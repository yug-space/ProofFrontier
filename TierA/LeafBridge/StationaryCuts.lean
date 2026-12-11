import PeakDegree
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! A single distribution on tight cuts balances every vertex of a positive optimum. -/
open Finset
open scoped Classical
namespace Erdos23.StationaryCuts
open IndependentFace WeightedExtremum IndependentRank
variable {V : Type} [Fintype V]

private theorem pairing {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (pos : ∀ i, 0 < w i) (a : V → ℝ) :
    ∃ c, form G c w w = b ∧ (∑ i, a i)*b ≤ ∑ i, a i*monoDegree G c w i := by
  let k := 1 - ∑ i, a i
  let y := fun i ↦ a i + k*w i
  have mass : ∑ i, y i = 1 := by simp [y,k,sum_add_distrib,← mul_sum,peak.1.1.2]
  obtain ⟨c,hc,lb⟩ := PeakDegree.profile_test peak y mass
    (fun i hi ↦ ((pos i).ne' hi).elim)
  have identity : ∑ i, w i*monoDegree G c w i = b := by
    rw [← hc]
    unfold form monoDegree
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros
    ring
  simp only [y,add_mul,mul_assoc,sum_add_distrib,← mul_sum,identity] at lb
  dsimp [k] at lb
  exact ⟨c,hc,by linarith⟩

abbrev Tight (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) := {c : V → Bool // form G c w w = b}

/-- Probability weights on the optimal cuts, with identical mean monochromatic neighbour
mass at every vertex. The constant is the minimum ordered loss. -/
theorem balanced {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (pos : ∀ i, 0 < w i) :
    ∃ μ : Tight G b w → ℝ, (∀ c, 0 ≤ μ c) ∧ (∑ c, μ c = 1) ∧
      ∀ i, ∑ c, μ c * monoDegree G c.val w i = b := by
  classical
  let row := fun c : Tight G b w ↦ monoDegree G c.val w
  let z : V → ℝ := fun _ ↦ b
  have member : z ∈ convexHull ℝ (Set.range row) := by
    by_contra out
    obtain ⟨f,u,sep,low⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((Set.finite_range row).isCompact_convexHull ℝ).isClosed out
    let a (i : V) := f (Pi.single (M := fun _ ↦ ℝ) i 1)
    have dual (v : V → ℝ) : f v = ∑ i, a i*v i := by
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      simp [a,mul_comm]
    obtain ⟨c,hc,ineq⟩ := pairing peak pos a
    let C : Tight G b w := ⟨c,hc⟩
    have bad := (sep (row C) (subset_convexHull ℝ _ ⟨C,rfl⟩)).trans low
    rw [dual,dual] at bad
    simp only [row,C,z,← sum_mul] at bad
    exact ineq.not_gt bad
  rw [convexHull_range_eq_exists_affineCombination] at member
  obtain ⟨s,p,positive,one,atZ⟩ := member
  rw [s.affineCombination_eq_linear_combination _ _ one] at atZ
  refine ⟨fun c ↦ if c ∈ s then p c else 0, fun c ↦ by by_cases h : c ∈ s <;> simp [h,positive],
    by simpa using one, ?_⟩
  intro i
  have eval := congrFun atZ i
  simpa [ite_mul,Finset.sum_apply,row,z] using eval

/-- A symmetric measure on ordered edges coming from the minimizing cuts. -/
structure Flow (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) where
  mass : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ mass i j
  symm : ∀ i j, mass i j = mass j i
  cap : ∀ i j, mass i j ≤ if G.Adj i j then w i*w j else 0
  row : ∀ i, ∑ j, mass i j = b*w i

/-- The coupling only charges edges lost by an optimal cut. -/
theorem supported_flow {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (pos : ∀ i, 0 < w i) : ∃ F : Flow G b w, ∀ i j, 0 < F.mass i j →
      ∃ c : Tight G b w, G.Adj i j ∧ c.val i = c.val j := by
  classical
  obtain ⟨μ,nn,total,bal⟩ := balanced peak pos
  let p (i j : V) := ∑ c, μ c * kernel G c.val i j
  have box (i j : V) : p i j ≤ if G.Adj i j then 1 else 0 := by
    calc
      p i j ≤ ∑ c, μ c * (if G.Adj i j then 1 else 0) := by
        apply sum_le_sum
        intro c _
        apply mul_le_mul_of_nonneg_left _ (nn c)
        by_cases e : G.Adj i j <;> simp [kernel,e]
        split <;> norm_num
      _ = _ := by rw [← sum_mul,total,one_mul]
  refine ⟨⟨fun i j ↦ w i*w j*p i j, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    apply mul_nonneg (mul_nonneg (pos i).le (pos j).le)
    apply sum_nonneg
    intro c _
    apply mul_nonneg (nn c)
    unfold kernel
    split <;> norm_num
  · intro i j
    rw [mul_comm (w i) (w j)]
    congr 1
    apply sum_congr rfl
    intro c _
    simp [kernel,G.adj_comm i j,eq_comm (a := c.val i)]
  · intro i j
    have hi := mul_le_mul_of_nonneg_left (box i j) (mul_nonneg (pos i).le (pos j).le)
    by_cases e : G.Adj i j <;> simpa [e] using hi
  · intro i
    rw [mul_comm b]
    calc
      _ = w i * ∑ c, μ c * monoDegree G c.val w i := by
        simp only [p,monoDegree,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro c _
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [bal]
  · intro i j hit
    change 0 < w i*w j*p i j at hit
    by_contra! never
    have zero : p i j = 0 := by
      apply sum_eq_zero
      intro c _
      have miss : ¬(G.Adj i j ∧ c.val i = c.val j) := fun h ↦ never c h.1 h.2
      simp [kernel,miss]
    simp [zero] at hit

theorem flow {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (pos : ∀ i, 0 < w i) : Nonempty (Flow G b w) :=
  ⟨(supported_flow peak pos).choose⟩

/-- Mass with first endpoint in A and second endpoint in B has a lower
bound from its two marginals and an upper bound from the graph. -/
theorem capacity {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (F : Flow G b w)
    (total : ∑ i, w i = 1) (A B : Finset V) :
    b*((∑ i ∈ A, w i)+(∑ j ∈ B, w j)-1) ≤
      ∑ i ∈ A, ∑ j ∈ B, if G.Adj i j then w i*w j else 0 := by
  have col (j : V) : ∑ i, F.mass i j = b*w j := by
    simpa only [F.symm _ j] using F.row j
  have first : (∑ i ∈ A, ∑ j ∈ B, F.mass i j) + (∑ i ∈ A, ∑ j ∈ Bᶜ, F.mass i j) =
      b*∑ i ∈ A, w i := by
    simp_rw [← sum_add_distrib,sum_add_sum_compl,F.row,mul_sum]
  have other : (∑ i ∈ A, ∑ j ∈ Bᶜ, F.mass i j) ≤ b * ∑ j ∈ Bᶜ, w j := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← col]
    exact sum_le_univ_sum_of_nonneg (fun i ↦ F.nonneg i j)
  have partition := B.sum_add_sum_compl w
  rw [total] at partition
  have upper := sum_le_sum (s := A) (fun i _ ↦ sum_le_sum (s := B) (fun j _ ↦ F.cap i j))
  nlinarith only [first,other,upper,congrArg (fun t ↦ b*t) partition]

/-- In particular each independent set has weight at most one half. -/
theorem independent_half {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (pos : ∀ i, 0 < w i) (hb : 0 < b) (A : Finset V)
    (ind : ∀ i ∈ A, ∀ j ∈ A, ¬G.Adj i j) : 2 * ∑ i ∈ A, w i ≤ 1 := by
  obtain ⟨F⟩ := flow peak pos
  have h := capacity F peak.1.1.2 A A
  have zero : (∑ i ∈ A, ∑ j ∈ A, if G.Adj i j then w i*w j else 0) = 0 :=
    sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ by simp [ind i hi j hj]
  rw [zero] at h
  have := nonpos_of_mul_nonpos_right h hb
  linarith

/-- At a positive peak a single globally minimizing cut controls the loss after
subtracting any weight vector. The correction is its loss on the subtracted vector. -/
theorem subtract_weights {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (u : V → ℝ) :
    ∃ c, form G c w w = b ∧ form G c (fun i ↦ w i - u i) (fun i ↦ w i - u i) ≤
      b*(1 - 2*∑ i, u i) + form G c u u := by
  obtain ⟨c,tight,slope⟩ := pairing peak pos u
  have expand := expansion G c w u (-1)
  rw [derivative,tight] at expand
  have sub : shift w u (-1) = fun i ↦ w i - u i := by ext i; simp [shift,sub_eq_add_neg]
  rw [sub] at expand
  exact ⟨c,tight,by nlinarith only [slope,expand]⟩

/-- Removing an independent set of mass a leaves ordered loss at most b(1−2a)
on the restriction of some globally optimal cut. We retain the original normalization. -/
theorem independent_residual {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (A : Finset V)
    (ind : ∀ i ∈ A, ∀ j ∈ A, ¬G.Adj i j) :
    ∃ c, form G c w w = b ∧
      form G c (fun i ↦ if i ∈ A then 0 else w i) (fun i ↦ if i ∈ A then 0 else w i)
        ≤ b*(1 - 2*∑ i ∈ A, w i) := by
  classical
  let u := fun i ↦ if i ∈ A then w i else 0
  obtain ⟨c,tight,bound⟩ := subtract_weights peak pos u
  have zero : form G c u u = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp_all [u,kernel]
  have weights : (fun i ↦ w i - u i) = fun i ↦ if i ∈ A then 0 else w i := by
    ext i
    by_cases h : i ∈ A <;> simp [u,h]
  exact ⟨c,tight,by simpa [zero,weights,u] using bound⟩

/-- An independent set with exactly half the weight at a positive peak leaves a
bipartite induced complement. The exhibiting cut is globally optimal. -/
theorem half_bipartite_complement {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (A : Finset V)
    (ind : ∀ i ∈ A, ∀ j ∈ A, ¬G.Adj i j) (half : 2*∑ i ∈ A, w i = 1) :
    ∃ c, form G c w w = b ∧ ∀ i ∉ A, ∀ j ∉ A, G.Adj i j → c i ≠ c j := by
  classical
  obtain ⟨c,tight,upper⟩ := independent_residual peak pos A ind
  rw [half,sub_self,mul_zero] at upper
  refine ⟨c,tight,?_⟩
  intro i hi j hj e same
  let z := fun k ↦ if k ∈ A then 0 else w k
  let f := fun k l ↦ kernel G c k l * z k * z l
  have nn (k l : V) : 0 ≤ f k l := by
    have nz (t : V) : 0 ≤ z t := by dsimp [z]; split <;> simp [le_of_lt (pos _)]
    have nk : 0 ≤ kernel G c k l := by unfold kernel; split <;> norm_num
    exact mul_nonneg (mul_nonneg nk (nz k)) (nz l)
  have one := single_le_sum (s := univ) (fun l _ ↦ nn i l) (mem_univ j)
  have row := single_le_sum (s := univ) (f := fun k ↦ ∑ l, f k l)
    (fun k _ ↦ sum_nonneg (fun l _ ↦ nn k l)) (mem_univ i)
  have bad : f i j ≤ 0 := one.trans (row.trans upper)
  simp [f,kernel,z,hi,hj,e,same,not_le.mpr (mul_pos (pos i) (pos j))] at bad

#print axioms subtract_weights
#print axioms independent_residual
#print axioms half_bipartite_complement
#print axioms flow
#print axioms capacity
#print axioms independent_half
#print axioms balanced
end Erdos23.StationaryCuts
