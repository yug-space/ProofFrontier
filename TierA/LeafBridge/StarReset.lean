import PeakPivot

/-! Reset a whole neighborhood using a single random color. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.StarReset
open IndependentFace IndependentRank WeightedNeighborhood WeightedExtremum
variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}

private theorem test (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (a : V → ℝ) :
    ∃ c, form G c w w = b ∧ (∑ i, a i)*b ≤ ∑ i, a i*monoDegree G c w i := by
  let t := 1 - ∑ i, a i
  let y := fun i ↦ a i + t*w i
  obtain ⟨c,h,k⟩ := PeakDegree.profile_test peak y
    (by simp [y,t,sum_add_distrib,←mul_sum,peak.1.1.2])
    (fun i hi ↦ ((pos i).ne' hi).elim)
  have cost : ∑ i, w i*monoDegree G c w i = b := by
    rw [←h]
    simp only [monoDegree,form,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros
    ring
  simp only [y,add_mul,mul_assoc,sum_add_distrib,←mul_sum,cost] at k
  unfold t at k
  exact ⟨c,h,by linarith⟩

private noncomputable def reset (G : SimpleGraph V) (r : V) (c : V → Bool) (a : Bool) (i : V) :=
  if G.Adj r i then a else if i=r then !a else c i

omit [Fintype V] in
private theorem delta (tf : G.CliqueFree 3) (r : V) (c : V → Bool) (i j : V) :
    kernel G (reset G r c true) i j + kernel G (reset G r c false) i j -
      2*kernel G c i j =
    adj G r i*(adj G i j - (if j=r then 1 else 0) - 2*kernel G c i j) +
    adj G r j*(adj G j i - (if i=r then 1 else 0) - 2*kernel G c j i) := by
  by_cases ir : i=r
  · subst i
    by_cases e : G.Adj r j
    · simp [kernel,reset,adj,e,e.symm,eq_comm (a := c j)]
    · simp [kernel,reset,adj,e,show ¬G.Adj j r from mt Adj.symm e]
  by_cases jr : j=r
  · subst j
    by_cases e : G.Adj r i
    · simp [kernel,reset,adj,e,e.symm,eq_comm (a := c r)]
    · simp [kernel,reset,adj,e,show ¬G.Adj i r from mt Adj.symm e]
  by_cases e : G.Adj i j
  · have tri := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf r i j
    by_cases a : G.Adj r i <;> by_cases d : G.Adj r j
    · exact (tri a d e).elim
    all_goals cases ci : c i <;> cases cj : c j <;>
      norm_num [kernel,adj,reset,ir,jr,e,e.symm,a,d,ci,cj]
  · simp [kernel,adj,e,show ¬G.Adj j i from mt Adj.symm e,ir,jr]

/-- Recoloring the closed neighborhood in both orientations cannot improve
a minimizing cut. Test this at a cut with high loss on the open neighborhood. -/
theorem star (tf : G.CliqueFree 3) (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (r : V) : (w r+2*b)*deg G w r ≤ ∑ i, adj G r i*w i*deg G w i := by
  let a := fun i ↦ adj G r i*w i
  obtain ⟨c,h,low⟩ := test peak pos a
  let z := fun i j ↦ a i * (adj G i j*w j - (if j=r then w r else 0) -
    2*(kernel G c i j*w j))
  have cell (i j : V) :
      kernel G (reset G r c true) i j*w i*w j + kernel G (reset G r c false) i j*w i*w j -
      2*(kernel G c i j*w i*w j) = z i j + z j i := by
    have t := congrArg (fun x : ℝ ↦ x*w i*w j) (delta tf r c i j)
    dsimp only [z,a]
    by_cases ir : i=r <;> by_cases jr : j=r <;>
      simp only [ir,jr,if_true,if_false] at t ⊢ <;> linarith only [t]
  have total := sum_congr (s₁ := univ) rfl (fun i _ ↦
    sum_congr (s₁ := univ) rfl (fun j _ ↦ cell i j))
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at total
  rw [show (∑ i, ∑ j, z j i) = ∑ i, ∑ j, z i j from sum_comm] at total
  have useful : 0 ≤ ∑ i, ∑ j, z i j := by
    have t := peak.1.2.1 (reset G r c true)
    have f := peak.1.2.1 (reset G r c false)
    unfold form at t f h
    linarith only [total,t,f,h]
  have row (i : V) : ∑ j, z i j =
      a i*deg G w i - a i*w r - 2*(a i*monoDegree G c w i) := by
    unfold z
    rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),←mul_sum]
    unfold deg monoDegree
    ring
  simp_rw [row] at useful
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←mul_sum] at useful
  change (w r+2*b)*(∑ i, a i) ≤ ∑ i, a i*deg G w i
  linarith only [low,useful]

theorem constraint (tf : G.CliqueFree 3) (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (r : V) : b + 2*(w r+2*b)*deg G w r ≤ density G w := by
  have h := peak.1.2.1 (fun j ↦ decide (G.Adj r j))
  rw [rooted G tf w r] at h
  linarith only [h,star tf peak pos r]

private theorem ordered {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (band : letI := H.fintype; density H.graph H.w ≤ 3197/10000)
    {i j : H.V} (e : H.graph.Adj i j) (order : H.w j ≤ H.w i) :
    H.w i + H.w j < 3361/10000 := by
  let := H.fintype
  have hb : 0 < H.b := by linarith [H.above]
  have inc := PeakPivot.incident H.triangleFree (fun k ↦ (H.positive k).le) e
  rw [H.peak.2.1] at inc
  obtain ⟨F,support⟩ := StationaryCuts.supported_flow H.peak H.positive
  by_contra! big
  rcases (F.nonneg i j).eq_or_lt with zero|hit
  · have di := PeakPivot.degree F e
    have dj := PeakPivot.degree F e.symm
    rw [F.symm j i] at dj
    rw [←zero,add_zero] at di dj
    have a := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left di hb) (H.positive i).le
    have c := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left dj hb) (H.positive j).le
    nlinarith only [a,c,inc,H.above,band,big,sq_nonneg (H.w i-H.w j),
      sq_nonneg (H.w i+H.w j-3361/10000)]
  obtain ⟨cut,_,same⟩ := support i j hit
  have di := PeakAtoms.eligible H.peak H.positive cut e.symm same.symm
  have dj := PeakAtoms.eligible H.peak H.positive cut e same
  have x := H.positive i
  have y := H.positive j
  have p := mul_le_mul_of_nonneg_left big x.le
  rcases le_total (H.w i) (2082/10000) with small|large
  · have t := mul_nonneg (sub_nonneg.mpr small)
      (show 0 ≤ H.w i-1279/10000 by linarith)
    nlinarith only [inc,H.above,band,p,t,mul_le_mul_of_nonneg_left di x.le,
      mul_le_mul_of_nonneg_left dj y.le]
  · have resetBound := constraint H.triangleFree H.peak H.positive j
    have u := mul_le_mul (show H.w j+2*(2/25) ≤ H.w j+2*H.b by linarith [H.above])
      dj (by linarith) (by linarith)
    have t := mul_nonneg (sub_nonneg.mpr large)
      (show 0 ≤ 2879/10000-H.w i by linarith [PeakAtoms.middle_atom H band i])
    nlinarith only [u,t,p,resetBound,H.above,band]

theorem middle_edge {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (band : letI := H.fintype; density H.graph H.w ≤ 3197/10000)
    {i j : H.V} (e : H.graph.Adj i j) : H.w i + H.w j < 3361/10000 := by
  rcases le_total (H.w j) (H.w i) with order|order
  · exact ordered H band e order
  · rw [add_comm]
    exact ordered H band e.symm order

/-- With the density tails assumed, it suffices to rule out witnesses
obeying the sharper bound on all adjacent pairs simultaneously. -/
theorem general_iff (paper : LeafBridge.PublishedTails) :
    Erdos23.Statements.general ↔
      ¬ ∃ (N : ℕ) (H : SaturatedPeak.Witness (2/25) N),
        SaturatedPeak.SmallerSafe H ∧ WeightedObstruction.Conditions H ∧
        (∀ i, H.w i < 49/200) ∧ (∀ i j, H.graph.Adj i j → H.w i + H.w j < 3361/10000) := by
  rw [PeakPivot.general_iff paper]
  constructor
  · rintro excludes ⟨N,H,sm,cond,atoms,edges⟩
    exact excludes ⟨N,H,sm,cond,atoms,fun i j e ↦ by linarith only [edges i j e]⟩
  · rintro excludes ⟨N,H,sm,cond,atoms,_⟩
    let := H.fintype
    have upper := (WeightedObstruction.strict_density paper H).2.le
    exact excludes ⟨N,H,sm,cond,atoms,fun _ _ e ↦ middle_edge H upper e⟩

#print axioms general_iff
#print axioms star
#print axioms constraint
#print axioms middle_edge
end Erdos23.StarReset
