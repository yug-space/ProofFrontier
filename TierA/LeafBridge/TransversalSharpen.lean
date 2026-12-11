import TransversalMass
import StationaryCuts

/-! Transversal restrictions on a positive optimum and the independent-set stability test. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.TransversalSharpen
open IndependentFace WeightedExtremum WeightedNeighborhood WeightedTransfer
variable {V : Type} [Fintype V]

/-- Every weighted degree is at most one half at a positive optimum. -/
theorem peak_degree {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (hb : 0 < b) (r : V) : deg G w r ≤ 1/2 := by
  let A := univ.filter (G.Adj r)
  have ind : ∀ i ∈ A, ∀ j ∈ A, ¬G.Adj i j := fun _ hi _ hj ↦
    OMA.R_Erdos23_erdos_23_R2.tri tf (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have mass : deg G w r = ∑ i ∈ A, w i := by simp [A,deg,adj,sum_filter,ite_mul]
  linarith only [StationaryCuts.independent_half peak pos hb A ind,mass]

/-- Any set hitting all odd cycles at a positive optimum has mass at least twice
the ordered cut loss. In particular a violating optimum needs mass above 4/25. -/
theorem peak_transversal {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (hb : 0 < b)
    (S : Finset V) (c : V → Bool) (bip : ∀ i ∉ S, ∀ j ∉ S, G.Adj i j → c i ≠ c j) :
    2*b ≤ ∑ i ∈ S, w i := by
  have h := (TransversalMass.incidence G w (fun i ↦ (pos i).le) S c bip).trans
    (sum_le_sum (s := S) (fun i _ ↦ mul_le_mul_of_nonneg_left (peak_degree tf peak pos hb i) (pos i).le))
  rw [← sum_mul,peak.2.1] at h
  linarith

/-- The two disjoint neighborhoods of an edge induce a bipartite graph.
At a positive optimum their combined mass is at most one minus twice the loss. -/
theorem adjacent_degrees {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (hb : 0 < b) {i j : V} (ij : G.Adj i j) :
    deg G w i + deg G w j ≤ 1 - 2*b := by
  let T := univ.filter fun x ↦ ¬G.Adj i x ∧ ¬G.Adj j x
  let c := fun x ↦ decide (G.Adj i x)
  have bip : ∀ x ∉ T, ∀ y ∉ T, G.Adj x y → c x ≠ c y := by
    intro x hx y hy xy
    have h (v : V) (hv : v ∉ T) (no : ¬G.Adj i v) : G.Adj j v := by
      by_contra bad
      exact hv (mem_filter.mpr ⟨mem_univ _,no,bad⟩)
    by_cases sx : G.Adj i x <;> by_cases sy : G.Adj i y
    · exact False.elim (OMA.R_Erdos23_erdos_23_R2.tri tf sx sy xy)
    · simp [c,sx,sy]
    · simp [c,sx,sy]
    · exact False.elim (OMA.R_Erdos23_erdos_23_R2.tri tf (h x hx sx) (h y hy sy) xy)
  have part : (∑ x ∈ T, w x) + (deg G w i + deg G w j) = 1 := by
    rw [←peak.1.1.2]
    simp only [T,sum_filter,deg,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases a : G.Adj i x <;> by_cases c : G.Adj j x
    all_goals first | exact False.elim (OMA.R_Erdos23_erdos_23_R2.tri tf ij a c) |
      simp [adj,a,c]
  linarith only [peak_transversal tf peak pos hb T c bip,part]

/-- Any edge matching inside an odd-cycle transversal increases its required
mass at a positive optimum. The symmetric matrix has row capacities given by
vertex weights. Its double sum counts each matched edge twice. -/
theorem matched_transversal {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (hb : 0 < b)
    (T : Finset V) (c : V → Bool) (bip : ∀ i ∉ T, ∀ j ∉ T, G.Adj i j → c i ≠ c j)
    (f : V → V → ℝ) (nn : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ f i j)
    (sym : ∀ i j, f i j = f j i) (edge : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j → f i j = 0)
    (cap : ∀ i ∈ T, ∑ j ∈ T, f i j ≤ w i) :
    2*b + 2*b*(∑ i ∈ T, ∑ j ∈ T, f i j) ≤ ∑ i ∈ T, w i := by
  let gap := fun i ↦ 1/2 - deg G w i
  have gp (i : V) : 0 ≤ gap i := sub_nonneg.mpr (peak_degree tf peak pos hb i)
  have cell (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      2*b * f i j ≤ gap i * f i j + gap j * f j i := by
    rw [←sym i j,←add_mul]
    by_cases e : G.Adj i j
    · have h := adjacent_degrees tf peak pos hb e
      apply mul_le_mul_of_nonneg_right _ (nn i hi j hj)
      dsimp [gap]; linarith
    · simp [edge i hi j hj e]
  have cells := sum_le_sum (s := T) (fun i hi ↦ sum_le_sum (s := T) (fun j hj ↦ cell i hi j hj))
  have rev : (∑ i ∈ T, ∑ j ∈ T, gap j*f j i) = ∑ i ∈ T, ∑ j ∈ T, gap i*f i j := sum_comm
  simp only [sum_add_distrib,rev,←mul_sum] at cells
  have rows := sum_le_sum (s := T) (fun i hi ↦ mul_le_mul_of_nonneg_left (cap i hi) (gp i))
  have inc := TransversalMass.incidence G w (fun i ↦ (pos i).le) T c bip
  rw [peak.2.1] at inc
  have total : (∑ i ∈ T, gap i*w i) + (∑ i ∈ T, w i*deg G w i) = (1/2)*(∑ i ∈ T, w i) := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [gap]; ring
  linarith only [cells,rows,inc,total]

/-- For any cut, the product of the two neighbor masses of an independent
neighborhood is at most the total missing mass between the shores. -/
private theorem rectangle (K : SimpleGraph V) (z : V → ℝ) (nn : ∀ i, 0 ≤ z i)
    (c : V → Bool) (near : V → Prop) (ind : ∀ i j, near i → near j → ¬ K.Adj i j) :
    let p := fun b ↦ ∑ i, if c i=b then z i else 0
    let u := fun b ↦ ∑ i, if near i ∧ c i=b then z i else 0
    density K z - form K c z z + 2*u true*u false ≤ 2*p true*p false := by
  let P := fun b i ↦ if c i=b then z i else 0
  let U := fun b i ↦ if near i ∧ c i=b then z i else 0
  have cell (i j : V) : z i*(adj K i j*z j) - kernel K c i j*z i*z j +
      U true i*U false j + U true j*U false i ≤ P true i*P false j + P true j*P false i := by
    by_cases a : near i <;> by_cases b : near j <;> by_cases e : K.Adj i j
    all_goals first | exact False.elim (ind i j a b e) |
      (cases ci : c i <;> cases cj : c j <;> simp [U,P,kernel,adj,a,b,e,ci,cj,mul_comm,
        mul_nonneg (nn i) (nn j)])
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ cell i j))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at h
  change density K z - form K c z z + 2*(∑ i, U true i)*(∑ i, U false i) ≤
    2*(∑ i, P true i)*(∑ i, P false i)
  change density K z - form K c z z + _ + _ ≤ _ + _ at h
  linarith only [h]

/-- A maximum degree neighborhood proves the weighted Mantel stability inequality. -/
private theorem stability (K : SimpleGraph V) (tf : K.CliqueFree 3) (z : V → ℝ)
    (nn : ∀ i, 0 ≤ z i) (r : V) (top : ∀ i, deg K z i ≤ deg K z r) :
    density K z + form K (fun i ↦ decide (K.Adj r i)) z z ≤
      2*(deg K z r)*((∑ i, z i) - deg K z r) := by
  have h := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left
    (top i) (show 0 ≤ z i - adj K r i*z i by by_cases a : K.Adj r i <;> simp [adj,a,nn i]))
  simp only [sub_mul,sum_sub_distrib,←sum_mul] at h
  change density K z - _ ≤ (∑ i,z i)*deg K z r - deg K z r*deg K z r at h
  linarith only [h,rooted K tf z r]

private theorem sums_outside (S : Finset V) (w : V → ℝ) :
    (∑ i, w i) = (∑ i : S, w i.val) + (∑ i : IndependentDeletion.Outside S, w i.val) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S)]
  congr 1
  congr 1
  ext i
  simp

private theorem min_bound {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (prod : x*y ≤ a^2) : x+y-|x-y| ≤ 2*a := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    by_contra! bad
    have ax : a < x := by linarith
    nlinarith only [prod,mul_nonneg hx (sub_nonneg.mpr h),mul_self_lt_mul_self ha ax]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    by_contra! bad
    have ay : a < y := by linarith
    nlinarith only [prod,mul_nonneg hy (sub_nonneg.mpr h),mul_self_lt_mul_self ha ay]

/-- An independent set of mass at least 59/100 suffices for the conjectured bound.
The set S in this statement is its complement. -/
theorem large_independent (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (S : Finset V)
    (ind : ∀ i j : IndependentDeletion.Outside S, ¬ G.Adj i j)
    (small : (∑ i : S, w i.val) ≤ 41/100) : value G w ≤ 2/25 := by
  let K := G.comap (fun i : S ↦ i.val)
  let z := fun i : S ↦ w i
  let q := ∑ i, z i
  have nn (i : S) : 0 ≤ z i := hw.1 i
  have qpos : 0 ≤ q := sum_nonneg fun i _ ↦ nn i
  have qsmall : q ≤ 41/100 := small
  have tfK : K.CliqueFree 3 := tf.comap (SimpleGraph.Embedding.induce (G := G) (S : Set V)).isContained
  have qsum : (∑ i : IndependentDeletion.Outside S, w i.val) = 1-q := by
    have hs := sums_outside S w
    change (∑ i, w i) = q + _ at hs
    linarith only [hs,hw.2]
  have easy := (value_le G w _).trans_eq (IndependentDeletion.joined_form G S w
    (fun _ ↦ false) (fun _ ↦ true) ind)
  have vac : (∑ i : IndependentDeletion.Outside S,
      w i.val * IndependentDeletion.side G S w (fun _ ↦ false) i.val true) = 0 := by
    simp [IndependentDeletion.side]
  have zero : form K (fun _ ↦ false) z z = density K z :=
    (WeightApproximation.density_eq K z).symm
  change value G w ≤ form K (fun _ ↦ false) z z + 2*_ at easy
  rw [vac,zero] at easy
  by_contra! bad
  have dense : 2/25 < density K z := by linarith only [easy,bad]
  have mantel := EdgePivot.mantel K tfK z nn
  change 2*density K z ≤ q^2 at mantel
  have qlow : 2/5 < q := by
    by_contra! le
    have sq := sq_le_sq' (a := q) (b := (2/5 : ℝ)) (by linarith) le
    nlinarith only [sq,mantel,dense]
  cases isEmpty_or_nonempty S with
  | inl h => simp [density] at dense; linarith
  | inr h =>
    obtain ⟨r,_,top⟩ := univ.exists_max_image (deg K z) univ_nonempty
    let c := fun i : S ↦ decide (K.Adj r i)
    let P := deg K z r
    let F := form K c z z
    have stab : density K z + F ≤ 2*P*(q-P) := stability K tfK z nn r (fun i ↦ top i (mem_univ i))
    have sideT : (∑ i : S, if c i = true then z i else 0) = P := by
      simp [P,deg,c,adj,ite_mul]
    have sideF : (∑ i : S, if c i = false then z i else 0) = q-P := by
      have all : (∑ i : S, if c i = false then z i else 0) +
          (∑ i : S, if c i = true then z i else 0) = q := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        cases c i <;> simp
      linarith only [all,sideT]
    let D := density K z
    have upper : 2*P*(q-P) ≤ q^2/2 := by nlinarith only [sq_nonneg (2*P-q)]
    have few : F ≤ q^2/2 - D := by linarith only [stab,upper]
    let u := fun (i : IndependentDeletion.Outside S) b ↦ IndependentDeletion.side G S w c i b
    have product (i : IndependentDeletion.Outside S) : u i true*u i false ≤ q^2/2 - D := by
      let near := fun j : S ↦ G.Adj i j
      have no : ∀ a b, near a → near b → ¬ K.Adj a b := fun _ _ x y ↦ OMA.R_Erdos23_erdos_23_R2.tri tf x y
      have h := rectangle K z nn c near no
      dsimp only at h
      rw [sideT,sideF] at h
      change D - F + 2*u i true*u i false ≤ 2*P*(q-P) at h
      linarith only [stab,upper,h]
    have restrict (t : ℝ) (pos : 0 ≤ t) (cap : q^2/2-D ≤ t^2) : value G w ≤ F + 2*(1-q)*t := by
      obtain ⟨d,_,eq⟩ := IndependentDeletion.exact_reinsertion G S w c ind
      have un (i : IndependentDeletion.Outside S) (b : Bool) : 0 ≤ u i b :=
        sum_nonneg fun j _ ↦ by split <;> first | exact hw.1 j | rfl
      have each := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left
        (min_bound (un i false) (un i true) pos (by rw [mul_comm]; exact (product i).trans cap)) (hw.1 i.val))
      rw [←sum_mul,qsum] at each
      have h := (value_le G w d).trans_eq eq
      change value G w ≤ F + ∑ i : IndependentDeletion.Outside S, w i.val *
        (u i false + u i true - |u i false - u i true|) at h
      linarith only [each,h]
    change 2/25 < D at dense
    by_cases split : q ≤ 409/1000
    · have sq := sq_le_sq' (a := q) (b := (409/1000 : ℝ)) (by linarith) split
      have h := restrict (61/1000) (by norm_num) (by nlinarith only [sq,dense])
      nlinarith only [bad,h,few,dense,sq,qlow]
    · have sq := sq_le_sq' (a := q) (b := (41/100 : ℝ)) (by linarith) qsmall
      have h := restrict (8/125) (by norm_num) (by nlinarith only [sq,dense])
      nlinarith only [bad,h,few,dense,sq,lt_of_not_ge split]

/-- Every normalized weighting with an odd-cycle transversal of mass at most 8/59
admits an Erdős cut. -/
theorem light (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (T : Finset V) (c : V → Bool)
    (bip : ∀ i ∉ T, ∀ j ∉ T, G.Adj i j → c i ≠ c j) (small : (∑ i ∈ T, w i) ≤ 8/59) :
    value G w ≤ 2/25 := by
  by_cases lo : ∀ i ∈ T, deg G w i ≤ 59/100
  · have h := (TransversalMass.incidence G w hw.1 T c bip).trans
      (sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (lo i hi) (hw.1 i)))
    rw [←sum_mul] at h
    linarith
  push Not at lo
  obtain ⟨r,_,high⟩ := lo
  let S := univ.filter (fun i ↦ ¬G.Adj r i)
  have ind : ∀ i j : IndependentDeletion.Outside S, ¬ G.Adj i j := by
    intro i j
    exact OMA.R_Erdos23_erdos_23_R2.tri tf (by simpa [S] using i.property) (by simpa [S] using j.property)
  apply large_independent G tf w hw S ind
  rw [Finset.sum_coe_sort]
  have total : (∑ i ∈ S, w i) + deg G w r = 1 := by
    rw [←hw.2]
    simp only [S,sum_filter,deg,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases e : G.Adj r i <;> simp [adj,e]
  linarith

#print axioms matched_transversal
#print axioms adjacent_degrees
#print axioms light
#print axioms large_independent
#print axioms peak_transversal
end Erdos23.TransversalSharpen
