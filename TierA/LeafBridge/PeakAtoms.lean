import WeightedObstruction

/-! Restrictions on the individual vertex masses of a positive weighted maximum. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PeakAtoms
open IndependentFace IndependentRank WeightedNeighborhood WeightedExtremum StationaryCuts
variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}

private theorem degrees (G : SimpleGraph V) (w : V → ℝ) (j : V) :
    deg G w j = PeakDegree.degree G w j := by simp [deg,adj,PeakDegree.degree,ite_mul]

/-- If i and j ever have the same color in an optimal cut, moving j to the
other side cannot improve it. So j must have at least twice i's weight in neighbors. -/
theorem eligible (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (c : Tight G b w) {i j : V} (ij : G.Adj i j) (same : c.val i=c.val j) :
    2*w i ≤ deg G w j := by
  have low : w i ≤ monoDegree G c.val w j := by
    have nn (u : V) (_ : u ∈ univ) : 0 ≤ kernel G c.val j u * w u := by
      unfold kernel
      split <;> simp [(pos u).le]
    simpa only [monoDegree,kernel,if_pos (And.intro ij.symm same.symm),one_mul] using
      single_le_sum nn (mem_univ i)
  have flip := PeakDegree.flip_loss G c.val w j
  rw [c.property] at flip
  have h := peak.1.2.1 (fun k ↦ if k=j then !(c.val k) else c.val k)
  have ok := nonneg_of_mul_nonneg_right (flip ▸ sub_nonneg.mpr h : 0 ≤
    2*w j*(PeakDegree.degree G w j - 2*monoDegree G c.val w j))
    (mul_pos (by norm_num : (0:ℝ)<2) (pos j))
  rw [degrees]
  linarith

/-- Any set of vertices can send its entire weight to neighboring vertices
with enough weighted degree to lose the corresponding edge in an optimal cut. -/
theorem expansion (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (hb : 0<b)
    (S T : Finset V)
    (closed : ∀ i ∈ S, ∀ j, G.Adj i j → 2*w i ≤ deg G w j → j ∈ T) :
    ∑ i ∈ S, w i ≤ ∑ j ∈ T, w j := by
  obtain ⟨F,support⟩ := supported_flow peak pos
  have rows (i : V) (hi : i ∈ S) : b*w i = ∑ j ∈ T, F.mass i j := by
    rw [←F.row]
    symm
    apply sum_subset (subset_univ _)
    intro j _ outside
    apply le_antisymm _ (F.nonneg i j)
    by_contra! hit
    obtain ⟨c,e,same⟩ := support i j hit
    exact outside (closed i hi j e (eligible peak pos c e same))
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sum,mul_sum]
  simp_rw [←F.row]
  conv_lhs =>
    enter [2,i]
    rw [F.row]
  rw [sum_congr rfl rows,sum_comm]
  apply sum_le_sum
  intro j _
  simp_rw [F.symm _ j]
  exact sum_le_univ_sum_of_nonneg (fun i ↦ F.nonneg j i)

/-- The neighbors of i of degree at least twice its weight have enough
total weight to absorb all of i. -/
theorem neighbors (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) (hb : 0<b) (i : V) :
    w i ≤ ∑ j ∈ univ.filter (fun j ↦ G.Adj i j ∧ 2*w i ≤ deg G w j), w j := by
  have h := expansion peak pos hb {i}
    (univ.filter (fun j ↦ G.Adj i j ∧ 2*w i ≤ deg G w j)) (by
      intro u hu j e h
      obtain rfl := mem_singleton.mp hu
      exact mem_filter.mpr ⟨mem_univ _,e,h⟩)
  simpa only [sum_singleton] using h

/-- Even a neighbor too light in degree to lose the edge to i must pay
the full stationary loss from its other neighbors. -/
theorem neighbor_floor (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    {i j : V} (heavy : b ≤ w i) (e : G.Adj i j) : w i+b ≤ deg G w j := by
  by_cases high : 2*w i ≤ deg G w j
  · linarith
  let y := fun k ↦ if k=j then (1:ℝ) else 0
  obtain ⟨c,tight,large⟩ := PeakDegree.profile_test peak y (by simp [y])
    (fun k hk ↦ ((pos k).ne' hk).elim)
  simp only [y,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at large
  have diff : c i ≠ c j := fun eq ↦ high (eligible peak pos ⟨c,tight⟩ e eq)
  have cell (k : V) : (if k=i then w i else 0) + kernel G c j k*w k ≤ adj G j k*w k := by
    by_cases hi : k=i
    · subst k
      simp [kernel,e.symm,diff.symm,adj]
    · by_cases edge : G.Adj j k <;> by_cases col : c j=c k <;>
        simp [hi,kernel,adj,edge,col,(pos k).le]
  have bound := sum_le_sum (s := univ) (fun k _ ↦ cell k)
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at bound
  exact (add_le_add_right large _).trans bound

/-- Refined neighborhood inequality. The first term pays for the neighbors
that can lose the edge to i. All residual neighbor mass pays at least w i+b. -/
theorem atom_bound (tf : G.CliqueFree 3) (peak : OptimalPeak G b w)
    (pos : ∀ i, 0 < w i) (hb : 0<b) (i : V) (heavy : b ≤ w i) :
    b + 4*(w i)^2 + 2*(w i+b)*(deg G w i-w i) ≤ density G w := by
  let T := fun j ↦ G.Adj i j ∧ 2*w i ≤ deg G w j
  have enough := neighbors peak pos hb i
  rw [sum_filter] at enough
  have cell (j : V) :
      (w i+b)*(adj G i j*w j) + (w i-b)*(if T j then w j else 0) ≤
        adj G i j*w j*deg G w j := by
    by_cases h : T j
    · simp only [if_pos h,adj,if_pos h.1,one_mul]
      nlinarith only [mul_le_mul_of_nonneg_left h.2 (pos j).le]
    · rw [if_neg h,mul_zero,add_zero]
      by_cases e : G.Adj i j
      · simp only [adj,if_pos e,one_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (neighbor_floor peak pos heavy e) (pos j).le
      · simp [adj,e]
  have total := sum_le_sum (s := univ) (fun j _ ↦ cell j)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at total
  have loss := peak.1.2.1 (fun j ↦ decide (G.Adj i j))
  rw [rooted G tf w i] at loss
  change (w i+b)*deg G w i + _ ≤ _ at total
  change w i ≤ ∑ j, if T j then w j else 0 at enough
  nlinarith only [loss,total,mul_le_mul_of_nonneg_left enough (sub_nonneg.mpr heavy)]

private theorem degree_mass (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (hb : 0<b) (i : V) : w i ≤ deg G w i := by
  apply (neighbors peak pos hb i).trans
  rw [sum_filter]
  apply sum_le_sum
  intro j _
  by_cases e : G.Adj i j <;> simp [adj,e]
  split <;> simp [(pos j).le]

private theorem half_density (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i) :
    2*b ≤ density G w := by
  have low := sum_le_sum (s := univ) (fun j _ ↦ mul_le_mul_of_nonneg_left
    ((PeakDegree.degree_lower peak j (pos j)).trans_eq (degrees _ _ _).symm) (pos j).le)
  rw [←sum_mul,peak.1.1.2,one_mul] at low
  exact low

theorem middle_atom {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (band : letI := H.fintype; density H.graph H.w ≤ 3197/10000) (i : H.V) :
    H.w i < 49/200 := by
  let := H.fintype
  have hb : 0<H.b := by linarith [H.above]
  have mass := degree_mass H.peak H.positive hb i
  by_contra! big
  have heavy : H.b ≤ H.w i := by linarith [half_density H.peak H.positive]
  have h := atom_bound H.triangleFree H.peak H.positive hb i heavy
  nlinarith only [h,H.above,band,mul_nonneg (add_nonneg (H.positive i).le hb.le)
    (sub_nonneg.mpr mass),sq_nonneg (H.w i-49/200),big]

/-- If two vertices are adjacent, the heavier one has degree at least twice
the lighter one's mass. If no optimal cut loses their edge, the entire
matching demand of the heavier vertex must be met by other neighbors. -/
theorem edge_degree (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (hb : 0 < b) {i j : V} (e : G.Adj i j) (order : w j ≤ w i) :
    2*w j ≤ deg G w i := by
  by_contra! small
  obtain ⟨F,support⟩ := supported_flow peak pos
  have zero : F.mass i j=0 := by
    refine le_antisymm (le_of_not_gt ?_) (F.nonneg _ _)
    intro h
    obtain ⟨c,_,same⟩ := support i j h
    exact small.not_ge (eligible peak pos c e.symm same.symm)
  have cell (k : V) : F.mass i k + (if j=k then b*w j else 0) ≤ b*(adj G i k*w k) := by
    by_cases jk : j=k
    · subst k
      simp [zero,adj,e]
    rw [if_neg jk,add_zero]
    by_cases h : G.Adj i k
    · simp only [adj,if_pos h,one_mul]
      rw [F.symm,F.row k |>.symm]
      exact single_le_sum (fun v _ ↦ F.nonneg k v) (mem_univ i)
    · simpa [adj,h] using F.cap i k
  have total := sum_le_sum (s := univ) (fun k _ ↦ cell k)
  rw [sum_add_distrib,F.row,sum_ite_eq,if_pos (mem_univ _),←mul_sum,←mul_add] at total
  have bound : w i + w j ≤ deg G w i := le_of_mul_le_mul_left total hb
  linarith

private theorem ordered_edge {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (band : letI := H.fintype; density H.graph H.w ≤ 3197/10000)
    {i j : H.V} (e : H.graph.Adj i j) (order : H.w j ≤ H.w i) :
    H.w i + H.w j < 3/8 := by
  let := H.fintype
  have hb : 0<H.b := by linarith [H.above]
  by_contra! large
  have x := middle_atom H band i
  have heavy : H.b ≤ H.w i := by linarith [half_density H.peak H.positive]
  have degree := edge_degree H.peak H.positive hb e order
  have h := atom_bound H.triangleFree H.peak H.positive hb i heavy
  have main : 2/25 + 4*(H.w i)^2 + 2*(H.w i+2/25)*(3/4-3*H.w i) ≤ 3197/10000 := by
    have replace := mul_le_mul (show H.w i+2/25 ≤ H.w i+H.b by linarith [H.above])
      (show 3/4-3*H.w i ≤ deg H.graph H.w i-H.w i by linarith)
      (by linarith) (by linarith [H.positive i])
    nlinarith only [replace,h,band,H.above]
  have nonneg := mul_nonneg (show 0 ≤ H.w i-3/16 by linarith)
    (show 0 ≤ 3/4-2*(H.w i)-6/25 by linarith)
  nlinarith only [main,nonneg,show 3/16 ≤ H.w i by linarith]

/-- In the residual density range every edge of a positive extremal
counterexample has combined mass strictly below three eighths. -/
theorem middle_edge {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (band : letI := H.fintype; density H.graph H.w ≤ 3197/10000)
    {i j : H.V} (e : H.graph.Adj i j) : H.w i + H.w j < 3/8 := by
  rcases le_total (H.w j) (H.w i) with order|order
  · exact ordered_edge H band e order
  · rw [add_comm]
    exact ordered_edge H band e.symm order

/-- The conjecture reduces to ruling out small atoms as well as the
previous simultaneous conditions, assuming the published density tails. -/
theorem general_iff (paper : LeafBridge.PublishedTails) :
    Erdos23.Statements.general ↔
      ¬ ∃ (N : ℕ) (H : SaturatedPeak.Witness (2/25) N),
        SaturatedPeak.SmallerSafe H ∧ WeightedObstruction.Conditions H ∧
        (∀ i, H.w i < 49/200) ∧ (∀ i j, H.graph.Adj i j → H.w i + H.w j < 3/8) := by
  rw [WeightedObstruction.general_iff paper]
  constructor
  · rintro excludes ⟨N,H,sm,cond,_,_⟩
    exact excludes ⟨N,H,sm,cond⟩
  · rintro excludes ⟨N,H,sm,cond⟩
    let := H.fintype
    have upper := (WeightedObstruction.strict_density paper H).2.le
    exact excludes ⟨N,H,sm,cond,middle_atom H upper,fun _ _ e ↦ middle_edge H upper e⟩

#print axioms general_iff
#print axioms neighbors
#print axioms neighbor_floor
#print axioms eligible
#print axioms edge_degree
#print axioms middle_edge
#print axioms expansion
#print axioms atom_bound
#print axioms middle_atom
end Erdos23.PeakAtoms
