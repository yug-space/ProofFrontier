import PrismRounding
import EdgePivot

/-! On a minimum-order obstruction both halves of a rounded balanced prism are supported
on proper subgraphs, so both halves satisfy the conjectured bound. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PrismMinimal
open IndependentFace WeightedExtremum WeightedNeighborhood SaturatedPeak PrismRounding FractionalPrism

/-- Any clique of at most two vertices in a positive obstruction has total weight below one half. -/
theorem clique_mass {N : ℕ} (H : Witness (2/25) N) (S : Finset H.V)
    (clique : H.graph.IsClique S) (size : S.card ≤ 2) : ∑ i ∈ S, H.w i < 1/2 := by
  let := H.fintype
  have bad : 2/25 < value H.graph H.w := H.peak.2.1 ▸ H.above
  have pair {i j : H.V} (e : H.graph.Adj i j) : H.w i+H.w j < 1/2 :=
    EdgePivot.pair_lt_half _ H.triangleFree _ H.peak.1.1 bad e
  by_cases two : S.card=2
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
    have edge := clique (by simp : i ∈ ({i,j} : Finset H.V)) (by simp : j ∈ ({i,j} : Finset H.V)) ne
    simpa [ne] using pair edge
  by_cases one : S.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have near : ∃ j, H.graph.Adj i j := by
      by_contra! none
      have deg := PeakDegree.degree_lower H.peak i (H.positive i)
      simp [PeakDegree.degree,none] at deg
      linarith only [deg,H.above]
    obtain ⟨j,e⟩ := near
    simp
    linarith only [H.positive j,pair e]
  have : S=∅ := card_eq_zero.mp (by omega)
  simp [this]

private theorem shore_safe {N : ℕ} (H : Witness (2/25) N) (small : SmallerSafe H)
    (a : H.V → ℝ) (nn : ∀ i, 0 ≤ a i) (half : @Finset.sum H.V ℝ _ (@univ H.V H.fintype) a = 1/2)
    (omitted : ∃ i, a i=0) : @value H.V H.fintype H.graph a ≤ 1/50 := by
  let := H.fintype
  obtain ⟨i,zero⟩ := omitted
  let S := (univ : Finset H.V).erase i
  let K := H.graph.comap (fun j : S ↦ j.val)
  have proper : S ≠ univ := by
    intro eq
    have mem : i ∈ S := by rw [eq]; exact mem_univ i
    exact notMem_erase i univ mem
  have less : Fintype.card S < Fintype.card H.V := by
    rw [Fintype.card_coe]
    exact (card_lt_card (ssubset_of_subset_of_ne (subset_univ S) proper)).trans_eq card_univ
  have tri : K.CliqueFree 3 := H.triangleFree.comap
    (SimpleGraph.Embedding.induce (G := H.graph) (S : Set H.V)).isContained
  have off (j : H.V) (h : j ∉ S) : a j=0 := by
    have eq : j=i := by simpa [S] using h
    exact eq ▸ zero
  have total : ∑ j : S, a j = 1/2 := by
    rw [← sum_subtype S (fun _ ↦ Iff.rfl)]
    exact (sum_subset (subset_univ S) (fun j _ hj ↦ off j hj)).trans half
  have simplex : (fun j : S ↦ 2*a j) ∈ stdSimplex ℝ S := by
    exact ⟨fun j ↦ mul_nonneg (by norm_num) (nn j),by rw [←mul_sum,total];norm_num⟩
  have bound := small S K less tri _ simplex
  rw [WeightApproximation.value_scale] at bound
  rw [PositiveSupport.value_restrict H.graph S a off]
  change value K (fun j ↦ a j) ≤ _
  linarith only [bound]

private theorem zero_off_small {V : Type} [Fintype V] (w a b : V → ℝ) (S : Finset V)
    (small : ∑ i ∈ S, w i < 1/2) (hb : ∀ i, 0 ≤ b i) (hbw : ∀ i, b i ≤ w i)
    (mass : ∑ i, b i = 1/2) (outside : ∀ i ∉ S, 0 < b i → a i=0) :
    ∃ i, a i=0 := by
  by_contra! all
  have zero {i : V} (hi : i ∉ S) : b i=0 := by
    by_contra ne
    exact all i (outside i hi (lt_of_le_of_ne (hb i) (Ne.symm ne)))
  have eq := sum_subset (f := b) (subset_univ S) (fun j _ hj ↦ zero hj)
  have bound := sum_le_sum (s := S) (fun i _ ↦ hbw i)
  linarith only [eq,mass,small,bound]

/-- Every balanced fractional allocation, with arbitrary fixed labels, is tested by the
sharp smaller-graph bounds on both rounded shores of a minimum-order obstruction. -/
theorem balanced {N : ℕ} (H : Witness (2/25) N) (small : SmallerSafe H)
    (x : H.V → ℝ) (l r : H.V → Fin 4) : letI := H.fintype
    feasible H.w (1/2) x → 5*H.b ≤ density H.graph H.w + 2*cost H.graph H.w l r x + 2/25 := by
  let := H.fintype
  intro hx
  obtain ⟨a,ha,minimal,clique,size⟩ := exists_min_two H.graph H.triangleFree H.w l r x hx
  let b (i : H.V) := H.w i-a i
  let S := splitSet H.w a
  have mass := clique_mass H S clique size
  have ha₀ (i : H.V) : 0 ≤ a i := ha.1.1 i
  have ha₁ (i : H.V) : a i ≤ H.w i := ha.1.2 i
  have hb₀ (i : H.V) : 0 ≤ b i := sub_nonneg.mpr (ha₁ i)
  have hb₁ (i : H.V) : b i ≤ H.w i := sub_le_self _ (ha₀ i)
  have hb : ∑ i, b i=1/2 := by
    simp only [b,sum_sub_distrib,H.peak.1.1.2,ha.2]
    norm_num
  have left : ∃ i, a i=0 := zero_off_small H.w a b S mass hb₀ hb₁ hb (by
    intro i outside pos
    by_contra ne
    exact outside (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (ha₀ i) (Ne.symm ne),sub_pos.mp pos⟩))
  have right : ∃ i, b i=0 := zero_off_small H.w b a S mass ha₀ ha₁ ha.2 (by
    intro i outside pos
    by_contra ne
    exact outside (mem_filter.mpr ⟨mem_univ _,pos,sub_pos.mp (lt_of_le_of_ne (hb₀ i) (Ne.symm ne))⟩))
  have goodA := shore_safe H small a ha₀ ha.2 left
  have goodB := shore_safe H small b hb₀ hb right
  have h := combined H.graph a b l r
  unfold doubled at h
  rw [RealTwins.value_sum _ _ _ ha₀ hb₀,RealTwins.density_sum] at h
  have add : (fun i ↦ a i+b i) = H.w := funext fun i ↦ by dsimp [b];ring
  rw [add,H.peak.2.1] at h
  have low := minimal x hx
  change defect H.graph a b l r ≤ cost H.graph H.w l r x at low
  linarith only [h,low,goodA,goodB]

/-- The same estimate in the two-fragment interface of the fractional prism theorem. -/
theorem split {N : ℕ} (H : Witness (2/25) N) (small : SmallerSafe H)
    (x y : H.V → ℝ) (l r : H.V → Fin 4) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (parts : (fun i ↦ x i+y i) = H.w) : letI := H.fintype
    (∑ i, x i)=1/2 →
      5*H.b ≤ density H.graph H.w + 2*defect H.graph x y l r + 2/25 := by
  let := H.fintype
  intro half
  have sums (i : H.V) : x i+y i=H.w i := congrFun parts i
  have f : feasible H.w (1/2) x := ⟨⟨hx,fun i ↦ by linarith only [sums i,hy i]⟩,half⟩
  have test := balanced H small x l r f
  have eq : (fun i ↦ H.w i-x i) = y := funext fun i ↦ by linarith only [sums i]
  simpa only [cost,eq] using test

#print axioms clique_mass
#print axioms balanced
#print axioms split
end Erdos23.PrismMinimal
