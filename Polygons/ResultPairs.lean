import Polygons.ResultSources

/-! Counting crossing points by the unique pair of polygon orders through each point. -/
noncomputable section

namespace Polygons
open OMA.S_oeis_a399145

/-- The common statement of the two-polygon calculation, before summing over orders. -/
def PairFormula : Prop := ∀ {s : ℝ}, s = 0 ∨ s = 1/2 → ∀ {m k : ℕ}, 3 ≤ m → m < k →
    (boundary s m ∩ boundary s k).Finite ∧
    (boundary s m ∩ boundary s k).ncard = 2 * (m - shared s m k)

/-- The points common to at least two polygons, all of order at most N. -/
def total (s : ℝ) (N : ℕ) : Set ℂ :=
  {p | ∃ m k : ℕ, 3 ≤ m ∧ m < k ∧ k ≤ N ∧ p ∈ boundary s m ∧ p ∈ boundary s k}

theorem mem_orderPairs {N : ℕ} {t : ℕ × ℕ} :
    t ∈ orderPairs N ↔ 3 ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ N := by
  simp only [orderPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem Clear.only_two {s : ℝ} (hc : Clear s) {m k l : ℕ} (hm : 3 ≤ m) (hmk : m < k)
    (hl : 3 ≤ l) {p : ℂ} (hpm : p ∈ boundary s m) (hpk : p ∈ boundary s k)
    (hpl : p ∈ boundary s l) : l = m ∨ l = k := by
  rcases lt_trichotomy l m with h | h | h
  · exact (hc l m k hl h hmk p hpl hpm hpk).elim
  · exact Or.inl h
  rcases lt_trichotomy l k with h' | h' | h'
  · exact (hc m l k hm h h' p hpm hpl hpk).elim
  · exact Or.inr h'
  · exact (hc m k l hm hmk h' p hpm hpk hpl).elim

theorem total_count {s : ℝ} (hs : s = 0 ∨ s = 1/2) (hc : Clear s)
    (pairs : PairFormula) (N : ℕ) :
    (total s N).Finite ∧ (total s N).ncard =
      2 * ∑ t ∈ orderPairs N, (t.1 - shared s t.1 t.2) := by
  let f (t : ℕ × ℕ) := boundary s t.1 ∩ boundary s t.2
  have hu : total s N = ⋃ t ∈ (↑(orderPairs N) : Set (ℕ × ℕ)), f t := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_coe, mem_orderPairs, f, Set.mem_inter_iff]
    constructor
    · rintro ⟨m, k, hm, hmk, hk, hp, hp'⟩
      exact ⟨(m,k), ⟨hm, hmk, hk⟩, hp, hp'⟩
    · rintro ⟨t, ⟨hm, hmk, hk⟩, hp, hp'⟩
      exact ⟨t.1, t.2, hm, hmk, hk, hp, hp'⟩
  have hf : ∀ t ∈ (↑(orderPairs N) : Set (ℕ × ℕ)), (f t).Finite := by
    intro t ht
    obtain ⟨hm, hmk, _⟩ := mem_orderPairs.mp ht
    exact (pairs hs hm hmk).1
  have hd : (↑(orderPairs N) : Set (ℕ × ℕ)).PairwiseDisjoint f := by
    intro t ht u hu' hne
    obtain ⟨hm, hmk, _⟩ := mem_orderPairs.mp ht
    obtain ⟨ha, hab, _⟩ := mem_orderPairs.mp hu'
    apply Set.disjoint_left.mpr
    rintro p ⟨hpm, hpk⟩ ⟨hpa, hpb⟩
    have ha' := hc.only_two hm hmk ha hpm hpk hpa
    have hb' := hc.only_two hm hmk (ha.trans hab.le) hpm hpk hpb
    apply hne
    exact Prod.ext (by omega) (by omega)
  have ht := (orderPairs N).finite_toSet
  rw [hu]
  refine ⟨ht.biUnion hf, ?_⟩
  rw [ht.ncard_biUnion hf hd, finsum_mem_eq_finite_toFinset_sum _ ht,
    show ht.toFinset = orderPairs N by ext; simp, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t hmem
  obtain ⟨hm, hmk, _⟩ := mem_orderPairs.mp hmem
  exact (pairs hs hm hmk).2

theorem sum_orderPairs (N : ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ t ∈ orderPairs N, f t =
      ∑ k ∈ Finset.Icc 3 N, ∑ m ∈ Finset.Ico 3 k, f (m,k) := by
  rw [orderPairs, Finset.sum_filter, Finset.sum_product_right]
  have houter : Finset.Icc 3 N ⊆ Finset.range (N+1) := by
    intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  rw [Finset.sum_subset houter]
  · refine Finset.sum_congr rfl ?_
    intro k hk
    rw [← Finset.sum_filter]
    have he : {m ∈ Finset.range (N+1) | 3 ≤ m ∧ m < k} = Finset.Ico 3 k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at *
      omega
    rw [he]
  · intro k hk hn
    have he : Finset.Ico 3 k = ∅ := by
      ext m
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, Finset.mem_range,
        Finset.mem_Icc] at *
      omega
    rw [he, Finset.sum_empty]

end Polygons
