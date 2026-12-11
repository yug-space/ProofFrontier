import TierA.FlagHistogram
import TierA.FlagFixedOne

/-! The nine one-root fixed-edge coefficient rows vanish on the histogram of
every actual graph with the stated number of edges. -/
namespace FlagFixedHistogram
open Finset SimpleGraph FlagHistogram
open scoped Classical

/-- Each edge occurs in exactly (23 choose 5) seven-vertex samples. -/
theorem induced_edges_total (G : Graph) :
    (∑ W ∈ samples, (G.induce (W : Set V)).edgeFinset.card) = 33649 * G.edgeFinset.card := by
  have occurrences (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (∑ W ∈ samples, if e.toFinset ⊆ W then 1 else 0) = (33649 : ℕ) := by
    have two : e.toFinset.card = 2 := by
      rw [Sym2.card_toFinset, if_neg (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, samples,
      card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega), two, card_univ]
    decide
  simp_rw [← G.card_filter_edgeFinset_toFinset_subset, Finset.card_filter]
  rw [sum_comm, sum_congr rfl occurrences, sum_const, nsmul_eq_mul, mul_comm]
  simp

/-- An exported one-root fixed-edge row is exactly zero, directly on the
unlabelled type histogram, without any remaining local-coefficient input. -/
theorem evaluation_zero (G : Graph) (ht : G.CliqueFree 3) (x : ℕ × FlagDual.Row)
    (hx : x ∈ FlagFixedOne.fixedRows) (hm : x.1 = G.edgeFinset.card) :
    FlagDual.evaluation x.2 (counts G ht) = 0 := by
  rw [eval_samples]
  have per (W) (hw : W ∈ samples) : x.2.coefficients.value (index G ht W) =
      6000 * ((G.induce (W : Set V)).edgeFinset.card : ℤ) - 420 * x.1 := by
    obtain ⟨iso⟩ := index_iso G ht hw
    rw [FlagFixedOne.coefficient_eq x hx, FlagFixedOne.rootedSum_eq, iso.card_edgeFinset_eq]
  rw [sum_congr rfl per, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, induced_edges_total,
    sum_const, nsmul_eq_mul, hm]
  have sc : samples.card = 480700 := by
    rw [samples, card_powersetCard, card_univ]
    decide
  rw [sc, Nat.cast_mul]
  ring

#print axioms induced_edges_total
#print axioms evaluation_zero
end FlagFixedHistogram
