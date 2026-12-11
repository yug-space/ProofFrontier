import TierA.FiniteFlagAtlas
import TierA.FlagCertificates.Replay.Soundness
import TierA.FlagPolicySampling

/-! Counting the 107 atlas classes in an actual 25-vertex graph and transporting
a separating certificate to the graph's seven-vertex samples. -/
namespace FlagHistogram
open Finset SimpleGraph
open scoped Classical

abbrev V := Fin 25
abbrev Graph := SimpleGraph V
abbrev samples := (univ : Finset V).powersetCard 7

/-- Values on sets of other sizes do not enter the histogram. -/
noncomputable def index (G : Graph) (ht : G.CliqueFree 3) (W : Finset V) : Fin 107 :=
  if h : W.card = 7 then FiniteFlagAtlas.sampleIndex G ht W h else 0

theorem index_iso (G : Graph) (ht : G.CliqueFree 3) {W : Finset V} (h : W ∈ samples) :
    Nonempty (FiniteFlagAtlas.representative (index G ht W) ≃g G.induce (W : Set V)) := by
  have hc := (mem_powersetCard.mp h).2
  simpa only [index, dif_pos hc] using FiniteFlagAtlas.sampleIndex_iso G ht W hc

noncomputable def counts (G : Graph) (ht : G.CliqueFree 3) : FlagDual.Histogram :=
  fun j => (samples.filter (fun W => index G ht W = j)).card

/-- Grouping any sample statistic that depends only on the isomorphism class. -/
theorem sum_counts {A : Type*} [AddCommMonoid A] (G : Graph) (ht : G.CliqueFree 3)
    (f : Fin 107 → A) :
    (∑ j, counts G ht j • f j) = ∑ W ∈ samples, f (index G ht W) := by
  simpa only [counts, sum_const] using
    (sum_fiberwise' samples (index G ht) f)

theorem counts_mass (G : Graph) (ht : G.CliqueFree 3) :
    ∑ j, counts G ht j = 480700 := by
  have h := sum_counts G ht (fun _ => (1 : ℕ))
  rw [← (by decide : Nat.choose 25 7 = 480700)]
  simpa [samples, card_powersetCard] using h

theorem counts_nonempty (G : Graph) (ht : G.CliqueFree 3) :
    ∃ j, 0 < counts G ht j := by
  by_contra! h
  have zero (j) : counts G ht j = 0 := Nat.eq_zero_of_le_zero (h j)
  have m := counts_mass G ht
  simp [zero] at m

theorem eval_samples (G : Graph) (ht : G.CliqueFree 3) (row : FlagDual.Row) :
    FlagDual.evaluation row (counts G ht) =
    ∑ W ∈ samples, row.coefficients.value (index G ht W) := by
  simpa only [FlagDual.evaluation, nsmul_eq_mul, mul_comm] using
    sum_counts G ht (fun j : Fin 107 => row.coefficients.value j)

abbrev Cut25 (G : Graph) := ∃ H : Graph, H ≤ G ∧ H.IsBipartite ∧
  (G.edgeFinset \ H.edgeFinset).card ≤ 25

/-- It suffices to identify each stored coefficient with a local score on the
actual seven-sets and prove the required zero/sign for that score's total in a
counterexample. These are explicit inputs to this transport theorem. -/
theorem cut_of_local_rows (G : Graph) (ht : G.CliqueFree 3) (c : FlagDual.Certificate)
    (valid : c.valid = true) (score : FlagDual.Term → Finset V → ℚ)
    (sameScore : ∀ t ∈ c.terms, ∀ W ∈ samples,
      (t.row.coefficients.value (index G ht W) : ℚ) = score t W)
    (signs : FlagCutPolicy.all_losses_ge_26 G → ∀ t ∈ c.terms,
      if t.row.descriptor.isEquality then (∑ W ∈ samples, score t W) = 0
      else (∑ W ∈ samples, score t W) ≤ 0) : Cut25 G := by
  by_contra noCut
  apply FlagDual.certificate_excludes_histogram c valid (counts G ht) (counts_nonempty G ht)
  intro t mem
  have total : (FlagDual.evaluation t.row (counts G ht) : ℚ) =
      ∑ W ∈ samples, score t W := by
    rw [eval_samples, Int.cast_sum]
    exact sum_congr rfl (sameScore t mem)
  have sign := signs (FlagCutPolicy.losses_of_no_bipartite_cut G noCut) t mem
  rw [← total] at sign
  cases e : t.row.descriptor.isEquality <;> simp only [FlagDual.Row.satisfied, e,
    Bool.false_eq_true, if_false, if_true] at sign ⊢ <;> exact_mod_cast sign

#print axioms index_iso
#print axioms counts_mass
#print axioms counts_nonempty
#print axioms eval_samples
#print axioms cut_of_local_rows
end FlagHistogram
