import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-266008
-- Kurisuto Asutora · https://mathoverflow.net/questions/266008
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_266008

theorem main : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (Y : ℝ),
  (∀ p ∈ S, Nat.Prime p ∧ 0 ≤ f p ∧ f p < 1) →
  (∏ p ∈ S, (1 - f p)⁻¹) ≤ Y →
  (∏ p ∈ S, (1 - f p / p)⁻¹) ≤ Y := by
  intro S f Y hyp bound
  refine le_trans (Finset.prod_le_prod ?_ ?_) bound
  · intro p hp
    obtain ⟨prime,lo,hi⟩ := hyp p hp
    have h : (1 : ℝ) ≤ p := by exact_mod_cast prime.one_le
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_self lo h).trans hi.le))
  · intro p hp
    obtain ⟨prime,lo,hi⟩ := hyp p hp
    have h : (1 : ℝ) ≤ p := by exact_mod_cast prime.one_le
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hi) (sub_le_sub_left (div_le_self lo h) 1)

#print axioms main
end OMA.S_mo_266008
end
