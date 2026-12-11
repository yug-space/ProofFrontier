import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-263535
-- Bidyut Sanki · https://mathoverflow.net/questions/263535
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_263535

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → Even n := by
  intro n G _ h
  have e := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
  rw [Nat.even_iff]
  omega

#print axioms main
end OMA.S_mo_263535
end
