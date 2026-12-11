import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-336955
-- Stanley Yao Xiao · https://mathoverflow.net/questions/336955
-- Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.
section
namespace OMA.S_mo_336955

theorem main : ∀ p k : ℕ, p.Prime → (p^k).divisors.card = k+1 := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

#print axioms main
end OMA.S_mo_336955
end
