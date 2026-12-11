import Mathlib

-- Target and definitions: https://lefttosolve.com/p/mo-336955 (credits in sources.json).

namespace OMA.S_mo_336955

theorem main : ∀ p k : ℕ, p.Prime → (p^k).divisors.card = k+1 := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

#print axioms main
end OMA.S_mo_336955
