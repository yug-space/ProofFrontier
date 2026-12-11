import Mathlib

-- Formal statement and definitions from https://lefttosolve.com/p/mo-187699 (see sources.json).

namespace OMA.S_mo_187699

theorem main : ∀ p : ℕ, Nat.Prime p →
    (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧
    (∀ a b : ℕ, a + p * b = p ↔ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by
  intro p hp
  refine ⟨fun d hd ↦ (Nat.dvd_prime hp).mp hd, ?_⟩
  intro a b
  constructor
  · intro h
    have hb : b ≤ 1 := by
      apply le_of_mul_le_mul_left _ hp.pos
      omega
    interval_cases b <;> simp_all
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

#print axioms main
end OMA.S_mo_187699
