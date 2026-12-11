import Mathlib

/-! Lift three integer arrays with a common line sum to a cube with prescribed margins. -/
namespace CubeLift
open Finset

variable {n : ℕ}

def spike (o i : Fin n) : ℤ := if i = o then 1 else 0

private theorem total (o : Fin n) : ∑ i, spike o i = 1 := by simp [spike]

def cell (o : Fin n) (A B C : Fin n → Fin n → ℤ) (r : ℤ) (i j k : Fin n) : ℤ :=
  spike o i * A j k + spike o j * B i k + spike o k * C i j -
  r * (spike o i * spike o j + spike o i * spike o k + spike o j * spike o k) +
  n * r * (spike o i * spike o j * spike o k)

def Balanced (A : Fin n → Fin n → ℤ) (r : ℤ) : Prop :=
  (∀ i, ∑ j, A i j = r) ∧ (∀ j, ∑ i, A i j = r)

/-- A common row and column sum suffices to prescribe all three families of lines. -/
theorem lift (o : Fin n) (A B C : Fin n → Fin n → ℤ) (r : ℤ)
    (a : Balanced A r) (b : Balanced B r) (c : Balanced C r) :
    (∀ j k, ∑ i, cell o A B C r i j k = A j k) ∧
    (∀ i k, ∑ j, cell o A B C r i j k = B i k) ∧
    (∀ i j, ∑ k, cell o A B C r i j k = C i j) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro x y
    simp only [cell, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      total, a.1, a.2, b.1, b.2, c.1, c.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

#print axioms lift
end CubeLift
