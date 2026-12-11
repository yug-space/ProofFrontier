import Mathlib

-- Formal statement and definitions from https://lefttosolve.com/p/mo-138287 (see sources.json).

namespace OMA.S_mo_138287

def weight (a b : ℝ) (v : Bool) : ℝ := if v then a else b

theorem main : ∀ (a b : ℝ) (u v w : Bool), u ≠ v → v ≠ w →
    weight a b u + weight a b v + weight a b w ≤ max (2*a+b) (a+2*b) := by
  intro a b u v w h k
  cases u <;> cases v <;> cases w <;> try contradiction
  · apply le_max_of_le_right
    simp only [weight, Bool.false_eq_true, if_false, if_true]
    linarith
  · apply le_max_of_le_left
    simp only [weight, Bool.false_eq_true, if_false, if_true]
    linarith

#print axioms main
end OMA.S_mo_138287
