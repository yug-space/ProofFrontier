import Mathlib

-- Target and definitions: https://lefttosolve.com/p/mo-262054 (credits in sources.json).

namespace OMA.S_mo_262054

theorem main : ∀ a b c t : ℚ, t ≠ 0 →
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * c +
      b * (a + c) * (t + t⁻¹) + a * c * (t + t⁻¹) ^ 2 =
    (a + b * t + c * t ^ 2) * (a + b * t⁻¹ + c * (t⁻¹) ^ 2) := by
  intro a b c t h
  field_simp
  ring

#print axioms main
end OMA.S_mo_262054
