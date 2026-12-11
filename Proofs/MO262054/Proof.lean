import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-262054
-- Max Alekseyev · https://mathoverflow.net/questions/262054
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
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
end
