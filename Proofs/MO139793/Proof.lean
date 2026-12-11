import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-139793
-- Basics · https://mathoverflow.net/questions/139793
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_139793

theorem main : ∀ (G : Type*) [Group G] (σ : G ≃* G),
    (∀ x, σ (σ x) = x) → ∀ a u : G,
    (u⁻¹*a*σ u) * σ (u⁻¹*a*σ u) = u⁻¹ * (a*σ a) * u := by
  intro G _ σ h a u
  rw [map_mul,map_mul,map_inv,h]
  group

#print axioms main
end OMA.S_mo_139793
end
