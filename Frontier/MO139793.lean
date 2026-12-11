import Mathlib

-- Target and definitions: https://lefttosolve.com/p/mo-139793 (credits in sources.json).

namespace OMA.S_mo_139793

theorem main : ∀ (G : Type*) [Group G] (σ : G ≃* G),
    (∀ x, σ (σ x) = x) → ∀ a u : G,
    (u⁻¹*a*σ u) * σ (u⁻¹*a*σ u) = u⁻¹ * (a*σ a) * u := by
  intro G _ σ h a u
  rw [map_mul,map_mul,map_inv,h]
  group

#print axioms main
end OMA.S_mo_139793
