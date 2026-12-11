import Mathlib

-- Formal statement and definitions from https://lefttosolve.com/p/mo-172405 (see sources.json).

open scoped Pointwise
namespace OMA.S_mo_172405

theorem main : ∀ (G : Type) [Group G], ∀ A : Set G, A ⊆ (A * A⁻¹) * A := by
  intro G _ A x hx
  exact ⟨x*x⁻¹, ⟨x,hx,x⁻¹,by simpa using hx,rfl⟩, x,hx,by simp⟩

#print axioms main
end OMA.S_mo_172405
