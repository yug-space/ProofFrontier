import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-172405
-- H. Khas · https://mathoverflow.net/questions/172405
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section

open scoped Pointwise
namespace OMA.S_mo_172405

theorem main : ∀ (G : Type) [Group G], ∀ A : Set G, A ⊆ (A * A⁻¹) * A := by
  intro G _ A x hx
  exact ⟨x*x⁻¹, ⟨x,hx,x⁻¹,by simpa using hx,rfl⟩, x,hx,by simp⟩

#print axioms main
end OMA.S_mo_172405
end
