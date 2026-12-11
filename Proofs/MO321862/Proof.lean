import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-321862
-- James Propp · https://mathoverflow.net/questions/321862
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section
namespace OMA.S_mo_321862

theorem main : (∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
  constructor
  · intro n hn
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num
  · intro x hx y hy e
    simp only [Set.mem_Icc] at hx hy
    dsimp at e
    have t (z : ℕ) (h : 1 ≤ z) : z ≤ z^2 := by nlinarith
    have eq : x^2+y = y^2+x := by have := t x hx.1; have := t y hy.1; omega
    nlinarith

#print axioms main
end OMA.S_mo_321862
end
