import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-316613
-- Empy2 · https://mathoverflow.net/questions/316613
-- Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.
section
namespace OMA.S_mo_316613

theorem main : ∀ (m : ℝ) (_hm : 1 ≤ m),
    let good := m^3 + 3*m*(m*(m-1)/2)
    let total := (3*m)*(3*m-1)*(3*m-2)/6
    9*good - 5*total = 9*m^2 - 5*m ∧ 5*total ≤ 9*good := by
  intro m h
  dsimp
  constructor
  · ring
  · nlinarith [show 0 ≤ m*(m-1) by nlinarith]

#print axioms main
end OMA.S_mo_316613
end
