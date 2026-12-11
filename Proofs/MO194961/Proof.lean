import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-194961
-- Alexey Milovanov · https://mathoverflow.net/questions/194961
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_194961

theorem main : Fintype.card {x : Fin 2 → ZMod 2 // x 0 = 0} = 2 := by
  decide +kernel

#print axioms main
end OMA.S_mo_194961
end
