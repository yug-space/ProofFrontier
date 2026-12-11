import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-162476
-- Peter Dukes · https://mathoverflow.net/questions/162476
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section

namespace OMA.S_mo_162476

def cube : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![0, 4], ![0, 6]], ![![1, 4], ![2, 5]]]

def lineSum : Fin 3 × Fin 2 × Fin 2 → ℤ
  | (d, u, v) => ∑ t : Fin 2,
      if d = 0 then cube t u v else if d = 1 then cube u t v else cube u v t

theorem main :
    Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11 := by
  constructor
  · intro x y
    revert x y
    decide +kernel
  · decide +kernel

#print axioms main
end OMA.S_mo_162476
end
