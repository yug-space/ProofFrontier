import Mathlib

-- Target and definitions: https://lefttosolve.com/p/mo-316613 (credits in sources.json).

namespace OMA.S_mo_316613

theorem main : ∀ (m : ℝ) (hm : 1 ≤ m),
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
