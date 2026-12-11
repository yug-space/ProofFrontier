import Mathlib

-- Target and definitions: https://lefttosolve.com/p/mo-194961 (credits in sources.json).

namespace OMA.S_mo_194961

theorem main : Fintype.card {x : Fin 2 → ZMod 2 // x 0 = 0} = 2 := by
  decide +kernel

#print axioms main
end OMA.S_mo_194961
