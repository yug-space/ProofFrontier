import Mathlib.Data.Fintype.Basic

/-! The universal neighbourhood-profile template for a separator of size five. -/
namespace Erdos23.SeparatorFiveTemplates

abbrev Base := Fin 5
abbrev Code := Fin 1024
abbrev Mask := Fin 32
abbrev Vertex := Fin 37

/-- The base edge {i,j}, with i<j, is bit j*(j−1)/2+i. -/
def baseEdge (d : Code) (i j : Base) : Bool :=
  let u := min i.val j.val
  let v := max i.val j.val
  decide (i ≠ j) && d.val.testBit (v*(v-1)/2+u)

/-- The outside profile is an independent subset with at least two base neighbours. -/
def valid (d : Code) (m : Mask) : Bool :=
  (List.finRange 5).any (fun i ↦ (List.finRange 5).any
    (fun j ↦ decide (i<j) && m.val.testBit i.val && m.val.testBit j.val)) &&
  (List.finRange 5).all (fun i ↦ (List.finRange 5).all (fun j ↦
    !(baseEdge d i j && m.val.testBit i.val && m.val.testBit j.val)))

def triangleFree (d : Code) : Bool :=
  (List.finRange 5).all (fun i ↦ (List.finRange 5).all (fun j ↦ (List.finRange 5).all
    (fun k ↦ !(baseEdge d i j && baseEdge d j k && baseEdge d k i))))

/-- Vertices 0..4 represent the separator and vertex 5+m represents outside profile m.
Invalid profiles are isolated. -/
def edge (d : Code) (i j : Vertex) : Bool :=
  let m : Mask := ⟨i.val-5,by omega⟩
  let n : Mask := ⟨j.val-5,by omega⟩
  if hi : i.val<5 then
    if hj : j.val<5 then baseEdge d ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else valid d n && n.val.testBit i.val
  else if j.val<5 then valid d m && m.val.testBit j.val
  else valid d m && valid d n && decide (m.val &&& n.val = 0)

end Erdos23.SeparatorFiveTemplates
