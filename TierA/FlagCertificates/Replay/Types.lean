import Std

/-! Exact integer replay of the normalized dual vectors. The coefficient trees use
a binary lookup with common subintervals collapsed to constants. -/
namespace FlagDual

inductive Cells where
  | constant (value : Int)
  | fork (pivot : Nat) (left right : Cells)

def Cells.value : Cells → Nat → Int
  | .constant x, _ => x
  | .fork pivot left right, j => if j < pivot then left.value j else right.value j

def Cells.maxAbs : Cells → Nat
  | .constant x => x.natAbs
  | .fork _ left right => max left.maxAbs right.maxAbs

/-- Descriptor fields follow the `terms` entries in the dual JSON files. -/
inductive Descriptor where
  | cut (roots rootMask : Nat) (colors : List Int)
  | fixed (roots rootMask edgeCount : Nat)
  | square (roots outside rootMask : Nat) (vector : List Int)
  | consecutive (roots outside rootMask feature : Nat) (offset : Int)

def Descriptor.isEquality : Descriptor → Bool
  | .fixed .. => true
  | _ => false

structure Row where
  descriptor : Descriptor
  coefficients : Cells

structure Term where
  row : Row
  multiplier : Int
  scaled : Int

structure Certificate where
  edgeCount : Nat
  denominator : Nat
  terms : List Term

/-- Equality rows may have either sign and refer to the same edge count.
Every other row must have nonnegative multiplier. Rescaling exactly clears
the maximum-absolute-entry denominator used in the JSON checker. -/
def Term.valid (m denominator : Nat) (t : Term) : Bool :=
  let norm := t.row.coefficients.maxAbs
  0 < norm && t.scaled * (norm : Int) == t.multiplier * (denominator : Int) &&
  match t.row.descriptor with
  | .fixed _ _ m' => m' == m
  | _ => 0 ≤ t.scaled && 0 ≤ t.multiplier

def total (terms : List Term) (j : Nat) : Int :=
  (terms.map (fun term => term.scaled * term.row.coefficients.value j)).sum

/-- Check all multipliers and the strict positivity of every atlas coordinate. -/
def Certificate.valid (c : Certificate) : Bool :=
  0 < c.denominator && c.terms.all (Term.valid c.edgeCount c.denominator) &&
  (List.range 107).all (fun j => 0 < total c.terms j)

end FlagDual
