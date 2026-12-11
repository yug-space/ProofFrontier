import TierA.FlagRoots
import TierA.FlagCutPolicy
import TierA.FiniteFlagSampling

/-! Edge-row formulas on a seven-vertex representative. Compressed category
signs are read in increasing raw category order, as in graph_tables.py. -/
namespace FlagEdgeRows
open Finset SimpleGraph FlagRoots
open scoped Classical

/-- For a fixed root graph, an outside adjacency mask may only meet an
independent set of roots in a triangle-free graph. -/
def allowedMask (r rootMask mask : ℕ) : Bool :=
  (List.range r).all fun i => (List.range r).all fun j =>
    !(decide (i < j) && rootMask.testBit (lexBit r i j) && mask.testBit i && mask.testBit j)

def categories (r rootMask : ℕ) : List ℕ :=
  List.range r ++ (((List.range (2^r)).filter (allowedMask r rootMask)).map (r + ·))

def expandedColor (r rootMask : ℕ) (signs : List ℤ) (raw : ℕ) : Option Bool :=
  let classes := categories r rootMask
  match signs[classes.idxOf raw]? with
  | some 1 => some true
  | some (-1) => some false
  | _ => none

noncomputable def policy {V : Type*} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Tuple r V) (rootMask : ℕ) (signs : List ℤ) (v : V) : Option Bool :=
  expandedColor r rootMask signs (category G ρ v)

/-- Integral inverse probability of including the endpoints of a sampled edge,
on the common scale 60. -/
def edgeScale (r t : ℕ) : ℕ := 60 * (25-r).descFactorial t / (7-r).descFactorial t

theorem edgeScale_eq (r t : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 5) (ht : t ≤ 2) :
    (edgeScale r t : ℚ) = 60 * FiniteFlagSampling.liftFactor r t :=
  (FiniteFlagSampling.edge_scale_60 r t hr hr' ht).symm

abbrev Vertex := Fin 7
abbrev Graph := SimpleGraph Vertex

/-- Local coefficient of an actual fixed-edge descriptor in the raw integer scale. -/
noncomputable def fixed (G : Graph) [DecidableRel G.Adj] (r rootMask m : ℕ) : ℤ :=
  ∑ ρ ∈ validRoots G r rootMask,
    ((∑ e ∈ G.edgeFinset, (edgeScale r (e.toFinset \ rootSet ρ).card : ℤ)) - 60 * (m : ℤ))

/-- Local coefficient of an actual partial-colouring descriptor in the raw integer scale. -/
noncomputable def cut (G : Graph) [DecidableRel G.Adj] (r rootMask : ℕ) (signs : List ℤ) : ℤ :=
  ∑ ρ ∈ validRoots G r rootMask, (120 * (371450 : ℤ) * 26 -
    2 * ∑ e ∈ G.edgeFinset, (edgeScale r (e.toFinset \ rootSet ρ).card : ℤ) *
      FlagCutPolicy.weight (policy G ρ rootMask signs e.out.1) (policy G ρ rootMask signs e.out.2))

#print axioms edgeScale_eq
end FlagEdgeRows
