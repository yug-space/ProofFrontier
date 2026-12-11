import TierA.FlagFastEdge
import TierA.FlagTupleEnum

/-! Fixed-arity root codes and cut evaluators for the three- and four-root
partial-colouring rows in the 77-edge dual. -/
namespace FlagFourRoot
open FlagEdgeEval FlagFastEdge

def sig3 (A : AdjTable) (f : Fin 3 → V) : ℕ :=
  (A (f 0) (f 1)).toNat + 2 * (A (f 0) (f 2)).toNat + 4 * (A (f 1) (f 2)).toNat

theorem sig3_eq (G : Graph) [DecidableRel G.Adj] (A : AdjTable) (ha : ∀ x y, A x y = decide (G.Adj x y))
    (f : Fin 3 → V) : sig3 A f = rootFn G f := by
  by_cases h01 : G.Adj (f 0) (f 1) <;>
  by_cases h02 : G.Adj (f 0) (f 2) <;>
  by_cases h12 : G.Adj (f 1) (f 2) <;>
  simp [sig3, rootFn, Fin.sum_univ_three, FlagRoots.lexBit, *]

def run (r : ℕ) (code : (Fin r → V) → ℕ) (A : AdjTable) (edges : List (V × V))
    (mask : ℕ) (palette : ℕ → Option Bool) : ℤ :=
  FlagTupleEnum.enumerateDistinct r fun f =>
    if code f = mask then FlagFastEdge.cut r A edges palette (List.ofFn f) else 0

theorem run_eq (G : Graph) [DecidableRel G.Adj] (A : AdjTable) (ha : ∀ x y, A x y = decide (G.Adj x y))
    {r : ℕ} (code : (Fin r → V) → ℕ) (hc : ∀ f, code f = rootFn G f)
    (edges : List (V × V)) (he : edges = edgeList A (List.finRange 7) (List.finRange 7))
    (mask : ℕ) (signs : List ℤ) (palette : ℕ → Option Bool)
    (hp : ∀ n, palette n = FlagEdgeRows.expandedColor r mask signs n) :
    run r code A edges mask palette = FlagEdgeRows.cut G r mask signs := by
  rw [← cutValue_eq]
  unfold run cutValue
  apply congrArg (FlagTupleEnum.enumerateDistinct r)
  funext f
  rw [hc]
  split <;> simp only [cut_eq G A ha edges he mask signs palette hp]

end FlagFourRoot
