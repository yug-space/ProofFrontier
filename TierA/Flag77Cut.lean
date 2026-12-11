import TierA.FlagFourRoot
import TierA.FlagFourFold
import TierA.Flag77Data

/-! Numerical cut rows measured on each labelled seven-vertex representative. -/
namespace Flag77Cut
open Flag77Data FlagFastEdge FlagFourRoot FlagDual FlagEdgeEval

def row : ℕ → Row
  | 0 => Reduced77.row0 | 1 => Reduced77.row1 | 2 => Reduced77.row2 | 3 => Reduced77.row3
  | 4 => Reduced77.row4 | 5 => Reduced77.row5 | 6 => Reduced77.row6 | _ => Reduced77.row7

def four (A : AdjTable) (edges : List (V × V)) (mask : ℕ) (colors : ℕ → Option Bool) : ℤ :=
  FlagFourFold.raw A mask (fun f => FlagFastEdge.cut 4 A edges colors (List.ofFn f))

private theorem four_eq (G : Graph) [DecidableRel G.Adj] (A : AdjTable)
    (ha : ∀ x y, A x y = decide (G.Adj x y)) (edges : List (V × V))
    (he : edges = edgeList A (List.finRange 7) (List.finRange 7))
    (z : Fin 64) (signs : List ℤ) (colors : ℕ → Option Bool)
    (hp : ∀ n, colors n = FlagEdgeRows.expandedColor 4 z signs n) :
    four A edges z colors = FlagEdgeRows.cut G 4 z signs := by
  rw [four, FlagFourFold.raw_eq G A ha z, ← cutValue_eq]
  unfold cutValue
  apply congrArg (FlagTupleEnum.enumerateDistinct 4)
  funext f
  split <;> simp only [FlagFastEdge.cut_eq G A ha edges he z signs colors hp]

def eval (k : Fin 8) (i : Fin 107) : ℤ :=
  let d := data i
  let s := spec k
  let A := adj d.matrix
  if s.r = 3 then run 3 (sig3 A) A d.edges s.mask (palette s)
  else four A d.edges s.mask (palette s)

theorem eval_eq (k : Fin 8) (i : Fin 107) [DecidableRel (FiniteFlagAtlas.representative i).Adj] :
    eval k i = FlagEdgeRows.cut (FiniteFlagAtlas.representative i) (spec k).r (spec k).mask (spec k).signs := by
  let G := FiniteFlagAtlas.representative i
  let A := adj (data i).matrix
  have ha := adj_eq i
  have he := edges_eq i
  have hp := palette_eq k
  have nr : (spec k).r = 3 ∨ (spec k).r = 4 := by fin_cases k <;> decide
  rcases nr with h | h
  · simp only [eval, h, if_pos]
    exact run_eq G A ha (sig3 A) (sig3_eq G A ha) _ he _ _ _ (by simpa only [h] using hp)
  · simp only [eval, h, Nat.reduceEqDiff, if_false]
    have zlt : (spec k).mask < 64 := by fin_cases k <;> decide
    exact four_eq G A ha _ he ⟨_,zlt⟩ _ _ (by simpa only [h] using hp)

#print axioms eval_eq
end Flag77Cut
