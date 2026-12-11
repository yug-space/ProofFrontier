import TierA.FlagMomentOneSemantics
import TierA.FlagCertificates.Replay.Rows3
import TierA.FlagCertificates.Replay.Rows5

/-! Kernel replay of the two exported singleton non-neighbour moment rows. -/
namespace FlagMomentOne
open Finset SimpleGraph
open scoped Classical

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row386_atlas : ∀ j : Fin 107, FlagDual.row386.coefficients.value j = atlasScore j 17 := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem row519_atlas : ∀ j : Fin 107, FlagDual.row519.coefficients.value j = atlasScore j 15 := by
  decide +kernel

theorem satisfied_of_atlas (row : FlagDual.Row) (a : ℤ) (ineq : row.descriptor.isEquality = false)
    (cells : ∀ j : Fin 107, row.coefficients.value j = atlasScore j a)
    (G : FlagHistogram.Graph) (ht : G.CliqueFree 3) : row.satisfied (FlagHistogram.counts G ht) := by
  simp only [FlagDual.Row.satisfied, ineq, Bool.false_eq_true, if_false,
    FlagHistogram.eval_samples]
  calc
    _ = ∑ W ∈ FlagHistogram.samples, score (fun v w => decide (G.Adj v w)) W a := by
      apply sum_congr rfl
      intro W hW
      rw [cells, atlasScore_eq G ht hW]
    _ ≤ 0 := total_nonpositive _ _

theorem row386_satisfied (G : FlagHistogram.Graph) (ht : G.CliqueFree 3) :
    FlagDual.row386.satisfied (FlagHistogram.counts G ht) :=
  satisfied_of_atlas _ 17 rfl row386_atlas G ht

theorem row519_satisfied (G : FlagHistogram.Graph) (ht : G.CliqueFree 3) :
    FlagDual.row519.satisfied (FlagHistogram.counts G ht) :=
  satisfied_of_atlas _ 15 rfl row519_atlas G ht

#print axioms row386_satisfied
#print axioms row519_satisfied
end FlagMomentOne
