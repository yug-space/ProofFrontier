import TierA.FlagPolicySampling
import TierA.FlagRoots

/-! The four flag row families summed over ordered, distinct roots. The
selection of roots, the colours and the integer flag scores can vary by row. -/
namespace FlagRootRows
open Finset SimpleGraph
open scoped Classical

abbrev V := Fin 25
abbrev Graph := SimpleGraph V
abbrev Roots (r : ℕ) := FlagRoots.Tuple r V
abbrev samples := (univ : Finset V).powersetCard 7
abbrev support {r : ℕ} (p : Roots r) := FlagRoots.rootSet p

inductive Recipe where
  | cut (r : ℕ) (size : r ≤ 5) (tuples : Finset (Roots r))
      (colour : Roots r → FlagCutPolicy.Policy) (scale : ℕ)
  | fixed (r : ℕ) (size : r ≤ 5) (tuples : Finset (Roots r)) (scale : ℕ)
  | square (r s : ℕ) (size : r + 2*s ≤ 7) (tuples : Finset (Roots r))
      (value : Roots r → Finset V → ℤ) (scale : ℕ)
  | consecutive (r s : ℕ) (size : r + 2*s ≤ 7) (tuples : Finset (Roots r))
      (mark : Roots r → Finset V → Bool) (offset : ℤ) (scale : ℕ)

def Recipe.isEquality : Recipe → Bool
  | .fixed .. => true
  | _ => false

noncomputable def Recipe.score (G : Graph) (W : Finset V) : Recipe → ℚ
  | .cut _ _ tuples colour scale => (scale : ℚ) * ∑ p ∈ tuples,
      ((if support p ⊆ W then 26 else 0) -
       FiniteFlagSampling.sampledEdges G (support p) W (FlagPolicySampling.edgeCost (colour p)))
  | .fixed _ _ tuples scale => (scale : ℚ) * ∑ p ∈ tuples,
      (FiniteFlagSampling.sampledEdges G (support p) W (fun _ => 1) -
       (if support p ⊆ W then (G.edgeFinset.card : ℚ) else 0))
  | .square _ s _ tuples value scale => -(scale : ℚ) * ∑ p ∈ tuples,
      FiniteFlagSampling.sampledMoment W (support p) s
        (fun A => value p A) (fun A => value p A)
  | .consecutive r s _ tuples mark a scale => -(scale : ℚ) * ∑ p ∈ tuples,
      FiniteFlagSampling.sampledMoment W (support p) s
        (FiniteFlagSampling.centeredFlag ((25-r).choose s) (mark p) true a)
        (FiniteFlagSampling.centeredFlag ((25-r).choose s) (mark p) true (a+1))

theorem Recipe.valid (G : Graph) (ht : G.CliqueFree 3) (hard : FlagCutPolicy.all_losses_ge_26 G)
    (row : Recipe) : if row.isEquality then (∑ W ∈ samples, row.score G W) = 0
      else (∑ W ∈ samples, row.score G W) ≤ 0 := by
  cases row with
  | cut r hr tuples colour scale =>
    simp only [Recipe.isEquality, Bool.false_eq_true, if_false, Recipe.score, ← mul_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    rw [sum_comm]
    exact sum_nonpos (fun p _ => FlagPolicySampling.sampled_policy_le_zero G ht (colour p)
      hard (support p) (by simpa using hr))
  | fixed r hr tuples scale =>
    simp only [Recipe.isEquality, if_true, Recipe.score, ← mul_sum]
    rw [sum_comm]
    have each (p : Roots r) := FiniteFlagSampling.fixed_edge_row_zero G (support p)
      (show (support p).card ≤ 5 by simpa using hr)
    simp [each, samples]
  | square r s hsize tuples value scale =>
    simp only [Recipe.isEquality, Bool.false_eq_true, if_false, Recipe.score, ← mul_sum]
    rw [sum_comm]
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
    apply sum_nonneg
    intro p _
    rw [FiniteFlagSampling.sampledMoment_total _ _ (by simp) (subset_univ _)
      _ (by simpa using hsize)]
    rw [mul_assoc, ← sq]
    positivity
  | consecutive r s hsize tuples mark a scale =>
    simp only [Recipe.isEquality, Bool.false_eq_true, if_false, Recipe.score, ← mul_sum]
    rw [sum_comm, mul_sum]
    apply sum_nonpos
    intro p _
    simpa only [FlagRoots.rootSet_card, support] using FiniteFlagSampling.integer_row_nonpositive
      (univ : Finset V) (support p) (by simp) (subset_univ _) s (by simpa using hsize)
      (mark p) true a scale

#print axioms Recipe.valid
end FlagRootRows
