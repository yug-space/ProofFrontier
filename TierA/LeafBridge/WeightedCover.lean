import ApproxRamsey
import WeightedTransfer
import HomDefect

/-! Exact, finite template cut certificates and the weighted density theorem. -/
open Finset
open scoped Classical
namespace Erdos23.WeightedCover
open WeightedExtremum WeightedTransfer WeightedNeighborhood CounterRamseyCover
variable {V : Type} [Fintype V]

/-- An integer cut mixture with per-edge loss at most 800/3197 suffices for
all nonnegative vertex weights on any graph respecting the certified labels. -/
theorem template_bound (paper : LeafBridge.PublishedTails) (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (f : V → ℕ)
    (cuts : Certificate) (k : ℕ) (massPos : 0 < mass cuts)
    (rate : 3197*k ≤ 800*mass cuts)
    (cert : ∀ i j, G.Adj i j → score (f i) (f j) cuts ≤ k) : Bounded G w := by
  rcases closed_band paper G tf w nn with done | ⟨_,high⟩
  · exact done
  have e := ApproxRamsey.cover G f w nn cuts k cert
  have rateR : (3197:ℝ)*k ≤ 800*(mass cuts : ℝ) := by exact_mod_cast rate
  have pos : 0 < (mass cuts : ℝ) := by exact_mod_cast massPos
  unfold Bounded
  by_contra! bad
  nlinarith only [e, mul_lt_mul_of_pos_left bad pos, mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right rateR (sq_nonneg (∑ i, w i))]

/-- At loss fraction 1/4, the margin at the top of the middle density band
also tolerates deletion of 1/10000 of the total normalized ordered mass. -/
theorem stable_quarter (paper : LeafBridge.PublishedTails) {G J : SimpleGraph V} (sub : J ≤ G)
    (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (cover : 4*value J w ≤ density J w)
    (budget : 10000*ApproxRamsey.omitted G J w ≤ (∑ i, w i)^2) : Bounded G w := by
  rcases closed_band paper G tf w nn with done | ⟨_,high⟩
  · exact done
  have cost := ApproxRamsey.subgraph_loss sub w nn
  unfold ApproxRamsey.omitted at budget cost
  unfold Bounded
  linarith

/-- A bound for all vertex weights on a template passes to each finite graph mapping to it.
Each template weight is the total mass of its fibre. -/
theorem hom_bound {U : Type} [Fintype U] (G : SimpleGraph V) (K : SimpleGraph U)
    (f : V → U) (preserves : ∀ i j, G.Adj i j → K.Adj (f i) (f j))
    (template : ∀ z : U → ℝ, (∀ i, 0 ≤ z i) → Bounded K z)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : Bounded G w := by
  have zero : HomDefect.defect G K f w = 0 := by
    unfold HomDefect.defect
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases e : G.Adj i j <;> simp [e, preserves i j]
  have cost := HomDefect.pullback G K f w nn
  rw [zero,add_zero] at cost
  have ub := template (HomDefect.load f w) (fun j ↦ sum_nonneg (fun i _ ↦ by
    split <;> simp [nn]))
  have total : ∑ j, HomDefect.load f w j = ∑ i, w i := by
    unfold HomDefect.load
    rw [sum_comm]
    simp
  unfold Bounded at *
  rw [total] at ub
  linarith

#print axioms hom_bound
#print axioms template_bound
#print axioms stable_quarter
end Erdos23.WeightedCover
