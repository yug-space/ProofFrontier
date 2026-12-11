import Blowup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SimpleGraph Finset
open scoped Classical
namespace Erdos23.MatchingCut

/-- A labeled induced matching, with the first two and last two roots paired. -/
def event {V : Type} (G : SimpleGraph V) (r : Fin 4 → V) : Prop :=
  G.Adj (r 0) (r 1) ∧ G.Adj (r 2) (r 3) ∧
  ¬G.Adj (r 0) (r 2) ∧ ¬G.Adj (r 0) (r 3) ∧
  ¬G.Adj (r 1) (r 2) ∧ ¬G.Adj (r 1) (r 3)

/-- A vertex lies on the selected side if it meets both edges of the matching. -/
noncomputable def side {V : Type} (G : SimpleGraph V) (r : Fin 4 → V) (x : V) : Bool :=
  decide ((G.Adj x (r 0) ∨ G.Adj x (r 1)) ∧ (G.Adj x (r 2) ∨ G.Adj x (r 3)))

noncomputable def placements {V : Type} [Fintype V] (G : SimpleGraph V) :=
  (Finset.univ : Finset (Fin 4 → V)).filter (event G)

/-- The number of placements times the globally optimal ordered deletion count
is bounded above by a sum that depends only on uncoloured six-slot samples. -/
theorem rooted_bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    (placements G).card * Blowup.minimum G ≤
      ∑ r ∈ placements G, Blowup.loss G (side G r) := by
  simpa using (sum_le_sum (s := placements G) (fun r _ ↦ Blowup.minimum_le G (side G r)))

/-- Integer normalization of an upper bound from a six-slot matching statistic. -/
theorem bound_of_moments {V : Type} [Fintype V] (G : SimpleGraph V)
    (positive : 0 < (placements G).card) {a b : ℕ}
    (moment : b * (∑ r ∈ placements G, Blowup.loss G (side G r)) ≤
      (placements G).card * (a * Fintype.card V ^ 2)) :
    b * Blowup.minimum G ≤ a * Fintype.card V ^ 2 := by
  refine Nat.le_of_mul_le_mul_left ?_ positive
  calc
    _ = b * ((placements G).card * Blowup.minimum G) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left b (rooted_bound G)).trans moment

/-- If a six-slot row separates two normalized distributions, its oscillation
times their total variation dominates the change in its expectation. -/
theorem expectation_change {I : Type} [Fintype I] (p q f : I → ℚ) (lo hi : ℚ)
    (mass : ∑ i, p i = ∑ i, q i) (low : ∀ i, lo ≤ f i) (high : ∀ i, f i ≤ hi) :
    (∑ i, p i * f i) - ∑ i, q i * f i ≤
      (hi - lo) * ∑ i, max (p i - q i) 0 := by
  have zero : (∑ i, (p i - q i) * lo) = 0 := by
    rw [← sum_mul, sum_sub_distrib, mass, sub_self, zero_mul]
  calc
    _ = ∑ i, (p i - q i) * (f i - lo) := by
      simp_rw [mul_sub, sum_sub_distrib, zero, sub_zero, sub_mul, sum_sub_distrib]
    _ ≤ ∑ i, max (p i - q i) 0 * (hi - lo) := by
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (low i))).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (high i) lo) (le_max_right _ _))
    _ = _ := by rw [← sum_mul, mul_comm]

/-- The numerical radius uses the exact 38-type row range and the mean at
the Clebsch law. These inputs can be reproduced by enumerating six slots. -/
theorem clebsch_radius {I : Type} [Fintype I] (p q f : I → ℚ)
    (mass : ∑ i, p i = ∑ i, q i)
    (low : ∀ i, -(8/1125 : ℚ) ≤ f i) (high : ∀ i, f i ≤ (92/1125 : ℚ))
    (reference : ∑ i, q i * f i = -(21/163840 : ℚ))
    (counterexample : 0 ≤ ∑ i, p i * f i) :
    (189/131072 : ℚ) ≤ ∑ i, max (p i - q i) 0 := by
  have h := expectation_change p q f _ _ mass low high
  rw [reference] at h
  linarith

#print axioms rooted_bound
#print axioms bound_of_moments
end Erdos23.MatchingCut
