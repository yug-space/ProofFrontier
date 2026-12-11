import Blowup
import Mathlib.Tactic.Linarith

/-! # Cut bounds for unequal weights on finite Cayley graphs

The sums use directed edges, so both losses double the usual deletion count
when the generators are inverse-closed and exclude the identity.
-/

open Finset
namespace Erdos23.ChallengerCayley

variable {Γ : Type} [Group Γ] [Fintype Γ]

private def mono (c : Γ → Bool) (x s : Γ) : ℚ := if c x = c (x * s) then 1 else 0

/-- Directed monochromatic edges of a cut on the uniform Cayley template. -/
def unweighted (S : Finset Γ) (c : Γ → Bool) : ℚ := ∑ s ∈ S, ∑ x, mono c x s

/-- Directed monochromatic weight in the cut obtained by left translation. -/
def weighted (S : Finset Γ) (c : Γ → Bool) (w : Γ → ℚ) (g : Γ) : ℚ :=
  ∑ s ∈ S, ∑ x, mono c (g * x) s * (w x * w (x * s))

private theorem autocorrelation_le (w : Γ → ℚ) (s : Γ) :
    ∑ x, w x * w (x * s) ≤ ∑ x, w x ^ 2 := by
  have point (x : Γ) : 2 * (w x * w (x*s)) ≤ w x ^ 2 + w (x*s) ^ 2 := by
    nlinarith [sq_nonneg (w x - w (x*s))]
  have h := sum_le_sum (s := (univ : Finset Γ)) (fun x _ ↦ point x)
  have shift : ∑ x, w (x*s)^2 = ∑ x, w x^2 := Equiv.sum_comp (Equiv.mulRight s) (fun x ↦ w x ^ 2)
  rw [← mul_sum, sum_add_distrib, shift] at h
  linarith

/-- Summing all translates eliminates the dependence between a template
cut and the weights. Each generator is controlled by one autocorrelation. -/
theorem translate_sum_le (S : Finset Γ) (c : Γ → Bool) (w : Γ → ℚ) :
    ∑ g, weighted S c w g ≤ unweighted S c * ∑ x, w x ^ 2 := by
  classical
  have shift (x s : Γ) : ∑ g, mono c (g*x) s = ∑ g, mono c g s :=
    Equiv.sum_comp (Equiv.mulRight x) (fun g ↦ mono c g s)
  unfold weighted unweighted
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro s _
  rw [sum_comm]
  simp_rw [← sum_mul, shift]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (autocorrelation_le w s)
    (sum_nonneg fun x _ ↦ by simp [mono]; split <;> norm_num)

/-- From any measured unweighted cut loss, one translated cut satisfies the
weighted bound. No symmetry of the vertex weights is required. -/
theorem exists_translate (S : Finset Γ) (c : Γ → Bool) (w : Γ → ℚ) :
    ∃ g, (Fintype.card Γ : ℚ) * weighted S c w g ≤
      unweighted S c * ∑ x, w x ^ 2 := by
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset Γ)) univ_nonempty
    (fun g _ ↦ bad g)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at strict
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (translate_sum_le S c w) (by positivity))) strict

/-- Uniform loss at most $6/169$ in unordered units transfers to the target
through the indicated second-moment neighbourhood of uniform weights. -/
theorem census_weighted_target (S : Finset Γ) (c : Γ → Bool) (w : Γ → ℚ)
    (uniformCut : 169 * unweighted S c ≤ 12 * (Fintype.card Γ : ℚ) ^ 2)
    (weightMoment : 150 * (Fintype.card Γ : ℚ) * (∑ x, w x ^ 2) ≤ 169) :
    ∃ g, 25 * weighted S c w g ≤ 2 := by
  obtain ⟨g, hg⟩ := exists_translate S c w
  refine ⟨g, ?_⟩
  have hn : (0 : ℚ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have prod := mul_le_mul_of_nonneg_right uniformCut
    (show (0 : ℚ) ≤ ∑ x, w x ^ 2 from sum_nonneg fun x _ ↦ sq_nonneg _)
  have moment := mul_le_mul_of_nonneg_right weightMoment hn.le
  apply le_of_mul_le_mul_left (a := (Fintype.card Γ : ℚ)) _ hn
  nlinarith only [hg, prod, moment]

#print axioms census_weighted_target
#print axioms exists_translate

end Erdos23.ChallengerCayley
