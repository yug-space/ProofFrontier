import ChallengerPentagonWeights
import Mathlib.Tactic

/-! Scalar bounds for arbitrary exception weights on a uniform background. -/
namespace Erdos23.CounterExceptionFaces
open Finset

/-- A mixture proper on the exceptions loses at most q t² + p t Y.
The two inequalities test the minimum of the target quadratic on Y ≥ 0. -/
theorem bipartite_bound {k q p t Y : ℝ} (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (cert : (25*p ≤ 2*k ∧ 25*q ≤ k^2) ∨ 25*p^2 + 4*q ≤ 4*k*p) :
    25 * (q*t^2 + p*t*Y) ≤ (k*t + Y)^2 := by
  rcases cert with ⟨linear, constant⟩ | tangent
  · have a := mul_nonneg (sub_nonneg.mpr constant) (sq_nonneg t)
    have b := mul_nonneg (sub_nonneg.mpr linear) (mul_nonneg ht hY)
    nlinarith only [a, b, sq_nonneg Y]
  · have a := mul_nonneg (sub_nonneg.mpr tangent) (sq_nonneg t)
    nlinarith only [a, sq_nonneg (2*Y + (2*k-25*p)*t)]

/-- Cone decomposition when the first endpoint is a smallest cycle vertex. -/
private theorem first_endpoint {a b c d e A B C D E : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) (hd : a ≤ d) (hc : a ≤ c) (he : b ≤ e)
    (hp : a+b ≤ c+d) (sC : 0 ≤ C) (sD : 0 ≤ D) (sE : 0 ≤ E)
    (sBCE : 0 ≤ B+C+E) (sBDE : 0 ≤ B+D+E) (sAll : 0 ≤ A+B+C+D+E) :
    0 ≤ a*A+b*B+c*C+d*D+e*E := by
  have base := mul_nonneg ha sAll
  have remainingE := mul_nonneg (sub_nonneg.mpr he) sE
  by_cases h : b ≤ c
  · nlinarith only [base, remainingE, mul_nonneg (sub_nonneg.mpr hb) sBCE,
      mul_nonneg (sub_nonneg.mpr h) sC, mul_nonneg (sub_nonneg.mpr hd) sD]
  · have remainder : 0 ≤ c+d-(a+b) := sub_nonneg.mpr hp
    nlinarith only [base, remainingE, mul_nonneg (sub_nonneg.mpr hc) sBCE,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) sBDE, mul_nonneg remainder sD]

/-- Eight ray tests imply a linear bound on the full minimum-edge cone.
Use coordinates (a,b,c,d,e) in cyclic order, with edge ab minimizing its
endpoint sum. A through E are the coefficients of the desired inequality. -/
theorem pentagon_cone {a b c d e A B C D E : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hac : a ≤ c) (hbe : b ≤ e) (hcd : a+b ≤ c+d) (hde : a+b ≤ d+e)
    (sC : 0 ≤ C) (sD : 0 ≤ D) (sE : 0 ≤ E)
    (sBDE : 0 ≤ B+D+E) (sBCE : 0 ≤ B+C+E)
    (sACE : 0 ≤ A+C+E) (sACD : 0 ≤ A+C+D) (sAll : 0 ≤ A+B+C+D+E) :
    0 ≤ a*A+b*B+c*C+d*D+e*E := by
  by_cases h₁ : a ≤ b ∧ a ≤ d
  · exact first_endpoint ha h₁.1 h₁.2 hac hbe hcd sC sD sE sBCE sBDE sAll
  by_cases h₂ : b ≤ a ∧ b ≤ d
  · have swapped := first_endpoint (A := B) (B := A) (C := E) (D := D) (E := C)
        hb h₂.1 h₂.2 hbe hac (by linarith : b+a ≤ e+d) sE sD sC
        (by linarith) (by linarith) (by linarith)
    linarith only [swapped]
  have da : d ≤ a := by grind
  have db : d ≤ b := by grind
  nlinarith only [mul_nonneg hd sAll, mul_nonneg (sub_nonneg.mpr da) sACE,
    mul_nonneg (sub_nonneg.mpr db) sBCE,
    mul_nonneg (sub_nonneg.mpr hcd) sC, mul_nonneg (sub_nonneg.mpr hde) sE]

#print axioms pentagon_cone

/-- For each marked edge, its mixture controls the outside and cross terms on
the cone where it minimizes the sum of its endpoint weights. -/
theorem pentagon_bound (t : ℝ) (y loss : Fin 5 → ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (certificate : ∀ i, (∀ j, y i + y (i+1) ≤ y j + y (j+1)) →
      25 * loss i ≤ 29^2*t^2 + 58*t*(∑ j, y j) + 25*y i*y (i+1)) :
    ∃ i, 25 * loss i ≤ (29*t + ∑ j, y j)^2 := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j : Fin 5 ↦ y j + y (j+1)) univ_nonempty
  have minimum : ∀ j, y i + y (i+1) ≤ y j + y (j+1) := fun j ↦ hi j (mem_univ j)
  obtain ⟨j, hj⟩ := Erdos23.ChallengerPentagonWeights.small_pair y
  have small : 5*(y i + y (i+1)) ≤ 2*∑ j, y j := by linarith [minimum j]
  have Ynonneg : 0 ≤ ∑ j, y j := sum_nonneg (fun j _ ↦ hy j)
  have pos : 0 ≤ 2*(∑ j, y j) + 5*(y i+y (i+1)) := by linarith [hy i, hy (i+1)]
  have prod := mul_nonneg (sub_nonneg.mpr small) pos
  refine ⟨i, ?_⟩
  nlinarith only [certificate i minimum, prod, sq_nonneg (y i-y (i+1))]

#print axioms bipartite_bound
#print axioms pentagon_bound
end Erdos23.CounterExceptionFaces
