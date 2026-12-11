import Blowup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Cut certificates for a 34-vertex template with uniform baseline and
arbitrary additional vertex weights on an induced pentagon. -/

open Finset
namespace Erdos23.ChallengerPentagonWeights

theorem small_pair (y : Fin 5 → ℝ) :
    ∃ i, 5 * (y i + y (i+1)) ≤ 2 * ∑ j, y j := by
  by_contra! h
  have bad := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 5))) univ_nonempty (fun i _ ↦ h i)
  have cycleSum : (∑ i : Fin 5, y (i+1)) = ∑ i, y i :=
    Equiv.sum_comp (Equiv.addRight 1) y
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, cycleSum] at bad
  change 5*(2* ∑ j, y j) < 5*((∑ j, y j)+(∑ j, y j)) at bad
  linarith

/-- Each cut loses at most 46 unweighted edges and only its designated edge
inside the pentagon. Its incident monochromatic degrees on the pentagon are
bounded by 3 on the endpoints and 2 elsewhere, or by 5 on the endpoints and
1 elsewhere. These two bounds on the linear term suffice for all weights. -/
theorem pentagon_slack (t : ℝ) (ht : 0 ≤ t) (y loss : Fin 5 → ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (cuts : ∀ i, let Y := ∑ j, y j
      let p := y i + y (i+1)
      loss i ≤ 46*t^2 + t*(2*Y + p) + y i*y (i+1) ∨
      loss i ≤ 46*t^2 + t*(Y + 4*p) + y i*y (i+1)) :
    ∃ i, 25 * loss i ≤ 1150*t^2 + 65*t*(∑ j, y j) + (∑ j, y j)^2 := by
  let Y := ∑ j, y j
  have total : 0 ≤ Y := sum_nonneg (fun j _ ↦ hy j)
  obtain ⟨i,small⟩ := small_pair y
  change 5 * (y i + y (i+1)) ≤ 2*Y at small
  have nonnegSum : 0 ≤ 2*Y + 5*(y i + y (i+1)) := by
    linarith [hy i, hy (i+1)]
  have prod := mul_nonneg (sub_nonneg.mpr small) nonnegSum
  have product : 25*y i*y (i+1) ≤ Y^2 := by
    nlinarith only [prod, sq_nonneg (y i-y (i+1))]
  have times := mul_nonneg ht (sub_nonneg.mpr small)
  refine ⟨i, ?_⟩
  change 25 * loss i ≤ 1150*t^2 + 65*t*Y + Y^2
  rcases cuts i with h|h
  · change loss i ≤ 46*t^2 + t*(2*Y + (y i+y (i+1)))+_ at h
    nlinarith only [times, h, product, sq_nonneg t, mul_nonneg ht total]
  · change loss i ≤ 46*t^2 + t*(Y + 4*(y i+y (i+1)))+_ at h
    nlinarith only [times, h, product, sq_nonneg t, mul_nonneg ht total]

theorem pentagon_target (t : ℝ) (ht : 0 ≤ t) (y loss : Fin 5 → ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (cuts : ∀ i, let Y := ∑ j, y j
      let p := y i + y (i+1)
      loss i ≤ 46*t^2 + t*(2*Y + p) + y i*y (i+1) ∨
      loss i ≤ 46*t^2 + t*(Y + 4*p) + y i*y (i+1)) :
    ∃ i, 25 * loss i ≤ (34*t + ∑ j, y j)^2 := by
  obtain ⟨i,hi⟩ := pentagon_slack t ht y loss hy cuts
  refine ⟨i, ?_⟩
  have nonnegY : 0 ≤ ∑ j, y j := sum_nonneg fun j _ ↦ hy j
  nlinarith only [hi, sq_nonneg t, mul_nonneg ht nonnegY]

/-- Additional weights on arbitrary vertices of the template are allowed inside
this explicit radius. Their total mass is r; degree 9 bounds their interaction
with the uniform background, and r²/2 bounds internal unordered edge weight. -/
theorem perturbation_target (t Y r base loss : ℝ) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (hr : 0 ≤ r) (small : 27*r ≤ t)
    (hbase : 25*base ≤ 1150*t^2 + 65*t*Y + Y^2)
    (hadd : loss ≤ base + r*(9*t+Y) + r^2/2) :
    25*loss ≤ (34*t+Y+r)^2 := by
  have a := mul_nonneg ht (sub_nonneg.mpr small)
  have b := mul_nonneg hr (sub_nonneg.mpr small)
  have c := mul_nonneg hY (sub_nonneg.mpr small)
  nlinarith only [hbase, hadd, a, b, c, mul_nonneg hr hY, sq_nonneg t, sq_nonneg r]

#print axioms perturbation_target

#print axioms pentagon_target
end Erdos23.ChallengerPentagonWeights
