import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Field

/-! Fourier cut inequalities for three fibres of a binary Cayley graph. -/
open Finset
namespace Erdos23.BinaryCosets

private theorem triple_le (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    9*x*y*z ≤ (x+y+z)*(x^2+y^2+z^2) := by
  nlinarith [mul_nonneg (show 0 ≤ x+y+z by linarith) (sq_nonneg (x-y)),
    mul_nonneg (show 0 ≤ x+y+z by linarith) (sq_nonneg (x-z)),
    mul_nonneg (show 0 ≤ x+y+z by linarith) (sq_nonneg (y-z)),
    mul_nonneg hx (sq_nonneg (y-z)), mul_nonneg hy (sq_nonneg (x-z)),
    mul_nonneg hz (sq_nonneg (x-y))]

/-- The four extensions of a Walsh character through a two-dimensional quotient. -/
def extensions (L x y z : ℚ) : Prop :=
  -L ≤ x+y+z ∧ -L ≤ x-y-z ∧ -L ≤ -x+y-z ∧ -L ≤ -x-y+z

theorem signed_triple {L x y z : ℚ} (hL : 0 ≤ L) (h : extensions L x y z) :
    -(9*x*y*z) ≤ L*(x^2+y^2+z^2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hs : 0 ≤ x^2+y^2+z^2 := by positivity
  have used (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a+b+c ≤ L) :
      9*a*b*c ≤ L*(a^2+b^2+c^2) :=
    (triple_le _ _ _ ha hb hc).trans (mul_le_mul_of_nonneg_right habc (by positivity))
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz
  · nlinarith [mul_nonneg (mul_nonneg hx hy) hz, mul_nonneg hL hs]
  · nlinarith [used x y (-z) hx hy (by linarith) (by linarith)]
  · nlinarith [used x (-y) z hx (by linarith) hz (by linarith)]
  · nlinarith [mul_nonneg hx (mul_nonneg_of_nonpos_of_nonpos hy hz), mul_nonneg hL hs]
  · nlinarith [used (-x) y z (by linarith) hy hz (by linarith)]
  · nlinarith [mul_nonneg hy (mul_nonneg_of_nonpos_of_nonpos hx hz), mul_nonneg hL hs]
  · nlinarith [mul_nonneg hz (mul_nonneg_of_nonpos_of_nonpos hx hy), mul_nonneg hL hs]
  · nlinarith [used (-x) (-y) (-z) (by linarith) (by linarith) (by linarith) (by linarith)]

/-- If all three quotient cuts are bad, one of the four extended signs works.
The inputs are the triangle-count identity and Parseval for nonconstant characters. -/
theorem coset_cut {I : Type} (K : Finset I) (x y z : I → ℚ) (a b c : ℚ)
    (tri : ∑ i ∈ K, x i*y i*z i = -(a*b*c))
    (energy : ∑ i ∈ K, ((x i)^2+(y i)^2+(z i)^2) ≤ 3/4) :
    a ≤ 29/100 ∨ b ≤ 29/100 ∨ c ≤ 29/100 ∨
      ∃ i ∈ K, ¬extensions (a+b+c-58/100) (x i) (y i) (z i) := by
  by_contra! bad
  obtain ⟨ha,hb,hc,all⟩ := bad
  let L := a+b+c-58/100
  have hL : 0 < L := by dsimp [L]; linarith
  have h := sum_le_sum (s := K) (fun i hi ↦ signed_triple hL.le (all i hi))
  have left : (∑ i ∈ K, -(9*x i*y i*z i)) = 9*(a*b*c) := by
    calc
      _ = (-9)*∑ i ∈ K, x i*y i*z i := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ = _ := by rw [tri]; ring
  rw [left, ← mul_sum] at h
  have lower : (29/100:ℚ)^2*L ≤ a*b*c := by
    let t : ℚ := 29/100
    have h₁ : 0 ≤ (a-t)*(b-t)*c := by
      apply mul_nonneg (mul_nonneg (by dsimp [t]; linarith) (by dsimp [t]; linarith))
      linarith
    have h₂ : 0 ≤ t*(a-t)*(c-t) := by dsimp [t]; positivity
    have h₃ : 0 ≤ t*(b-t)*(c-t) := by dsimp [t]; positivity
    dsimp [t] at h₁ h₂ h₃
    dsimp [L]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left energy hL.le]

end Erdos23.BinaryCosets
