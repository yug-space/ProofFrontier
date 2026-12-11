import Mathlib.Tactic

/-! A one-hyperplane Fourier inequality for triangle-free binary Cayley graphs. -/

open Finset
namespace Erdos23.BinaryHyperplane

/-- The positive-orthant cubic is certified by one square. -/
theorem cubic (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    147*x*y^2 ≤ (x+y)*(32*x^2 + 45*y^2) := by
  nlinarith only [mul_nonneg (sq_nonneg (4*x-3*y)) (show 0 ≤ 2*x+5*y by positivity)]

/-- Rectifying the possibly negative coefficient of the zero fibre. -/
theorem signed_pair (t α β : ℚ) (ht : 0 ≤ t) (ext : |β| ≤ t+α) :
    -(147*α*β^2) ≤ t*(32*α^2 + 45*β^2) := by
  rcases le_total 0 α with h|h
  · nlinarith only [mul_nonneg h (sq_nonneg β), mul_nonneg ht (show 0 ≤ 32*α^2+45*β^2 by positivity)]
  · have h₁ := cubic (-α) |β| (by linarith) (abs_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right (show -α+|β| ≤ t by linarith)
      (show 0 ≤ 32*(-α)^2+45*|β|^2 by positivity)
    rw [sq_abs] at h₁ h₂
    linarith

/-- Positivity across the entire density range. No graph density tail is used. -/
theorem scalar_sharp (a b : ℚ) (lo : 5/32 < a) (ab : a ≤ b) :
    (b-a)*(32*a*(1-a) + 45*b*(1-b)) < 147*a*b^2 := by
  let l : ℚ := 5/32
  have hl : 0 ≤ l := by norm_num [l]
  have ha : 0 ≤ a := hl.trans lo.le
  have hb : 0 ≤ b := ha.trans ab
  have da : 0 < a-l := sub_pos.mpr lo
  have hbpos : 0 < b := lt_of_lt_of_le (lt_of_le_of_lt hl lo) ab
  have a2 : a*a ≤ b*b := mul_le_mul ab ab ha hb
  have lb : l ≤ b := le_trans lo.le ab
  have al : a*l ≤ b*b := mul_le_mul ab lb hl hb
  have l2 : l*l ≤ b*b := mul_le_mul lb lb hl hb
  let f (x : ℚ) := 147*x*b^2 - (b-x)*(32*x*(1-x)+45*b*(1-b))
  have monotone : f l < f a := by
    have coeff : 0 < 102*b^2+13*b+32*(a+l)*b+32*(a+l)-32*(a^2+a*l+l^2) := by
      nlinarith only [a2, al, l2, sq_nonneg b, hbpos, ha, hl, mul_nonneg (add_nonneg ha hl) hb]
    dsimp [f]
    nlinarith only [mul_pos da coeff]
  have base : 0 ≤ f l := by
    have fac : f l = 45 * (b-3/8)^2 * (b+5/48) := by dsimp [f,l]; ring
    rw [fac]
    positivity
  exact sub_pos.mp (lt_of_le_of_lt base monotone)

theorem scalar (a b : ℚ) (lo : 4/25 ≤ a) (ab : a ≤ b) :
    (b-a)*(32*a*(1-a) + 45*b*(1-b)) < 147*a*b^2 :=
  scalar_sharp a b (by linarith only [lo]) ab

/-- On a least-intersection hyperplane, the other hyperplanes give the bound
on the two extensions of each character. Mixed triangle-freeness and the two
nonconstant Parseval identities then force density below 4/25 inside it. -/
theorem small_fibre_sharp {I : Type*} (K : Finset I) (α β : I → ℚ) (a b : ℚ)
    (ab : a ≤ b) (ext : ∀ i ∈ K, |β i| ≤ b-a+α i)
    (tri : ∑ i ∈ K, α i*(β i)^2 = -(a*b^2))
    (eA : ∑ i ∈ K, (α i)^2 = a*(1-a))
    (eB : ∑ i ∈ K, (β i)^2 = b*(1-b)) :
    a ≤ 5/32 := by
  by_contra! lo
  have point := sum_le_sum (s := K) (fun i hi ↦ signed_pair (b-a) (α i) (β i)
    (sub_nonneg.mpr ab) (ext i hi))
  simp only [sum_neg_distrib, mul_assoc, ← mul_sum, sum_add_distrib, tri, eA, eB] at point
  linarith only [point, scalar_sharp a b lo ab]

theorem small_fibre {I : Type*} (K : Finset I) (α β : I → ℚ) (a b : ℚ)
    (ab : a ≤ b) (ext : ∀ i ∈ K, |β i| ≤ b-a+α i)
    (tri : ∑ i ∈ K, α i*(β i)^2 = -(a*b^2))
    (eA : ∑ i ∈ K, (α i)^2 = a*(1-a))
    (eB : ∑ i ∈ K, (β i)^2 = b*(1-b)) :
    a < 4/25 :=
  lt_of_le_of_lt (small_fibre_sharp K α β a b ab ext tri eA eB) (by norm_num)

#print axioms small_fibre_sharp
#print axioms small_fibre
end Erdos23.BinaryHyperplane
