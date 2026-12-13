import Polygons.ChordCoordinates
import Polygons.Fourier
import Polygons.Twist

/-! # Excluding short six-term relations

Angles within 1/14 turn of zero project strictly between ±1/2 on the imaginary
axis. Their pairwise differences are less than one seventh of a turn.
-/

noncomputable section
namespace Polygons

private theorem short_angle {x : ℝ} (h : |x| < 1/14) :
    |2 * Real.pi * x| < Real.pi / 6 := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  nlinarith [Real.pi_pos]

theorem seventh_re {x : ℝ} (h : |x| < 1/14) : 1/2 < (pt x).re := by
  rw [pt_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos]) (by linarith [short_angle h, Real.pi_pos])

theorem seventh_im {x : ℝ} (h : |x| < 1/14) : |(pt x).im| < 1/2 := by
  rw [pt_im, abs_lt, ← Real.sin_pi_div_six, ← Real.sin_neg]
  obtain ⟨hl, hu⟩ := abs_lt.mp (short_angle h)
  constructor
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hl
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hu

private theorem small_period {x : ℝ} (hx : |x| < 1) (hp : pt x = 1) : x = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hp
  rw [mul_comm _ (x : ℂ)] at hn
  have h : (x : ℂ) = n := mul_right_cancel₀
    (by exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hn
  have he : x = n := by exact_mod_cast h
  rw [he] at hx
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  have h₁ : (-1 : ℤ) < n := by exact_mod_cast hl
  have h₂ : n < (1 : ℤ) := by exact_mod_cast hu
  rw [he, show n = 0 by omega, Int.cast_zero]

theorem seventh_ne {x y : ℝ} (hx : |x| < 1/14) (hy : |y| < 1/14)
    {w : ℂ} (hw : IsPrimitiveRoot w 7) : pt x ≠ pt y * w := by
  intro he
  have hn : pt y ≠ 0 := Complex.exp_ne_zero _
  have hq : pt (x - y) = w := by
    apply mul_left_cancel₀ hn
    rw [← pt_add, add_sub_cancel, he]
  have hz := hw.pow_eq_one
  rw [← hq, pt_pow] at hz
  norm_num only [Nat.cast_ofNat] at hz
  have hs : |7 * (x - y)| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    linarith [abs_sub x y]
  have heq : x = y := by linarith [small_period hs hz]
  apply hw.ne_one (by decide)
  rw [← hq, heq, sub_self]
  simp [pt]

/-- The Galois conjugates and the geometric short-arc conditions exclude the relation. -/
theorem six_short {N p : ℕ} [Fact (Nat.Prime p)] (hN : 0 < N) (hp : 7 ≤ p)
    (hd : p ∣ N) (z : Fin 6 → ℂ) (hz : ∀ i, z i ^ N = 1) (gone : ∏ i, z i = 1)
    (non : ∃ i, z i ^ (N / p) ≠ 1) (eq : ∑ i, z i = ∑ i, (z i)⁻¹)
    (short : ∀ i, ∃ x : ℝ, |x| < 1/14 ∧ z i = pt x)
    (sep : ∀ i j, i ≠ j → z i * z j ≠ 1) : False := by
  obtain ⟨r, e, K, hr, hr', he, ht⟩ := residue_fourier hN hp hd z hz gone non eq
  choose t hsmall hpt using short
  refine six_twist hp z r gone hr ?_ ?_ ?_ ?_ sep hr' e he K ht
  · intro i
    rw [hpt, norm_pt]
  · intro i
    rw [hpt]
    exact seventh_re (hsmall i)
  · intro i
    rw [hpt]
    exact seventh_im (hsmall i)
  · intro hp' i j w hw
    rw [hp'] at hw
    rw [hpt, hpt]
    exact seventh_ne (hsmall i) (hsmall j) hw

end Polygons
