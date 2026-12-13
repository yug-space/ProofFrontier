import Polygons.Base

/-! Coordinates in which the open chord is vertical. -/
noncomputable section
namespace Polygons

theorem pt_add_int (x : ℝ) (z : ℤ) : pt (x + z) = pt x := by
  unfold pt
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add,
    mul_comm _ (z : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem pt_add (x y : ℝ) : pt (x + y) = pt x * pt y := by
  simp only [pt, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem pt_exp (x : ℝ) : pt x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold pt
  push_cast
  congr 1
  ring

@[simp] theorem norm_pt (x : ℝ) : ‖pt x‖ = 1 := by
  rw [pt_exp, Complex.norm_exp_ofReal_mul_I]

theorem pt_re (x : ℝ) : (pt x).re = Real.cos (2 * Real.pi * x) := by
  rw [pt_exp, Complex.exp_ofReal_mul_I_re]

theorem pt_im (x : ℝ) : (pt x).im = Real.sin (2 * Real.pi * x) := by
  rw [pt_exp, Complex.exp_ofReal_mul_I_im]

/-- Rotate so the midpoint ray of the arc is the positive real axis. -/
def turnChord (x w : ℝ) (p : ℂ) : ℂ := pt (-(x + w/2)) * p

@[simp] theorem norm_turnChord (x w : ℝ) (p : ℂ) : ‖turnChord x w p‖ = ‖p‖ := by
  rw [turnChord, norm_mul, norm_pt, one_mul]

theorem turnChord_pt (x w t : ℝ) : turnChord x w (pt t) = pt (t - (x + w/2)) := by
  rw [turnChord, ← pt_add, sub_eq_add_neg, add_comm (-(x + w/2))]

theorem turnChord_combo (x w a b : ℝ) (p q : ℂ) :
    turnChord x w (a • p + b • q) = a • turnChord x w p + b • turnChord x w q := by
  simp only [turnChord, mul_add, mul_smul_comm]

theorem turnChord_left (x w : ℝ) :
    (turnChord x w (pt x)).re = Real.cos (Real.pi*w) ∧
    (turnChord x w (pt x)).im = -Real.sin (Real.pi*w) := by
  rw [turnChord_pt, pt_re, pt_im,
    show 2 * Real.pi * (x - (x + w/2)) = -(Real.pi*w) by ring, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl⟩

theorem turnChord_right (x w : ℝ) :
    (turnChord x w (pt (x+w))).re = Real.cos (Real.pi*w) ∧
    (turnChord x w (pt (x+w))).im = Real.sin (Real.pi*w) := by
  rw [turnChord_pt, pt_re, pt_im,
    show 2 * Real.pi * (x+w - (x + w/2)) = Real.pi*w by ring]
  exact ⟨rfl, rfl⟩

theorem chord_cos_pos {w : ℝ} (hw : 0 < w) (h : w ≤ 1/3) : 0 < Real.cos (Real.pi*w) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

theorem chord_sin_pos {w : ℝ} (hw : 0 < w) (h : w ≤ 1/3) : 0 < Real.sin (Real.pi*w) := by
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem inside_iff_chord {x w t : ℝ} (hw : 0 < w) (h : w ≤ 1/3) :
    inside x w t ↔ Real.cos (Real.pi*w) < (turnChord x w (pt t)).re := by
  have hpi := Real.pi_pos
  have hpos : 0 < 2 * Real.pi := by positivity
  have hbound : Real.pi*w ≤ Real.pi := by nlinarith
  constructor
  · rintro ⟨z, hz, hz'⟩
    rw [← pt_add_int t z, turnChord_pt, pt_re, ← Real.cos_abs (2 * Real.pi * (t + z - (x + w/2)))]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hbound
    rw [abs_mul, abs_of_pos hpos]
    calc
      _ < 2 * Real.pi * (w/2) := mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith,
        by linarith⟩) hpos
      _ = Real.pi*w := by ring
  · intro hi
    let z := -round (t - (x + w/2))
    have hm : |t + z - (x + w/2)| ≤ 1/2 := by
      dsimp [z]
      rw [Int.cast_neg, show t + -(round (t - (x + w/2)) : ℝ) - (x + w/2) =
        t - (x + w/2) - round (t - (x + w/2)) by ring]
      exact abs_sub_round _
    rw [← pt_add_int t z, turnChord_pt, pt_re, ← Real.cos_abs (2 * Real.pi * (t + z - (x + w/2)))] at hi
    have bound : |2 * Real.pi * (t + z - (x + w/2))| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hpos]
      nlinarith
    have hlt : |2 * Real.pi * (t + z - (x + w/2))| < Real.pi*w := by
      by_contra! hn
      exact hi.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) bound hn)
    rw [abs_mul, abs_of_pos hpos, show Real.pi*w = 2 * Real.pi * (w/2) by ring] at hlt
    obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_mul_lt_mul_left hlt hpos.le)
    exact ⟨z, by linarith, by linarith⟩

end Polygons
