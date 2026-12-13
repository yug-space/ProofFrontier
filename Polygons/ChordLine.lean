import Polygons.ChordCoordinates

/-! A chord consists of the points of its supporting line that are strictly inside the disk. -/
noncomputable section
namespace Polygons

theorem chord_combo_re (x w a b : ℝ) (p q : ℂ) :
    (turnChord x w (a • p + b • q)).re =
      a * (turnChord x w p).re + b * (turnChord x w q).re := by
  rw [turnChord_combo]
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]

theorem chord_combo_im (x w a b : ℝ) (p q : ℂ) :
    (turnChord x w (a • p + b • q)).im =
      a * (turnChord x w p).im + b * (turnChord x w q).im := by
  rw [turnChord_combo]
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]

theorem chord_endpoints_ne {x w : ℝ} (hw : 0 < w) (h : w ≤ 1/3) : pt x ≠ pt (x+w) := by
  intro he
  have he' := congrArg (fun p ↦ (turnChord x w p).im) he
  rw [(turnChord_left x w).2, (turnChord_right x w).2] at he'
  linarith [chord_sin_pos hw h]

theorem mem_edge_iff {x w : ℝ} {p : ℂ} (hw : 0 < w) (h : w ≤ 1/3) :
    p ∈ edge x w ↔ (turnChord x w p).re = Real.cos (Real.pi*w) ∧ ‖p‖ < 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · rw [chord_combo_re, (turnChord_left x w).1, (turnChord_right x w).1,
        ← add_mul, hab, one_mul]
    · exact norm_combo_lt_of_ne (norm_pt x).le (norm_pt (x+w)).le
        (chord_endpoints_ne hw h) ha hb hab
  · rintro ⟨hre, hn⟩
    let u := (turnChord x w p).im
    let s := Real.sin (Real.pi*w)
    have hs : 0 < s := chord_sin_pos hw h
    have hu : u^2 < s^2 := by
      have hh := Complex.sq_norm_sub_sq_re (turnChord x w p)
      rw [norm_turnChord, hre] at hh
      dsimp only [u, s]
      nlinarith [norm_nonneg p, Real.sin_sq_add_cos_sq (Real.pi*w)]
    have hl : 0 < s - u := by nlinarith [sq_nonneg (u - s)]
    have hr : 0 < s + u := by nlinarith [sq_nonneg (u + s)]
    let a := (s-u)/(2*s)
    let b := (s+u)/(2*s)
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp
      ring
    refine ⟨a, b, div_pos hl (by positivity), div_pos hr (by positivity), hab, ?_⟩
    apply mul_left_cancel₀ (Complex.exp_ne_zero _ :
      pt (-(x+w/2)) ≠ 0)
    change turnChord x w (a • pt x + b • pt (x+w)) = turnChord x w p
    apply Complex.ext
    · rw [chord_combo_re, (turnChord_left x w).1, (turnChord_right x w).1,
        ← add_mul, hab, one_mul, hre]
    · rw [chord_combo_im, (turnChord_left x w).2, (turnChord_right x w).2]
      change (s-u)/(2*s) * (-s) + (s+u)/(2*s) * s = u
      field_simp
      ring

theorem pt_arg (p : ℂ) :
    ‖p‖ • pt (Complex.arg p / (2 * Real.pi)) = p := by
  rw [Complex.real_smul, pt_exp, mul_div_cancel₀ _ (by positivity)]
  exact Complex.norm_mul_exp_arg_mul_I p

theorem edge_inside {x w : ℝ} {p : ℂ} (hw : 0 < w) (h : w ≤ 1/3) (hp : p ∈ edge x w) :
    inside x w (Complex.arg p / (2 * Real.pi)) := by
  rw [inside_iff_chord hw h]
  obtain ⟨hre, hn⟩ := (mem_edge_iff hw h).mp hp
  have heq : ‖p‖ * (turnChord x w (pt (Complex.arg p / (2 * Real.pi)))).re =
      Real.cos (Real.pi*w) := by
    rw [← hre]
    conv_rhs => rw [← pt_arg p]
    simp only [turnChord, mul_smul_comm, Complex.smul_re, smul_eq_mul]
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_left hle (norm_nonneg p)
  rw [heq] at hmul
  nlinarith [chord_cos_pos hw h]

end Polygons
