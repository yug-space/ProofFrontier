import Polygons.ChordLine

/-! A wider chord crosses a shorter chord exactly when one of its endpoints
is on the open arc cut off by the shorter chord. -/

noncomputable section
namespace Polygons

private theorem chord_midpoint_norm {x w : ℝ} (hw : 0 < w) (h : w ≤ 1/3) :
    ‖(1/2 : ℝ) • pt x + (1/2 : ℝ) • pt (x+w)‖ = Real.cos (Real.pi*w) := by
  have he : turnChord x w ((1/2 : ℝ) • pt x + (1/2 : ℝ) • pt (x+w)) =
      (Real.cos (Real.pi*w) : ℂ) := by
    apply Complex.ext
    · rw [chord_combo_re, (turnChord_left x w).1, (turnChord_right x w).1,
        Complex.ofReal_re]
      ring
    · rw [chord_combo_im, (turnChord_left x w).2, (turnChord_right x w).2,
        Complex.ofReal_im]
      ring
  rw [← norm_turnChord x w, he, Complex.norm_real, Real.norm_of_nonneg (chord_cos_pos hw h).le]

/-- The midpoint of the wider chord is strictly behind the shorter chord. -/
private theorem chord_sum_lt {x w y v : ℝ} (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) :
    (turnChord y v (pt x)).re + (turnChord y v (pt (x+w))).re <
      2 * Real.cos (Real.pi*v) := by
  have bound := Complex.re_le_norm
    (turnChord y v ((1/2 : ℝ) • pt x + (1/2 : ℝ) • pt (x+w)))
  rw [chord_combo_re, norm_turnChord, chord_midpoint_norm (hv.trans hw) h] at bound
  have lt : Real.cos (Real.pi*w) < Real.cos (Real.pi*v) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (mul_lt_mul_of_pos_left hw Real.pi_pos)
  linarith

private theorem combo_exists {A B C : ℝ} (h : A + B < 2*C) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧ a*A+b*B = C) ↔ C < A ∨ C < B := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, he⟩
    by_contra! hn
    rcases lt_or_ge A C with hA | hA
    · have f := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA ha)
        (mul_le_mul_of_nonneg_left hn.2 hb.le)
      rw [he, ← add_mul, hab, one_mul] at f
      exact lt_irrefl _ f
    · have hB : B < C := by linarith
      have f := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hn.1 ha.le)
        (mul_lt_mul_of_pos_left hB hb)
      rw [he, ← add_mul, hab, one_mul] at f
      exact lt_irrefl _ f
  · rintro (hA | hB)
    · have hB : B < C := by linarith
      have hD : 0 < A-B := by linarith
      refine ⟨(C-B)/(A-B), (A-C)/(A-B), div_pos (sub_pos.mpr hB) hD,
        div_pos (sub_pos.mpr hA) hD, ?_, ?_⟩ <;> field_simp <;> ring
    · have hA : A < C := by linarith
      have hD : 0 < B-A := by linarith
      refine ⟨(B-C)/(B-A), (C-A)/(B-A), div_pos (sub_pos.mpr hB) hD,
        div_pos (sub_pos.mpr hA) hD, ?_, ?_⟩ <;> field_simp <;> ring

theorem crossing_iff {x w y v : ℝ} (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) :
    (edge x w ∩ edge y v).Nonempty ↔ inside y v x ∨ inside y v (x+w) := by
  have hv' := hw.le.trans h
  rw [inside_iff_chord hv hv', inside_iff_chord hv hv', ← combo_exists
    (chord_sum_lt (x := x) (y := y) hv hw h)]
  constructor
  · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, hp⟩
    exact ⟨a, b, ha, hb, hab, by
      rw [← chord_combo_re]
      exact ((mem_edge_iff hv hv').mp hp).1⟩
  · rintro ⟨a, b, ha, hb, hab, he⟩
    have hp : a • pt x + b • pt (x+w) ∈ edge x w := ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨_, hp, (mem_edge_iff hv hv').mpr
      ⟨by rw [chord_combo_re, he], ((mem_edge_iff (hv.trans hw) h).mp hp).2⟩⟩

theorem crossing_xor {x w y v : ℝ} (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) :
    ¬ (inside y v x ∧ inside y v (x+w)) := by
  have hv' := hw.le.trans h
  rw [inside_iff_chord hv hv', inside_iff_chord hv hv']
  rintro ⟨hl, hr⟩
  linarith [chord_sum_lt (x := x) (y := y) hv hw h]

private theorem combo_unique {A B C a b a' b' : ℝ} (h : A + B < 2*C)
    (hab : a+b = 1) (hab' : a'+b' = 1) (he : a*A+b*B = C) (he' : a'*A+b'*B = C) :
    a = a' ∧ b = b' := by
  have hne : A ≠ B := by
    intro eq
    rw [eq, ← add_mul, hab, one_mul] at he
    linarith
  have ha : a = a' := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-a')*(A-B) = 0 by
      linear_combination he - he' - B * hab + B * hab')).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨ha, by linarith⟩

theorem crossing_unique {x w y v : ℝ} (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) :
    (edge x w ∩ edge y v).Subsingleton := by
  rintro p ⟨⟨a, b, ha, hb, hab, rfl⟩, hp⟩ q ⟨⟨a', b', ha', hb', hab', rfl⟩, hq⟩
  have ep := ((mem_edge_iff hv (hw.le.trans h)).mp hp).1
  have eq := ((mem_edge_iff hv (hw.le.trans h)).mp hq).1
  rw [chord_combo_re] at ep eq
  obtain ⟨rfl, rfl⟩ := combo_unique (chord_sum_lt hv hw h) hab hab' ep eq
  rfl

end Polygons
