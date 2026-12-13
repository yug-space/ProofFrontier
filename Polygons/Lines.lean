import Polygons.Chords

/-! Algebraic equations of chords and their nondegeneracy at proper intersections. -/
namespace Polygons

theorem pt_mul_star (x : ℝ) : pt x * star (pt x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pt]
  norm_num

/-- The chord equation is linear in the point and its conjugate. -/
theorem chord_relation {x w : ℝ} {p : ℂ} (hp : p ∈ edge x w) :
    p + pt x * pt (x+w) * star p = pt x + pt (x+w) := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := hp
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  simp only [star_add, star_smul, star_trivial]
  simp only [Complex.real_smul]
  linear_combination (pt x + pt (x+w)) * hab' +
    (a : ℂ) * pt (x+w) * pt_mul_star x + (b : ℂ) * pt x * pt_mul_star (x+w)

private theorem chord_endpoint_not_inside {x w t : ℝ} (hw : 0 < w) (h : w ≤ 1/3)
    (hi : inside x w t) : pt t ≠ pt x ∧ pt t ≠ pt (x+w) := by
  have ht := (inside_iff_chord hw h).mp hi
  constructor
  · intro e
    rw [e, (turnChord_left x w).1] at ht
    exact ht.false
  · intro e
    rw [e, (turnChord_right x w).1] at ht
    exact ht.false

private theorem same_sum_prod {A B C D : ℂ} (hs : A+B = C+D) (hp : A*B = C*D) :
    A = C ∨ A = D := by
  have h : (A-C)*(A-D) = 0 := by linear_combination A * hs - hp
  simpa only [sub_eq_zero] using mul_eq_zero.mp h

/-- Intersecting chords of unequal angular widths have different line coefficients. -/
theorem crossing_slopes_ne {x w y v : ℝ} {p : ℂ}
    (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) (hp : p ∈ edge x w) (hq : p ∈ edge y v) :
    pt x * pt (x+w) ≠ pt y * pt (y+v) := by
  intro e
  have hsum : pt x + pt (x+w) = pt y + pt (y+v) := by
    rw [← chord_relation hp, ← chord_relation hq, e]
  rcases (crossing_iff hv hw h).mp ⟨p, hp, hq⟩ with hi | hi
  · have hn := chord_endpoint_not_inside hv (hw.le.trans h) hi
    exact (same_sum_prod hsum e).elim hn.1 hn.2
  · have hn := chord_endpoint_not_inside hv (hw.le.trans h) hi
    rw [add_comm (pt x)] at hsum
    rw [mul_comm (pt x)] at e
    exact (same_sum_prod hsum e).elim hn.1 hn.2

/-- Distinct line coefficients give uniqueness for the two formal unknowns. -/
theorem chord_system_unique {s t u v p q p' q' : ℂ} (hne : s ≠ t)
    (hs : p + s*q = u) (ht : p + t*q = v) (hs' : p' + s*q' = u) (ht' : p' + t*q' = v) :
    p = p' ∧ q = q' := by
  have hh : (s-t)*(q-q') = 0 := by linear_combination hs - ht - hs' + ht'
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨by rw [hq] at hs; exact add_right_cancel (hs.trans hs'.symm), hq⟩

private theorem line_left (x w : ℝ) :
    pt x + pt x * pt (x+w) * star (pt x) = pt x + pt (x+w) := by
  linear_combination pt (x+w) * pt_mul_star x

private theorem line_right (x w : ℝ) :
    pt (x+w) + pt x * pt (x+w) * star (pt (x+w)) = pt x + pt (x+w) := by
  linear_combination pt x * pt_mul_star (x+w)

/-- A proper crossing of unequal chords involves four distinct endpoints across the pair. -/
theorem crossing_endpoints_ne {x w y v : ℝ} {p : ℂ}
    (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) (hp : p ∈ edge x w) (hq : p ∈ edge y v) :
    pt x ≠ pt y ∧ pt x ≠ pt (y+v) ∧ pt (x+w) ≠ pt y ∧ pt (x+w) ≠ pt (y+v) := by
  have hs := crossing_slopes_ne hv hw h hp hq
  have hn := ((mem_edge_iff hv (hw.le.trans h)).mp hq).2
  have helper {a b : ℝ}
      (ha : pt a + pt x * pt (x+w) * star (pt a) = pt x + pt (x+w))
      (hb : pt b + pt y * pt (y+v) * star (pt b) = pt y + pt (y+v)) : pt a ≠ pt b := by
    intro e
    rw [← e] at hb
    have he := (chord_system_unique hs (chord_relation hp) (chord_relation hq) ha hb).1
    rw [he, norm_pt] at hn
    exact hn.false
  exact ⟨helper (line_left x w) (line_left y v), helper (line_left x w) (line_right y v),
    helper (line_right x w) (line_left y v), helper (line_right x w) (line_right y v)⟩

end Polygons
