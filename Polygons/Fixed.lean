import Polygons.Grid

/-! A cyclotomic automorphism fixing a proper point of a side and its conjugate
stabilizes that side as an unordered pair. -/
namespace Polygons

/-- The line equation of unit endpoints gives positive barycentric weights in the disk.
The complex product of the displacements already equals a negative real. -/
theorem openSegment_of_chord_relation {p A B : ℂ} (hp : ‖p‖ < 1) (hb : ‖B‖ = 1)
    (h : p + A * B * star p = A + B) : p ∈ openSegment ℝ A B := by
  have hb' : B * star B = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hb]
    norm_num
  have he : (p-A) * star (p-B) = p * star p - 1 := by
    rw [star_sub]
    linear_combination -(star B) * h + (A * star p - 1) * hb'
  let a : ℝ := ‖p-B‖^2
  let b : ℝ := 1-‖p‖^2
  have ha : 0 < a := by
    have hne : p ≠ B := fun he ↦ hp.ne (he ▸ hb)
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have hb₀ : 0 < b := by
    dsimp only [b]
    nlinarith [norm_nonneg p]
  have he' : (a : ℂ) * A + (b : ℂ) * B = ((a+b : ℝ) : ℂ) * p := by
    have hm : (a : ℂ) = (p-B) * star (p-B) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have hn : (b : ℂ) = 1 - p * star p := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      simp only [b, Complex.ofReal_sub, Complex.ofReal_one]
    rw [Complex.ofReal_add, hm, hn]
    linear_combination -(p-B) * he
  have hab := add_pos ha hb₀
  refine ⟨a/(a+b), b/(a+b), div_pos ha hab, div_pos hb₀ hab,
    by rw [← add_div, div_self hab.ne'], ?_⟩
  simp only [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, ← add_div]
  rw [he', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hab.ne')]

private theorem endpoints_of_support {z : ℂ} {x w : ℝ} (hn : ‖z‖ = 1)
    (he : (turnChord x w z).re = Real.cos (Real.pi*w)) :
    z = pt x ∨ z = pt (x+w) := by
  have hsq := Complex.sq_norm_sub_sq_re (turnChord x w z)
  rw [norm_turnChord, hn, he] at hsq
  have him : (turnChord x w z).im ^ 2 = Real.sin (Real.pi*w) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*w)]
  have inj : Function.Injective (turnChord x w) :=
    fun _ _ eq ↦ mul_left_cancel₀ (Complex.exp_ne_zero _) eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hpos | hneg
  · right
    apply inj
    exact Complex.ext (he.trans (turnChord_right x w).1.symm)
      (hpos.trans (turnChord_right x w).2.symm)
  · left
    apply inj
    exact Complex.ext (he.trans (turnChord_left x w).1.symm)
      (hneg.trans (turnChord_left x w).2.symm)

private theorem mapped_vertex {m : ℕ} (hm : 0 < m) (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ℕ) :
    ∃ j : ℕ, σ (pt (start 0 m i)) = pt (start 0 m j) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hr : IsPrimitiveRoot (pt (1/(m : ℝ))) m := by
    simpa only [pt, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      mul_one_div] using Complex.isPrimitiveRoot_exp m hm.ne'
  have hp : σ (pt (start 0 m i)) ^ m = 1 := by
    rw [← map_pow, pt_order m i hm, map_one]
  obtain ⟨j, _, hj⟩ := hr.eq_pow_of_pow_eq_one hp
  refine ⟨j, hj.symm.trans ?_⟩
  rw [pt_pow, start, add_zero, mul_one_div]

private theorem grid_support {m i : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    (turnChord (start 0 m i) (1/(m : ℝ)) (pt (start 0 m j))).re ≤
      Real.cos (Real.pi * (1 / (m : ℝ))) := by
  have hm' : 0 < m := by omega
  by_contra! hh
  have hi := (inside_iff_chord (by positivity) (short_width hm)).mpr hh
  obtain ⟨b, hb, hb', _⟩ := grid_slot hm' hm' hm' dvd_rfl dvd_rfl j i hi
  rw [Nat.div_self hm'] at hb'
  omega

theorem fixed_pair {m i : ℕ} {p : ℂ} (hm : 3 ≤ m)
    (hp : p ∈ edge (start 0 m i) (1/(m:ℝ))) {σ : ℂ ≃ₐ[ℚ] ℂ}
    (h1 : σ p = p) (h2 : σ (star p) = star p) :
    (σ (pt (start 0 m i)) = pt (start 0 m i) ∧
      σ (pt (start 0 m (i+1))) = pt (start 0 m (i+1))) ∨
    (σ (pt (start 0 m i)) = pt (start 0 m (i+1)) ∧
      σ (pt (start 0 m (i+1))) = pt (start 0 m i)) := by
  have hm' : 0 < m := by omega
  have hw : 0 < 1 / (m : ℝ) := by positivity
  have hn : pt (start 0 m i) ≠ pt (start 0 m (i+1)) := by
    rw [← step_start]
    exact chord_endpoints_ne hw (short_width hm)
  have hne : σ (pt (start 0 m i)) ≠ σ (pt (start 0 m (i+1))) :=
    fun eq ↦ hn (σ.injective eq)
  obtain ⟨j, hj⟩ := mapped_vertex hm' σ i
  obtain ⟨k, hk⟩ := mapped_vertex hm' σ (i+1)
  have he := congrArg σ (chord_relation hp)
  simp only [map_mul, map_add, step_start, h1, h2, hj, hk] at he
  obtain ⟨hr, hnorm⟩ := (mem_edge_iff hw (short_width hm)).mp hp
  obtain ⟨a, b, ha, hb, hab, hab'⟩ := openSegment_of_chord_relation hnorm
    (norm_pt (start 0 m k)) he
  rw [← hab', chord_combo_re] at hr
  have H := grid_support (i := i) hm j
  have K := grid_support (i := i) hm k
  have ej := endpoints_of_support (norm_pt (start 0 m j)) (H.antisymm (by
    by_contra! hl
    have hx := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl ha)
      (mul_le_mul_of_nonneg_left K hb.le)
    rw [hr, ← add_mul, hab, one_mul] at hx
    exact hx.false))
  have ek := endpoints_of_support (norm_pt (start 0 m k)) (K.antisymm (by
    by_contra! hl
    have hx := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left H ha.le)
      (mul_lt_mul_of_pos_left hl hb)
    rw [hr, ← add_mul, hab, one_mul] at hx
    exact hx.false))
  rw [step_start] at ej ek
  rw [hj, hk] at hne ⊢
  rcases ej with ej | ej <;> rcases ek with ek | ek <;> grind

end Polygons
