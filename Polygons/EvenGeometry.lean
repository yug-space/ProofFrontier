import Polygons.Lines

/-! A chord through p, with its endpoints listed in either order. We record
a short angular interval containing each endpoint and their product. -/

namespace Polygons

/-- The endpoints may be listed in either order, so that a fixed endpoint can go first. -/
structure FlipEdge (p : ℂ) where
  a : ℂ
  b : ℂ
  w : ℝ
  pos : 0 < w
  small : w ≤ 1/3
  rep : ∃ x, p ∈ edge x w ∧ ((a = pt x ∧ b = pt (x+w)) ∨ (a = pt (x+w) ∧ b = pt x))

namespace FlipEdge

variable {p : ℂ} (e f g : FlipEdge p)

theorem unit_a : e.a * star e.a = 1 := by
  obtain ⟨x, _, h⟩ := e.rep
  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha, pt_mul_star]

theorem unit_b : e.b * star e.b = 1 := by
  obtain ⟨x, _, h⟩ := e.rep
  rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb, pt_mul_star]

theorem b_ne_zero : e.b ≠ 0 := left_ne_zero_of_mul_eq_one e.unit_b

include e in
theorem norm_lt : ‖p‖ < 1 := by
  obtain ⟨x, hp, _⟩ := e.rep
  exact ((mem_edge_iff e.pos e.small).mp hp).2

theorem line : p + e.a * e.b * star p = e.a + e.b := by
  obtain ⟨x, hp, h⟩ := e.rep
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb, chord_relation hp]
  · rw [ha, hb, mul_comm (pt (x + e.w)), chord_relation hp, add_comm]

private theorem ne_of_lt (h : f.w < e.w) :
    e.a ≠ f.a ∧ e.b ≠ f.b ∧ e.a * e.b ≠ f.a * f.b := by
  obtain ⟨x, hx, hx'⟩ := e.rep
  obtain ⟨y, hy, hy'⟩ := f.rep
  obtain ⟨hne₁, hne₂, hne₃, hne₄⟩ := crossing_endpoints_ne f.pos h e.small hx hy
  have hs := crossing_slopes_ne f.pos h e.small hx hy
  rcases hx' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hy' with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    rw [ha, hb, hc, hd] <;> refine ⟨by assumption, by assumption, ?_⟩ <;>
    simpa only [mul_comm] using hs

theorem distinct (h : e.w ≠ f.w) :
    e.a ≠ f.a ∧ e.b ≠ f.b ∧ e.a * e.b ≠ f.a * f.b := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨ha, hb, hs⟩ := f.ne_of_lt e h
    exact ⟨ha.symm, hb.symm, hs.symm⟩
  · exact e.ne_of_lt f h

private theorem close :
    ∃ u v : ℝ, e.b = pt u ∧ e.a * e.b = pt v ∧
      |u - Complex.arg p / (2 * Real.pi)| < e.w ∧
      |v - 2 * (Complex.arg p / (2 * Real.pi))| < e.w := by
  obtain ⟨x, hp, h⟩ := e.rep
  obtain ⟨z, hz, hz'⟩ := edge_inside e.pos e.small hp
  have h₁ : pt (x - z) = pt x := by
    rw [sub_eq_add_neg, ← Int.cast_neg, pt_add_int]
  have h₂ : pt (x + e.w - z) = pt (x + e.w) := by
    rw [sub_eq_add_neg, ← Int.cast_neg, pt_add_int]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨x + e.w - z, (x - z) + (x + e.w - z), ?_, ?_, ?_, ?_⟩
    · rw [hb, h₂]
    · rw [ha, hb, pt_add (x - z), h₁, h₂]
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · refine ⟨x - z, (x - z) + (x + e.w - z), ?_, ?_, ?_, ?_⟩
    · rw [hb, h₁]
    · rw [ha, hb, pt_add (x - z), h₁, h₂, mul_comm]
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith

/-- No two selected endpoints can have product opposite to that of the third edge. -/
theorem prod_ne_neg (h : e.w + f.w + g.w ≤ 1/2) :
    e.b * f.b ≠ -(g.a * g.b) := by
  obtain ⟨u, _, hu, _, hu', _⟩ := e.close
  obtain ⟨v, _, hv, _, hv', _⟩ := f.close
  obtain ⟨_, t, _, ht, _, ht'⟩ := g.close
  rw [hu, hv, ht, ← pt_add]
  have hd : |u + v - t| < 1/2 := by
    rw [abs_lt] at hu' hv' ht' ⊢
    constructor <;> linarith
  intro he
  have hzero : pt (-t) * pt t = 1 := by
    rw [← pt_add, neg_add_cancel]
    simp [pt]
  have hn : pt (u + v - t) = -1 := by
    rw [sub_eq_add_neg, pt_add, he, neg_mul, mul_comm, hzero]
  have hr := congrArg Complex.re hn
  rw [pt_re, Complex.neg_re, Complex.one_re] at hr
  have hπ : |2 * Real.pi * (u + v - t)| < Real.pi := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    nlinarith [Real.pi_pos]
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hπ
  rw [Real.cos_pi, Real.cos_abs, hr] at hlt
  exact hlt.false

end FlipEdge
end Polygons
