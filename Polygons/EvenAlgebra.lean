import Polygons.EvenGeometry

/-! Effects of a root-of-unity automorphism fixing one endpoint of each chord
and either fixing or negating the other. -/
namespace Polygons.FlipEdge

variable {p Q R : ℂ} (e f g : FlipEdge p)

/-- The line equation for a fixed chord. -/
def Kept (Q R : ℂ) : Prop := Q + e.a * e.b * R = e.a + e.b

/-- The line equation when the second endpoint changes sign. -/
def Flipped (Q R : ℂ) : Prop := Q + -(e.a * e.b) * R = e.a - e.b

private theorem conjugate_flip (h : e.Flipped Q R) : e.Flipped (star R) (star Q) := by
  unfold Flipped at *
  have he := congrArg star h
  simp only [star_add, star_neg, star_mul, star_sub] at he
  linear_combination -(e.a * e.b) * he -
    (e.b * star e.b * star R + e.b) * e.unit_a + (e.a - star R) * e.unit_b

private theorem unit_diff {A B : ℂ} (hA : A * star A = 1) (hB : B * star B = 1) :
    A * B * star (A-B) = -(A-B) := by
  rw [star_sub]
  linear_combination B * hA - A * hB

private theorem unit_prod : e.a * e.b * star (e.a * e.b) = 1 := by
  rw [star_mul]
  linear_combination e.b * star e.b * e.unit_a + e.unit_b

private theorem two_flips (h : e.w ≠ f.w) (he : e.Flipped Q R) (hf : f.Flipped Q R) :
    star p ≠ R ∧ p - Q = e.b * f.b * (star p - R) := by
  obtain ⟨ha, _, hs⟩ := e.distinct f h
  have he' := e.conjugate_flip he
  have hf' := f.conjugate_flip hf
  have hneg : -(e.a * e.b) ≠ -(f.a * f.b) := fun h ↦ hs (neg_inj.mp h)
  obtain ⟨_, hr⟩ := chord_system_unique hneg he hf he' hf'
  have hm : (e.a * e.b - f.a * f.b) * (star p - R) = 2 * (e.a - f.a) := by
    unfold Flipped at he hf
    linear_combination e.line - f.line + he - hf
  refine ⟨?_, ?_⟩
  · intro heq
    rw [heq, sub_self, mul_zero] at hm
    exact (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ha)) hm.symm
  · have hstar := congrArg star hm
    rw [star_mul, star_mul, star_sub (star p), hr, star_star, star_star, star_ofNat] at hstar
    have hn : (e.a * e.b - f.a * f.b) * (p - Q) =
        2 * (e.b * f.b) * (e.a - f.a) := by
      calc
        _ = -((e.a * e.b * (f.a * f.b)) * star (e.a * e.b - f.a * f.b)) * (p - Q) := by
          rw [unit_diff e.unit_prod f.unit_prod, neg_neg]
        _ = -(e.a * e.b * (f.a * f.b)) * (2 * star (e.a - f.a)) := by
          linear_combination -(e.a * e.b * (f.a * f.b)) * hstar
        _ = -2 * (e.b * f.b) * (e.a * f.a * star (e.a - f.a)) := by ring
        _ = _ := by rw [unit_diff e.unit_a f.unit_a]; ring
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination hn - (e.b * f.b) * hm

theorem one_impossible (h : f.w ≠ g.w) (he : e.Flipped Q R)
    (hf : f.Kept Q R) (hg : g.Kept Q R) : False := by
  obtain ⟨rfl, rfl⟩ := chord_system_unique (f.distinct g h).2.2 hf hg f.line g.line
  have ea : Q = e.a := by
    unfold Flipped at he
    linear_combination (e.line + he) / 2
  have hn : ‖e.a‖ = 1 := by
    obtain ⟨x, _, hr⟩ := e.rep
    rcases hr with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha, norm_pt]
  exact e.norm_lt.ne (by rw [ea, hn])

theorem two_impossible (h : e.w ≠ f.w) (hb : e.w + f.w + g.w ≤ 1/2)
    (he : e.Flipped Q R) (hf : f.Flipped Q R) (hg : g.Kept Q R) : False := by
  obtain ⟨hn, hp⟩ := e.two_flips f h he hf
  apply e.prod_ne_neg f g hb
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  unfold Kept at hg
  linear_combination g.line - hg - hp

theorem three_impossible (hef : e.w ≠ f.w) (heg : e.w ≠ g.w) (hfg : f.w ≠ g.w)
    (he : e.Flipped Q R) (hf : f.Flipped Q R) (hg : g.Flipped Q R) : False := by
  obtain ⟨hn, hp⟩ := e.two_flips f hef he hf
  have hq := (e.two_flips g heg he hg).2
  apply (f.distinct g hfg).2.1
  apply mul_left_cancel₀ e.b_ne_zero
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  exact hp.symm.trans hq

end Polygons.FlipEdge
