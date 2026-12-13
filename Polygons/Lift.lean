import Polygons.Move

/-! Choose real representatives of the side angles using the direction of a
proper crossing. Each representative arc contains that direction. -/
namespace Polygons
noncomputable section

theorem pt_nz (x : ℝ) : pt x ≠ 0 := Complex.exp_ne_zero _

theorem pt_quot (x y : ℝ) : pt x / pt y = pt (x - y) := by
  rw [div_eq_iff (pt_nz _), ← pt_add, sub_add_cancel]

theorem primitive_step (m : ℕ) (hm : 0 < m) : IsPrimitiveRoot (pt (1/(m:ℝ))) m := by
  simpa only [pt,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,mul_one_div]
    using Complex.isPrimitiveRoot_exp m hm.ne'

theorem lift_edge {p : ℂ} {m N : ℕ} (hm : 3 ≤ m) (dm : m ∣ N) (hp : p ∈ boundary 0 m) :
    ∃ x : ℝ, p ∈ edge x (1/(m:ℝ)) ∧ pt x ^ N = 1 ∧
      x < Complex.arg p / (2*Real.pi) ∧ Complex.arg p / (2*Real.pi) < x+1/(m:ℝ) := by
  obtain ⟨i,hi⟩ := hp
  have h₀ : 0 < m := by omega
  obtain ⟨z,hl,hr⟩ := edge_inside (by positivity) (short_width hm) hi
  let x := start 0 m i
  have a : pt (x - z) = pt x := by
    simpa only [sub_eq_add_neg,Int.cast_neg] using pt_add_int x (-z)
  refine ⟨x-z,?_,?_,?_,?_⟩
  · unfold edge
    rw [pt_add, a, ← pt_add]
    exact hi
  · rw [a]
    exact pow_up (pt_order m i h₀) dm
  · dsimp [x]; linarith
  · dsimp [x]; linarith

/-- Every normalized summand is within a fourteenth of a turn. -/
theorem short_term {x y z u v w θ ξ : ℝ}
    (hu : x < θ ∧ θ < x+u) (hv : y < θ ∧ θ < y+v) (hw : z < θ ∧ θ < z+w)
    (s : u+v+w ≤ 1/7) (hξ : ξ = x ∨ ξ = x+u) :
    ∃ a : ℝ, |a| < 1/14 ∧
      pt ξ * pt y * pt (y+v) / pt (x+u/2+(y+v/2)+(z+w/2)) = pt a := by
  rw [← pt_add, ← pt_add, pt_quot]
  refine ⟨_,?_,rfl⟩
  rcases hξ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith

theorem square_center (x y z u v w : ℝ) :
    (pt (x+u/2+(y+v/2)+(z+w/2)))^2 =
      pt x * pt (x+u) * pt y * pt (y+v) * pt z * pt (z+w) := by
  simp only [pow_two, ← pt_add]
  congr 1
  ring

theorem order_from_pair {m d : ℕ} (hm : 0 < m) {x : ℝ} {B C R : ℂ}
    (a : (pt x * B * C / R)^d = 1) (b : (pt (x+1/(m:ℝ)) * B * C / R)^d = 1) :
    m ∣ d := by
  apply (primitive_step m hm).dvd_of_pow_eq_one
  rw [pt_add, show pt x * pt (1/(m:ℝ)) * B * C / R =
    pt (1/(m:ℝ)) * (pt x * B * C / R) by ring, mul_pow, a, mul_one] at b
  exact b

end
end Polygons
