import Polygons.Choice

/-! A single power fixing the other two polygons gives both equations for the fixed point. -/
namespace Polygons

theorem fixed_two {p : ℂ} {k l : ℕ} (hk : 3 ≤ k) (hkl : k < l)
    (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (s₁ : ∀ z : ℂ, z^k = 1 → σ z = z)
    (s₂ : ∀ z : ℂ, z^l = 1 → σ z = z) :
    σ p = p ∧ σ (star p) = star p := by
  obtain ⟨i,hi⟩ := pk
  obtain ⟨j,hj⟩ := pl
  have hl : 0 < l := by omega
  have e₁ := chord_relation hi
  have e₂ := chord_relation hj
  have sep := crossing_slopes_ne (by positivity) (narrow (by omega) hkl) (short_width hk) hi hj
  rw [step_start] at e₁ e₂
  rw [step_start,step_start] at sep
  have b₁ := congrArg σ e₁
  have b₂ := congrArg σ e₂
  simp only [map_add, map_mul, s₁ _ (pt_order k i (by omega)),
    s₁ _ (pt_order k (i.val+1) (by omega))] at b₁
  simp only [map_add, map_mul, s₂ _ (pt_order l j hl),
    s₂ _ (pt_order l (j.val+1) hl)] at b₂
  exact chord_system_unique sep b₁ b₂ e₁ e₂

theorem pow_up {z : ℂ} {a b : ℕ} (h : z^a = 1) (d : a ∣ b) : z^b = 1 := by
  obtain ⟨u,rfl⟩ := d
  simp [pow_mul, h]

theorem make_move {N m k l q : ℕ} {p : ℂ} (hN : 0 < N)
    (hm : 4 ≤ m) (hk : 3 ≤ k) (hkl : k < l)
    (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (mn : m ∣ N) (kn : k ∣ N) (ln : l ∣ N)
    (minimal : ∀ X, m ∣ X → k ∣ X → l ∣ X → N ∣ X)
    (hq : q.Prime) (large : 3 ≤ q ∨ q ∣ N/q)
    (qk : q ∣ N/k) (ql : q ∣ N/l) :
    ∃ (d : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ), σ p = p ∧ σ (star p) = star p ∧
      (∀ z : ℂ, z^m = 1 → σ z = z^(1+d)) ∧ ¬m ∣ d ∧ (¬m ∣ 1+d+1 ∨ 2 ∣ m) := by
  have qn := qk.trans (Nat.div_dvd_of_dvd kn)
  have h : q*(N/q) = N := Nat.mul_div_cancel' qn
  have kd : k ∣ N/q := Nat.dvd_div_of_mul_dvd
    (by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd kn).mp qk)
  have ld : l ∣ N/q := Nat.dvd_div_of_mul_dvd
    (by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd ln).mp ql)
  have md : ¬ m ∣ N/q := by
    intro d
    have lt := Nat.div_lt_self hN hq.one_lt
    exact (not_le.mpr lt) (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN qn) hq.pos)
      (minimal _ d kd ld))
  obtain ⟨t,ht,hm₁,hm₂⟩ := move_choice hm hq large (by rw [h]; exact mn) md
  rw [h] at ht
  obtain ⟨σ,hs⟩ := galois_power N _ hN ht
  have aux (a : ℕ) (an : a ∣ N) (d : a ∣ N/q) (z : ℂ) (hz : z ^ a = 1) : σ z = z := by
    rw [hs z (pow_up hz an), pow_add, pow_one, pow_up hz (dvd_mul_of_dvd_right d t), mul_one]
  have f := fixed_two hk hkl pk pl σ (aux k kn kd) (aux l ln ld)
  exact ⟨_,σ,f.1,f.2,fun z hz ↦ hs z (pow_up hz mn),hm₁,hm₂⟩

end Polygons
