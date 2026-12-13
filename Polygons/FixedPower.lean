import Polygons.Fixed

/-! The two possible endpoint actions give congruence and parity restrictions on the power. -/
namespace Polygons

theorem fixed_power {m d : ℕ} {p : ℂ} (hm : 3 ≤ m) (hp : p ∈ boundary 0 m)
    {σ : ℂ ≃ₐ[ℚ] ℂ} (h1 : σ p = p) (h2 : σ (star p) = star p)
    (hs : ∀ z : ℂ, z^m = 1 → σ z = z^(1+d)) :
    m ∣ d ∨ (m ∣ 1+d+1 ∧ ¬2 ∣ m) := by
  obtain ⟨⟨i, _⟩, hp⟩ := hp
  change p ∈ edge (start 0 m i) (1 / (m : ℝ)) at hp
  let z := pt (1 / (m : ℝ))
  have hm' : 0 < m := by omega
  have hz : IsPrimitiveRoot z m := by
    simpa only [z, pt, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      mul_one_div] using Complex.isPrimitiveRoot_exp m hm'.ne'
  have he (j : ℕ) : pt (start 0 m j) = z^j := by
    dsimp only [z]
    rw [pt_pow, start, add_zero, mul_one_div]
  have zn : z ≠ 0 := hz.ne_zero hm'.ne'
  have zi : z^i ≠ 0 := pow_ne_zero i zn
  have hσ := hs z hz.pow_eq_one
  have h := fixed_pair hm hp h1 h2
  rw [he i, he (i+1), pow_succ, map_mul] at h
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · left
    rw [hi] at hj
    have hfix := mul_left_cancel₀ zi hj
    apply hz.dvd_of_pow_eq_one
    apply mul_left_cancel₀ zn
    calc
      _ = z^(1+d) := by rw [pow_add, pow_one]
      _ = σ z := hσ.symm
      _ = z * 1 := hfix.trans (mul_one _).symm
  · rw [hi, mul_assoc] at hj
    have hinv : z * σ z = 1 := mul_left_cancel₀ zi (hj.trans (mul_one _).symm)
    right
    constructor
    · apply hz.dvd_of_pow_eq_one
      rw [pow_succ, ← hσ, mul_comm, hinv]
    · intro hev
      have hodd : m ∣ i + 1 + i := by
        apply hz.dvd_of_pow_eq_one
        rw [pow_add, pow_succ, ← hi, map_pow, mul_comm, ← mul_pow, hinv, one_pow]
      have := hev.trans hodd
      omega

end Polygons
