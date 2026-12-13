import Polygons.EvenAlgebra
import Polygons.Power

/-! Excluding a common multiple divisible by four for a triple of aligned polygons
whose angular widths sum to at most one half of a turn. -/

namespace Polygons

private theorem powered_edge {m M : ℕ} {p : ℂ} (hm : 3 ≤ m) (hd : m ∣ 2*M)
    (hp : p ∈ boundary 0 m) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hσ : ∀ z : ℂ, z^(2*M) = 1 → σ z = z^(M+1)) :
    ∃ e : FlipEdge p, e.w = 1/(m : ℝ) ∧
      ((m ∣ M ∧ e.Kept (σ p) (σ (star p))) ∨ e.Flipped (σ p) (σ (star p))) := by
  obtain ⟨i, hp⟩ := hp
  let x := start 0 m i
  let w : ℝ := 1/m
  change p ∈ edge x w at hp
  have hm' : 0 < m := by omega
  have hw : 0 < w := by dsimp [w]; positivity
  have hw' : w ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hx : pt x ^ m = 1 := pt_order m i hm'
  have hr : IsPrimitiveRoot (pt w) m := by
    simpa only [pt, w, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      mul_one_div] using Complex.isPrimitiveRoot_exp m hm'.ne'
  have ha : pt x ^ (2*M) = 1 := by
    obtain ⟨u, hu⟩ := hd
    rw [hu, pow_mul, hx, one_pow]
  have hb := (hr.pow_eq_one_iff_dvd (2*M)).2 hd
  have hu : σ (pt x) = pt x ^ M * pt x := by rw [hσ _ ha, pow_succ]
  have hv : σ (pt (x+w)) = (pt x ^ M * pt w ^ M) * pt (x+w) := by
    have hz : pt (x+w) ^ (2*M) = 1 := by rw [pt_add, mul_pow, ha, hb, one_mul]
    rw [hσ _ hz, pow_succ, pt_add, mul_pow]
  have rel := congrArg σ (chord_relation hp)
  simp only [map_add, map_mul] at rel
  rw [hu, hv] at rel
  let e : FlipEdge p :=
    ⟨pt x, pt (x+w), w, hw, hw', x, hp, Or.inl ⟨rfl, rfl⟩⟩
  by_cases hdiv : m ∣ M
  · have hu' : pt x ^ M = 1 := by
      obtain ⟨u, hu⟩ := hdiv
      rw [hu, pow_mul, hx, one_pow]
    have hv' := (hr.pow_eq_one_iff_dvd M).2 hdiv
    rw [hu', hv', one_mul, one_mul, one_mul] at rel
    exact ⟨e, rfl, Or.inl ⟨hdiv, rel⟩⟩
  · have hu' : pt x ^ M = 1 ∨ pt x ^ M = -1 := by
      apply sq_eq_one_iff.mp
      rw [← pow_mul, mul_comm M, ha]
    have hv' : pt w ^ M = -1 := by
      have ht : (pt w ^ M)^2 = 1 := by rw [← pow_mul, mul_comm M, hb]
      exact (sq_eq_one_iff.mp ht).resolve_left (mt (hr.dvd_of_pow_eq_one M) hdiv)
    rw [hv'] at rel
    rcases hu' with hu' | hu'
    · refine ⟨e, rfl, Or.inr ?_⟩
      change σ p + -(pt x * pt (x+w)) * σ (star p) = pt x - pt (x+w)
      rw [hu'] at rel
      linear_combination rel
    · let f : FlipEdge p :=
        ⟨pt (x+w), pt x, w, hw, hw', x, hp, Or.inr ⟨rfl, rfl⟩⟩
      refine ⟨f, rfl, Or.inr ?_⟩
      change σ p + -(pt (x+w) * pt x) * σ (star p) = pt (x+w) - pt x
      rw [hu'] at rel
      linear_combination rel

/-- The half-period Galois map cannot negate a single endpoint of any of the three sides. -/
theorem no_four_half {m k l : ℕ} {p : ℂ} (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (bound : (1:ℝ)/m + 1/k + 1/l ≤ 1/2) : ¬4 ∣ Nat.lcm m (Nat.lcm k l) := by
  intro hdiv
  obtain ⟨a, ha⟩ := hdiv
  let M := 2*a
  have hN : Nat.lcm m (Nat.lcm k l) = 2*M := by rw [ha]; dsimp [M]; ring
  have hpos : 0 < 2*M := by
    rw [← hN]
    exact Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
  have hcop : (M+1).Coprime (2*M) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right, Nat.odd_add_one]
      rintro ⟨j, hj⟩
      dsimp [M] at hj
      omega
    · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  obtain ⟨σ, hσ⟩ := galois_power (2*M) (M+1) hpos hcop
  have hm' : m ∣ 2*M := hN ▸ Nat.dvd_lcm_left m (Nat.lcm k l)
  have hkl' : Nat.lcm k l ∣ 2*M := hN ▸ Nat.dvd_lcm_right m (Nat.lcm k l)
  have hk' := (Nat.dvd_lcm_left k l).trans hkl'
  have hl' := (Nat.dvd_lcm_right k l).trans hkl'
  obtain ⟨e, ew, he⟩ := powered_edge hm hm' pm σ hσ
  obtain ⟨f, fw, hf⟩ := powered_edge (by omega) hk' pk σ hσ
  obtain ⟨g, gw, hg⟩ := powered_edge (by omega) hl' pl σ hσ
  have ef : e.w ≠ f.w := by
    rw [ew, fw]
    exact (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hmk)).ne'
  have eg : e.w ≠ g.w := by
    rw [ew, gw]
    exact (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hmk.trans hkl)).ne'
  have fg : f.w ≠ g.w := by
    rw [fw, gw]
    have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact (one_div_lt_one_div_of_lt hk (by exact_mod_cast hkl)).ne'
  rw [← ew, ← fw, ← gw] at bound
  rcases he with ⟨dm, he⟩ | he <;> rcases hf with ⟨dk, hf⟩ | hf <;>
    rcases hg with ⟨dl, hg⟩ | hg
  · have hd := Nat.lcm_dvd dm (Nat.lcm_dvd dk dl)
    rw [hN] at hd
    have hh := Nat.le_of_dvd (show 0 < M by omega) hd
    omega
  · exact g.one_impossible e f ef hg he hf
  · exact f.one_impossible e g eg hf he hg
  · exact f.two_impossible g e fg (by linarith) hf hg he
  · exact e.one_impossible f g fg he hf hg
  · exact e.two_impossible g f eg (by linarith) he hg hf
  · exact e.two_impossible f g ef bound he hf hg
  · exact e.three_impossible f g ef eg fg he hf hg

/-- Specialization to a total angular width of at most one third of a turn. -/
theorem no_four {m k l : ℕ} {p : ℂ} (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (bound : (1:ℝ)/m + 1/k + 1/l ≤ 1/3) : ¬4 ∣ Nat.lcm m (Nat.lcm k l) :=
  no_four_half hm hmk hkl pm pk pl (bound.trans (by norm_num))

end Polygons
