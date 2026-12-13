import Polygons.Lines
import Polygons.Power

/-! # Reducing midpoint alignment to vertex alignment

Write N for the least common multiple of the three orders. When N is even,
raising the endpoints to power N+1 fixes the chord coefficients and multiplies
each chord's constant by a sign. Uniqueness for the pair of lines with the same
sign forces the third sign to agree. Consequently the three quotients of N by
the orders are odd, and a single rotation aligns all three vertex sets.
-/

noncomputable section
namespace Polygons

private theorem end_start (s : ℝ) (m i : ℕ) :
    start s m i + 1 / (m : ℝ) = start s m (i + 1) := by
  unfold start
  push_cast
  ring

/-- Midpoint alignment places every vertex at an odd half multiple of the spacing. -/
theorem pt_half_order (m i : ℕ) (hm : 0 < m) :
    pt (start (1/2) m i) ^ m = -1 := by
  rw [pt_pow, start, mul_div_cancel₀ _ (by positivity), add_comm]
  have hp : pt (1/2) = -1 := by
    unfold pt
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  simpa only [Int.cast_natCast] using (pt_add_int (1/2) (i : ℤ)).trans hp

private theorem sign_endpoint {m N a : ℕ} (hm : 0 < m) (hN : N = m * a)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hσ : ∀ z : ℂ, z ^ (2 * N) = 1 → σ z = z ^ (N + 1))
    (i : ℕ) :
    σ (pt (start (1/2) m i)) = (-1 : ℂ) ^ a * pt (start (1/2) m i) := by
  have hp : pt (start (1/2) m i) ^ N = (-1 : ℂ)^a := by
    rw [hN, pow_mul, pt_half_order m i hm]
  have hz : pt (start (1/2) m i) ^ (2 * N) = 1 := by
    rw [mul_comm 2 N, pow_mul, hp, pow_right_comm]
    norm_num
  rw [hσ _ hz, pow_succ, hp]

private theorem sign_line {m N a i : ℕ} (hm : 0 < m) (hN : N = m * a)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hσ : ∀ z : ℂ, z ^ (2 * N) = 1 → σ z = z ^ (N + 1))
    {p : ℂ} (hp : p ∈ edge (start (1/2) m i) (1 / (m : ℝ))) :
    σ p + pt (start (1/2) m i) * pt (start (1/2) m i + 1 / (m : ℝ)) * σ (star p) =
      (-1 : ℂ)^a * (pt (start (1/2) m i) + pt (start (1/2) m i + 1 / (m : ℝ))) := by
  have h := congrArg σ (chord_relation hp)
  simp only [map_add, map_mul, end_start, sign_endpoint hm hN σ hσ] at h
  rw [end_start]
  have hs : ((-1 : ℂ)^a)^2 = 1 := by rw [pow_right_comm]; norm_num
  linear_combination h - pt (start (1/2) m i) * pt (start (1/2) m (i + 1)) * σ (star p) * hs

private theorem endpoints_sum_ne {x w : ℝ} (hw : 0 < w) (h : w ≤ 1/3) :
    pt x + pt (x + w) ≠ 0 := by
  intro eq
  have he := congrArg (fun p ↦ (turnChord x w p).re) eq
  change (turnChord x w (pt x + pt (x + w))).re = (turnChord x w 0).re at he
  rw [show turnChord x w (pt x + pt (x+w)) =
      turnChord x w (pt x) + turnChord x w (pt (x+w)) by simp [turnChord, mul_add],
    Complex.add_re, (turnChord_left x w).1, (turnChord_right x w).1] at he
  simp only [turnChord, mul_zero, Complex.zero_re] at he
  linarith [chord_cos_pos hw h]

private theorem force_sign {p q p' q' A B C X Y Z a b c : ℂ}
    (hAB : A ≠ B) (hZ : Z ≠ 0)
    (e₁ : p + A*q = X) (e₂ : p + B*q = Y) (e₃ : p + C*q = Z)
    (f₁ : p' + A*q' = a*X) (f₂ : p' + B*q' = b*Y) (f₃ : p' + C*q' = c*Z)
    (hab : a = b) : a = c := by
  have g₁ : a*p + A*(a*q) = a*X := by linear_combination a * e₁
  have g₂ : a*p + B*(a*q) = b*Y := by rw [← hab]; linear_combination a * e₂
  obtain ⟨hp, hq⟩ := chord_system_unique hAB f₁ f₂ g₁ g₂
  rw [hp, hq] at f₃
  apply mul_right_cancel₀ hZ
  linear_combination f₃ - a * e₃

private theorem signs_equal {p q p' q' A B C X Y Z : ℂ} {a b c : ℕ}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (e₁ : p + A*q = X) (e₂ : p + B*q = Y) (e₃ : p + C*q = Z)
    (f₁ : p' + A*q' = (-1)^a * X) (f₂ : p' + B*q' = (-1)^b * Y)
    (f₃ : p' + C*q' = (-1)^c * Z) :
    (-1 : ℂ)^a = (-1)^b ∧ (-1 : ℂ)^a = (-1)^c := by
  by_cases hab : (-1 : ℂ)^a = (-1)^b
  · exact ⟨hab, force_sign hAB hZ e₁ e₂ e₃ f₁ f₂ f₃ hab⟩
  exfalso
  apply hab
  by_cases hac : (-1 : ℂ)^a = (-1)^c
  · exact force_sign hAC hY e₁ e₃ e₂ f₁ f₃ f₂ hac
  have hbc : (-1 : ℂ)^b = (-1)^c := by
    have ha := neg_one_pow_eq_or ℂ a
    have hb := neg_one_pow_eq_or ℂ b
    have hc := neg_one_pow_eq_or ℂ c
    grind
  exact (force_sign hBC hX e₂ e₃ e₁ f₂ f₃ f₁ hbc).symm

private theorem odd_ratio {N m k l a b c : ℕ} (hN : 0 < N)
    (hm : N = m * a) (hk : N = k * b) (hl : N = l * c)
    (hmin : ∀ t, m ∣ t → k ∣ t → l ∣ t → N ∣ t)
    (hs : (-1 : ℂ)^a = (-1)^b ∧ (-1 : ℂ)^a = (-1)^c) :
    Odd a ∧ Odd b ∧ Odd c := by
  have he (j : ℕ) : (-1 : ℂ)^j = -1 ↔ Odd j :=
    neg_one_pow_eq_neg_one_iff_odd (by norm_num)
  have hab : Odd a ↔ Odd b := by rw [← he, ← he, hs.1]
  have hac : Odd a ↔ Odd c := by rw [← he, ← he, hs.2]
  suffices ha : Odd a from ⟨ha, hab.mp ha, hac.mp ha⟩
  by_contra hna
  have hd (x y : ℕ) (h : N = x*y) (hy : ¬ Odd y) : x ∣ N / 2 := by
    apply Nat.dvd_div_of_mul_dvd
    obtain ⟨z, hz⟩ := Nat.not_odd_iff_even.mp hy
    exact ⟨z, by rw [h, hz]; ring⟩
  have hb := hd k b hk (mt hab.mpr hna)
  have hc := hd l c hl (mt hac.mpr hna)
  have hdiv := hmin (N / 2) (hd m a hm hna) hb hc
  have hn : 0 < N / 2 := by
    have hn' : N ≠ 1 := by
      intro eq
      have hodd : Odd N := by rw [eq]; exact odd_one
      rw [hm, Nat.odd_mul] at hodd
      exact hna hodd.2
    omega
  exact (Nat.not_le_of_gt (Nat.div_lt_self hN (by decide : 1 < 2))) (Nat.le_of_dvd hn hdiv)

private theorem triple_odd {N m k l a b c : ℕ} (hN : 0 < N)
    (hm : 3 ≤ m) (hk : m < k) (hl : k < l)
    (ha : N = m * a) (hb : N = k * b) (hc : N = l * c)
    (hmin : ∀ t, m ∣ t → k ∣ t → l ∣ t → N ∣ t)
    {p : ℂ} (hp : p ∈ boundary (1/2) m) (hq : p ∈ boundary (1/2) k)
    (hr : p ∈ boundary (1/2) l) : Odd a ∧ Odd b ∧ Odd c := by
  by_cases hn : Odd N
  · exact ⟨(Nat.odd_mul.mp (ha ▸ hn : Odd (m*a))).2,
      (Nat.odd_mul.mp (hb ▸ hn : Odd (k*b))).2, (Nat.odd_mul.mp (hc ▸ hn : Odd (l*c))).2⟩
  have hcop : (N + 1).Coprime (2 * N) :=
    Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_add_one.mpr hn))
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left N))
  obtain ⟨σ, hσ⟩ := galois_power (2 * N) (N + 1) (by positivity) hcop
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  obtain ⟨u, hu⟩ := hr
  have hm' : 0 < m := by omega
  have hk' : 0 < k := by omega
  have hl' : 0 < l := by omega
  have hw : 1 / (m : ℝ) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hv : 1 / (k : ℝ) < 1 / (m : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hk)
  have ht : 1 / (l : ℝ) < 1 / (k : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hl)
  have ht' : 0 < 1 / (l : ℝ) := by positivity
  have hv' := ht'.trans ht
  apply odd_ratio hN ha hb hc hmin
  exact signs_equal (crossing_slopes_ne hv' hv hw hi hj)
    (crossing_slopes_ne ht' (ht.trans hv) hw hi hu)
    (crossing_slopes_ne ht' ht (hv.le.trans hw) hj hu)
    (endpoints_sum_ne (hv'.trans hv) hw) (endpoints_sum_ne hv' (hv.le.trans hw))
    (endpoints_sum_ne ht' (ht.le.trans (hv.le.trans hw)))
    (chord_relation hi) (chord_relation hj) (chord_relation hu)
    (sign_line hm' ha σ hσ hi) (sign_line hk' hb σ hσ hj) (sign_line hl' hc σ hσ hu)

private theorem start_mod {m : ℕ} (hm : 0 < m) (j : ℕ) :
    pt (start 0 m j) = pt (start 0 m (j % m)) := by
  have he : ((j % m : ℕ) : ℝ) + (m : ℝ) * ((j / m : ℕ) : ℝ) = j := by
    exact_mod_cast Nat.mod_add_div j m
  rw [← pt_add_int (start 0 m (j % m)) ((j / m : ℕ) : ℤ), Int.cast_natCast]
  congr 1
  unfold start
  field_simp
  linarith

private theorem rotate_boundary {m : ℕ} (hm : 0 < m)
    {t : ℝ} {u : ℕ} (hu : Odd u) (ht : 2 * (m : ℝ) * t = u)
    {p : ℂ} (hp : p ∈ boundary (1/2) m) : pt t * p ∈ boundary 0 m := by
  obtain ⟨j, rfl⟩ := hu
  push_cast at ht
  obtain ⟨i, hi⟩ := hp
  let v : ℕ := i.val + j + 1
  have he : pt t * pt (start (1/2) m i) = pt (start 0 m (v % m)) := by
    rw [← pt_add, ← start_mod hm]
    congr 1
    unfold start v
    push_cast
    field_simp
    linarith
  have he' : pt t * pt (start (1/2) m i + 1 / m) = pt (start 0 m (v % m) + 1 / m) := by
    rw [pt_add, ← mul_assoc, he, ← pt_add]
  refine ⟨⟨v % m, Nat.mod_lt _ hm⟩, ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hi
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [mul_add, mul_smul_comm, mul_smul_comm, he, he']

/-- Clearing proper triple crossings in the vertex-aligned case suffices for the
midpoint-aligned case. -/
theorem clear_midpoint (hc : Clear 0) : Clear (1/2) := by
  intro m k l hm hk hl p hp hq hr
  let N := (m.lcm k).lcm l
  have hm' : 0 < m := by omega
  have hk' : 0 < k := by omega
  have hl' : 0 < l := by omega
  have hN : 0 < N := Nat.lcm_pos (Nat.lcm_pos hm' hk') hl'
  have hmin : ∀ t, m ∣ t → k ∣ t → l ∣ t → N ∣ t := fun _ hu hv hw ↦
    Nat.lcm_dvd (Nat.lcm_dvd hu hv) hw
  obtain ⟨a, ha⟩ : m ∣ N := dvd_trans (Nat.dvd_lcm_left m k) (Nat.dvd_lcm_left _ l)
  obtain ⟨b, hb⟩ : k ∣ N := dvd_trans (Nat.dvd_lcm_right m k) (Nat.dvd_lcm_left _ l)
  obtain ⟨c, hc'⟩ : l ∣ N := Nat.dvd_lcm_right _ l
  obtain ⟨oa, ob, oc⟩ := triple_odd hN hm hk hl ha hb hc' hmin hp hq hr
  let t : ℝ := (a : ℝ) * b * c / (2 * N)
  have ha' : (N : ℝ) = m * (a : ℝ) := by exact_mod_cast ha
  have hb' : (N : ℝ) = k * (b : ℝ) := by exact_mod_cast hb
  have hc'' : (N : ℝ) = l * (c : ℝ) := by exact_mod_cast hc'
  have h₁ : 2 * (m : ℝ) * t = ↑(b*c) := by
    unfold t
    push_cast
    field_simp
    rw [ha']
    ring
  have h₂ : 2 * (k : ℝ) * t = ↑(a*c) := by
    unfold t
    push_cast
    field_simp
    rw [hb']
    ring
  have h₃ : 2 * (l : ℝ) * t = ↑(a*b) := by
    unfold t
    push_cast
    field_simp
    rw [hc'']
    ring
  exact hc m k l hm hk hl (pt t * p) (rotate_boundary hm' (ob.mul oc) h₁ hp)
    (rotate_boundary hk' (oa.mul oc) h₂ hq) (rotate_boundary hl' (oa.mul ob) h₃ hr)

end Polygons
