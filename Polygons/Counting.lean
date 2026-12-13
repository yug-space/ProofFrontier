import Polygons.Chords

/-! # Counting crossings of a fixed pair of polygons

Each open arc of the larger polygon contains at most one endpoint of a fixed side
of the smaller polygon. Summing first over open arcs counts each endpoint that is
not a shared vertex. Summing over the smaller polygon then counts each such vertex twice.
-/

noncomputable section
namespace Polygons
open Finset
open scoped Classical

private def aligned (s : ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∃ z : ℤ, (k : ℝ) * t - s = z

private theorem arc_slot {s t : ℝ} {k : ℕ} (hk : 0 < k) (j : Fin k) :
    inside (start s k j) (1 / (k : ℝ)) t ↔
      ¬ aligned s k t ∧ (j.val : ℤ) = ⌊(k : ℝ) * t - s⌋ % (k : ℤ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold inside start
  rw [show ((j.val : ℝ) + s) / k + 1 / k = (j.val + s + 1) / k by ring]
  simp only [div_lt_iff₀ hk', lt_div_iff₀ hk']
  constructor
  · rintro ⟨z, h₁, h₂⟩
    have h₃ : (((j.val : ℤ) - z * (k : ℤ) : ℤ) : ℝ) < (k : ℝ) * t - s := by
      push_cast
      linarith
    have hf : ⌊(k : ℝ) * t - s⌋ = (j.val : ℤ) - z * (k : ℤ) := by
      apply Int.floor_eq_iff.mpr
      refine ⟨h₃.le, ?_⟩
      push_cast
      linarith
    constructor
    · rintro ⟨u, hu⟩
      rw [hu, Int.floor_intCast] at hf
      rw [hu, hf] at h₃
      exact lt_irrefl _ h₃
    · rw [hf, Int.sub_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · rintro ⟨hn, hj⟩
    let a : ℤ := ⌊(k : ℝ) * t - s⌋
    have ha : (a : ℝ) < k * t - s :=
      lt_of_le_of_ne (Int.floor_le _) fun h ↦ hn ⟨a, h.symm⟩
    have hb : (k : ℝ) * t - s < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have he : (j.val : ℤ) + k * (a / k) = a := by
      rw [hj]
      exact Int.emod_add_mul_ediv a k
    have he' : (j.val : ℝ) + k * ((a / k : ℤ) : ℝ) = a := by exact_mod_cast he
    refine ⟨-(a / k), ?_, ?_⟩ <;> push_cast <;> linarith

private theorem arc_unique {s t : ℝ} {k : ℕ} (hk : 0 < k) {i j : Fin k}
    (hi : inside (start s k i) (1 / (k : ℝ)) t)
    (hj : inside (start s k j) (1 / (k : ℝ)) t) : i = j := by
  have h := ((arc_slot hk i).mp hi).2.trans ((arc_slot hk j).mp hj).2.symm
  exact Fin.ext (by exact_mod_cast h)

private theorem arc_sum (s : ℝ) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    (∑ j : Fin k, if inside (start s k j) (1 / (k : ℝ)) t then 1 else 0 : ℕ) =
      if aligned s k t then 0 else 1 := by
  by_cases h : aligned s k t
  · simp only [arc_slot hk, h, not_true_eq_false, false_and, if_false, if_true, sum_const_zero]
  let a : ℤ := ⌊(k : ℝ) * t - s⌋ % (k : ℤ)
  have ha : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have hb : a < k := Int.emod_lt_of_pos _ (by omega)
  let i : Fin k := ⟨a.toNat, by omega⟩
  have hi : inside (start s k i) (1 / (k : ℝ)) t :=
    (arc_slot hk i).mpr ⟨h, Int.toNat_of_nonneg ha⟩
  have he : ∀ j : Fin k, inside (start s k j) (1 / (k : ℝ)) t ↔ i = j := by
    intro j
    exact ⟨arc_unique hk hi, fun e ↦ e ▸ hi⟩
  simp only [he, if_neg h]
  simp

private theorem reduce_aligned {s : ℝ} (hs : 0 ≤ s) {a b d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hab : a < b) (i : ℕ) :
    aligned s (b * d) (start s (a * d) i) ↔
      ∃ z : ℕ, (b : ℝ) * (i + s) = a * (z + s) := by
  have h : ∀ u : ℝ, (↑(b * d) : ℝ) * start s (a * d) i - s = u ↔
      (b : ℝ) * (i + s) = a * (u + s) := by
    intro u
    unfold start
    push_cast
    rw [sub_eq_iff_eq_add]
    field_simp
  constructor
  · rintro ⟨z, hz⟩
    have he := (h z).mp hz
    have hn : 0 ≤ (z : ℝ) := by
      have hk : (a : ℝ) < b := by exact_mod_cast hab
      have hm : 0 < (a : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hk.le hs, mul_nonneg
        (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) i)]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hn : 0 ≤ z)
    exact ⟨n, by simpa using he⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (h _).mpr (by simpa using hn)⟩

private theorem zero_aligned {a b d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hab : a < b) (hc : a.Coprime b) (i : ℕ) :
    aligned 0 (b * d) (start 0 (a * d) i) ↔ ∃ j : ℕ, i = a * j + 0 := by
  rw [reduce_aligned le_rfl ha hd hab]
  simp only [add_zero]
  constructor
  · rintro ⟨z, hz⟩
    have he : b * i = a * z := by exact_mod_cast hz
    exact hc.dvd_of_dvd_mul_left ⟨z, he⟩
  · rintro ⟨j, rfl⟩
    exact ⟨b * j, by push_cast; ring⟩

private theorem half_aligned {a b d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hab : a < b) (hc : a.Coprime b) (i : ℕ) :
    aligned (1/2) (b * d) (start (1/2) (a * d) i) ↔
      (Odd a ∧ Odd b) ∧ ∃ j : ℕ, i = a * j + a / 2 := by
  rw [reduce_aligned (by norm_num : (0:ℝ) ≤ 1/2) ha hd hab]
  constructor
  · rintro ⟨z, hz⟩
    have he : b * (2 * i + 1) = a * (2 * z + 1) := by
      exact_mod_cast (show (b : ℝ) * (2 * i + 1) = a * (2 * z + 1) by linarith)
    obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_left (show a ∣ b * (2 * i + 1) from ⟨_, he⟩)
    obtain ⟨v, hv⟩ := hc.symm.dvd_of_dvd_mul_left
      (show b ∣ a * (2 * z + 1) from ⟨_, he.symm⟩)
    have hau := Nat.odd_mul.mp
      (show Odd (a * u) from hu ▸ (show Odd (2 * i + 1) from ⟨i, rfl⟩))
    have hbv := Nat.odd_mul.mp
      (show Odd (b * v) from hv ▸ (show Odd (2 * z + 1) from ⟨z, rfl⟩))
    refine ⟨⟨hau.1, hbv.1⟩, ?_⟩
    obtain ⟨j, rfl⟩ := hau.2
    refine ⟨j, ?_⟩
    rw [mul_add, mul_one, ← mul_assoc, mul_comm a 2, mul_assoc] at hu
    omega
  · rintro ⟨⟨ha', hb'⟩, j, rfl⟩
    obtain ⟨u, rfl⟩ := ha'
    obtain ⟨v, rfl⟩ := hb'
    refine ⟨(2 * v + 1) * j + v, ?_⟩
    rw [show (2 * u + 1) / 2 = u by omega]
    push_cast
    ring

private theorem progression_count {a d r : ℕ} (hr : r < a) :
    #{i : Fin (a * d) | ∃ j : ℕ, i.val = a * j + r} = d := by
  have ha : 0 < a := by omega
  let f : Fin d → Fin (a * d) := fun j ↦ ⟨a * j.val + r, by
    calc a * j.val + r < a * (j.val + 1) := by rw [mul_add, mul_one]; omega
         _ ≤ a * d := Nat.mul_le_mul_left _ j.isLt⟩
  have he : #(univ : Finset (Fin d)) =
      #{i : Fin (a * d) | ∃ j : ℕ, i.val = a * j + r} := by
    apply Finset.card_bij (fun j _ ↦ f j)
    · exact fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.val, rfl⟩
    · intro i _ j _ h
      have h' : a * i.val + r = a * j.val + r := congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h'))
    · intro i hi
      obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
      have hj' : j < d := Nat.lt_of_mul_lt_mul_left
        (show a * j < a * d by have := i.isLt; omega)
      exact ⟨⟨j, hj'⟩, mem_univ _, Fin.ext hj.symm⟩
  simpa using he.symm

private theorem same_two {a b d : ℕ} (ha : 0 < a) (hd : 0 < d) (hab : a < b)
    (hc : a.Coprime b) :
    (a*d).factorization 2 = (b*d).factorization 2 ↔ Odd a ∧ Odd b := by
  rw [Nat.factorization_mul ha.ne' hd.ne',
    Nat.factorization_mul (show 0 < b by omega).ne' hd.ne',
    Finsupp.add_apply, Finsupp.add_apply, add_right_cancel_iff]
  constructor
  · intro he
    have hdvd : ¬(2 ∣ a ∧ 2 ∣ b) := by
      rintro ⟨h₁, h₂⟩
      have := Nat.dvd_gcd h₁ h₂
      rw [hc.gcd_eq_one] at this
      omega
    have hn : ¬2 ∣ a := by
      intro ha'
      have hb' : ¬2 ∣ b := fun h ↦ hdvd ⟨ha', h⟩
      have ht := Nat.prime_two.factorization_pos_of_dvd ha.ne' ha'
      rw [he, Nat.factorization_eq_zero_of_not_dvd hb'] at ht
      omega
    have hm : ¬2 ∣ b := by
      intro hb'
      have ht := Nat.prime_two.factorization_pos_of_dvd (by omega : b ≠ 0) hb'
      rw [← he, Nat.factorization_eq_zero_of_not_dvd hn] at ht
      omega
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  · rintro ⟨h₁, h₂⟩
    rw [Nat.factorization_eq_zero_of_not_dvd h₁.not_two_dvd_nat,
        Nat.factorization_eq_zero_of_not_dvd h₂.not_two_dvd_nat]

private theorem aligned_count_reduced {s : ℝ} (hs : s = 0 ∨ s = 1/2) {a b d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hab : a < b) (hc : a.Coprime b) :
    #{i : Fin (a * d) | aligned s (b * d) (start s (a * d) i)} =
      shared s (a * d) (b * d) := by
  unfold shared
  rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
  rcases hs with rfl | rfl
  · simp only [zero_aligned ha hd hab hc, true_or, if_true]
    exact progression_count ha
  · simp only [same_two ha hd hab hc]
    by_cases h : Odd a ∧ Odd b
    · simp only [half_aligned ha hd hab hc, h, true_and, or_true, if_true]
      exact progression_count (show a / 2 < a by omega)
    · have hn : (1/2 : ℝ) ≠ 0 := by norm_num
      simp only [half_aligned ha hd hab hc, h, false_and, hn, or_self, if_false]
      simp

private theorem aligned_count {s : ℝ} (hs : s = 0 ∨ s = 1/2) {m k : ℕ}
    (hm : 0 < m) (hk : m < k) :
    #{i : Fin m | aligned s k (start s m i)} = shared s m k := by
  let d := m.gcd k
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hm' : m / d * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
  have hk' : k / d * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_right m k)
  have ha : 0 < m / d := by
    by_contra! h
    have : m / d = 0 := Nat.eq_zero_of_le_zero h
    rw [this, zero_mul] at hm'
    omega
  have hab : m / d < k / d := Nat.lt_of_mul_lt_mul_right (by rw [hm', hk']; exact hk)
  have hc : (m / d).Coprime (k / d) := Nat.coprime_div_gcd_div_gcd hd
  have H := aligned_count_reduced hs ha hd hab hc
  rw [hm', hk'] at H
  exact H

private theorem aligned_periodic (s : ℝ) (k : ℕ) (t : ℝ) :
    aligned s k (t + 1) ↔ aligned s k t := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z - k, by push_cast; linarith⟩
  · rintro ⟨z, hz⟩
    exact ⟨z + k, by push_cast; linarith⟩

private theorem aligned_next (s : ℝ) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (k : ℕ) (i : Fin m) :
    aligned s k (start s m i + 1 / (m : ℝ)) ↔ aligned s k (start s m (i + 1 : Fin m)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    unfold start
    push_cast
    ring_nf
  · have he : i.val + 1 = m := by omega
    rw [he, Nat.mod_self, ← aligned_periodic s k (start s m 0)]
    have he' : (i.val : ℝ) + 1 = m := by exact_mod_cast he
    have ht : start s m i + 1 / (m : ℝ) = start s m 0 + 1 := by
      unfold start
      push_cast
      field_simp
      linarith
    rw [ht]

private theorem endpoint_sum {s : ℝ} (hs : s = 0 ∨ s = 1/2) {m k : ℕ}
    (hm : 3 ≤ m) (hk : m < k) :
    (∑ i : Fin m, ((if aligned s k (start s m i) then 0 else 1) +
      (if aligned s k (start s m i + 1 / (m : ℝ)) then 0 else 1)) : ℕ) =
      2 * (m - shared s m k) := by
  have hpos : 0 < m := by omega
  let _ : NeZero m := ⟨hpos.ne'⟩
  have hi : (∑ i : Fin m, if aligned s k (start s m i) then 0 else 1 : ℕ) =
      m - shared s m k := by
    have he := Finset.card_filter_add_card_filter_not
      (s := univ) (fun i : Fin m ↦ aligned s k (start s m i))
    rw [aligned_count hs hpos hk, card_univ, Fintype.card_fin] at he
    rw [← Nat.eq_sub_of_add_eq' he, Finset.card_filter]
    simp only [ite_not]
  rw [sum_add_distrib, hi, two_mul]
  congr 1
  refine Eq.trans ?_ hi
  apply Fintype.sum_equiv (Equiv.addRight (1 : Fin m))
  intro i
  change (if _ then _ else _) = (if aligned s k (start s m (i + 1 : Fin m)) then _ else _)
  simp only [aligned_next s hm k i]

private theorem edge_pair_card {x w y v : ℝ} (hv : 0 < v) (hw : v < w) (h : w ≤ 1/3) :
    (edge x w ∩ edge y v).ncard =
      (if inside y v x then 1 else 0) + (if inside y v (x + w) then 1 else 0) := by
  have hsub := crossing_unique (x := x) (y := y) hv hw h
  let _ := hsub.finite.to_subtype
  have hle := Set.ncard_le_one_iff_subsingleton.mpr hsub
  have hpos := (Set.ncard_pos hsub.finite).trans (crossing_iff hv hw h)
  have hxor := crossing_xor (x := x) (y := y) hv hw h
  by_cases h₁ : inside y v x
  · have h₂ : ¬ inside y v (x + w) := fun h₂ ↦ hxor ⟨h₁, h₂⟩
    rw [if_pos h₁, if_neg h₂, add_zero]
    exact le_antisymm hle (hpos.mpr (.inl h₁))
  rw [if_neg h₁, zero_add]
  by_cases h₂ : inside y v (x + w)
  · rw [if_pos h₂]
    exact le_antisymm hle (hpos.mpr (.inr h₂))
  rw [if_neg h₂]
  exact Nat.eq_zero_of_not_pos (fun hp ↦ (hpos.mp hp).elim h₁ h₂)

/-- Each small-polygon vertex not shared with the larger polygon contributes two crossings. -/
theorem pair_count {s : ℝ} (hs : s = 0 ∨ s = 1/2) {m k : ℕ} (hm : 3 ≤ m)
    (hk : m < k) :
    (boundary s m ∩ boundary s k).Finite ∧
      (boundary s m ∩ boundary s k).ncard = 2 * (m - shared s m k) := by
  have hmp : 0 < m := by omega
  have hkp : 0 < k := by omega
  have hv : 0 < 1 / (k : ℝ) := by positivity
  have hw : 1 / (k : ℝ) < 1 / (m : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hk)
  have h : 1 / (m : ℝ) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  let e : Fin m × Fin k → Set ℂ := fun ij ↦
    edge (start s m ij.1) (1 / (m : ℝ)) ∩ edge (start s k ij.2) (1 / (k : ℝ))
  have he : boundary s m ∩ boundary s k = ⋃ ij, e ij := by
    ext p
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact Set.mem_iUnion.mpr ⟨(i, j), hi, hj⟩
    · intro hp
      obtain ⟨⟨i, j⟩, hi, hj⟩ := Set.mem_iUnion.mp hp
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hf : ∀ ij, (e ij).Finite := fun ij ↦
    (crossing_unique (x := start s m ij.1) (y := start s k ij.2) hv hw h).finite
  have hd : Pairwise (Function.onFun Disjoint e) := by
    intro ij ij' hne
    apply Set.disjoint_left.mpr
    rintro p ⟨hi, hj⟩ ⟨hi', hj'⟩
    apply hne
    exact Prod.ext (arc_unique hmp (edge_inside (hv.trans hw) h hi)
      (edge_inside (hv.trans hw) h hi')) (arc_unique hkp
      (edge_inside hv (hw.le.trans h) hj) (edge_inside hv (hw.le.trans h) hj'))
  rw [he]
  refine ⟨Set.finite_iUnion hf, ?_⟩
  rw [Set.ncard_iUnion_of_finite hf hd, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Eq.trans ?_ (endpoint_sum hs hm hk)
  apply sum_congr rfl
  intro i _
  simp only [e, edge_pair_card hv hw h, sum_add_distrib, arc_sum s hkp]

end Polygons
