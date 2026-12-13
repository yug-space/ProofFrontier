import Polygons.Beta

/-! # The omitted frequency in the six-term root-of-unity argument -/

noncomputable section
namespace Polygons

open Finset

/-- Two singleton residues with distinct labels give a primitive quotient. -/
private theorem twist_pair {p : ℕ} [Fact (Nat.Prime p)] {e : ℂ} (he : IsPrimitiveRoot e p)
    {a b : ZMod p} (h : a ≠ b) (K : ℂ) :
    ∃ w : ℂ, IsPrimitiveRoot w p ∧ K * e ^ a.val = K * e ^ b.val * w := by
  refine ⟨e ^ (a - b).val, he.pow_of_coprime _ ?_, ?_⟩
  · have h₀ := (ZMod.val_ne_zero (a - b)).mpr (sub_ne_zero.mpr h)
    have pp : Nat.Prime p := Fact.out
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    exact fun hd ↦ (ZMod.val_lt (a - b)).not_ge (Nat.le_of_dvd (by omega) hd)
  · have h₁ : b + (a - b) = a := by abel
    have h₂ := ZMod.val_add b (a - b)
    rw [h₁] at h₂
    rw [mul_assoc, ← pow_add, h₂]
    simpa only [← he.eq_orderOf] using
      (congrArg (fun v : ℂ ↦ K * v) (pow_mod_orderOf e (b.val + (a - b).val)))

private theorem twist_count {p : ℕ} [Fact (Nat.Prime p)] (hp : 7 ≤ p)
    (n : ZMod p → ℕ) (pos : ∀ a, 1 ≤ n a) (total : ∑ a, n a = 12)
    (zero : 4 ≤ n 0) (a : ZMod p) :
    p = 7 ∧ ∃ b : ZMod p, b ≠ a ∧ b ≠ -a ∧ n b = 1 := by
  constructor
  · have hle : (∑ b : ZMod p, (1 + if b = 0 then 3 else 0 : ℕ)) ≤ ∑ b, n b := by
      apply sum_le_sum
      intro b _
      by_cases hb : b = 0
      · simpa [hb] using zero
      · simpa [hb] using pos b
    simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one,
      sum_ite_eq', mem_univ, if_true, total] at hle
    have pp : Nat.Prime p := Fact.out
    have he : p = 7 ∨ p = 8 ∨ p = 9 := by omega
    rcases he with h | h | h
    · exact h
    · rw [h] at pp
      norm_num at pp
    · rw [h] at pp
      norm_num at pp
  · by_contra! hn
    have hle : (∑ b : ZMod p, (2 + if b = 0 then 2 else 0 : ℕ)) ≤
        ∑ b, (n b + (if b = a then 1 else 0) + if b = -a then 1 else 0) := by
      apply sum_le_sum
      intro b _
      by_cases hb : b = 0
      · simp only [hb, if_true]
        omega
      · have h := pos b
        simp only [hb, if_false, add_zero]
        by_cases h₁ : b = a
        · rw [if_pos h₁]
          omega
        by_cases h₂ : b = -a
        · rw [if_pos h₂]
          omega
        have := hn b h₁ h₂
        omega
    simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul,
      sum_ite_eq', mem_univ, if_true, total] at hle
    omega

/-- The twisted Fourier identity is impossible when a single term has too small
an imaginary part to account for the zero residue. -/
theorem six_twist {p : ℕ} [Fact (Nat.Prime p)] (hp : 7 ≤ p) (z : Fin 6 → ℂ)
    (r : Fin 6 → ZMod p) (gone : ∏ i, z i = 1) (rsum : ∑ i, r i = 0)
    (un : ∀ i, ‖z i‖ = 1) (pos : ∀ i, 1 / 2 < (z i).re)
    (small : ∀ i, |(z i).im| < 1 / 2)
    (close : p = 7 → ∀ i j, ∀ w : ℂ, IsPrimitiveRoot w p → z i ≠ z j * w)
    (sep : ∀ i j, i ≠ j → z i * z j ≠ 1) (non : ∃ i, r i ≠ 0)
    (e : ℂ) (he : IsPrimitiveRoot e p) (K : ℂ)
    (ht : ∀ a, (∑ i ∈ univ.filter (fun i ↦ r i = a), z i) -
      (∑ i ∈ univ.filter (fun i ↦ r i = -a), (z i)⁻¹) = K * e ^ a.val) : False := by
  by_cases hK : K = 0
  · apply six_zero (by omega : 3 ≤ p) z r gone rsum un pos sep non
    intro a
    exact sub_eq_zero.mp (by simpa [hK] using ht a)
  let s (a : ZMod p) := univ.filter (fun i ↦ r i = a)
  let n (a : ZMod p) := (s a).card + (s (-a)).card
  have sumc : ∑ a, (s a).card = 6 := by
    simp only [s, card_filter]
    rw [sum_comm]
    simp
  have total : ∑ a, n a = 12 := by
    have hneg : (∑ a, (s (-a)).card) = ∑ a, (s a).card := by
      exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun a ↦ (s a).card)
    simp only [n, sum_add_distrib, hneg, sumc]
  have allpos (a : ZMod p) : 1 ≤ n a := by
    have he₀ : e ≠ 0 := he.ne_zero (by omega)
    by_contra! hn
    change (s a).card + (s (-a)).card < 1 at hn
    have ha : s a = ∅ := card_eq_zero.mp (by omega)
    have hb : s (-a) = ∅ := card_eq_zero.mp (by omega)
    have h := ht a
    change (∑ i ∈ s a, z i) - (∑ i ∈ s (-a), (z i)⁻¹) = _ at h
    simp [ha, hb, hK, he₀] at h
  have hs : ∃ a, n a = 1 := by
    by_contra! hn
    have h : (∑ _a : ZMod p, (2 : ℕ)) ≤ ∑ a, n a := by
      apply sum_le_sum
      intro a _
      have := allpos a
      have := hn a
      omega
    simp only [sum_const, card_univ, ZMod.card, smul_eq_mul, total] at h
    omega
  have single (a : ZMod p) (ha : n a = 1) :
      ∃ b : ZMod p, (b = a ∨ b = -a) ∧ ∃ i : Fin 6, z i = K * e ^ b.val := by
    have aux (b : ZMod p) (hb : (s b).card = 1) (hc : (s (-b)).card = 0) :
        ∃ i : Fin 6, z i = K * e ^ b.val := by
      obtain ⟨i, hi⟩ := card_eq_one.mp hb
      refine ⟨i, ?_⟩
      have h := ht b
      change (∑ i ∈ s b, z i) - (∑ i ∈ s (-b), (z i)⁻¹) = _ at h
      simpa [hi, card_eq_zero.mp hc] using h
    change (s a).card + (s (-a)).card = 1 at ha
    by_cases h : (s a).card = 1
    · exact ⟨a, Or.inl rfl, aux a h (by omega)⟩
    · exact ⟨-a, Or.inr rfl, aux (-a) (by omega) (by rw [neg_neg]; omega)⟩
  obtain ⟨a, ha⟩ := hs
  obtain ⟨a', ha', i, hi⟩ := single a ha
  have kn : ‖K‖ = 1 := by
    have h := un i
    rw [hi, norm_mul, norm_pow, he.norm'_eq_one (by omega), one_pow, mul_one] at h
    exact h
  have zero : 4 ≤ n 0 := by
    have h₀ := allpos 0
    simp only [n, neg_zero] at h₀ ⊢
    by_contra! hn
    obtain ⟨j, hj⟩ := card_eq_one.mp (show (s 0).card = 1 by omega)
    have h := ht 0
    change (∑ i ∈ s 0, z i) - (∑ i ∈ s (-0), (z i)⁻¹) = _ at h
    simp only [neg_zero, hj, sum_singleton, ZMod.val_zero, pow_zero, mul_one] at h
    rw [← h, Complex.inv_eq_conj (un j), Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at kn
    linarith [small j]
  obtain ⟨hp₇, b, hb, hb', hn⟩ := twist_count hp n allpos total zero a
  obtain ⟨b', hbb, j, hj⟩ := single b hn
  have hne : a' ≠ b' := by grind
  obtain ⟨w, hw, h⟩ := twist_pair he hne K
  exact close hp₇ i j w hw (by rw [hi, hj]; exact h)

end Polygons
