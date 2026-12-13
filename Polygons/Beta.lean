import Mathlib

/-! # Six unit terms whose sums vanish in every residue class -/

noncomputable section
namespace Polygons

open Finset

private theorem betaCard {z : Fin 6 → ℂ} (un : ∀ i, ‖z i‖ = 1)
    (pos : ∀ i, 1 / 2 < (z i).re) (s t : Finset (Fin 6)) (ne : s.Nonempty)
    (he : ∑ i ∈ s, z i = ∑ i ∈ t, (z i)⁻¹) : s.card < 2 * t.card := by
  have h := congrArg Complex.re he
  rw [Complex.re_sum, Complex.re_sum] at h
  have h₁ := sum_lt_sum_of_nonempty (f := fun _ ↦ (1 / 2 : ℝ))
    (g := fun i ↦ (z i).re) ne (fun i _ ↦ pos i)
  have h₂ : (∑ i ∈ t, ((z i)⁻¹).re) ≤ ∑ _i ∈ t, (1 : ℝ) := by
    apply sum_le_sum
    intro i _
    simpa [un i] using Complex.re_le_norm ((z i)⁻¹)
  rw [h] at h₁
  have h₃ := h₁.trans_le h₂
  simp only [sum_const, nsmul_eq_mul, mul_one] at h₃
  have : (s.card : ℝ) < 2 * t.card := by linarith
  exact_mod_cast this

private theorem betaTriple {x y z a b c : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hs : x + y + z = a + b + c) (hp : x * y * z = a * b * c) :
    x = a ∨ x = b ∨ x = c := by
  have hpair (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      u * v + u * w + v * w = u * v * w * (starRingEnd ℂ) (u + v + w) := by
    have une : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    have vne : v ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    have wne : w ≠ 0 := norm_ne_zero_iff.mp (hw.symm ▸ one_ne_zero)
    rw [map_add, map_add, ← Complex.inv_eq_conj hu, ← Complex.inv_eq_conj hv,
      ← Complex.inv_eq_conj hw]
    field_simp
    ring
  have hs₂ : x * y + x * z + y * z = a * b + a * c + b * c := by
    rw [hpair _ _ _ hx hy hz, hpair _ _ _ ha hb hc, hp, hs]
  have h : (x - a) * (x - b) * (x - c) = 0 := by
    linear_combination x ^ 2 * hs - x * hs₂ + hp
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using h

private theorem betaNoPair {z : Fin 6 → ℂ} (un : ∀ i, ‖z i‖ = 1)
    (pos : ∀ i, 1 / 2 < (z i).re) (sep : ∀ i j, i ≠ j → z i * z j ≠ 1)
    (s : Finset (Fin 6)) (hc : s.card = 2)
    (he : ∑ i ∈ s, z i = ∑ i ∈ s, (z i)⁻¹) : False := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hc
  simp [hij] at he
  have hi : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [un])
  have hj : z j ≠ 0 := norm_ne_zero_iff.mp (by simp [un])
  have hne : z i + z j ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, Complex.zero_re] at h'
    linarith [pos i, pos j]
  apply sep i j hij
  apply mul_left_cancel₀ hne
  calc
    (z i + z j) * (z i * z j) = ((z i)⁻¹ + (z j)⁻¹) * (z i * z j) := by rw [he]
    _ = (z i + z j) * 1 := by field_simp; ring

private theorem betaNoTriples {z : Fin 6 → ℂ} (un : ∀ i, ‖z i‖ = 1)
    (sep : ∀ i j, i ≠ j → z i * z j ≠ 1) (s t : Finset (Fin 6)) (dis : Disjoint s t)
    (cs : s.card = 3) (ct : t.card = 3) (he : ∑ i ∈ s, z i = ∑ i ∈ t, (z i)⁻¹)
    (hp : (∏ i ∈ s, z i) * (∏ i ∈ t, z i) = 1) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp cs
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := card_eq_three.mp ct
  simp [hab, hac, hbc, hxy, hxw, hyw, ← add_assoc, ← mul_assoc] at he hp
  have hp' : z a * z b * z c = (z x)⁻¹ * (z y)⁻¹ * (z w)⁻¹ := by
    rw [← mul_inv, ← mul_inv]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hp)
  have h : ∀ i ∈ ({x, y, w} : Finset (Fin 6)), z a ≠ (z i)⁻¹ := by
    intro i hi e
    have hai : a ≠ i := fun f ↦ disjoint_left.mp dis (by simp [← f]) hi
    apply sep _ _ hai
    rw [e, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp [un]))]
  have h' := betaTriple (un a) (un b) (un c)
    (show ‖(z x)⁻¹‖ = 1 by simp [un]) (show ‖(z y)⁻¹‖ = 1 by simp [un])
    (show ‖(z w)⁻¹‖ = 1 by simp [un]) he hp'
  rcases h' with h' | h' | h'
  · exact h x (by simp) h'
  · exact h y (by simp) h'
  · exact h w (by simp) h'


/-- A nonzero pair of residue classes uses at least four indices. The residue sum then
forces the counts on the two sides to agree. The product hypothesis rules out the last
case of a partition into two triples of unit complex numbers. -/
theorem six_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 3 ≤ p) (z : Fin 6 → ℂ)
    (r : Fin 6 → ZMod p) (gone : ∏ i, z i = 1) (rsum : ∑ i, r i = 0)
    (un : ∀ i, ‖z i‖ = 1) (pos : ∀ i, 1 / 2 < (z i).re)
    (sep : ∀ i j, i ≠ j → z i * z j ≠ 1) (non : ∃ i, r i ≠ 0)
    (hzero : ∀ a, (∑ i ∈ univ.filter (fun i ↦ r i = a), z i) =
      ∑ i ∈ univ.filter (fun i ↦ r i = -a), (z i)⁻¹) : False := by
  let s (a : ZMod p) := univ.filter (fun i ↦ r i = a)
  have mem (i : Fin 6) (a : ZMod p) : i ∈ s a ↔ r i = a := by simp [s]
  have two : (2 : ZMod p) ≠ 0 := by
    have h : (↑(2 : ℕ) : ZMod p) ≠ 0 := by
      intro e
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp e)
      omega
    simpa using h
  have dis (a : ZMod p) (ha : a ≠ 0) : Disjoint (s a) (s (-a)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h : a = -a := ((mem i a).mp hi).symm.trans ((mem i (-a)).mp hj)
    apply mul_ne_zero two ha
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  have bounds (a : ZMod p) (hh : a ≠ 0) (h : (s a).Nonempty) :
      2 ≤ (s a).card ∧ 2 ≤ (s (-a)).card ∧
      (s a).card < 2 * (s (-a)).card ∧ (s (-a)).card < 2 * (s a).card := by
    have h₁ := betaCard un pos (s a) (s (-a)) h (hzero a)
    have h₂ : (s (-a)).Nonempty := card_pos.mp (by omega)
    have h₃ := betaCard un pos (s (-a)) (s a) h₂ (by simpa [s] using hzero (-a))
    by_cases ha : (s a).card = 1
    · have hb : (s (-a)).card = 1 := by omega
      obtain ⟨i, hi⟩ := card_eq_one.mp ha
      obtain ⟨j, hj⟩ := card_eq_one.mp hb
      have hv : (∑ i ∈ s a, z i) = ∑ i ∈ s (-a), (z i)⁻¹ := hzero a
      rw [hi, hj, sum_singleton, sum_singleton] at hv
      by_cases hij : i = j
      · have e := (mem i a).mp (hi.symm ▸ mem_singleton_self i)
        have e' := (mem i (-a)).mp (by rw [hj, hij]; simp)
        have h0 := eq_neg_iff_add_eq_zero.mp (e.symm.trans e')
        rw [← two_mul] at h0
        have a0 := (mul_eq_zero.mp h0).resolve_left two
        exact False.elim (hh a0)
      · exact False.elim (sep i j hij (by
          rw [hv, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp [un]))]))
    have h₄ := card_pos.mpr h
    omega
  obtain ⟨i, hi⟩ := non
  let a := r i
  have ha : a ≠ 0 := hi
  have h := bounds a ha ⟨i, (mem i a).mpr rfl⟩
  have hst := dis a ha
  have sumcard := card_union_of_disjoint hst
  have total := card_le_univ (s a ∪ s (-a))
  rw [Fintype.card_fin] at total
  have rest : (s a ∪ s (-a))ᶜ = s 0 := by
    ext j
    rw [mem_compl, mem_union, mem, mem, mem]
    constructor
    · intro hm
      by_contra hj
      obtain ⟨h₁, h₂, _⟩ := bounds (r j) hj ⟨j, (mem j _).mpr rfl⟩
      have hdis : Disjoint (s a ∪ s (-a)) (s (r j) ∪ s (-r j)) := by
        apply disjoint_left.mpr
        intro l hl hlj
        rw [mem_union, mem, mem] at hl hlj
        rcases hl with hl | hl <;> rcases hlj with hlj | hlj <;>
          apply hm <;> grind
      have ht := card_le_univ ((s a ∪ s (-a)) ∪ (s (r j) ∪ s (-r j)))
      rw [card_union_of_disjoint hdis, card_union_of_disjoint (dis _ hj),
        Fintype.card_fin] at ht
      omega
    · intro hj
      simp [hj, ha, Ne.symm ha]
  have count : (s a).card = (s (-a)).card := by
    have sumr (b : ZMod p) : ∑ j ∈ s b, r j = (s b).card • b := by
      rw [← sum_const]
      exact sum_congr rfl (fun j hj ↦ (mem j b).mp hj)
    have e := sum_compl_add_sum (s a ∪ s (-a)) r
    rw [rsum, rest, sum_union hst, sumr, sumr, sumr, smul_zero, zero_add] at e
    by_contra hn
    have cases : ((s a).card = 2 ∧ (s (-a)).card = 3) ∨
        ((s a).card = 3 ∧ (s (-a)).card = 2) := by omega
    rcases cases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at e
      apply ha
      calc
        a = -(2 • a + 3 • (-a)) := by abel
        _ = 0 := by rw [e, neg_zero]
    · rw [h₁, h₂] at e
      apply ha
      calc
        a = 3 • a + 2 • (-a) := by abel
        _ = 0 := e
  have ca : (s a).card = 3 := by
    by_contra hn
    have c₀ : (s 0).card = 2 := by
      rw [← rest, card_compl, Fintype.card_fin]
      omega
    exact betaNoPair un pos sep (s 0) c₀ (by simpa [s] using hzero 0)
  apply betaNoTriples un sep (s a) (s (-a)) hst ca (count.symm.trans ca) (hzero a)
  have full : s a ∪ s (-a) = univ := by
    apply eq_univ_of_card
    rw [Fintype.card_fin]
    omega
  rw [← prod_union hst, full]
  exact gone

end Polygons
