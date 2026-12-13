import Polygons.Power

/-! # Fourier inversion on six roots of unity

For N = pD, multiplying the exponent by 1 + tD gives a Galois conjugate except
possibly at one nonzero frequency t modulo p. This forces the difference between
opposite residue sums to be a multiple of a single additive character.
-/

noncomputable section
namespace Polygons
open Finset

variable {p : ℕ} [Fact (Nat.Prime p)]

private theorem one_exception (D : ℕ) :
    ∃ t₀ : ZMod p, t₀ ≠ 0 ∧
      ∀ t : ZMod p, t ≠ t₀ → (1 + t.val * D).Coprime (p * D) := by
  have hp : Nat.Prime p := Fact.out
  have he : ∃ t₀ : ZMod p, t₀ ≠ 0 ∧ ∀ t : ZMod p, 1 + t * D = 0 → t = t₀ := by
    by_cases hd : (D : ZMod p) = 0
    · exact ⟨1, one_ne_zero, fun t h ↦ by simp [hd] at h⟩
    · refine ⟨-(D : ZMod p)⁻¹, neg_ne_zero.mpr (inv_ne_zero hd), ?_⟩
      intro t h
      apply mul_right_cancel₀ hd
      rw [neg_mul, inv_mul_cancel₀ hd]
      exact eq_neg_of_add_eq_zero_left (add_comm (t * D) 1 |>.trans h)
  obtain ⟨t₀, hn, hu⟩ := he
  refine ⟨t₀, hn, ?_⟩
  intro t ht
  apply Nat.Coprime.mul_right
  · apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro h
    apply ht
    apply hu
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  · exact (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)

private theorem char_product (ψ : AddChar (ZMod p) ℂ) (r : Fin 6 → ZMod p)
    (s : Finset (Fin 6)) : ψ (∑ i ∈ s, r i) = ∏ i ∈ s, ψ (r i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

private theorem invert_fiber (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    (z : Fin 6 → ℂ) (r : Fin 6 → ZMod p) (a : ZMod p) :
    (∑ t : ZMod p, (∑ i, z i * ψ (t * r i)) * ψ (t * -a)) =
      (p : ℂ) * ∑ i ∈ univ.filter (fun i ↦ r i = a), z i := by
  simp only [sum_mul]
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc, ← ψ.map_add_eq_mul, ← mul_add, ← mul_sum]
  rw [AddChar.sum_mulShift _ hψ, ZMod.card, ← sub_eq_add_neg]
  simp only [sub_eq_zero]
  split <;> simp [mul_comm]

private def twist_sum (ψ : AddChar (ZMod p) ℂ) (z : Fin 6 → ℂ) (r : Fin 6 → ZMod p)
    (t : ZMod p) : ℂ :=
  (∑ i, z i * ψ (t * r i)) - ∑ i, (z i)⁻¹ * ψ (t * -r i)

private theorem twist_zero {N D : ℕ} (hN : 0 < N) (hd : N = p * D)
    (z : Fin 6 → ℂ) (hz : ∀ i, z i ^ N = 1)
    (eq : ∑ i, z i = ∑ i, (z i)⁻¹) (ψ : AddChar (ZMod p) ℂ)
    (r : Fin 6 → ZMod p) (hr : ∀ i, ψ (r i) = z i ^ D)
    (t : ZMod p) (ht : (1 + t.val * D).Coprime (p * D)) :
    twist_sum ψ z r t = 0 := by
  obtain ⟨σ, hσ⟩ := galois_power N (1 + t.val * D) hN (hd.symm ▸ ht)
  have he (i : Fin 6) : σ (z i) = z i * ψ (t * r i) := by
    rw [hσ _ (hz i), pow_add, pow_one, mul_comm t.val, pow_mul, ← hr,
      ← ψ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have h := congrArg σ eq
  simp only [map_sum, map_inv₀, he, mul_inv] at h
  unfold twist_sum
  simp only [mul_neg, ψ.map_neg_eq_inv]
  exact sub_eq_zero.mpr h

/-- Every opposite-fiber difference is a fixed scalar times a power of a primitive
p-th root. The residues have zero sum and at least one is nonzero. -/
theorem residue_fourier {N p : ℕ} [Fact (Nat.Prime p)] (hN : 0 < N) (hp : 7 ≤ p)
    (hd : p ∣ N) (z : Fin 6 → ℂ) (hz : ∀ i, z i ^ N = 1) (gone : ∏ i, z i = 1)
    (non : ∃ i, z i ^ (N / p) ≠ 1) (eq : ∑ i, z i = ∑ i, (z i)⁻¹) :
    ∃ (r : Fin 6 → ZMod p) (e K : ℂ), (∑ i, r i = 0) ∧ (∃ i, r i ≠ 0) ∧
      IsPrimitiveRoot e p ∧ ∀ a : ZMod p,
      (∑ i ∈ Finset.univ.filter (fun i ↦ r i = a), z i) -
        (∑ i ∈ Finset.univ.filter (fun i ↦ r i = -a), (z i)⁻¹) = K * e ^ a.val := by
  let D := N / p
  have hD : N = p * D := (Nat.mul_div_cancel' hd).symm
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  let ψ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have hroot (i : Fin 6) : (z i ^ D) ^ p = 1 := by
    rw [← pow_mul, mul_comm D p, ← hD, hz]
  have hex (i : Fin 6) : ∃ a : ZMod p, ψ a = z i ^ D := by
    obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one (hroot i)
    exact ⟨↑j, (AddChar.zmodChar_apply' hζ.pow_eq_one j).trans hj⟩
  choose r hr using hex
  obtain ⟨t₀, ht₀, ht⟩ := one_exception (p := p) D
  let F := twist_sum ψ z r
  have hF (t : ZMod p) (h : t ≠ t₀) : F t = 0 :=
    twist_zero hN hD z hz eq ψ r hr t (ht t h)
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  refine ⟨r, ψ (-t₀), F t₀ / p, ?_, ?_, ?_, ?_⟩
  · apply (hψ.zmod_char_eq_one_iff p _).mp
    rw [char_product]
    simp only [hr, prod_pow, gone, one_pow]
  · obtain ⟨i, hi⟩ := non
    refine ⟨i, fun he ↦ hi ?_⟩
    rw [← show ψ (r i) = z i ^ (N / p) from hr i, he, ψ.map_zero_eq_one]
  · have hn : (-t₀).val ≠ 0 := (ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr ht₀)
    have hc := Nat.coprime_of_lt_prime hn (ZMod.val_lt _) (Fact.out : Nat.Prime p)
    exact hζ.pow_of_coprime _ hc.symm
  · intro a
    have he : (∑ t : ZMod p, F t * ψ (t * -a)) = F t₀ * ψ (t₀ * -a) := by
      apply sum_eq_single t₀
      · intro t _ h
        rw [hF t h, zero_mul]
      · simp
    have h₁ := invert_fiber ψ hψ z r a
    have h₂ := invert_fiber ψ hψ (fun i ↦ (z i)⁻¹) (fun i ↦ -r i) a
    simp only [neg_eq_iff_eq_neg] at h₂
    unfold F twist_sum at he
    rw [show ψ (-t₀) ^ a.val = ψ (t₀ * -a) by
      rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
      congr 1
      ring]
    apply mul_left_cancel₀ hp'
    rw [mul_sub, ← h₁, ← h₂, ← sum_sub_distrib]
    simp only [F, twist_sum, sub_mul, sum_sub_distrib] at he ⊢
    rw [he]
    field_simp

end Polygons
