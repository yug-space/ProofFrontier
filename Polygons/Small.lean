import Mathlib

/-! # Removing orders three, four and five -/

namespace Polygons

/-- A prime dividing the grid but missing from an order occurs in the quotient. -/
private theorem small_div {p x N : ℕ} (hp : Nat.Prime p) (hx : x ∣ N)
    (hn : p ∣ N) (missing : ¬p ∣ x) : p ∣ N / x := by
  rw [← Nat.mul_div_cancel' hx] at hn
  exact (hp.dvd_mul.mp hn).resolve_left missing

/-- If the order four is present, an order not divisible by four has even quotient. -/
private theorem small_four {x N : ℕ} (hn : 4 ∣ N) (hx : x ∣ N) (miss : ¬4 ∣ x) :
    2 ∣ N / x := by
  by_contra h
  have cp : Nat.Coprime 4 (N / x) := (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 2
  apply miss
  apply cp.dvd_of_dvd_mul_right
  rw [Nat.mul_div_cancel' hx]
  exact hn

/-- When the first order is three, no odd prime can occur in a reduced
ratio between the two larger orders. -/
private theorem small_ratio {N x y g : ℕ} (gx : g ∣ x) (gy : g ∣ y) (hg : 0 < g)
    (cp : Nat.Coprime (x / g) (y / g)) (xy : ¬x ∣ y) (hx : x ∣ N) (hy : y ∣ N)
    (three : 3 ∣ N) (miss : ¬3 ∣ x)
    (ex : ∀ q : ℕ, Nat.Prime q → 3 ≤ q → q ∣ N / 3 → q ∣ N / y → False) :
    2 ∣ x / g := by
  have hne : x / g ≠ 1 := by
    intro h
    have e := Nat.mul_div_cancel' gx
    rw [h, mul_one] at e
    exact xy (e ▸ gy)
  have hdiv : x / g ∣ N / y := by
    apply cp.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc, Nat.mul_div_cancel' gx, Nat.mul_div_cancel' gy, Nat.mul_div_cancel' hy]
    exact hx
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqx := hqd.trans (Nat.div_dvd_of_dvd gx)
  by_cases he : q = 2
  · exact he ▸ hqd
  have high : 3 ≤ q := by have := hq.two_le; omega
  have hq3 : ¬q ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    have : q = 3 := by omega
    exact miss (this ▸ hqx)
  exact False.elim (ex q hq high (small_div hq three (hqx.trans hx) hq3) (hqd.trans hdiv))

/-- Under the complement-divisibility exclusions, the first order is at least six. -/
theorem small_exclude {m k l N : ℕ} (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (hN : 0 < N) (mn : m ∣ N) (kn : k ∣ N) (ln : l ∣ N) (nmk : ¬m ∣ k)
    (nml : ¬m ∣ l) (nkl : ¬k ∣ l)
    (bound : ∀ q : ℕ, Nat.Prime q → (3 ≤ q ∨ q ∣ N / q) →
      ((q ∣ N / m → q ∣ N / k → False) ∧ (q ∣ N / m → q ∣ N / l → False) ∧
       (4 ≤ m → q ∣ N / k → q ∣ N / l → False))) : 6 ≤ m := by
  by_contra! h
  interval_cases m
  · have hg := Nat.gcd_pos_of_pos_left l (Nat.pos_of_dvd_of_pos kn hN)
    have cp := Nat.coprime_div_gcd_div_gcd hg
    have a := small_ratio (Nat.gcd_dvd_left k l) (Nat.gcd_dvd_right k l) hg cp nkl
      kn ln mn nmk (fun q hq h₃ ↦ (bound q hq (Or.inl h₃)).2.1)
    have nlk : ¬l ∣ k := fun h ↦ hkl.not_ge (Nat.le_of_dvd (by omega) h)
    have b := small_ratio (Nat.gcd_dvd_right k l) (Nat.gcd_dvd_left k l) hg cp.symm nlk
      ln kn mn nml (fun q hq h₃ ↦ (bound q hq (Or.inl h₃)).1)
    have := Nat.dvd_gcd a b
    rw [cp.gcd_eq_one] at this
    exact Nat.prime_two.not_dvd_one this
  · have htwo : 2 ∣ N / 2 :=
      small_four mn ((by decide : 2 ∣ 4).trans mn) (by decide)
    exact (bound 2 Nat.prime_two (Or.inr htwo)).2.2 le_rfl (small_four mn kn nmk)
      (small_four mn ln nml)
  · exact (bound 5 Nat.prime_five (Or.inl (by decide))).2.2 (by decide)
      (small_div Nat.prime_five kn mn nmk) (small_div Nat.prime_five ln mn nml)

end Polygons
