import Mathlib

/-! # A bound for three reciprocal orders from their prime divisors -/

namespace Polygons

private theorem orderOddPrime {d N : ℕ} (hd : 3 ≤ d) (dd : d ∣ N) (nf : ¬4 ∣ N) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ d := by
  by_cases ht : 2 ∣ d
  · obtain ⟨e, he⟩ := ht
    obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
    have hne : p ≠ 2 := by
      rintro rfl
      apply nf
      apply dvd_trans _ dd
      rw [he]
      exact mul_dvd_mul_left 2 hpe
    exact ⟨p, hp, by have := hp.two_le; omega, hpe.trans (he ▸ dvd_mul_left _ _)⟩
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hne : p ≠ 2 := fun h ↦ ht (h ▸ hpd)
    exact ⟨p, hp, by have := hp.two_le; omega, hpd⟩

private theorem orderBoundSorted {a b c : ℕ} (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) :
    7 * (a + b + c) ≤ a * b * c := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  ring_nf
  omega

private theorem orderBoundsThree {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    7 * (a + b + c) ≤ a * b * c ∧ (7 ≤ a ∨ 7 ≤ b ∨ 7 ≤ c) := by
  obtain ⟨i, hi⟩ := oa
  obtain ⟨j, hj⟩ := ob
  obtain ⟨k, hk⟩ := oc
  refine ⟨?_, by omega⟩
  have h : (5 ≤ b ∧ 7 ≤ c) ∨ (5 ≤ c ∧ 7 ≤ b) ∨
      (5 ≤ a ∧ 7 ≤ c) ∨ (5 ≤ c ∧ 7 ≤ a) ∨ (5 ≤ a ∧ 7 ≤ b) ∨ (5 ≤ b ∧ 7 ≤ a) := by omega
  rcases h with h | h | h | h | h | h
  · exact orderBoundSorted ha h.1 h.2
  · nlinarith [orderBoundSorted ha h.1 h.2]
  · nlinarith [orderBoundSorted hb h.1 h.2]
  · nlinarith [orderBoundSorted hb h.1 h.2]
  · nlinarith [orderBoundSorted hc h.1 h.2]
  · nlinarith [orderBoundSorted hc h.1 h.2]

private theorem orderPrimeMoves {x N p : ℕ} (dx : x ∣ N) (hp : Nat.Prime p)
    (d : p ∣ N) (hne : ¬p ∣ N / x) : p ∣ x := by
  rw [← Nat.mul_div_cancel' dx] at d
  exact (hp.dvd_mul.mp d).resolve_right hne

/-- If no odd prime occurs twice among the complementary orders, one prime is
at least seven, and the original three orders have small total angular width. -/
theorem order_bounds {N m k l : ℕ} (hN : 0 < N) (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (dm : m ∣ N) (dk : k ∣ N) (dl : l ∣ N) (grid : 3 ≤ N / l) (nf : ¬4 ∣ N)
    (pairs : ∀ p : ℕ, Nat.Prime p → 3 ≤ p →
      ¬((p ∣ N / m ∧ p ∣ N / k) ∨ (p ∣ N / m ∧ p ∣ N / l) ∨ (p ∣ N / k ∧ p ∣ N / l))) :
    (1 : ℝ) / m + 1 / k + 1 / l ≤ 1 / 7 ∧ ∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ∣ N := by
  have gm := grid.trans (Nat.div_le_div_left (hmk.trans hkl).le (Nat.pos_of_dvd_of_pos dm hN))
  have gk := grid.trans (Nat.div_le_div_left hkl.le (by omega))
  obtain ⟨a, pa, ha, da⟩ := orderOddPrime gm (Nat.div_dvd_of_dvd dm) nf
  obtain ⟨b, pb, hb, db⟩ := orderOddPrime gk (Nat.div_dvd_of_dvd dk) nf
  obtain ⟨c, pc, hc, dc⟩ := orderOddPrime grid (Nat.div_dvd_of_dvd dl) nf
  have an := da.trans (Nat.div_dvd_of_dvd dm)
  have bn := db.trans (Nat.div_dvd_of_dvd dk)
  have cn := dc.trans (Nat.div_dvd_of_dvd dl)
  have na := pairs a pa ha
  have nb := pairs b pb hb
  have nc := pairs c pc hc
  have ab : a ≠ b := fun e ↦ na (Or.inl ⟨da, e.symm ▸ db⟩)
  have ac : a ≠ c := fun e ↦ na (Or.inr (Or.inl ⟨da, e.symm ▸ dc⟩))
  have bc : b ≠ c := fun e ↦ nb (Or.inr (Or.inr ⟨db, e.symm ▸ dc⟩))
  have bm := orderPrimeMoves dm pb bn (fun h ↦ nb (Or.inl ⟨h, db⟩))
  have cm := orderPrimeMoves dm pc cn (fun h ↦ nc (Or.inr (Or.inl ⟨h, dc⟩)))
  have ak := orderPrimeMoves dk pa an (fun h ↦ na (Or.inl ⟨da, h⟩))
  have ck := orderPrimeMoves dk pc cn (fun h ↦ nc (Or.inr (Or.inr ⟨h, dc⟩)))
  have al := orderPrimeMoves dl pa an (fun h ↦ na (Or.inr (Or.inl ⟨da, h⟩)))
  have bl := orderPrimeMoves dl pb bn (fun h ↦ nb (Or.inr (Or.inr ⟨db, h⟩)))
  have bcm : b * c ≤ m := Nat.le_of_dvd (by omega)
    (((Nat.coprime_primes pb pc).mpr bc).mul_dvd_of_dvd_of_dvd bm cm)
  have ack : a * c ≤ k := Nat.le_of_dvd (by omega)
    (((Nat.coprime_primes pa pc).mpr ac).mul_dvd_of_dvd_of_dvd ak ck)
  have abl : a * b ≤ l := Nat.le_of_dvd (by omega)
    (((Nat.coprime_primes pa pb).mpr ab).mul_dvd_of_dvd_of_dvd al bl)
  obtain ⟨hprod, high⟩ := orderBoundsThree ha hb hc (pa.odd_of_ne_two (by omega))
    (pb.odd_of_ne_two (by omega)) (pc.odd_of_ne_two (by omega)) ab ac bc
  constructor
  · have bound {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u * v ≤ w) :
        (1 : ℝ) / w ≤ 1 / ((u : ℝ) * v) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    refine le_trans (add_le_add (add_le_add (bound pb.pos pc.pos bcm)
      (bound pa.pos pc.pos ack)) (bound pa.pos pb.pos abl)) ?_
    have ha' : 0 < (a : ℝ) := by positivity
    have hb' : 0 < (b : ℝ) := by positivity
    have hc' : 0 < (c : ℝ) := by positivity
    field_simp
    exact_mod_cast (show (a + b + c) * 7 ≤ b * c * a by linarith)
  · rcases high with h | h | h
    · exact ⟨a, pa, h, an⟩
    · exact ⟨b, pb, h, bn⟩
    · exact ⟨c, pc, h, cn⟩

end Polygons
