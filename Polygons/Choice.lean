import Polygons.Grid
/-! A power fixing two orders must move the endpoints of the third when one
prime power occurs only in that order, with the possible exceptions 2 and 3. -/
namespace Polygons

private theorem choice_t {p X : ℕ} (hp : Nat.Prime p) (large : 3 ≤ p ∨ p ∣ X) :
    ∃ t : ℕ, ¬ p ∣ t ∧ ¬p ∣ 1 + t*X ∧ (p ∣ (1 + t*X)+1 → p ≤ 3) := by
  by_cases hx : p ∣ X
  · refine ⟨1,hp.not_dvd_one,?_,?_⟩
    · exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_left (show p ∣ 1*X by simpa)).mpr h)
    · intro h
      rw [show 1+1*X+1=2+X by omega] at h
      have := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_iff_left hx).mpr h)
      omega
  · have h : 3 ≤ p := large.resolve_right hx
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    let t := ((X : ZMod p)⁻¹).val
    have eq : (t : ZMod p) * X = 1 := by
      simp only [t,ZMod.natCast_zmod_val]
      exact inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).mp hx)
    refine ⟨t,?_,?_,?_⟩
    · intro hd
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul] at eq
      exact zero_ne_one eq
    · intro hd
      have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add, Nat.cast_mul, eq, Nat.cast_one] at hs
      have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [one_add_one_eq_two] using hs)
      exact Nat.not_dvd_of_pos_of_lt (by decide) h h2
    · intro hd
      have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, eq, Nat.cast_one] at hs
      have h3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at hs ⊢; exact hs)
      exact Nat.le_of_dvd (by decide) h3

theorem move_choice {m p X : ℕ} (hm : 4 ≤ m) (hp : Nat.Prime p)
    (large : 3 ≤ p ∨ p ∣ X) (dm : m ∣ p*X) (ne : ¬m ∣ X) :
    ∃ t : ℕ, (1+t*X).Coprime (p*X) ∧ ¬m ∣ t*X ∧ (¬m ∣ 1+t*X+1 ∨ 2 ∣ m) := by
  obtain ⟨t, nt, hr, hs⟩ := choice_t hp large
  have pm : p ∣ m := by
    by_contra np
    exact ne ((hp.coprime_iff_not_dvd.mpr np).symm.dvd_of_dvd_mul_left dm)
  refine ⟨t, Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hr).symm
    ((Nat.coprime_add_mul_right_left ..).mpr (Nat.coprime_one_left _)),?_,?_⟩
  · intro h
    have cp := hp.coprime_iff_not_dvd.mpr nt
    obtain ⟨g, hg⟩ := pm
    rw [hg] at h dm ne
    have gx := Nat.dvd_of_mul_dvd_mul_left hp.pos dm
    obtain ⟨d,hd⟩ := gx
    rw [hd] at h ne
    have gp : 0 < g := by
      by_contra! he
      have h0 : g = 0 := by omega
      rw [h0, mul_zero] at hg
      omega
    have pd : p ∣ d := cp.dvd_of_dvd_mul_left (by
      rw [mul_comm p, mul_left_comm] at h
      exact Nat.dvd_of_mul_dvd_mul_left gp h)
    exact ne (by rw [mul_comm]; exact Nat.mul_dvd_mul_left _ pd)
  · by_cases even : 2 ∣ m
    · exact Or.inr even
    left
    intro he
    have ps := hs (pm.trans he)
    have two : m ∣ 2*p := by
      have h1 := dvd_mul_of_dvd_left he p
      rw [show (1+t*X+1)*p = 2*p + t*(p*X) by ring] at h1
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right dm t)).mpr h1
    have cp : m.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm
    have := Nat.le_of_dvd hp.pos (cp.dvd_of_dvd_mul_left two)
    omega

end Polygons
