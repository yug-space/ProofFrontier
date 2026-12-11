import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace ProofFrontier

private def divisor (i r : ℕ) : ℕ :=
  if i = 0 then 5 else if r%2 = 0 then 7 else if r%4 = 1 then 37 else
  if r%8 = 3 then 1297 else if r = 7 then 17 else 98801

private theorem table : ∀ i : Fin 2, ∀ r : Fin 16,
    1 < divisor i r ∧ divisor i r ≤ 98801 ∧
    Nat.ModEq (divisor i r) (6^16) 1 ∧
    divisor i r ∣ 2^(i.val)*3551284569409*6^(r.val)+1 := by
  decide

/-- A common witness works on both k = l and k = l+1 for every l. -/
theorem erdos203_diagonals :
    Nat.Coprime 3551284569409 6 ∧
    ∀ (t : ℕ) (i : Fin 2), ¬ Nat.Prime (2^(t+i.val)*3^t*3551284569409+1) := by
  refine ⟨by decide, ?_⟩
  intro t i
  let r : Fin 16 := ⟨t%16, Nat.mod_lt _ (by decide)⟩
  obtain ⟨h1,h2,h3,h4⟩ := table i r
  let d := divisor i r
  have red : Nat.ModEq d (6^t) (6^r.val) := by
    calc
      _ = 6^(16*(t/16)+r.val) := by rw [show 16*(t/16)+r.val = t by dsimp [r]; omega]
      _ = (6^16)^(t/16)*6^r.val := by rw [pow_add,pow_mul]
      _ ≡ 1^(t/16)*6^r.val [MOD d] := (h3.pow _).mul_right _
      _ = _ := by simp
  let a := 2^i.val*3551284569409
  have hd : d ∣ a*6^t+1 := Nat.dvd_of_mod_eq_zero
    (Eq.trans (show (a*6^t+1)%d = (a*6^r.val+1)%d from (red.mul_left a).add_right 1)
      (Nat.mod_eq_zero_of_dvd h4))
  have big : 3551284569409 ≤ a*6^t := by
    have p : 1 ≤ 2^i.val := Nat.one_le_pow _ _ (by decide)
    have q : 1 ≤ 6^t := Nat.one_le_pow _ _ (by decide)
    exact le_trans (by dsimp [a]; omega : 3551284569409 ≤ a) (by simpa using Nat.mul_le_mul_left a q)
  rw [show 2^(t+i.val)*3^t*3551284569409+1 = a*6^t+1 by
    dsimp [a]; rw [pow_add, show (6:ℕ)=2*3 by decide, mul_pow]; ring]
  intro hp
  change 1 < d at h1
  change d ≤ 98801 at h2
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

#print axioms erdos203_diagonals
end ProofFrontier
