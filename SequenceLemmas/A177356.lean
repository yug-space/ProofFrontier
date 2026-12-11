import Std

namespace A177356

/-- At step j+1 the modulus is offset+j+1. -/
def rumor (base offset seed : Nat) : Nat → Nat
  | 0 => seed
  | j + 1 => (base * rumor base offset seed j) % (j + 1 + offset)

/-- The universal termination question from the catalogue. -/
def Conjecture : Prop :=
  ∀ b n s : Nat, 1 < b → 0 < n → ∃ m, rumor b n s m = 0

/-- The unwrapped value grows by at least one at each step. -/
private theorem growth (b s : Nat) (hb : 2 ≤ b) (hs : 0 < s) (j : Nat) :
    s * b ^ j + 1 ≤ s * b ^ (j+1) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  have hp : 0 < s * b ^ j := Nat.mul_pos hs (Nat.pow_pos (by omega))
  have := Nat.mul_le_mul_left (s * b ^ j) hb
  omega

private theorem growth_gap (b s j d : Nat) (hb : 2 ≤ b) (hs : 0 < s) :
    s * b^j + d ≤ s * b^(j+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := growth b s hb hs (j+d)
    change s * b^j + (d+1) ≤ s * b^(j+d+1)
    omega

/-- Choose the offset so the kth modulus equals the kth unwrapped value.
Every positive intermediate step stays strictly below its own modulus. -/
theorem prescribed_first_zero (b s k : Nat) (hb : 2 ≤ b) (hs : 0 < s) (hk : 0 < k) :
    let n := s * b^k - k
    0 < n ∧ rumor b n s k = 0 ∧
      ∀ j, j < k → rumor b n s j = s * b^j := by
  dsimp only
  have hsize := growth_gap b s 0 k hb hs
  simp at hsize
  have hstrict (j : Nat) (hj : 0 < j) (hjk : j < k) :
      s * b^j < j + (s * b^k - k) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hlarge : 2 ≤ s * b^(i+1) := by
      have := growth b s hb hs i
      have : 0 < s * b^i := Nat.mul_pos hs (Nat.pow_pos (by omega))
      omega
    have hdouble := Nat.mul_le_mul_left (s * b^(i+1)) hb
    have hnext : s * b^(i+1) + 2 ≤ s * b^((i+1)+1) := by
      rw [Nat.pow_succ b (i+1), ← Nat.mul_assoc]
      omega
    have hgap := growth_gap b s (i+1+1) (k-(i+1+1)) hb hs
    rw [show i+1+1+(k-(i+1+1)) = k by omega] at hgap
    change s * b^(i+1) < (i+1) + (s * b^k - k)
    omega
  have hbefore (j : Nat) (hj : j < k) :
      rumor b (s * b^k - k) s j = s * b^j := by
    induction j with
    | zero => simp [rumor]
    | succ i ih =>
      rw [rumor, ih (by omega)]
      rw [show b * (s * b^i) = s * b^(i+1) by
        rw [Nat.pow_succ]; ac_rfl]
      exact Nat.mod_eq_of_lt (hstrict (i+1) (by omega) hj)
  refine ⟨by omega, ?_, hbefore⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [rumor, hbefore i (by omega)]
  rw [show b * (s * b^i) = s * b^(i+1) by
    rw [Nat.pow_succ]; ac_rfl]
  change s + (i+1) ≤ s * b^(i+1) at hsize
  rw [show i + 1 + (s * b^(i+1) - (i+1)) = s * b^(i+1) by omega]
  exact Nat.mod_self _

end A177356

#print axioms A177356.prescribed_first_zero
