import Std

/-! The denominator-cleared telescoping identity in the reduction from
universal rumor termination to Erdős 261(ii). At offset n we start at n.
Digit k corresponds to quotient number k + 1 in RumorReduction.md. -/
namespace RumorReduction

def state (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => (2 * state n k) % (n + k + 1)

def digit (n k : Nat) : Nat :=
  (2 * state n k) / (n + k + 1)

theorem digit_le_one (n k : Nat) : digit n k ≤ 1 := by
  have h : state n k < n + k + 1 := by
    cases k with
    | zero => simp [state]
    | succ k =>
      have h := Nat.mod_lt (2 * state n k) (show 0 < n + k + 1 by omega)
      simp only [state]
      omega
  have hlt : 2 * state n k < (n + k + 1) * 2 := by omega
  have hq : (2 * state n k) / (n + k + 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  unfold digit
  omega

theorem division_step (n k : Nat) :
    2 * state n k = digit n k * (n + k + 1) + state n (k + 1) := by
  simpa only [digit, state, Nat.mul_comm (n + k + 1)] using
    (Nat.div_add_mod (2 * state n k) (n + k + 1)).symm

/-- Sum of the first j selected terms with common denominator 2^(n+m). -/
def weighted (n m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    weighted n m k + digit n k * (n + k + 1) * 2 ^ (m - (k + 1))

theorem telescope (n m j : Nat) (hj : j ≤ m) :
    2 ^ m * n = weighted n m j + 2 ^ (m - j) * state n j := by
  induction j with
  | zero => simp [weighted, state]
  | succ k ih =>
    have hpow : m - k = m - (k + 1) + 1 := by omega
    rw [ih (by omega), hpow, Nat.pow_succ, Nat.mul_assoc, division_step, Nat.mul_add]
    simp only [weighted]
    ac_rfl

theorem representation_of_hit (n m : Nat) (hit : state n m = 0) :
    2 ^ m * n = weighted n m m := by
  simpa [hit] using telescope n m m (Nat.le_refl m)

/-- For n ≥ 2, hitting zero requires two different selected indices. -/
theorem two_digits_of_hit (n m : Nat) (hn : 2 ≤ n) (hit : state n m = 0) :
    ∃ k, 0 < k ∧ k < m ∧ digit n 0 = 1 ∧ digit n k = 1 := by
  have q0 : digit n 0 = 1 := by
    unfold digit
    simp only [state, Nat.add_zero]
    apply Nat.div_eq_of_lt_le <;> omega
  have hfirst := division_step n 0
  rw [q0, Nat.one_mul, Nat.add_zero] at hfirst
  change 2 * n = n + 1 + state n 1 at hfirst
  have z1 : 0 < state n 1 := by omega
  apply Classical.byContradiction
  intro h
  have pos : ∀ j, 1 ≤ j → j ≤ m → 0 < state n j := by
    intro j
    induction j with
    | zero => omega
    | succ k ih =>
      intro _ hkm
      by_cases hk : k = 0
      · simpa [hk] using z1
      · have prev := ih (by omega) (by omega)
        have neq : digit n k ≠ 1 := fun eq => h ⟨k, by omega, by omega, q0, eq⟩
        have le := digit_le_one n k
        have qk : digit n k = 0 := by omega
        have step := division_step n k
        rw [qk, Nat.zero_mul, Nat.zero_add] at step
        omega
  have hm : 0 < m := by
    cases m with
    | zero => simp [state] at hit; omega
    | succ m => omega
  have positive := pos m hm (Nat.le_refl m)
  omega

/-- Termination on the diagonal family supplies at least two distinct indices
    for a denominator-cleared dyadic representation of each n/2^n, n ≥ 2. -/
theorem diagonal_reduction
    (terminates : ∀ n, 2 ≤ n → ∃ m, state n m = 0)
    (n : Nat) (hn : 2 ≤ n) :
    ∃ m k, 0 < k ∧ k < m ∧ digit n 0 = 1 ∧ digit n k = 1 ∧
      2 ^ m * n = weighted n m m := by
  obtain ⟨m, hit⟩ := terminates n hn
  obtain ⟨k, hk, hkm, q0, qk⟩ := two_digits_of_hit n m hn hit
  exact ⟨m, k, hk, hkm, q0, qk, representation_of_hit n m hit⟩

#print axioms diagonal_reduction

end RumorReduction
