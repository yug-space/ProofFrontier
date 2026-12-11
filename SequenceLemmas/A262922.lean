import Std

namespace A262922

/-- The source sequence starts at one. Here position zero stores its initial value. -/
def seq (R initial : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 =>
    let p := seq R initial n
    let d := Nat.gcd p (n + 2)
    if d = 1 then p + (n + 2) + R else p / d

/-- Eventual affine behavior separately on every residue class modulo one period. -/
def IsQuasiPeriodic (a : Nat → Nat) : Prop :=
  ∃ T N : Nat, 0 < T ∧ ∀ n ≥ N, a (n + 2*T) + a n = 2*a (n+T)

/-- The unresolved parameter range in Zizka's question. -/
def Conjecture : Prop :=
  ∀ R u : Nat, 4 ≤ R → 0 < u → ¬ IsQuasiPeriodic (seq R u)

private theorem positive (R u : Nat) (hu : 0 < u) (n : Nat) : 0 < seq R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    simp only [seq]
    split
    · omega
    · exact Nat.div_gcd_pos_of_pos_left _ ih

private theorem addition_of_nondecrease {R u n : Nat} (hu : 0 < u)
    (h : seq R u n ≤ seq R u (n+1)) :
    Nat.gcd (seq R u n) (n+2) = 1 ∧ seq R u (n+1) = seq R u n + (n+2) + R := by
  have hp := positive R u hu n
  have hd := Nat.gcd_pos_of_pos_left (n+2) hp
  by_cases hg : Nat.gcd (seq R u n) (n+2) = 1
  · exact ⟨hg, by simp only [seq, hg, if_true]⟩
  · simp only [seq, hg, if_false] at h
    have := Nat.div_lt_self hp (by omega : 1 < Nat.gcd (seq R u n) (n+2))
    omega

private theorem odd_at_even_update {x n : Nat} (h : x.gcd n = 1) (hn : n % 2 = 0) :
    x % 2 = 1 := by
  apply Classical.byContradiction
  intro he
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : x % 2 = 0))
    (Nat.dvd_of_mod_eq_zero hn)
  rw [h] at hd
  exact (by decide : ¬ 2 ∣ 1) hd

/-- Two even update moduli two steps apart cannot both accept an odd input
throughout three consecutive additions. Every four updates contain a strict drop. -/
theorem drop_in_four (R u N : Nat) (hu : 0 < u) :
    ∃ j, N ≤ j ∧ j < N + 4 ∧ seq R u (j+1) < seq R u j := by
  apply Classical.byContradiction
  intro h
  let i := N + N % 2
  have hi : N ≤ i ∧ i ≤ N+1 ∧ i % 2 = 0 := by dsimp [i]; omega
  have hstep (j : Nat) (hj : N ≤ j) (hj' : j < N+4) :=
    addition_of_nondecrease (R := R) (u := u) (n := j) hu
      (Nat.le_of_not_gt (fun hdrop => h ⟨j, hj, hj', hdrop⟩))
  obtain ⟨hg, ha⟩ := hstep i (by omega) (by omega)
  obtain ⟨_, hb⟩ := hstep (i+1) (by omega) (by omega)
  obtain ⟨hg', _⟩ := hstep (i+2) (by omega) (by omega)
  have ho := odd_at_even_update hg (by omega)
  have ho' := odd_at_even_update hg' (by omega)
  change seq R u (i+2) = seq R u (i+1) + (i+3) + R at hb
  omega

/-- In particular an eventual affine tail of period one is impossible. -/
theorem no_period_one (R u : Nat) (hu : 0 < u) :
    ¬ ∃ N, ∀ n ≥ N, seq R u (n+2) + seq R u n = 2 * seq R u (n+1) := by
  rintro ⟨N, h⟩
  obtain ⟨j, hj, _, hd⟩ := drop_in_four R u N hu
  have falls (k : Nat) : seq R u (j+k+1) < seq R u (j+k) := by
    induction k with
    | zero => exact hd
    | succ k ih =>
      have := h (j+k) (by omega)
      change seq R u (j+k+2) < seq R u (j+k+1)
      omega
  have bound (k : Nat) : seq R u (j+k) + k ≤ seq R u j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := falls k
      change seq R u (j+k+1) + (k+1) ≤ seq R u j
      omega
  have := bound (seq R u j + 1)
  omega

/-- The four residue classes of the original OEIS entry, with R=2 and seed 1. -/
theorem four_term_formula (t : Nat) :
    seq 2 1 (4*t) = 1 ∧ seq 2 1 (4*t+1) = 4*t+5 ∧
    seq 2 1 (4*t+2) = 2*(4*t+5) ∧ seq 2 1 (4*t+3) = 4*t+5 := by
  have block (t : Nat) (h : seq 2 1 (4*t) = 1) :
      seq 2 1 (4*t+1) = 4*t+5 ∧ seq 2 1 (4*t+2) = 2*(4*t+5) ∧
      seq 2 1 (4*t+3) = 4*t+5 ∧ seq 2 1 (4*t+4) = 1 := by
    have h1 : seq 2 1 (4*t+1) = 4*t+5 := by
      rw [seq, h]
      simp
      omega
    have g2 : Nat.gcd (4*t+5) (4*t+3) = 1 := by
      conv => lhs; arg 1; rw [show 4*t+5 = 2+(4*t+3) by omega]
      rw [Nat.gcd_add_self_left, Nat.gcd_rec]
      simp [show (4*t+3)%2 = 1 by omega]
    have h2 : seq 2 1 (4*t+2) = 2*(4*t+5) := by
      rw [seq, h1]
      simp only [show 4*t+1+2 = 4*t+3 by omega, g2, if_true]
      omega
    have g3 : Nat.gcd (2*(4*t+5)) (4*t+4) = 2 := by
      rw [show 2*(4*t+5) = 2+2*(4*t+4) by omega,
        Nat.gcd_add_mul_right_left, Nat.gcd_eq_left (by exact Nat.dvd_of_mod_eq_zero (by omega))]
    have h3 : seq 2 1 (4*t+3) = 4*t+5 := by
      rw [seq, h2]
      simp only [show 4*t+2+2 = 4*t+4 by omega, g3, if_neg (by decide : 2 ≠ 1)]
      omega
    have h4 : seq 2 1 (4*t+4) = 1 := by
      rw [seq, h3]
      simp [show 4*t+3+2 = 4*t+5 by omega, show 4*t+5 ≠ 1 by omega,
        Nat.div_self (by omega : 0 < 4*t+5)]
    exact ⟨h1, h2, h3, h4⟩
  have reset (j : Nat) : seq 2 1 (4*j) = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 4*(j+1) = 4*j+4 by omega]
      exact (block j ih).2.2.2
  obtain ⟨h1, h2, h3, _⟩ := block t (reset t)
  exact ⟨reset t, h1, h2, h3⟩

end A262922

#print axioms A262922.drop_in_four
#print axioms A262922.no_period_one
#print axioms A262922.four_term_formula
