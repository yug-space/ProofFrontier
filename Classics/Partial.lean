import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace ProofFrontier

/-- Every finite list of positive multipliers can be defeated by arbitrarily
large m coprime to 6. The quantifier order matters for Erdős 203. -/
theorem finite_multipliers (B L : ℕ) :
    ∃ m > L, Nat.Coprime m 6 ∧ ∀ a : ℕ, 1 ≤ a → a ≤ B → ¬ Nat.Prime (a*m+1) := by
  let F := (B+1).factorial
  let m := 1 + 6 * (F * (L+1))
  have hF : 1 ≤ F := Nat.factorial_pos _
  have hm : L+1 < m := by
    dsimp [m]
    have := Nat.mul_le_mul_right (L+1) hF
    nlinarith
  refine ⟨m, by omega, (Nat.coprime_add_mul_left_left 1 6 _).mpr (by decide), ?_⟩
  intro a ha hab hp
  obtain ⟨d, hd⟩ : a + 1 ∣ F := Nat.dvd_factorial (by omega) (by omega)
  have hdiv : a+1 ∣ a*m+1 := by
    refine ⟨1+6*a*d*(L+1), ?_⟩
    dsimp only [m]
    rw [hd]
    ring
  rcases (Nat.dvd_prime hp).mp hdiv with h|h
  · omega
  · nlinarith

theorem erdos203_box (K J L : ℕ) :
    ∃ m > L, Nat.Coprime m 6 ∧ ∀ k ≤ K, ∀ j ≤ J, ¬ Nat.Prime (2^k * 3^j * m + 1) := by
  obtain ⟨m, hm, hc, h⟩ := finite_multipliers (2^K * 3^J) L
  refine ⟨m, hm, hc, fun k hk j hj => h _ (by exact Nat.succ_le_of_lt (by positivity)) ?_⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (Nat.pow_le_pow_right (by decide) hj)

/-- The k = 2 instance of Erdős 686, in cross-multiplied form. -/
def TwoFactors (N : ℕ) : Prop :=
  ∃ n m : ℕ, n + 2 ≤ m ∧ (m+1)*(m+2) = N*((n+1)*(n+2))

theorem pell_to_ratio (N u v : ℕ) (hN : 2 ≤ N) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (pell : u^2 = N*v^2 + 1) : TwoFactors N := by
  let A := N*v^2 + N*u*v
  let B := N*v^2 + u*v
  have huv : 2 ≤ u*v := by nlinarith
  have gap : B+2 ≤ A := by
    dsimp [A,B]
    nlinarith [Nat.mul_le_mul_right (u*v) hN]
  have hB : 1 ≤ B := by dsimp [B]; omega
  have eq : A*(A+1) = N*(B*(B+1)) := by
    dsimp [A,B]
    ring_nf
    simp only [pell]
    ring
  refine ⟨B-1,A-1,by omega,?_⟩
  rw [show A-1+1 = A by omega, show A-1+2 = A+1 by omega,
      show B-1+1 = B by omega, show B-1+2 = B+1 by omega]
  exact eq

theorem erdos686_nonsquare (N : ℕ) (hN : 2 ≤ N) (h : ¬ IsSquare (N : ℤ)) :
    TwoFactors N := by
  obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by omega : 0 < (N : ℤ)) h
  apply pell_to_ratio N a.x.toNat a.y.toNat hN (by omega) (by omega)
  have e : a.x ^ 2 = (N : ℤ) * a.y ^ 2 + 1 := by linarith [a.prop]
  zify
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ a.x), Int.toNat_of_nonneg (by omega : 0 ≤ a.y)]

#print axioms erdos203_box
#print axioms erdos686_nonsquare

def FourFactors (N : ℕ) : Prop :=
  ∃ n m : ℕ, n + 4 ≤ m ∧
    (m+1)*(m+2)*(m+3)*(m+4) = N*((n+1)*(n+2)*(n+3)*(n+4))

private def pairIndex (n : ℕ) := (n^2+5*n+2)/2

private theorem twice_index (n : ℕ) : 2 * pairIndex n = n^2 + 5*n + 2 := by
  unfold pairIndex
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · rw [h, show (k+k)^2+5*(k+k)+2 = 2*(2*k^2+5*k+1) by ring]
    omega
  · rw [h, show (2*k+1)^2+5*(2*k+1)+2 = 2*(2*k^2+7*k+4) by ring]
    omega

private theorem pair_identity (t : ℕ) :
    (t+1)*(t+2)*(t+3)*(t+4) = 4*((pairIndex t+1)*(pairIndex t+2)) := by
  rw [show 4*((pairIndex t+1)*(pairIndex t+2)) =
    (2*pairIndex t+2)*(2*pairIndex t+4) by ring, twice_index]
  ring

theorem four_implies_two (N : ℕ) (h : FourFactors N) : TwoFactors N := by
  obtain ⟨n,m,hgap,he⟩ := h
  refine ⟨pairIndex n, pairIndex m, ?_, ?_⟩
  · nlinarith [twice_index n, twice_index m]
  · rw [pair_identity, pair_identity, mul_left_comm N 4] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he

theorem four_exclusion : ¬ TwoFactors 4 ∧ ¬ FourFactors 4 := by
  have h : ¬ TwoFactors 4 := by
    rintro ⟨n,m,hm,he⟩
    by_cases hle : m ≤ 2*n+1
    · nlinarith
    · have : 2*n+2 ≤ m := by omega
      nlinarith
  exact ⟨h, fun a => h (four_implies_two _ a)⟩

#print axioms four_implies_two
#print axioms four_exclusion
end ProofFrontier
