import Mathlib.Tactic

namespace ProofFrontier

private theorem sums_ordered (M L a b c d : ℤ) (hM : 1 ≤ M) (hL : L^2 ≤ 8*M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (_hc : 0 ≤ c) (_hcd : c ≤ d)
    (he : (M+a)^2+(M+b)^2 = (M+c)^2+(M+d)^2) :
    c+d ≤ a+b := by
  have parity (x : ℤ) : 2 ∣ x^2-x := by
    rcases Int.even_or_odd x with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨2*k^2-k, by rw [h]; ring⟩
    · exact ⟨2*k^2+k, by rw [h]; ring⟩
  have pa := parity (M+a)
  have pb := parity (M+b)
  have pc := parity (M+c)
  have pd := parity (M+d)
  by_contra! h
  have gap : a+b+2 ≤ c+d := by omega
  have bound : (b-a)^2 ≤ L^2 := by nlinarith
  have high : 8*M < (c+d-(a+b))*(4*M+a+b+c+d) := by
    nlinarith [mul_nonneg (by omega : 0 ≤ c+d-(a+b)-2)
      (by omega : 0 ≤ 4*M+a+b+c+d)]
  nlinarith [sq_nonneg (d-c)]

/-- Any two sorted pairs in this short interval of roots with equal sums
of squares are identical. This is a local case of the Sidon problem. -/
theorem erdos773_interval (M L a b c d : ℤ) (hM : 1 ≤ M) (hL : L^2 ≤ 8*M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ L)
    (he : (M+a)^2+(M+b)^2 = (M+c)^2+(M+d)^2) :
    a = c ∧ b = d := by
  have hs := le_antisymm (sums_ordered M L c d a b hM hL hc hcd hd ha hab he.symm)
    (sums_ordered M L a b c d hM hL ha hab hb hc hcd he)
  have eq : (b-a)^2 = (d-c)^2 := by
    linear_combination 2*he - (4*M+a+b+c+d)*hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> omega

#print axioms erdos773_interval
end ProofFrontier
