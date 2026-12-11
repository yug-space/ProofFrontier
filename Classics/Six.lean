import Mathlib.Tactic

namespace ProofFrontier

private def F (z : ℤ) := (z^2-1)*(z^2-9)*(z^2-25)
private def Q (z : ℤ) := 2*z^3-35*z

private theorem multiple (z : ℤ) : 3 ∣ Q z := by
  have h : z = 3*(z/3) ∨ z = 3*(z/3)+1 ∨ z = 3*(z/3)+2 := by omega
  generalize z/3 = t at h
  rcases h with h|h|h <;> rw [h] <;> unfold Q
  · exact ⟨18*t^3-35*t, by ring⟩
  · exact ⟨18*t^3+18*t^2-29*t-11, by ring⟩
  · exact ⟨18*t^3+36*t^2-11*t-18, by ring⟩

private theorem upper (x y : ℤ) (hy : 7 ≤ y)
    (h : F x = 4*F y) : 2*x < 3*y := by
  by_contra! hh
  have a : 49 ≤ y^2 := by nlinarith
  have b : 9*y^2 ≤ 4*x^2 := by nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 3*y) hh]
  have c : 0 < F y := by
    unfold F
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have d : 729*F y ≤ 64*F x := by
    unfold F
    calc
      _ = (9*(y^2-1))*(9*(y^2-9))*(9*(y^2-25)) := by ring
      _ ≤ (4*(x^2-1))*(4*(x^2-9))*(4*(x^2-25)) := by
        have e : 49 ≤ x^2 := by linarith
        have h₁ : 0 ≤ 9*(y^2-1) := by linarith
        have h₂ : 0 ≤ 9*(y^2-9) := by linarith
        have h₃ : 0 ≤ 4*(x^2-25) := by linarith
        have h₄ : 0 ≤ 4*(x^2-9) := by linarith
        have h₅ : 0 ≤ 4*(x^2-1) := by linarith
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) h₂ h₅)
          (by linarith) (by linarith) (mul_nonneg h₅ h₄)
      _ = _ := by ring
  linarith

private theorem large_gap (x y : ℤ) (hy : 25 ≤ y) (hx : y+12 ≤ x) :
    756*y^2-189*x^2+2700 < 3*(2*Q y + Q x) := by
  let t := y-25
  have ht : y = 25+t := by dsimp [t]; omega
  let u := x-(y+12)
  have hu : x = y+12+u := by dsimp [u]; omega
  have ht0 : 0 ≤ t := by omega
  have hu0 : 0 ≤ u := by omega
  rw [hu,ht]
  unfold Q
  apply sub_pos.mp
  ring_nf
  positivity

theorem six_exclusion (n m : ℕ) (gap : n+6 ≤ m) :
    (m+1)*(m+2)*(m+3)*(m+4)*(m+5)*(m+6) ≠
      4*((n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)) := by
  intro he
  zify at he
  let x : ℤ := 2*m+7
  let y : ℤ := 2*n+7
  have hy : 7 ≤ y := by dsimp [y]; omega
  have hx : y+12 ≤ x := by dsimp [x,y]; omega
  have h : F x = 4*F y := by
    unfold F x y
    linear_combination 64*he
  have hu := upper x y hy h
  have hy' : 25 ≤ y := by omega
  have id : (2*Q y-Q x)*(2*Q y+Q x) = 756*y^2-189*x^2+2700 := by
    unfold Q
    unfold F at h
    linear_combination -4*h
  have hp : 0 < 756*y^2-189*x^2+2700 := by
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ x) (by omega : x ≤ 2*y)]
  have hg := large_gap x y hy' hx
  obtain ⟨u,hu'⟩ := multiple x
  obtain ⟨v,hv'⟩ := multiple y
  have hs : 0 < 2*Q y+Q x := by omega
  have hd : 0 < 2*Q y-Q x := pos_of_mul_pos_left (by rw [id]; exact hp) hs.le
  have hd' : 3 ≤ 2*Q y-Q x := by omega
  linarith [mul_le_mul_of_nonneg_right hd' hs.le]

#print axioms six_exclusion
end ProofFrontier
