import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

open Finset
namespace Erdos23.BinaryWalsh

abbrev Cube (r : ℕ) := Fin r → ZMod 2

def dot {r : ℕ} (k x : Cube r) := ∑ i, k i * x i

def sign {r : ℕ} (k x : Cube r) : ℚ := if dot k x = 0 then 1 else -1

@[simp] theorem sign_zero {r : ℕ} (x : Cube r) : sign 0 x = 1 := by simp [sign, dot]

theorem sign_comm {r : ℕ} (k x : Cube r) : sign k x = sign x k := by
  have h : dot k x = dot x k := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [sign, h]

theorem sign_add {r : ℕ} (k x y : Cube r) : sign k (x+y) = sign k x * sign k y := by
  have h : dot k (x+y) = dot k x + dot k y := by simp [dot, mul_add, sum_add_distrib]
  unfold sign
  rw [h]
  exact (show ∀ a b : ZMod 2, (if a+b=0 then (1:ℚ) else -1) =
    (if a=0 then (1:ℚ) else -1)*(if b=0 then (1:ℚ) else -1) by decide +kernel) _ _

theorem orthogonal {r : ℕ} (x : Cube r) :
    (∑ k : Cube r, sign k x) = if x = 0 then (Fintype.card (Cube r) : ℚ) else 0 := by
  classical
  by_cases h : x = 0
  · subst x; simp [sign, dot]
  rw [if_neg h]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! no; exact h (funext no)
  let e : Cube r := Pi.single i 1
  have he : sign e x = -1 := by
    have hd : dot e x = x i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
      · simp
    simp [sign, hd, hi]
  have hh := Equiv.sum_comp (Equiv.addRight e) (fun k : Cube r ↦ sign k x)
  change (∑ k : Cube r, sign (k+e) x) = ∑ k : Cube r, sign k x at hh
  have shift (k : Cube r) : sign (k+e) x = -sign k x := by
    rw [sign_comm, sign_add, sign_comm x e, he, sign_comm x k]; ring
  simp_rw [shift, sum_neg_distrib] at hh
  linarith

def coeff {r : ℕ} (s : Finset (Cube r)) (k : Cube r) : ℚ := ∑ x ∈ s, sign k x

@[simp] theorem coeff_zero {r : ℕ} (s : Finset (Cube r)) : coeff s 0 = s.card := by
  simp [coeff]

private theorem add_eq_zero_iff {r : ℕ} (x y : Cube r) : x+y=0 ↔ x=y := by
  have hn : -y = y := by funext i; change -y i = y i; exact CharTwo.neg_eq _
  rw [_root_.add_eq_zero_iff_eq_neg, hn]

theorem parseval {r : ℕ} (s : Finset (Cube r)) :
    ∑ k : Cube r, (coeff s k)^2 = (Fintype.card (Cube r) : ℚ) * s.card := by
  classical
  simp only [coeff, sq, sum_mul, mul_sum, ← sign_add]
  rw [sum_comm]
  simp_rw [show ∀ x : Cube r, (∑ k : Cube r, ∑ y ∈ s, sign k (y+x)) =
    ∑ y ∈ s, (if x=y then (Fintype.card (Cube r) : ℚ) else 0) from fun x ↦ by
      rw [sum_comm]; simp_rw [orthogonal, add_eq_zero_iff]; simp [eq_comm]]
  simp [mul_comm]

theorem triple_zero {r : ℕ} (a b c : Finset (Cube r))
    (free : ∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ c, x+y+z ≠ 0) :
    ∑ k : Cube r, coeff a k*coeff b k*coeff c k = 0 := by
  classical
  simp only [coeff, sum_mul, mul_sum, ← sign_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [sum_comm]
  apply sum_eq_zero
  intro y hy
  rw [sum_comm]
  apply sum_eq_zero
  intro z hz
  rw [orthogonal, if_neg (free z hz y hy x hx)]

end Erdos23.BinaryWalsh
