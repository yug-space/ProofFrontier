import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace Erdos23.RegularParameters

/-- The integer eigenvalue and multiplicity constraints for a nontrivial
triangle-free strongly regular graph in the open middle-density band. -/
theorem middle_parameters (N k μ : ℕ) (hk : 0 < k) (hm : 0 < μ)
    (paths : μ * N + k = μ * (k+1) + k^2)
    (low : 1243 * N < 5000 * k) (high : 10000 * k < 3197 * N)
    (spectrum : 2*k+μ = μ*N ∨ ∃ r g : ℕ,
      k = μ*(r+1)+r^2 ∧ k+N*r = r+(2*r+μ)*g) :
    (N = 10 ∧ k = 3 ∧ μ = 1) ∨ (N = 16 ∧ k = 5 ∧ μ = 2) := by
  rcases spectrum with conference | ⟨r,g,deg,mult⟩
  · have eq : k * (k+μ) = k*3 := by nlinarith only [paths, conference]
    have small : k+μ = 3 := Nat.eq_of_mul_eq_mul_left hk eq
    have : k ≤ 2 := by omega
    have : μ ≤ 2 := by omega
    interval_cases k <;> interval_cases μ <;> omega
  have rr : r ≤ 2 := by
    by_contra! hb
    have hk' : 4*μ+1 ≤ k := by
      nlinarith [Nat.mul_le_mul_left μ (show 4 ≤ r+1 by omega),
        Nat.mul_self_le_mul_self hb]
    have hn : 5*k+1 ≤ N := by
      by_contra! h
      have h₁ := Nat.mul_le_mul_left μ (show N ≤ 5*k by omega)
      have h₂ := Nat.mul_le_mul_left k hk'
      nlinarith only [h₁,h₂,paths,hm]
    omega
  interval_cases r
  · simp at deg
    subst k
    have eq : μ * N = μ * (2*μ) := by nlinarith only [paths]
    have := Nat.eq_of_mul_eq_mul_left hm eq
    omega
  · have hdeg : k = 2*μ+1 := by nlinarith only [deg]
    have eq : μ * N = μ * (3*k+1) := by
      rw [hdeg] at paths ⊢
      nlinarith only [paths]
    have hn := Nat.eq_of_mul_eq_mul_left hm eq
    have bounded : μ ≤ 3 := by omega
    interval_cases μ <;> simp_all
    omega
  · have hdeg : k = 3*μ+4 := by nlinarith only [deg]
    have eq : μ*N = μ*(12*μ+26)+12 := by rw [hdeg] at paths; nlinarith only [paths]
    have hn : 12*μ+27 ≤ N := by
      by_contra! h
      have h' := Nat.mul_le_mul_left μ (show N ≤ 12*μ+26 by omega)
      omega
    have h' := Nat.mul_le_mul_left μ hn
    nlinarith only [h', eq, low, hdeg, hn]

/-- Instantiate the path-count identity from Mathlib's strongly regular graph API. -/
theorem graph_parameters {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N k μ : ℕ} (regular : G.IsSRGWith N k 0 μ) (hm : 0 < μ)
    (low : 1243 * N < 5000 * k) (high : 10000 * k < 3197 * N)
    (spectrum : 2*k+μ = μ*N ∨ ∃ r g : ℕ,
      k = μ*(r+1)+r^2 ∧ k+N*r = r+(2*r+μ)*g) :
    (N = 10 ∧ k = 3 ∧ μ = 1) ∨ (N = 16 ∧ k = 5 ∧ μ = 2) := by
  have hk : 0 < k := by omega
  apply middle_parameters N k μ hk hm _ low high spectrum
  have h := SimpleGraph.IsSRGWith.param_eq G regular (by omega)
  simp only [Nat.sub_zero] at h
  have h₁ : k-1+1 = k := by omega
  have h₂ : N-k-1+1+k = N := by omega
  nlinarith only [h, congrArg (k*·) h₁, congrArg (μ*·) h₂]

#print axioms middle_parameters
end Erdos23.RegularParameters
