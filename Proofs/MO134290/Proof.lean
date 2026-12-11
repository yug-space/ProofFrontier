import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-134290
-- Stefan Kohl · https://mathoverflow.net/questions/134290
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section

namespace OMA.S_mo_134290

theorem main : ∀ a : ℝ, a = (9 - Real.sqrt 89) / 4 → ∀ p : ℝ → ℝ,
    (∀ x, p x = a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a) →
    p 1 = 1 ∧ p 2 = 1 ∧ p 3 = p (3 - p 2) + p (3 - p 1) ∧
    deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) + deriv p (3 - p 1) * (1 - deriv p 1) ∧
    ∀ x : ℝ, x ≤ 3 → 0 < p x := by
  intro a ha p hp
  have eq : 2*a^2-9*a-1 = 0 := by
    rw [ha]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 89)]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 89)
  have na : a ≤ 0 := by nlinarith [Real.sqrt_nonneg 89]
  have la : -1/4 ≤ a := by nlinarith [Real.sqrt_nonneg 89]
  have p1 : p 1 = 1 := by rw [hp]; ring
  have p2 : p 2 = 1 := by rw [hp]; ring
  have dp (x : ℝ) : deriv p x = a*(3*x^2)+(1/2-6*a)*(2*x)+(11*a-3/2) := by
    rw [funext hp]
    have d := hasDerivAt_id' x
    have h := (((((d.pow 3).const_mul a).add ((d.pow 2).const_mul (1/2-6*a))).add
      (d.const_mul (11*a-3/2))).add_const 2).sub_const (6*a)
    convert h.deriv using 1
    all_goals norm_num
  refine ⟨p1,p2,?_,?_,?_⟩
  · rw [p2,p1,show (3:ℝ)-1=2 by norm_num,p2,hp]; ring
  · rw [p2,p1,show (3:ℝ)-1=2 by norm_num,dp,dp,dp]
    nlinarith only [eq]
  intro x hx
  rw [hp]
  have nn : 0 ≤ 1/2 + a*(x-3) := by nlinarith
  by_cases h : 0 ≤ (x-1)*(x-2)
  · nlinarith only [mul_nonneg h nn]
  · have lo : 1 ≤ x := by nlinarith
    have hi : 1/2+a*(x-3) ≤ 1 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (x-3/2)) nn,hi]

#print axioms main
end OMA.S_mo_134290
end
