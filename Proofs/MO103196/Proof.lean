import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-103196
-- Alexander Chervov · https://mathoverflow.net/questions/103196
section

namespace OMA.S_mo_103196

open Polynomial

def weight (q : (ZMod 2)[X]) : ℕ := q.support.card

noncomputable def f (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 3 + X ^ 2 + X + 1

noncomputable def g (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

private theorem bump (p q : (ZMod 2)[X]) :
    weight (p+q) ≤ weight p + weight q :=
  (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

private theorem small (n k : ℕ) :
    weight ((X : (ZMod 2)[X]) ^ (n+1) + X ^ n + X ^ k + 1) ≤ 4 := by
  apply (bump _ _).trans
  have h := bump ((X : (ZMod 2)[X]) ^ (n+1) + X ^ n) (X ^ k)
  have t := bump ((X : (ZMod 2)[X]) ^ (n+1)) (X ^ n)
  have one : (1 : (ZMod 2)[X]).support = {0} := by simpa only [pow_zero] using (support_X_pow (R := ZMod 2) 0)
  simp [weight, one] at h t ⊢
  omega

theorem main : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by
  intro N hN
  have two : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
      (show (2 : ZMod 2) = 0 by decide)
  have F : f N * (X+1) = X^(N+1)+X^N+X^4+1 := by
    calc
      _ = X^(N+1)+X^N+X^4+1 + 2*(X+X^2+X^3) := by unfold f; ring
      _ = _ := by rw [two,zero_mul,add_zero]
  have H : g N * (X+1) = X^(N+1)+X^N+X^5+1 := by
    calc
      _ = X^(N+1)+X^N+X^5+1 + 2*(X+X^2+X^3+X^4) := by unfold g; ring
      _ = _ := by rw [two,zero_mul,add_zero]
  have low : ({0,1,2,3} : Finset ℕ) ⊆ (f N).support := by
    intro i hi
    have lt : i ≤ 3 := by simp at hi; omega
    have ne : i ≠ N := by omega
    simp only [mem_support_iff, f, coeff_add, coeff_X_pow, if_neg ne]
    interval_cases i <;> norm_num [coeff_X,coeff_one]
  have high : ({0,1,2,3,4} : Finset ℕ) ⊆ (g N).support := by
    intro i hi
    have lt : i ≤ 4 := by simp at hi; omega
    have ne : i ≠ N := by omega
    simp only [mem_support_iff, g, coeff_add, coeff_X_pow, if_neg ne]
    interval_cases i <;> norm_num [coeff_X,coeff_one]
  refine ⟨fun e ↦ ?_,?_⟩
  · have h := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) e
    simp at h
  rw [F,H]
  have a : 4 ≤ weight (f N) := Finset.card_le_card low
  have b : 5 ≤ weight (g N) := Finset.card_le_card high
  exact lt_of_le_of_lt (add_le_add (small N 4) (small N 5)) (by omega)

#print axioms main
end OMA.S_mo_103196
end
