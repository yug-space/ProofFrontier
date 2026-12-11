import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-275343
-- THC · https://mathoverflow.net/questions/275343
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_275343

open scoped Matrix

theorem main : ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ j, Even (∑ i : Fin n, A i j)) → A.det ≠ 1 ∧ A.det ≠ -1 := by
  intro n hn A col
  have nonunit : ¬ IsUnit A.det := by
    intro h
    let v := (fun _ : Fin n ↦ (1:ℤ)) ᵥ* A
    have even (j : Fin n) : Even (v j) := by
      simpa [v,Matrix.vecMul,dotProduct] using col j
    let j : Fin n := ⟨0,hn⟩
    have e : Even ((v ᵥ* A⁻¹) j) := by
      unfold Matrix.vecMul dotProduct
      rw [even_iff_two_dvd]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (even_iff_two_dvd.mp (even i)) _
    unfold v at e
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ h,Matrix.vecMul_one] at e
    norm_num at e
  constructor <;> intro e <;> apply nonunit <;> rw [e] <;> simp

#print axioms main
end OMA.S_mo_275343
end
