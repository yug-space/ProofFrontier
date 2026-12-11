import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-141970
-- Binzhou Xia · https://mathoverflow.net/questions/141970
-- Credit: @t1c1
section

namespace OMA.S_mo_141970

open Matrix

def IsZMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j ≤ 0

def IsNonsingularMMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsZMatrix A ∧ IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → IsZMatrix A →
    (fun _ => (1 : ℝ)) ᵥ* A = (fun _ => 1) → IsNonsingularMMatrix A := by
  intro n A sym z col
  have row (i : Fin n) : ∑ j, A i j = 1 := by
    have h := congrFun col i
    simpa only [vecMul, dotProduct, one_mul, sym.apply i] using h
  have positive (x : Fin n → ℝ) (h : ∀ i, 0 ≤ (A *ᵥ x) i) (i : Fin n) : 0 ≤ x i := by
    obtain ⟨k,_,lo⟩ := Finset.exists_min_image Finset.univ x ⟨i,Finset.mem_univ _⟩
    refine (h k).trans (le_trans ?_ (lo i (Finset.mem_univ _)))
    calc
      _ = ∑ j, A k j*x j := rfl
      _ ≤ ∑ j, A k j*x k := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases e : k = j
        · rw [e]
        exact mul_le_mul_of_nonpos_left (lo j hj) (z k j e)
      _ = x k := by rw [← Finset.sum_mul,row,one_mul]
  have unit : IsUnit A := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y h
    funext i
    apply le_antisymm
    · exact sub_nonneg.mp (positive (y-x) (by simp [mulVec_sub,h]) i)
    · exact sub_nonneg.mp (positive (x-y) (by simp [mulVec_sub,h]) i)
  refine ⟨z,unit,?_⟩
  intro i j
  have t := positive (A⁻¹ *ᵥ Pi.single j 1) (by
    rw [mulVec_mulVec,mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp unit),one_mulVec]
    intro k
    simp [Pi.single_apply]
    split <;> norm_num) i
  rw [mulVec_single_one] at t
  exact t

#print axioms main
end OMA.S_mo_141970
end
