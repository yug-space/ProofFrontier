import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-111562
-- dima · https://mathoverflow.net/questions/111562
section
namespace OMA.S_mo_111562

def Θ := Set.Ioo (-(1/4):ℝ) (1/4)
def y (i : Fin 3) : ℝ := ![-1,0,1] i

theorem main : sSup ((fun t : ℝ => ‖t - 0‖) '' {t ∈ Θ | |t - 0| ≤ 2}) = 1/4 ∧
  ∀ a ∈ Set.Ioo (1/4:ℝ) 1, ∃ p : ℝ → Fin 3 → ℝ,
    (∀ θ ∈ Θ, (∀ i, 0 < p θ i ∧ |y i - θ| ≤ 2 ∧ DifferentiableAt ℝ (fun t => p t i) θ) ∧
      (∑ i, p θ i) = 1 ∧ (∑ i, y i * p θ i) = θ) ∧
    (∑ i, (deriv (fun t => p t i) 0)^2 / p 0 i)⁻¹ = a := by
  constructor
  · apply le_antisymm
    · apply csSup_le
      · refine ⟨_,0,⟨?_,?_⟩,rfl⟩ <;> norm_num [Θ]
      rintro _ ⟨t,⟨ht,_⟩,rfl⟩
      change ‖t - 0‖ ≤ 1/4
      rw [sub_zero,Real.norm_eq_abs,abs_le]
      exact ⟨ht.1.le,ht.2.le⟩
    · by_contra! h
      obtain ⟨t,lt,hi⟩ := exists_between (max_lt h (show (0:ℝ) < 1/4 by norm_num))
      obtain ⟨low,pos⟩ := max_lt_iff.mp lt
      have mem : ‖t-0‖ ∈ (fun x : ℝ ↦ ‖x - 0‖) '' {x ∈ Θ | |x - 0| ≤ 2} := by
        refine ⟨t,⟨⟨by linarith,hi⟩,?_⟩,rfl⟩
        rw [sub_zero,abs_of_pos pos]; linarith
      have bnd : BddAbove ((fun x : ℝ ↦ ‖x - 0‖) '' {x ∈ Θ | |x - 0| ≤ 2}) := by
        refine ⟨2,?_⟩
        rintro _ ⟨x,⟨_,hx⟩,rfl⟩
        simpa only [Real.norm_eq_abs] using hx
      have hle := le_csSup bnd mem
      rw [sub_zero,Real.norm_eq_abs,abs_of_pos pos] at hle
      exact low.not_ge hle
  intro a ha
  obtain ⟨lo,hi⟩ := ha
  refine ⟨fun t ↦ ![(a-t)/2,1-a,(a+t)/2],?_,?_⟩
  · intro θ h
    obtain ⟨h₁,h₂⟩ := h
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [y,abs_le] <;>
        (repeat' apply And.intro) <;> first | fun_prop | linarith
    · simp [Fin.sum_univ_succ]; ring
    · simp [Fin.sum_univ_succ,y]; ring
  · have a0 : a ≠ 0 := by linarith
    have ha1 : deriv (fun t : ℝ ↦ (a-t)/2) 0 = -1/2 := by
      simp [(((hasDerivAt_id' (0 : ℝ)).const_sub a).div_const 2).deriv]
    have ha2 : deriv (fun t : ℝ ↦ (a+t)/2) 0 = 1/2 := by
      simp [(((hasDerivAt_id' (0 : ℝ)).const_add a).div_const 2).deriv]
    simp [Fin.sum_univ_succ,ha1,ha2]
    field_simp
    ring

#print axioms main
end OMA.S_mo_111562
end
