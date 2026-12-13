import Mathlib

/-! # The six terms of the normalized chord determinant

The common square-root denominator makes complementary triples reciprocal.
The difference of the two sums is the determinant of the three line equations.
-/

noncomputable section
namespace Polygons

/-- The six terms from three ordered pairs of endpoints, with common denominator R. -/
def six (A B C D E F R : ℂ) : Fin 6 → ℂ :=
  ![A*C*D/R, B*C*D/R, C*E*F/R, D*E*F/R, E*A*B/R, F*A*B/R]

private theorem six_prod {A B C D E F R : ℂ} (nr : R ≠ 0)
    (sq : R^2 = A*B*C*D*E*F) : ∏ i, six A B C D E F R i = 1 := by
  rw [Fin.prod_univ_six]
  simp only [six, Matrix.cons_val]
  field_simp
  calc
    _ = (A*B*C*D*E*F)^3 := by ring
    _ = _ := by rw [← sq]; ring

private theorem complementary {R : ℂ} (nr : R ≠ 0) (U V : ℂ) (hu : U * V = R^2) :
    (U/R)⁻¹ = V/R := by
  apply inv_eq_of_mul_eq_one_right
  rw [div_mul_div_comm, hu, ← pow_two, div_self (pow_ne_zero _ nr)]

private theorem six_sum {A B C D E F R p q : ℂ} (nr : R ≠ 0)
    (sq : R^2 = A*B*C*D*E*F) (eq1 : p+A*B*q=A+B)
    (eq2 : p+C*D*q=C+D) (eq3 : p+E*F*q=E+F) :
    ∑ i, six A B C D E F R i = ∑ i, (six A B C D E F R i)⁻¹ := by
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [six, Matrix.cons_val]
  rw [complementary nr (A*C*D) (B*E*F) (by rw [sq]; ac_rfl),
    complementary nr (B*C*D) (A*E*F) (by rw [sq]; ac_rfl),
    complementary nr (C*E*F) (D*A*B) (by rw [sq]; ac_rfl),
    complementary nr (D*E*F) (C*A*B) (by rw [sq]; ac_rfl),
    complementary nr (E*A*B) (F*C*D) (by rw [sq]; ac_rfl),
    complementary nr (F*A*B) (E*C*D) (by rw [sq]; ac_rfl)]
  simp only [← add_div]
  congr 1
  linear_combination (E*F - C*D) * eq1 + (A*B - E*F) * eq2 + (C*D - A*B) * eq3

private theorem no_reciprocal {R U V a b : ℂ} (nr : R ≠ 0) (ne : a ≠ b)
    (h : U*V*b = R^2*a) : U/R * (V/R) ≠ 1 := by
  intro he
  rw [div_mul_div_comm, ← pow_two, div_eq_one_iff_eq (pow_ne_zero _ nr)] at he
  rw [he] at h
  exact ne (mul_left_cancel₀ (pow_ne_zero _ nr) h.symm)

private theorem six_sep {A B C D E F R : ℂ} (nr : R ≠ 0) (sq : R^2 = A*B*C*D*E*F)
    (s12 : A*B ≠ C*D) (s13 : A*B ≠ E*F) (s23 : C*D ≠ E*F)
    (d12 : A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D)
    (d13 : A ≠ E ∧ A ≠ F ∧ B ≠ E ∧ B ≠ F)
    (d23 : C ≠ E ∧ C ≠ F ∧ D ≠ E ∧ D ≠ F) :
    ∀ i j, i ≠ j → six A B C D E F R i * six A B C D E F R j ≠ 1 := by
  obtain ⟨ac, ad, bc, bd⟩ := d12
  obtain ⟨ae, af, be, bf⟩ := d13
  obtain ⟨ce, cf, de, df⟩ := d23
  suffices aux : ∀ i j, i < j → six A B C D E F R i * six A B C D E F R j ≠ 1 by
    intro i j h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact aux i j hij
    · rw [mul_comm]
      exact aux j i hji
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp only [six]
  · apply no_reciprocal nr s23
    rw [sq]; ac_rfl
  · apply no_reciprocal nr bc.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr bd.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr af
    rw [sq]; ac_rfl
  · apply no_reciprocal nr ae
    rw [sq]; ac_rfl
  · apply no_reciprocal nr ac.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr ad.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr bf
    rw [sq]; ac_rfl
  · apply no_reciprocal nr be
    rw [sq]; ac_rfl
  · apply no_reciprocal nr s13.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr de.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr df.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr ce.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr cf.symm
    rw [sq]; ac_rfl
  · apply no_reciprocal nr s12
    rw [sq]; ac_rfl

/-- The normalized terms multiply to one and sum to the sum of their inverses.
Different sides and distinct endpoints exclude every reciprocal pair. -/
theorem six_algebra {A B C D E F R p q : ℂ} (nr : R ≠ 0) (sq : R^2 = A*B*C*D*E*F)
    (eq1 : p+A*B*q=A+B) (eq2 : p+C*D*q=C+D) (eq3 : p+E*F*q=E+F)
    (s12 : A*B ≠ C*D) (s13 : A*B ≠ E*F) (s23 : C*D ≠ E*F)
    (d12 : A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D)
    (d13 : A ≠ E ∧ A ≠ F ∧ B ≠ E ∧ B ≠ F)
    (d23 : C ≠ E ∧ C ≠ F ∧ D ≠ E ∧ D ≠ F) :
    let z := six A B C D E F R
    (∏ i, z i = 1) ∧ (∑ i, z i = ∑ i, (z i)⁻¹) ∧
      (∀ i j, i ≠ j → z i * z j ≠ 1) :=
  ⟨six_prod nr sq, six_sum nr sq eq1 eq2 eq3, six_sep nr sq s12 s13 s23 d12 d13 d23⟩

end Polygons
