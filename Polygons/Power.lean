import Polygons.Base

/-! # The simultaneous power action on complex roots of unity

We extend the automorphism of a cyclotomic field first to the polynomial algebra
on a transcendence basis, and then to its algebraic closure.
-/

noncomputable section
namespace Polygons

/-- Integer powers of a circle point multiply the angle in turns. -/
theorem pt_pow (x : ℝ) (n : ℕ) : (pt x)^n = pt (n*x) := by
  unfold pt
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- The vertices at shift zero are roots of unity. -/
theorem pt_order (m i : ℕ) (hm : 0 < m) : pt (start 0 m i)^m = 1 := by
  rw [pt_pow, start, add_zero, mul_div_cancel₀ _ (by positivity)]
  unfold pt
  push_cast
  rw [mul_comm]
  exact Complex.exp_nat_mul_two_pi_mul_I i

private theorem extend_aut {K : Type} [Field K] [Algebra K ℂ] (τ : K ≃+* K) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (τ x) := by
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K ℂ
  let A := Algebra.adjoin K (Set.range (Subtype.val : S → ℂ))
  let e : MvPolynomial S K ≃ₐ[K] A := hS.1.aevalEquiv
  let u : A ≃+* A := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv S τ).trans e.toRingEquiv)
  have hu (x : K) : u (algebraMap K A x) = algebraMap K A (τ x) := by
    change e ((MvPolynomial.mapEquiv S τ) (e.symm (algebraMap K A x))) = _
    rw [e.symm.commutes, MvPolynomial.mapEquiv_apply, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq]
    exact e.commutes (τ x)
  let _ : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hS
  refine ⟨(IsAlgClosure.equivOfEquiv ℂ ℂ u).toRatAlgEquiv, ?_⟩
  intro x
  rw [RingEquiv.coe_toRatAlgEquiv, IsScalarTower.algebraMap_apply K A ℂ x,
    IsAlgClosure.equivOfEquiv_algebraMap, hu, ← IsScalarTower.algebraMap_apply]

/-- A single rational automorphism acts by the prescribed power on every Nth root. -/
theorem galois_power (N r : ℕ) (hN : 0 < N) (hr : r.Coprime N) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ z : ℂ, z ^ N = 1 → σ z = z ^ r := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let K := CyclotomicField N ℚ
  let _ : IsCyclotomicExtension {N} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := N) (K := ℚ)
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra K ℂ := f.toRingHom.toAlgebra
  let ζ := IsCyclotomicExtension.zeta N ℚ K
  have hζ : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ K
  let τ := IsCyclotomicExtension.fromZetaAut (hζ.pow_of_coprime r hr)
    (Polynomial.cyclotomic.irreducible_rat hN)
  have hτ : τ ζ = ζ ^ r := IsCyclotomicExtension.fromZetaAut_spec _ _
  obtain ⟨σ, hσ⟩ := extend_aut τ.toRingEquiv
  have he : σ (algebraMap K ℂ ζ) = (algebraMap K ℂ ζ)^r := by
    rw [hσ]
    change algebraMap K ℂ (τ ζ) = _
    rw [hτ, map_pow]
  have hw := hζ.map_of_injective (algebraMap K ℂ).injective
  refine ⟨σ, ?_⟩
  intro z hz
  obtain ⟨i, _, rfl⟩ := hw.eq_pow_of_pow_eq_one hz
  rw [map_pow, he, pow_right_comm]

end Polygons
