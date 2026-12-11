import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-126549
-- Michael Brown · https://mathoverflow.net/questions/126549
section

namespace OMA.S_mo_126549
open MeasureTheory Set
open scoped ENNReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (fX fY : ℝ → ℝ≥0∞), Measurable X → Measurable Y →
    Measurable fX → Measurable fY →
    (∀ S : Set ℝ, MeasurableSet S → P (X ⁻¹' S) = ∫⁻ t in S, fX t) →
    (∀ S : Set ℝ, MeasurableSet S → P (Y ⁻¹' S) = ∫⁻ t in S, fY t) →
    ∀ β a ε : ℝ, 1 < β → 0 < a → 0 < ε →
    (∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ Y ω ∧ Y ω ≤ β * X ω) →
    (∫⁻ t in Icc a (a * (1 + ε)), fY t) ≤ ∫⁻ t in Icc (a / β) (a * (1 + ε)), fX t := by
  intro Ω _ P _ X Y fX fY _ _ _ _ lawX lawY β a ε hβ _ _ bound
  rw [← lawY _ measurableSet_Icc, ← lawX _ measurableSet_Icc]
  apply measure_mono_ae
  filter_upwards [bound] with ω h
  intro y
  exact ⟨(div_le_iff₀ (by linarith : 0 < β)).mpr
    (by rw [mul_comm]; exact y.1.trans h.2.2), h.2.1.trans y.2⟩

#print axioms main
end OMA.S_mo_126549
end
