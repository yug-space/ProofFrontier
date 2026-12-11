import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-322767
-- Gagar · https://mathoverflow.net/questions/322767
section
namespace OMA.S_mo_322767
open MeasureTheory ProbabilityTheory Set

open Filter
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (p : ℝ), 0 < p → (∀ n, MeasurableSet (A n)) → iIndepSet A P →
    (∀ n, P (A n) = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-p))) →
    P {ω | ∀ N : ℕ, ∃ n ≥ N, ω ∈ A n} = if p ≤ 1 then 1 else 0 := by
  intro Ω _ P _ A p _ meas indep law
  have event : {ω | ∀ N : ℕ, ∃ n ≥ N, ω ∈ A n} = limsup A atTop := by
    ext ω
    simp [mem_limsup_iff_frequently_mem, frequently_atTop]
  rw [event]
  let f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)
  have pos (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have crit : Summable f ↔ -p < -1 :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)^(-p)) 1).trans Real.summable_nat_rpow
  split_ifs with h
  · apply measure_limsup_eq_one meas indep
    by_contra bad
    have t := ENNReal.summable_toReal bad
    have u : Summable f := t.congr (fun i ↦ by rw [law]; exact ENNReal.toReal_ofReal (pos i))
    linarith [crit.mp u]
  · apply measure_limsup_atTop_eq_zero
    simp_rw [law]
    rw [← ENNReal.ofReal_tsum_of_nonneg pos (crit.mpr (by linarith))]
    exact ENNReal.ofReal_ne_top

#print axioms main
end OMA.S_mo_322767
end
