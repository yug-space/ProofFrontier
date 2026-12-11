import TierA.FlagCertificates.Replay.Types
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Soundness of integer dual combination for counts of the 107 atlas types. -/
namespace FlagDual
open Finset
open scoped BigOperators

abbrev Histogram := Fin 107 → ℕ

/-- Unnormalized sum of a coefficient row over the induced-seven-set histogram. -/
def evaluation (row : Row) (hist : Histogram) : ℤ :=
  ∑ j : Fin 107, row.coefficients.value j * (hist j : ℤ)

/-- The graph-theoretic input for one exported coefficient row. -/
def Row.satisfied (row : Row) (hist : Histogram) : Prop :=
  if row.descriptor.isEquality then evaluation row hist = 0 else evaluation row hist ≤ 0

private theorem scale_nonnegative (t : Term) {m d : ℕ} (valid : t.valid m d = true)
    (ineq : t.row.descriptor.isEquality = false) : 0 ≤ t.scaled := by
  cases h : t.row.descriptor <;> simp_all [Term.valid, Descriptor.isEquality]

private theorem evaluated_combination (terms : List Term) (hist : Histogram) {m d : ℕ}
    (ok : ∀ t ∈ terms, t.valid m d = true)
    (h : ∀ t ∈ terms, t.row.satisfied hist) :
    ∑ j : Fin 107, total terms j * (hist j : ℤ) ≤ 0 := by
  induction terms with
  | nil => simp [total]
  | cons t ts ih =>
    have tail := ih (fun a ha => ok a (List.mem_cons_of_mem t ha))
      (fun a ha => h a (List.mem_cons_of_mem t ha))
    have head := h t (List.mem_cons_self ..)
    have tv := ok t (List.mem_cons_self ..)
    have headBound : t.scaled * evaluation t.row hist ≤ 0 := by
      cases eq : t.row.descriptor.isEquality with
      | false =>
        exact mul_nonpos_of_nonneg_of_nonpos (scale_nonnegative t tv eq)
          (by simpa [Row.satisfied, eq] using head)
      | true =>
        have zero : evaluation t.row hist = 0 := by simpa [Row.satisfied, eq] using head
        simp [zero]
    have cons (j : Fin 107) : total (t :: ts) j =
        t.scaled * t.row.coefficients.value j + total ts j := by simp [total]
    simp only [cons, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    exact add_nonpos headBound tail

theorem certificate_excludes_histogram (c : Certificate) (ok : c.valid = true)
    (hist : Histogram) (nonempty : ∃ j, 0 < hist j) (rows : ∀ t ∈ c.terms, t.row.satisfied hist) : False := by
  have full := ok
  simp only [Certificate.valid, Bool.and_eq_true, List.all_eq_true] at full
  have positive (j : Fin 107) : 0 < total c.terms j :=
    of_decide_eq_true (full.2 _ (List.mem_range.mpr j.isLt))
  have bad := evaluated_combination c.terms hist full.1.2 rows
  have pos : 0 < ∑ j : Fin 107, total c.terms j * (hist j : ℤ) := by
    obtain ⟨j,hj⟩ := nonempty
    apply Finset.sum_pos' (fun i _ => mul_nonneg (positive i).le (Nat.cast_nonneg _))
    exact ⟨j, mem_univ _, mul_pos (positive j) (by exact_mod_cast hj)⟩
  exact (not_lt_of_ge bad) pos

#print axioms certificate_excludes_histogram
end FlagDual
