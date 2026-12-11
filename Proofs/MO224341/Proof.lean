import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-224341
-- Arnold Neumaier · https://mathoverflow.net/questions/224341
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_224341
def sign (b : Bool) : ℝ := if b then 1 else -1
def form (a b : ℝ) (v : Bool × Bool) : ℝ :=
  a*(sign v.1)^2 + 2*b*(sign v.1)*(sign v.2) - a*(sign v.2)^2
noncomputable def count (a b : ℝ) : ℕ :=
  (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v)).card
theorem main : ∀ a b : ℝ, 2 ≤ count a b ∧ (b ≠ 0 → count a b = 2) := by
  intro a b
  have all : (Finset.univ : Finset (Bool × Bool)) =
      {(false,false),(false,true),(true,false),(true,true)} := by decide
  unfold count
  rw [all]
  rcases lt_trichotomy b 0 with h|h|h
  · have neg : 2*b < 0 := by linarith
    norm_num [Finset.filter_insert, Finset.filter_singleton,form,sign,show ¬0 ≤ 2*b by linarith,
      show 0 ≤ -(2*b) by linarith]
  · subst b
    norm_num [Finset.filter_insert, Finset.filter_singleton,form,sign]
  · norm_num [Finset.filter_insert, Finset.filter_singleton,form,sign,show 0 ≤ 2*b by linarith,
      show ¬0 ≤ -(2*b) by linarith]

#print axioms main
end OMA.S_mo_224341
end
