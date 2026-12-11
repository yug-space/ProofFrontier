import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-320464
-- Turbo · https://mathoverflow.net/questions/320464
-- Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.
section
namespace OMA.S_mo_320464

theorem main : ∀ (p : Polynomial ℤ) (a b : ℤ), Irreducible p →
    ((Finset.Icc a b).filter fun x => p.eval x = 0).card ≤ 1 := by
  intro p a b hp
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have div : Polynomial.X - Polynomial.C x ∣ p :=
    Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hx).2
  have rev := (Polynomial.irreducible_X_sub_C x).dvd_symm hp div
  have dy : Polynomial.X - Polynomial.C y ∣ p :=
    Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hy).2
  have h := Polynomial.dvd_iff_isRoot.mp (dy.trans rev)
  simpa [Polynomial.IsRoot,sub_eq_zero,eq_comm] using h

#print axioms main
end OMA.S_mo_320464
end
