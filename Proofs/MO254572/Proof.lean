import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-254572
-- Moonwalker · https://mathoverflow.net/questions/254572
section
namespace OMA.S_mo_254572

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

open Topology
theorem main : ∀ (n m : ℕ) (S : Finset (Space n)) (z : Space n), z ∉ S →
    ∀ (H : Space n → ℝ) (B : ℝ), ∃ f : Space n → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ x ∈ S, f x = 0 ∧ ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) ∧
      B < |f z - H z| := by
  intro n m S z hz H B
  have neigh : (↑S : Set (Space n))ᶜ ∈ 𝓝 z :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  obtain ⟨g,supp,_,smooth,_,one⟩ := exists_contDiff_tsupport_subset (n := ⊤) neigh
  let c := H z + |B| + 1
  let f := fun x ↦ c * g x
  have sub : tsupport f ⊆ tsupport g :=
    tsupport_mul_subset_right (f := fun _ ↦ c) (g := g)
  refine ⟨f,contDiff_const.mul smooth,?_,?_⟩
  · intro x hx
    have outside : x ∉ tsupport f := fun h ↦ supp (sub h) hx
    constructor
    · exact image_eq_zero_of_notMem_tsupport outside
    · intro k _
      by_contra ne
      exact outside (support_iteratedFDeriv_subset (𝕜 := ℝ) k ne)
  · dsimp only [f,c]
    rw [one,mul_one]
    exact lt_of_lt_of_le (by linarith [le_abs_self B]) (le_abs_self _)

#print axioms main
end OMA.S_mo_254572
end
