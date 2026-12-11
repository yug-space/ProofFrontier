import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-242487
-- A.C. · https://mathoverflow.net/questions/242487
section
namespace OMA.S_mo_242487

theorem main : ∀ R : ℕ → ℕ → Bool,
    (∃ l : List ℕ, l.Nodup ∧ ∀ i, i ∈ l ↔ ∃ w, R i w = true) ∨
    (∃ f : ℕ → ℕ, Function.Injective f ∧
      (∀ i, (∃ w, R i w = true) ↔ ∃ m, f m = i) ∧
      ∃ D : ℕ → ℕ → ℕ → Bool, ∀ m i, f m = i ↔ ∃ t, D m i t = true) := by
  intro R
  let p := fun i ↦ ∃ w, R i w = true
  rcases (Set.ofPred p).finite_or_infinite with h|h
  · left
    exact ⟨h.toFinset.toList, Finset.nodup_toList _, fun i ↦ by simp [p]⟩
  · right
    refine ⟨Nat.nth p,Nat.nth_injective h,?_,fun m i _ ↦ decide (Nat.nth p m = i),?_⟩
    · intro i
      change i ∈ Set.ofPred p ↔ i ∈ Set.range (Nat.nth p)
      rw [Nat.range_nth_of_infinite h]
    · simp

#print axioms main
end OMA.S_mo_242487
end
