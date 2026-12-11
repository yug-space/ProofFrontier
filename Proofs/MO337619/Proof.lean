import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-337619
-- Trung · https://mathoverflow.net/questions/337619
section
namespace OMA.S_mo_337619

structure Network (n : ℕ) where
  graph : SimpleGraph (Fin n)
  decAdj : DecidableRel graph.Adj
  node : Fin n → ℚ
  link : Fin n → Fin n → ℚ
  link_symm : ∀ x y, link x y = link y x
  link_nonneg : ∀ x y, 0 ≤ link x y

instance {n} (B : Network n) : DecidableRel B.graph.Adj := B.decAdj

abbrev Allocation (n m : ℕ) := Fin n → Finset (Fin m)

def Crossing {n m : ℕ} (B : Network m) (f : Allocation n m) (a c : Fin n) :
    Finset (Fin m × Fin m) :=
  ((f a).product (f c)).filter (fun p => B.graph.Adj p.1 p.2)

def NodesOK {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m) : Prop :=
  (∀ a, (f a).Nonempty ∧ A.node a < ∑ b ∈ f a, B.node b) ∧
  (∀ a c, a ≠ c → Disjoint (f a) (f c))

def LinksOK {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m)
    (g : Fin n → Fin n → Finset (Fin m × Fin m)) : Prop :=
  ∀ a c, a < c → A.graph.Adj a c →
    (g a c).Nonempty ∧ g a c ⊆ Crossing B f a c ∧
    A.link a c < ∑ p ∈ g a c, B.link p.1 p.2

def Feasible {n m : ℕ} (A : Network n) (B : Network m) : Prop :=
  ∃ f : Allocation n m, ∃ g, NodesOK A B f ∧ LinksOK A B f g

def test {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m) : Bool :=
  decide ((∀ a, (f a).Nonempty ∧ A.node a < ∑ b ∈ f a, B.node b) ∧
    (∀ a c, a ≠ c → Disjoint (f a) (f c)) ∧
    (∀ a c, a < c → A.graph.Adj a c →
      (Crossing B f a c).Nonempty ∧
      A.link a c < ∑ p ∈ Crossing B f a c, B.link p.1 p.2))

def search {n m : ℕ} (A : Network n) (B : Network m)
    (candidates : List (Allocation n m)) : Option (Allocation n m) :=
  candidates.find? (test A B)

theorem main : ∀ {n m : ℕ} (A : Network n) (B : Network m)
    (candidates : List (Allocation n m)),
    (∀ f, f ∈ candidates) →
    ((∀ f, search A B candidates = some f →
      NodesOK A B f ∧ LinksOK A B f (Crossing B f)) ∧
    (search A B candidates = none ↔ ¬ Feasible A B)) := by
  intro n m A B xs full
  have iffTest (f : Allocation n m) :
      test A B f = true ↔ NodesOK A B f ∧ LinksOK A B f (Crossing B f) := by
    simp [test,NodesOK,LinksOK,and_assoc]
  constructor
  · intro f h
    exact (iffTest f).mp (List.find?_some h)
  · rw [search,List.find?_eq_none]
    constructor
    · rintro no ⟨f,g,nodes,links⟩
      apply no f (full f)
      apply (iffTest f).mpr
      refine ⟨nodes,?_⟩
      intro a c lt adj
      obtain ⟨has,sub,bound⟩ := links a c lt adj
      exact ⟨has.mono sub,Finset.Subset.refl _,bound.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ ↦ B.link_nonneg _ _)⟩
    · intro no f _ h
      exact no ⟨f,Crossing B f,(iffTest f).mp h⟩

#print axioms main
end OMA.S_mo_337619
end
