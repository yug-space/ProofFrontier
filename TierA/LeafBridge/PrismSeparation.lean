import OrderedPrism

/-! A triangle-free graph of order eleven with a balanced recursive prism tree
and no acyclic cyclic orientation of a proper three-coloring. -/
open Finset
namespace Erdos23.PrismSeparation
abbrev V := Fin 11
def rows : Array ℕ := #[1616, 1376, 1856, 1920, 385, 642, 135, 120, 30, 45, 15]
def edge (i j : V) : Bool := (rows[i.val]!).testBit j.val

def G : SimpleGraph V where
  Adj i j := edge i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun i j ↦ inferInstanceAs (Decidable (edge i j = true))

private def pick {U : Type} [Fintype U] (f : U → V) (mask : ℕ) : Finset U :=
  univ.filter fun i ↦ mask.testBit (f i).val

private def rootLabel (i : V) : Fin 3 := (#[0, 0, 2, 2, 1, 1, 0, 1, 2, 2, 0] : Array (Fin 3))[i.val]!
private def pentLabel (i : V) : Fin 3 := (#[0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1] : Array (Fin 3))[i.val]!

private theorem empty_leaf {U : Type} [Fintype U] (K : SimpleGraph U)
    (none : ∀ i j, ¬K.Adj i j) : PrismCuts.Tree U K :=
  .empty K (by ext i j; simp [none i j])

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem splitC {U : Type} [Fintype U] [d : DecidableEq U] (K : SimpleGraph U)
    (S : Finset U) (label : U → Fin 3)
    (bal : S.card ≤ Sᶜ.card+1 ∧ Sᶜ.card ≤ S.card+1)
    (ok : ∀ i j, K.Adj i j → ((i∈S ↔ j∈S) ↔ label i≠label j))
    (left : PrismCuts.Tree S (K.comap (fun i : S ↦ i.val)))
    (right : PrismCuts.Tree ↥(Sᶜ) (K.comap (fun i : ↥(Sᶜ) ↦ i.val))) :
    PrismCuts.Tree U K := by
  have constructor := PrismCuts.Tree.split K S label
  have de : (fun (a b : U) ↦ Classical.propDecidable (a=b)) = d := Subsingleton.elim _ _
  rw [de] at constructor
  exact constructor bal ok left right

theorem tree : PrismCuts.Tree V G := by
  refine splitC G (pick id 819) rootLabel (by decide +kernel) (by decide +kernel) ?_ ?_
  · refine splitC _ (pick (fun i ↦ i.val) 289) (fun _ ↦ 0)
      (by decide +kernel) (by decide +kernel)
      (empty_leaf _ (by decide +kernel)) (empty_leaf _ (by decide +kernel))
  · refine splitC _ (pick (fun i ↦ i.val) 136) (fun i ↦ pentLabel i.val)
      (by decide +kernel) (by decide +kernel) ?_ ?_
    · refine splitC _ (pick (fun i ↦ i.val.val) 8) (fun _ ↦ 0)
        (by decide +kernel) (by decide +kernel)
        (empty_leaf _ (by decide +kernel)) (empty_leaf _ (by decide +kernel))
    · refine splitC _ (pick (fun i ↦ i.val.val) 4) (fun _ ↦ 0)
        (by decide +kernel) (by decide +kernel)
        (empty_leaf _ (by decide +kernel)) (empty_leaf _ (by decide +kernel))

theorem triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨i,j,k,ij,ik,jk,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  have h : ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z := by decide +kernel
  exact h i j k ij ik jk

set_option synthInstance.maxSize 20000 in
private theorem forced : ∀ a0 : Fin 3, 
    ∀ a4 : Fin 3, a0 ≠ a4 → 
    ∀ a8 : Fin 3, a4 ≠ a8 → 
    ∀ a1 : Fin 3, a8 ≠ a1 → 
    ∀ a5 : Fin 3, a1 ≠ a5 → 
    ∀ a9 : Fin 3, a0 ≠ a9 → a5 ≠ a9 → 
    ∀ a10 : Fin 3, a0 ≠ a10 → a1 ≠ a10 → 
    ∀ a2 : Fin 3, a8 ≠ a2 → a9 ≠ a2 → a10 ≠ a2 → 
    ∀ a3 : Fin 3, a8 ≠ a3 → a9 ≠ a3 → a10 ≠ a3 → 
    ∀ a6 : Fin 3, a0 ≠ a6 → a1 ≠ a6 → a2 ≠ a6 → 
    ∀ a7 : Fin 3, a4 ≠ a7 → a5 ≠ a7 → a3 ≠ a7 → a6 ≠ a7 → 
    a0 = a1 ∧ a4 = a5 ∧ a8 = a9 := by decide +kernel

/-- Opposite vertices of the six-cycle receive equal colors in every proper three-coloring. -/
theorem antipodes (color : V → Fin 3) (proper : ∀ i j, G.Adj i j → color i ≠ color j) :
    color 0 = color 1 ∧ color 4 = color 5 ∧ color 8 = color 9 := by
  exact forced
    (color 0)
    (color 4) (proper 0 4 (by decide))
    (color 8) (proper 4 8 (by decide))
    (color 1) (proper 8 1 (by decide))
    (color 5) (proper 1 5 (by decide))
    (color 9) (proper 0 9 (by decide)) (proper 5 9 (by decide))
    (color 10) (proper 0 10 (by decide)) (proper 1 10 (by decide))
    (color 2) (proper 8 2 (by decide)) (proper 9 2 (by decide)) (proper 10 2 (by decide))
    (color 3) (proper 8 3 (by decide)) (proper 9 3 (by decide)) (proper 10 3 (by decide))
    (color 6) (proper 0 6 (by decide)) (proper 1 6 (by decide)) (proper 2 6 (by decide))
    (color 7) (proper 4 7 (by decide)) (proper 5 7 (by decide)) (proper 3 7 (by decide)) (proper 6 7 (by decide))

/-- Every proper coloring makes the same six-cycle directed, in one
direction or the other. Thus no ordering can support a forward coloring. -/
theorem no_cyclic_ranking {T : Type} [Preorder T] (color : V → Fin 3) (r : V → T)
    (proper : ∀ i j, G.Adj i j → color i ≠ color j)
    (advances : ∀ i j, G.Adj i j → color j=color i+1 → r i < r j) : False := by
  obtain ⟨same01,same45,same89⟩ := antipodes color proper
  have orientation : ∀ a b c : Fin 3, a≠b → b≠c → c≠a →
      (b=a+1 ∧ c=b+1 ∧ a=c+1) ∨ (a=b+1 ∧ b=c+1 ∧ c=a+1) := by decide +kernel
  have neq80 : color 8 ≠ color 0 := by rw [same01]; exact proper 8 1 (by decide)
  rcases orientation _ _ _ (proper 0 4 (by decide)) (proper 4 8 (by decide)) neq80 with h|h
  · have t0 := advances 0 4 (by decide) (by grind)
    have t1 := advances 4 8 (by decide) (by grind)
    have t2 := advances 8 1 (by decide) (by grind)
    have t3 := advances 1 5 (by decide) (by grind)
    have t4 := advances 5 9 (by decide) (by grind)
    have t5 := advances 9 0 (by decide) (by grind)
    exact (t0.trans (t1.trans (t2.trans (t3.trans (t4.trans t5))))).false
  · have t0 := advances 0 9 (by decide) (by grind)
    have t1 := advances 9 5 (by decide) (by grind)
    have t2 := advances 5 1 (by decide) (by grind)
    have t3 := advances 1 8 (by decide) (by grind)
    have t4 := advances 8 4 (by decide) (by grind)
    have t5 := advances 4 0 (by decide) (by grind)
    exact (t0.trans (t1.trans (t2.trans (t3.trans (t4.trans t5))))).false

/-- The witness lies outside the ordered class for every possible linear order,
including orders unrelated to the vertex numbering. -/
theorem no_forward_order (order : LinearOrder V) (color : V → Fin 3) :
    ¬@OrderedPrism.Forward V order G color := by
  let := order
  intro h
  have proper (i j : V) (edge : G.Adj i j) : color i ≠ color j := by
    rcases lt_or_gt_of_ne edge.ne with lt|gt
    · have f := h edge lt
      have neq : ∀ z : Fin 3, z+1 ≠ z := by decide +kernel
      exact fun eq ↦ neq _ (f.symm.trans eq.symm)
    · have f := h edge.symm gt
      have neq : ∀ z : Fin 3, z+1 ≠ z := by decide +kernel
      exact fun eq ↦ neq _ (f.symm.trans eq)
  apply @no_cyclic_ranking V order.toPartialOrder.toPreorder color id proper
  intro i j edge step
  rcases lt_or_gt_of_ne edge.ne with lt|gt
  · exact lt
  · have backward := h edge.symm gt
    have clash : ∀ a b : Fin 3, b=a+1 → a=b+1 → False := by decide +kernel
    exact (clash _ _ step backward).elim

#print axioms no_forward_order
#print axioms tree
#print axioms triangle_free
#print axioms no_cyclic_ranking
end Erdos23.PrismSeparation
