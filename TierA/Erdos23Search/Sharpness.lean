import Mathlib

/-! The balanced five-cycle blow-up attains the 25-edge deletion bound.
The 25 affine functions on the five residues give edge-disjoint odd cycles. -/

namespace Erdos23Sharpness
open SimpleGraph Finset

abbrev V := Fin 25
private def part (x : V) : Fin 5 := ⟨x.val / 5, by omega⟩
private def nextTo (i j : Fin 5) := i+1 = j ∨ j+1 = i
private instance (i j : Fin 5) : Decidable (nextTo i j) := inferInstanceAs (Decidable (_ ∨ _))

def graph : SimpleGraph V where
  Adj x y := nextTo (part x) (part y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x => (by decide : ∀ i : Fin 5, ¬ nextTo i i) (part x)⟩

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (nextTo _ _))

theorem triangle_free : graph.CliqueFree 3 := by
  intro S h
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp h
  exact (by decide : ∀ i j k : Fin 5, nextTo i j → nextTo i k → ¬nextTo j k)
    (part a) (part b) (part c) ab ac bc

/-- Cycle with intercept a and slope b on the five classes. -/
private def point (r : V) (i : Fin 5) : V :=
  ⟨5*i.val + (r.val / 5 + i.val * (r.val % 5)) % 5, by omega⟩

private def cycleId (x y : V) : Nat :=
  let (u,v) := if part x + 1 = part y then (x,y) else (y,x)
  let slope := (v.val % 5 + 5 - u.val % 5) % 5
  let intercept := (u.val % 5 + 25 - (part u).val * slope) % 5
  5*intercept + slope

private theorem cycle_ids : ∀ (r : V) (i : Fin 5),
    cycleId (point r i) (point r (i+1)) = r.val ∧
    cycleId (point r (i+1)) (point r i) = r.val := by decide

private theorem tagged {r s : V} {i j : Fin 5}
    (same : s(point r i, point r (i+1)) = s(point s j, point s (j+1))) : r = s := by
  obtain ⟨a,b⟩ | ⟨a,b⟩ := Sym2.eq_iff.mp same
  · apply Fin.ext
    rw [← (cycle_ids r i).1, a, b, (cycle_ids s j).1]
  · apply Fin.ext
    rw [← (cycle_ids r i).1, a, b, (cycle_ids s j).2]

private theorem odd_cycle (f : Fin 5 → Fin 2) : ∃ i, f i = f (i+1) := by
  have cases5 : ∀ a b c d e : Fin 2, a=b ∨ b=c ∨ c=d ∨ d=e ∨ e=a := by decide
  rcases cases5 (f 0) (f 1) (f 2) (f 3) (f 4) with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

/-- Every bipartite subgraph misses at least one distinct edge from each cycle. -/
theorem lower_bound (H : SimpleGraph V) [DecidableRel H.Adj] (bip : H.IsBipartite) :
    25 ≤ (graph.edgeFinset \ H.edgeFinset).card := by
  classical
  obtain ⟨col⟩ := bip
  choose index eq using fun r : V => odd_cycle (fun i => col (point r i))
  let edge (r : V) := s(point r (index r), point r (index r+1))
  have maps (r : V) : edge r ∈ graph.edgeFinset \ H.edgeFinset := by
    apply mem_sdiff.mpr
    have adj : ∀ (t : V) (i : Fin 5), graph.Adj (point t i) (point t (i+1)) := by decide
    refine ⟨mem_edgeFinset.mpr (adj r (index r)), ?_⟩
    intro h
    exact col.valid (mem_edgeFinset.mp h) (eq r)
  simpa using card_le_card_of_injOn (s := (univ : Finset V)) edge (fun r _ => maps r)
    (fun _ _ _ _ same => tagged same)

private def colour (v : V) : Fin 2 := ⟨(part v).val % 2, by omega⟩
def crossing : SimpleGraph V where
  Adj x y := graph.Adj x y ∧ colour x ≠ colour y
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance : DecidableRel crossing.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem sharp : graph.CliqueFree 3 ∧
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ graph ∧ H.IsBipartite ∧
      (graph.edgeFinset \ H.edgeFinset).card = 25) ∧
    (∀ H : SimpleGraph V, ∀ _ : DecidableRel H.Adj, H.IsBipartite →
      25 ≤ (graph.edgeFinset \ H.edgeFinset).card) := by
  refine ⟨triangle_free, ⟨crossing, inferInstance, fun _ _ h => h.1,
    ⟨SimpleGraph.Coloring.mk colour (fun h => h.2)⟩, ?_⟩, fun H _ => lower_bound H⟩
  decide

#print axioms sharp
end Erdos23Sharpness
