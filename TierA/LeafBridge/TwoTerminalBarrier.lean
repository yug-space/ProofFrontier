import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Erdos23.Interface

/-! A weighted five-cycle whose two inflated path branches require opposite terminal parities. -/

namespace Erdos23.TwoTerminalBarrier

open SimpleGraph Sym2

abbrev V := Fin 5
abbrev Cut := V → Bool
abbrev Edges := List (V × V)

def short : Edges := [(0, 1), (1, 2)]
def long : Edges := [(2, 3), (3, 4), (4, 0)]

/-- The two edge lists partition the ordinary pentagon's unordered edges. -/
theorem cycle_edges : (short ++ long).Nodup ∧
    (∀ e ∈ short ++ long, e.swap ∉ short ++ long) ∧
    ∀ u v : V, (SimpleGraph.cycleGraph 5).Adj u v ↔
      (u, v) ∈ short ++ long ∨ (v, u) ∈ short ++ long := by decide +kernel

def w (v : V) : ℚ := if v = 0 ∨ v = 2 then 3 else 2
def mass (vs : List V) : ℚ := (vs.map w).sum
def share (vs : List V) : ℚ := mass vs / mass [1, 3, 4]

def inflated (vs : List V) (v : V) : ℚ :=
  if v = 0 ∨ v = 2 then w v else if v ∈ vs then w v / share vs else 0

def loss (edges : Edges) (weights : V → ℚ) (c : Cut) : ℚ :=
  (edges.map fun (u, v) ↦ if c u = c v then weights u * weights v else 0).sum

def same (c : Cut) : Bool := c 0 == c 2

/-- A lower bound on every cut of the prescribed parity, with a cut attaining it. -/
def attains (edges : Edges) (weights : V → ℚ) (s : Bool) (d : ℚ) : Prop :=
  (∀ c : Cut, same c = s → d ≤ loss edges weights c) ∧
    ∃ c : Cut, same c = s ∧ loss edges weights c = d

def shortValue (s : Bool) : ℚ := if s then 0 else 18
def longValue (s : Bool) : ℚ := if s then 9 else 0

theorem inflated_minima : ∀ s : Bool,
    attains short (inflated [1]) s (shortValue s) ∧
    attains long (inflated [3, 4]) s (longValue s) := by
  unfold attains
  decide +kernel

theorem cycle_minima : ∀ s : Bool,
    attains (short ++ long) w s (if s then 4 else 6) := by
  unfold attains
  decide +kernel

/-- Neither parity minimizes both inflated branches. Both shared-parity averages exceed the
target, although an unrestricted cut of the original cycle satisfies it. -/
theorem rescaled_obstruction :
    (¬ ∃ s : Bool, shortValue s = 0 ∧ longValue s = 0) ∧
    (∀ s : Bool, share [1] * shortValue s + share [3, 4] * longValue s = 6) ∧
    (∃ c : Cut, loss (short ++ long) w c = 4) ∧
    4 < mass [0, 1, 2, 3, 4]^2 / 25 ∧ mass [0, 1, 2, 3, 4]^2 / 25 < 6 := by
  decide +kernel

theorem triangle_free : (cycleGraph 5).CliqueFree 3 := by
  unfold CliqueFree
  decide +kernel

private theorem four_edges : ∀ edges : Finset (Sym2 (Fin 4)),
    (∀ u v z, s(u,v) ∈ edges → s(v,z) ∈ edges → s(z,u) ∉ edges) →
    ∃ c : Fin 4 → Bool, ∀ u v, s(u,v) ∈ edges → c u ≠ c v := by decide +kernel

/-- Every smaller triangle-free graph has a cut crossing every edge. -/
theorem smaller_graphs {α : Type} [Fintype α] (G : SimpleGraph α)
    (small : Fintype.card α ≤ 4) (tf : G.CliqueFree 3) :
    ∃ c : α → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  cases isEmpty_or_nonempty α with
  | inl h => exact ⟨fun _ ↦ false, fun u ↦ isEmptyElim u⟩
  | inr h =>
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := α) (β := Fin 4) (by simpa using small)
    let K := G.map e
    have ht : K.CliqueFree 3 := SimpleGraph.cliqueFree_map_iff.mpr tf
    obtain ⟨c, hc⟩ := four_edges K.edgeFinset (fun u v z uv vz zu ↦
      OMA.R_Erdos23_erdos_23_R2.tri ht (SimpleGraph.mem_edgeFinset.mp uv)
        (K.adj_symm (SimpleGraph.mem_edgeFinset.mp zu)) (SimpleGraph.mem_edgeFinset.mp vz))
    exact ⟨c ∘ e, fun u v huv ↦ hc _ _
      (SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.map_adj_apply.mpr huv))⟩

#print axioms triangle_free
#print axioms smaller_graphs
#print axioms cycle_edges
#print axioms inflated_minima
#print axioms cycle_minima
#print axioms rescaled_obstruction

end Erdos23.TwoTerminalBarrier
