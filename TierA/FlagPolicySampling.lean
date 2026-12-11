import TierA.FiniteFlagSampling
import TierA.FlagCutPolicy

/-! The rooted cut inequality sampled on induced seven-vertex sets. -/
namespace FlagCutPolicy
open Finset SimpleGraph
open scoped Classical

/-- A graph which fails the 25-edge deletion bound has at least 26
monochromatic edges under every colouring. -/
theorem losses_of_no_bipartite_cut (G : Graph)
    (fail : ¬ ∃ H : Graph, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25) :
    all_losses_ge_26 G := by
  intro c
  by_contra! few
  apply fail
  let H : Graph :=
    { Adj := fun u v => G.Adj u v ∧ c u ≠ c v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let b : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk (fun v => b (c v))
    (fun h eq => h.2 (b.injective eq))⟩, ?_⟩
  have subset : G.edgeFinset \ H.edgeFinset ⊆ G.edgeFinset.filter (fun e => c e.out.1 = c e.out.2) := by
    intro e he
    obtain ⟨inG, outH⟩ := mem_sdiff.mp he
    apply mem_filter.mpr
    refine ⟨inG, ?_⟩
    by_contra ne
    have ep : s(e.out.1,e.out.2) = e := e.out_eq
    have adj : G.Adj e.out.1 e.out.2 := by
      change s(e.out.1,e.out.2) ∈ G.edgeSet
      rw [ep]
      exact SimpleGraph.mem_edgeFinset.mp inG
    have inside : s(e.out.1,e.out.2) ∈ H.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (show H.Adj _ _ from ⟨adj, ne⟩)
    exact outH (ep ▸ inside)
  have few25 : (G.edgeFinset.filter (fun e => c e.out.1 = c e.out.2)).card ≤ 25 := Nat.le_of_lt_succ few
  exact (card_le_card subset).trans few25

#print axioms losses_of_no_bipartite_cut
end FlagCutPolicy

namespace FlagPolicySampling
open Finset SimpleGraph
open scoped Classical

/-- Weight of an unordered edge in a partial colouring. -/
noncomputable def edgeCost (p : FlagCutPolicy.Policy) (e : Sym2 (Fin 25)) : ℚ :=
  (FlagCutPolicy.weight (p e.out.1) (p e.out.2) : ℚ) / 371450

/-- For every fixed root set and policy, the actual seven-vertex cut row has
nonpositive total in a graph whose every colouring loses at least 26 edges. -/
theorem sampled_policy_le_zero (G : SimpleGraph (Fin 25))
    (ht : G.CliqueFree 3) (p : FlagCutPolicy.Policy) (hard : FlagCutPolicy.all_losses_ge_26 G)
    (R : Finset (Fin 25)) (hr : R.card ≤ 5) :
    (∑ W ∈ (univ : Finset (Fin 25)).powersetCard 7,
      ((if R ⊆ W then 26 else 0) - FiniteFlagSampling.sampledEdges G R W (edgeCost p))) ≤ 0 :=
  FiniteFlagSampling.cut_row_nonpositive G R hr (edgeCost p) 26
    (FlagCutPolicy.rational_policy_bound G ht p hard)

#print axioms sampled_policy_le_zero
end FlagPolicySampling
