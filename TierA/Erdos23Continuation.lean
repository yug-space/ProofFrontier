import TierA.Erdos23ThreeColour
import TierA.Flag77Graph

namespace Erdos23Maximal
open Finset SimpleGraph
open scoped Classical

theorem cut_at_most_77 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card ≤ 77) : Cut25 G := by
  by_cases h : G.edgeFinset.card = 77
  · exact Flag77Graph.cut_of_77_edges G ht h
  · exact cut_at_most_76 G ht (by omega)

/-- In the 25-vertex reduction it suffices to handle the 78–116 edge range.
The remaining graphs fail the three-colour tests, including deletion of a
vertex of degree at least the edge count minus 77. -/
theorem n5_of_residual_from_78
    (res : ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ J : SimpleGraph V, G ≤ J → J.CliqueFree 3 → J = G) →
      (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
      78 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 116 → (∀ v, G.degree v ≤ 11) →
      (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 14) →
      (∀ x y : V, x ≠ y → ¬ ∃ g : V → Fin 5,
        ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
          g u + 1 = g v ∨ g v + 1 = g u) →
      (∀ v, 25 < (G.edgeFinset.filter (sameSide (G.neighborFinset v))).card) →
      (∀ u v, G.Adj u v → (G.edgeFinset.filter
        (fun e => ∀ z ∈ e, z ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
          < G.edgeFinset.card) →
      (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19) →
      (∀ x, 10 ≤ G.degree x → (univ.filter (fun v => 10 ≤ G.degree v)).card + G.degree x ≤ 18) →
      (G.edgeFinset.card ≤ 84 → ¬ G.Colorable 3) →
      (∀ x, G.edgeFinset.card ≤ 77 + G.degree x → ¬ ∃ c : V → Fin 3,
        ∀ u v, u ≠ x → v ≠ x → G.Adj u v → c u ≠ c v) → Cut25 G)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) : Cut25 G := by
  apply n5_of_residual_from_77 _ G ht
  intro J hJ maximal common lo hi degrees indep hom neighbors edges
  by_cases hm : J.edgeFinset.card = 77
  · exact Flag77Graph.cut_of_77_edges J hJ hm
  have noTriangle (x u v : V) (hxu : J.Adj x u) (hxv : J.Adj x v) (huv : J.Adj u v) : False :=
    (J.isIndepSet_neighborSet_of_triangleFree hJ x hxu hxv) huv.ne huv
  by_cases adjacent : ∃ u v, J.Adj u v ∧ 20 ≤ J.degree u + J.degree v
  · obtain ⟨u, v, adj, degreesSum⟩ := adjacent
    obtain ⟨cut, loss⟩ := Erdos23LowDegree.E23Extension.adjacent_core J (by simp)
      noTriangle degrees u v adj degreesSum
    exact Erdos23FiveCycle.cut_subgraph J cut loss
  have adjacentBound (u v : V) (adj : J.Adj u v) : J.degree u + J.degree v ≤ 19 := by
    by_contra! h
    exact adjacent ⟨u, v, adj, h⟩
  by_cases high : ∃ x, 10 ≤ J.degree x ∧
      19 ≤ (univ.filter (fun v => 10 ≤ J.degree v)).card + J.degree x
  · obtain ⟨x, dx, total⟩ := high
    obtain ⟨cut, loss⟩ := Erdos23LowDegree.E23Sharp.high_core J (by simp) x dx
      noTriangle adjacentBound total
    exact Erdos23FiveCycle.cut_subgraph J cut loss
  have highBound (x : V) (hx : 10 ≤ J.degree x) :
      (univ.filter (fun v => 10 ≤ J.degree v)).card + J.degree x ≤ 18 := by
    by_contra! h
    exact high ⟨x, hx, h⟩
  by_cases h : J.edgeFinset.card ≤ 84 ∧ J.Colorable 3
  · exact Erdos23ThreeColour.cut_at_most_84 J hJ h.2 h.1
  by_cases root : ∃ x, J.edgeFinset.card ≤ 77 + J.degree x ∧ ∃ c : V → Fin 3,
      ∀ u v, u ≠ x → v ≠ x → J.Adj u v → c u ≠ c v
  · obtain ⟨x, bound, c, proper⟩ := root
    exact Erdos23ThreeColour.cut_of_three_colour_off_vertex J hJ x c proper bound
  exact res J hJ maximal common (by omega) hi degrees indep hom neighbors edges adjacentBound highBound
    (fun size colourable => h ⟨size, colourable⟩)
    (fun x bound proper => root ⟨x, bound, proper⟩)

#print axioms cut_at_most_77
#print axioms n5_of_residual_from_78
end Erdos23Maximal
