import TierA.BalancedCutSampling
import TierA.BalancedCutAveraging

/-! The balanced 12-subset rounding argument for the sparse part of Erdős 23. -/
namespace BalancedCutGraph
open Finset SimpleGraph
open scoped Classical

theorem at_most_74_edges (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card ≤ 74) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  apply BalancedCutAveraging.cut_of_correlations ((univ : Finset (Fin 25)).powersetCard 12)
    (powersetCard_nonempty.mpr (by simp)) G hm (BalancedCutSampling.vertexSign G)
  · intro s _ v
    rcases BalancedCutSampling.vertexSign_values G s v with h | h | h <;> simp [h]
  · exact fun _ _ adj => BalancedCutSampling.edge_collision_bound G ht adj

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- With maximum degree eleven, the worst edge collision probability in
the same experiment is 12781/37145, attained at degrees one and ten. -/
theorem at_most_75_of_degree_le_eleven (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card ≤ 75) (degrees : ∀ v, G.degree v ≤ 11) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  let samples := (univ : Finset (Fin 25)).powersetCard 12
  have table : ∀ d e : Fin 12, 0 < d.val → 0 < e.val →
      37145 * BalancedCutArithmetic.collisionNumerator d e ≤
        12781 * BalancedCutArithmetic.collisionDenominator := by decide +kernel
  apply BalancedCutAveraging.cut_of_correlation_bound samples
    (powersetCard_nonempty.mpr (by simp)) G 12781 37145 (by decide)
    (by exact_mod_cast (show 12781 * G.edgeFinset.card < 26 * 37145 by omega))
    (BalancedCutSampling.vertexSign G)
  · intro s _ v
    rcases BalancedCutSampling.vertexSign_values G s v with h | h | h <;> simp [h]
  · intro u v uv
    obtain ⟨du,dv,_⟩ := BalancedCutSampling.edge_degree_bounds G ht uv
    have tu := degrees u
    have tv := degrees v
    have t := table ⟨G.degree u, by omega⟩ ⟨G.degree v, by omega⟩ du dv
    simp only [samples, card_powersetCard, card_univ, Fintype.card_fin,
      BalancedCutSampling.edge_correlation G ht uv]
    simpa only [BalancedCutArithmetic.collisionDenominator, BalancedCutSampling.choose_eq,
      add_sub_cancel] using t

#print axioms at_most_75_of_degree_le_eleven
#print axioms at_most_74_edges
end BalancedCutGraph
