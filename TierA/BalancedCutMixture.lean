import TierA.BalancedCutGraph

/-! A mixture of two balanced random cuts handles 76 edges at maximum degree 11.
The first degree rule is used twice as often as the second. -/
namespace BalancedCutMixture
open Finset SimpleGraph
open scoped Classical

private def alternate (d : ℕ) : ℕ :=
  if d ≤ 2 then 0 else if 7 ≤ d ∧ d ≤ 10 then 2 else 1

private abbrev base := BalancedCutArithmetic.weight
private abbrev numerator := BalancedCutArithmetic.collisionNumeratorWith
private abbrev denominator := BalancedCutArithmetic.collisionDenominator

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem mixed_table : ∀ d e : Fin 12, 0 < d.val → 0 < e.val →
    148580 * (2 * numerator base d e + numerator alternate d e) ≤
      50593 * (3 * denominator) := by decide +kernel

theorem at_most_76_of_degree_le_eleven (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card ≤ 76) (degrees : ∀ v, G.degree v ≤ 11) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  let sets := (univ : Finset (Fin 25)).powersetCard 12
  let rule (i : Fin 3) := if i = 0 then alternate else base
  let z (s : Fin 3 × Finset (Fin 25)) := BalancedCutSampling.vertexSignWith (rule s.1) G s.2
  apply BalancedCutAveraging.cut_of_correlation_bound ((univ : Finset (Fin 3)) ×ˢ sets)
    (univ_nonempty.product (powersetCard_nonempty.mpr (by simp))) G 50593 148580 (by decide)
    (by exact_mod_cast (show 50593 * G.edgeFinset.card < 26 * 148580 by omega)) z
  · intro s _ v
    rcases BalancedCutSampling.vertexSignWith_values (rule s.1) G s.2 v with h | h | h <;> simp [z,h]
  · intro u v uv
    obtain ⟨du,dv,_⟩ := BalancedCutSampling.edge_degree_bounds G ht uv
    have tu := degrees u
    have tv := degrees v
    have tab := mixed_table ⟨G.degree u, by omega⟩ ⟨G.degree v, by omega⟩ du dv
    have corr (w) := BalancedCutSampling.edge_correlation_with w G ht uv
    have o : (1 : Fin 3) ≠ 0 := by decide
    have t : (2 : Fin 3) ≠ 0 := by decide
    simp only [sets, card_product, card_powersetCard, card_univ, Fintype.card_fin, sum_product,
      z, Fin.sum_univ_three, rule, if_neg o, if_neg t, ↓reduceIte, corr, Nat.cast_mul, Nat.cast_ofNat]
    simp only [denominator, BalancedCutArithmetic.collisionDenominator,
      BalancedCutSampling.choose_eq] at tab
    dsimp only [numerator] at tab
    linarith only [tab]

#print axioms at_most_76_of_degree_le_eleven
end BalancedCutMixture
