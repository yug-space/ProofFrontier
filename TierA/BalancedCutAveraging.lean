import Mathlib

/-! # Turning an edge-collision bound into a cut on 25 vertices

The threshold scores take values −1, 0, 1. A zero score uses a fair tie bit.
For two distinct vertices, each of the four ordered bit pairs occurs in
exactly 2²³ assignments of the 25 independent tie bits.
The final double count works with actual unordered edges of a simple graph. -/

namespace BalancedCutAveraging
open Finset SimpleGraph
open scoped Classical

abbrev Coins := Fin 25 → Bool

def colour (z : ℤ) (t : Coins) (v : Fin 25) : Bool :=
  if z = 0 then t v else decide (0 < z)

private def encoded (i : Fin 3) : ℤ := (i.val : ℤ) - 1

private theorem two_bits (u v : Fin 25) (ne : u ≠ v) (g : Bool → Bool → ℤ) :
    (∑ t : Coins, g (t u) (t v)) =
      8388608 * (g false false + g false true + g true false + g true true) := by
  let A := {j : Fin 25 // j ≠ u}
  let w : A := ⟨v, ne.symm⟩
  let B := {j : A // j ≠ w}
  let e : Coins ≃ Bool × (Bool × (B → Bool)) :=
    (Equiv.funSplitAt u Bool).trans ((Equiv.refl Bool).prodCongr (Equiv.funSplitAt w Bool))
  have ca : Fintype.card A = 24 := by simp [A]
  have cb : Fintype.card B = 23 := by simp [B, Fintype.card_subtype_compl, ca]
  calc
    _ = ∑ t : Bool × (Bool × (B → Bool)), g t.1 t.2.1 :=
      e.sum_comp (fun t => g t.1 t.2.1)
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, cb, nsmul_eq_mul, Fintype.sum_bool]
      norm_num
      ring

private theorem encode {z : ℤ} (h₁ : -1 ≤ z) (h₂ : z ≤ 1) : ∃ i, z = encoded i := by
  interval_cases z
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem tie_sum (u v : Fin 25) (hne : u ≠ v) (a b : ℤ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    (∑ t : Coins, if colour a t u = colour b t v then (1:ℤ) else 0) = 16777216*(1+a*b) := by
  obtain ⟨x,rfl⟩ := encode ha.1 ha.2
  obtain ⟨y,rfl⟩ := encode hb.1 hb.2
  let g (i j : Bool) : ℤ := if (if encoded x = 0 then i else decide (0 < encoded x)) =
      (if encoded y = 0 then j else decide (0 < encoded y)) then 1 else 0
  change (∑ t : Coins, g (t u) (t v)) = _
  rw [two_bits u v hne g]
  fin_cases x <;> fin_cases y <;> decide

private theorem averaging {W E : Type*} (samples : Finset W) (edges : Finset E)
    (mono : W → E → Prop) [∀ w, DecidablePred (mono w)] (nonempty : samples.Nonempty) (num den : ℤ) (den_pos : 0 < den)
    (small : num * edges.card < 26 * den)
    (per : ∀ e ∈ edges, den * (∑ s ∈ samples, if mono s e then (1:ℤ) else 0) ≤
      num * (samples.card:ℤ)) :
    ∃ s ∈ samples, (edges.filter (mono s)).card ≤ 25 := by
  by_contra! all
  have hh (s) (hs : s ∈ samples) : (26 : ℤ) ≤ ∑ e ∈ edges, if mono s e then 1 else 0 := by
    rw [Finset.sum_boole]
    exact_mod_cast (show 26 ≤ (edges.filter (mono s)).card from all s hs)
  have hl := Finset.sum_le_sum hh
  simp only [Finset.sum_const, nsmul_eq_mul] at hl
  rw [Finset.sum_comm] at hl
  have hu := Finset.sum_le_sum per
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hu
  have hpos : (0:ℤ) < samples.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have upper := mul_lt_mul_of_pos_right small hpos
  have lower := mul_le_mul_of_nonneg_left hl den_pos.le
  nlinarith only [upper, lower, hu]

private theorem endpoint_pair {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e := e.out_eq

private theorem ends_adj (G : SimpleGraph (Fin 25)) (e : Sym2 (Fin 25))
    (he : e ∈ G.edgeFinset) : G.Adj e.out.1 e.out.2 := by
  change s(e.out.1,e.out.2) ∈ G.edgeSet
  rw [endpoint_pair]
  exact SimpleGraph.mem_edgeFinset.mp he

/-- The expected-loss deduction for the sign experiment. Its single probability
input is the signed correlation after fixing the endpoints of an edge. -/
theorem cut_of_correlation_bound {X : Type*} (samples : Finset X) (nonempty : samples.Nonempty)
    (G : SimpleGraph (Fin 25)) (num den : ℤ) (den_pos : 0 < den)
    (small : num * G.edgeFinset.card < 26 * den)
    (z : X → Fin 25 → ℤ) (bounded : ∀ s ∈ samples, ∀ v, -1 ≤ z s v ∧ z s v ≤ 1)
    (correlation : ∀ u v, G.Adj u v →
      den * ((samples.card:ℤ) + ∑ s ∈ samples, z s u * z s v) ≤
        num * (2 * (samples.card:ℤ))) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  let draw := samples ×ˢ (Finset.univ : Finset (Coins))
  let col (s : X × Coins) (v : Fin 25) := colour (z s.1 v) s.2 v
  let mono (s : X × Coins) (e : Sym2 (Fin 25)) := col s e.out.1 = col s e.out.2
  have good (e) (he : e ∈ G.edgeFinset) :
      den * (∑ s ∈ draw, if mono s e then (1:ℤ) else 0) ≤ num * (draw.card:ℤ) := by
    have adj := ends_adj G e he
    have hh := correlation _ _ adj
    simp only [draw, Finset.sum_product, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.reducePow, Nat.cast_mul, Nat.cast_ofNat, mono, col]
    have summand (s) (hs : s ∈ samples) :=
      tie_sum e.out.1 e.out.2 adj.ne (z s e.out.1) (z s e.out.2)
        (bounded s hs e.out.1) (bounded s hs e.out.2)
    rw [Finset.sum_congr rfl summand, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    nlinarith only [hh]
  obtain ⟨s, _, loss⟩ := averaging draw G.edgeFinset mono (nonempty.product Finset.univ_nonempty) num den den_pos small good
  let H : SimpleGraph (Fin 25) :=
    { Adj := fun u v => G.Adj u v ∧ col s u ≠ col s v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let e2 : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk (fun v => e2 (col s v))
    (fun h eq => h.2 (e2.injective eq))⟩, ?_⟩
  apply (Finset.card_le_card ?_).trans loss
  intro e he
  obtain ⟨hg, nh⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_filter.mpr ⟨hg, ?_⟩
  by_contra ne
  have adj := ends_adj G e hg
  have hh : s(e.out.1,e.out.2) ∈ H.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (show H.Adj _ _ from ⟨adj, ne⟩)
  exact nh ((endpoint_pair e) ▸ hh)

theorem cut_of_correlations {X : Type*} (samples : Finset X) (nonempty : samples.Nonempty)
    (G : SimpleGraph (Fin 25)) (small : G.edgeFinset.card ≤ 74)
    (z : X → Fin 25 → ℤ) (bounded : ∀ s ∈ samples, ∀ v, -1 ≤ z s v ∧ z s v ≤ 1)
    (correlation : ∀ u v, G.Adj u v →
      371450 * ((samples.card:ℤ) + ∑ s ∈ samples, z s u * z s v) ≤
        129097 * (2 * (samples.card:ℤ))) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 :=
  cut_of_correlation_bound samples nonempty G 129097 371450 (by decide)
    (by exact_mod_cast (show 129097 * G.edgeFinset.card < 26 * 371450 by omega))
    z bounded correlation

#print axioms cut_of_correlation_bound
#print axioms cut_of_correlations
end BalancedCutAveraging
