import TierA.FlagRootTransport
import TierA.FlagEdgeRows
import TierA.FlagRootRows

/-! Reindexing the rooted edge sums of a seven-vertex representative inside a
25-vertex host graph. -/
namespace FlagEdgeTransport
open Finset SimpleGraph FlagRoots
open scoped Classical
abbrev V := Fin 25
abbrev U := Fin 7

variable {G : SimpleGraph V} {H : SimpleGraph U} {W : Finset V}
private abbrev emb (e : H ≃g G.induce (W : Set V)) : U ↪ V :=
  e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

private theorem sum_roots (e : H ≃g G.induce (W : Set V)) (r mask : ℕ)
    {A : Type*} [AddCommMonoid A] (f : Tuple r V → A) :
    ∑ p ∈ validRoots H r mask, f (p.trans (emb e)) =
    ∑ q ∈ (validRoots G r mask).filter (fun q => rootSet q ⊆ W), f q := by
  calc
    _ = ∑ q ∈ validRoots (G.induce (W : Set V)) r mask, f (extendRoot W q) := by
      convert sum_iso_roots e r mask (fun q => f (extendRoot W q)) using 1 <;> congr!
    _ = _ := by convert sum_induced_roots G W r mask f using 1 <;> congr!

private theorem map_edges (e : H ≃g G.induce (W : Set V)) :
    H.edgeFinset.map (emb e).sym2Map =
      G.edgeFinset.filter (fun edge => edge.toFinset ⊆ W) := by
  apply Finset.eq_of_subset_of_card_le
  · intro edge he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp he
    induction b using Sym2.ind with
    | h u v =>
      have adj : H.Adj u v := mem_edgeFinset.mp hb
      have adj' : G.Adj (emb e u) (emb e v) := e.map_adj_iff.mpr adj
      refine mem_filter.mpr ⟨mem_edgeFinset.mpr adj', ?_⟩
      change s((e u : V), (e v : V)).toFinset ⊆ W
      rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(e u).property, (e v).property⟩
  · rw [card_map, G.card_filter_edgeFinset_toFinset_subset, e.card_edgeFinset_eq]

private theorem endpoints_map (f : U ↪ V) (b : Sym2 U) :
    (f.sym2Map b).toFinset = b.toFinset.map f := by
  induction b using Sym2.ind with
  | h u v => simp [Function.Embedding.sym2Map_apply, Sym2.toFinset_mk_eq]

private theorem outside_count {r : ℕ} (f : U ↪ V) (p : Tuple r U) (b : Sym2 U) :
    ((f.sym2Map b).toFinset \ rootSet (p.trans f)).card = (b.toFinset \ rootSet p).card := by
  rw [endpoints_map]
  have roots : rootSet (p.trans f) = (rootSet p).map f := (Finset.map_map p f univ).symm
  rw [roots, ← Finset.map_sdiff, card_map]

private theorem map_category {r : ℕ} (e : H ≃g G.induce (W : Set V))
    (p : Tuple r U) (v : U) :
    category G (p.trans (emb e)) (emb e v) = category H p v := by
  by_cases h : ∃ i, p i = v
  · obtain ⟨i,rfl⟩ := h
    change category G (p.trans (emb e)) ((p.trans (emb e)) i) = _
    rw [category_root, category_root]
  · have a : v ∉ rootSet p := by simpa [rootSet] using h
    have b : emb e v ∉ rootSet (p.trans (emb e)) := by simpa [rootSet] using h
    rw [category_outside _ _ b, category_outside _ _ a]
    congr 1
    exact ((neighborMask_induce G W (isoRoot e p) (e v)).symm).trans (neighborMask_iso e p v)

private theorem weight_swap (a b : Option Bool) : FlagCutPolicy.weight a b = FlagCutPolicy.weight b a := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases b with
    | none => rfl
    | some y => cases x <;> cases y <;> rfl

private def edgeWeight {X : Type*} (p : X → Option Bool) (b : Sym2 X) : ℤ :=
  Sym2.lift ⟨fun x y => FlagCutPolicy.weight (p x) (p y), fun _ _ => weight_swap _ _⟩ b

private theorem weight_out {X : Type*} (p : X → Option Bool) (b : Sym2 X) :
    edgeWeight p b = FlagCutPolicy.weight (p b.out.1) (p b.out.2) := by
  change edgeWeight p b = edgeWeight p s(b.out.1, b.out.2)
  exact congrArg (edgeWeight p) (show s(b.out.1, b.out.2) = b from b.out_eq).symm

private theorem map_weight {r : ℕ} (e : H ≃g G.induce (W : Set V)) (p : Tuple r U)
    (mask : ℕ) (signs : List ℤ) (b : Sym2 U) :
    edgeWeight (FlagEdgeRows.policy G (p.trans (emb e)) mask signs) ((emb e).sym2Map b) =
      edgeWeight (FlagEdgeRows.policy H p mask signs) b := by
  induction b using Sym2.ind with
  | h x y =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, edgeWeight, Sym2.lift_mk,
      FlagEdgeRows.policy, map_category]

private theorem supported {r : ℕ} (e : H ≃g G.induce (W : Set V)) (p : Tuple r U) :
    rootSet (p.trans (emb e)) ⊆ W := extendRoot_subset W (isoRoot e p)

private theorem sum_supported (e : H ≃g G.induce (W : Set V)) (r mask : ℕ)
    (f : Tuple r V → ℚ) (hz : ∀ q, ¬rootSet q ⊆ W → f q = 0) :
    ∑ p ∈ validRoots H r mask, f (p.trans (emb e)) = ∑ q ∈ validRoots G r mask, f q := by
  rw [sum_roots, sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : rootSet q ⊆ W <;> simp [h, hz]

private theorem lifted_edges {r : ℕ} (e : H ≃g G.induce (W : Set V))
    (hr : 1 ≤ r) (hr' : r ≤ 5) (p : Tuple r U) (cost : Sym2 V → ℚ) :
    (∑ b ∈ H.edgeFinset, (FlagEdgeRows.edgeScale r (b.toFinset \ rootSet p).card : ℚ) *
      cost ((emb e).sym2Map b)) =
      60 * FiniteFlagSampling.sampledEdges G (rootSet (p.trans (emb e))) W cost := by
  rw [FiniteFlagSampling.sampledEdges, if_pos (supported e p), ← map_edges e, sum_map, mul_sum]
  apply sum_congr rfl
  intro b _
  have bound : (b.toFinset \ rootSet p).card ≤ 2 := by
    apply le_trans (card_le_card sdiff_subset)
    rw [Sym2.card_toFinset]
    split <;> decide
  rw [outside_count, rootSet_card, FlagEdgeRows.edgeScale_eq _ _ hr hr' bound]
  ring

noncomputable def fixedRecipe (G : SimpleGraph V) (r mask : ℕ) (hr : r ≤ 5) : FlagRootRows.Recipe :=
  .fixed r hr (validRoots G r mask) 60

noncomputable def cutRecipe (G : SimpleGraph V) (r mask : ℕ) (signs : List ℤ) (hr : r ≤ 5) :
    FlagRootRows.Recipe := .cut r hr (validRoots G r mask)
      (fun p => FlagEdgeRows.policy G p mask signs) (120 * 371450)

theorem fixed_transport (e : H ≃g G.induce (W : Set V)) (r mask : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 5) :
    (FlagEdgeRows.fixed H r mask G.edgeFinset.card : ℚ) = (fixedRecipe G r mask hr').score G W := by
  let f (q : Tuple r V) : ℚ := 60 * (FiniteFlagSampling.sampledEdges G (rootSet q) W (fun _ => 1)
      - (if rootSet q ⊆ W then (G.edgeFinset.card : ℚ) else 0))
  have hz (q) (h : ¬ rootSet q ⊆ W) : f q = 0 := by simp [f, FiniteFlagSampling.sampledEdges, h]
  calc
    _ = ∑ p ∈ validRoots H r mask, f (p.trans (emb e)) := by
      rw [FlagEdgeRows.fixed, Int.cast_sum]
      apply sum_congr rfl
      intro p _
      have h := lifted_edges e hr hr' p (fun _ => 1)
      simp only [mul_one] at h
      simp only [f, supported e p, if_true, Int.cast_sub, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Int.cast_ofNat]
      linarith
    _ = _ := by
      rw [sum_supported e r mask f hz]
      simp only [fixedRecipe, FlagRootRows.Recipe.score, mul_sum, f, FlagRootRows.support,
        Nat.cast_ofNat]

theorem cut_transport (e : H ≃g G.induce (W : Set V)) (r mask : ℕ) (signs : List ℤ)
    (hr : 1 ≤ r) (hr' : r ≤ 5) :
    (FlagEdgeRows.cut H r mask signs : ℚ) = (cutRecipe G r mask signs hr').score G W := by
  let pol (q : Tuple r V) := FlagEdgeRows.policy G q mask signs
  let f (q : Tuple r V) : ℚ := 44574000 * ((if rootSet q ⊆ W then 26 else 0) -
    FiniteFlagSampling.sampledEdges G (rootSet q) W (FlagPolicySampling.edgeCost (pol q)))
  have hz (q) (h : ¬ rootSet q ⊆ W) : f q = 0 := by simp [f, FiniteFlagSampling.sampledEdges, h]
  calc
    _ = ∑ p ∈ validRoots H r mask, f (p.trans (emb e)) := by
      rw [FlagEdgeRows.cut, Int.cast_sum]
      apply sum_congr rfl
      intro p _
      have per (b : Sym2 U) : FlagPolicySampling.edgeCost (pol (p.trans (emb e))) ((emb e).sym2Map b) =
          (edgeWeight (FlagEdgeRows.policy H p mask signs) b : ℚ) / 371450 := by
        unfold FlagPolicySampling.edgeCost pol
        rw [← weight_out, map_weight]
      have h := lifted_edges e hr hr' p (FlagPolicySampling.edgeCost (pol (p.trans (emb e))))
      simp only [per, ← mul_div_assoc, ← sum_div, weight_out] at h
      simp only [f, supported e p, if_true, Int.cast_sub, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Int.cast_ofNat]
      linarith
    _ = _ := by
      rw [sum_supported e r mask f hz]
      simp only [cutRecipe, FlagRootRows.Recipe.score, mul_sum, f, pol, FlagRootRows.support,
        Nat.cast_mul, Nat.cast_ofNat]
      norm_num

#print axioms fixed_transport
#print axioms cut_transport

end FlagEdgeTransport
