import TierA.FlagHistogram

/-! The two one-root, one-outside-vertex consecutive rows of the dual tables.
Feature zero marks the non-neighbours of the root. Equal outside vertices
and distinct outside vertices carry the respective scaled weights 20 and 92. -/
namespace FlagMomentOne
open Finset SimpleGraph
open scoped BigOperators

def centered (adjacent : Bool) (a : ℤ) : ℤ := (if adjacent then 0 else 24) - a

def summand {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a : ℤ) (v u w : V) : ℤ :=
  if v = u ∨ v = w then 0 else
    -(if u = w then 20 else 92) * centered (adj v u) a * centered (adj v w) (a+1)

def score {V : Type*} [DecidableEq V] (adj : V → V → Bool) (W : Finset V) (a : ℤ) : ℤ :=
  ∑ v ∈ W, ∑ u ∈ W, ∑ w ∈ W, summand adj a v u w

def atlasScore (j : Fin 107) (a : ℤ) : ℤ :=
  score (fun v w : Fin 7 => FiniteFlagAtlas.edgeBit (FiniteFlagAtlas.code j) v w) univ a

def mark {V : Type*} [DecidableEq V] (adj : V → V → Bool) (v : V) (A : Finset V) : Bool :=
  decide (∃ u ∈ A, adj v u = false)

@[simp] theorem center_single {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (v u : V) (a : ℤ) :
    FiniteFlagSampling.centeredFlag 24 (mark adj v) true a {u} =
      (centered (adj v u) a : ℚ) := by
  cases h : adj v u <;> simp [FiniteFlagSampling.centeredFlag, centered, mark, h]

theorem scaled_pair {V : Type*} [DecidableEq V] (u w : V) :
    (5:ℚ) * FiniteFlagSampling.liftFactor 1 (({u}:Finset V) ∪ {w}).card =
      (if u = w then 20 else 92) := by
  by_cases h : u = w
  · subst w
    norm_num [FiniteFlagSampling.liftFactor, Nat.descFactorial]
  · norm_num [h, FiniteFlagSampling.liftFactor, Nat.descFactorial]

theorem root_score (adj : Fin 25 → Fin 25 → Bool) (v : Fin 25) (W : Finset (Fin 25)) (a : ℤ) :
    (if v ∈ W then (∑ u ∈ W, ∑ w ∈ W, summand adj a v u w : ℤ) else 0 : ℚ) =
    -5 * FiniteFlagSampling.sampledMoment W {v} 1
      (FiniteFlagSampling.centeredFlag 24 (mark adj v) true a)
      (FiniteFlagSampling.centeredFlag 24 (mark adj v) true (a+1)) := by
  classical
  by_cases hv : v ∈ W
  · simp only [hv, if_true, FiniteFlagSampling.sampledMoment, singleton_subset_iff,
      powersetCard_one, sum_map, Function.Embedding.coeFn_mk, center_single, Int.cast_sum,
      mul_sum]
    have reduce (u w : Fin 25) :
        (summand adj a v u w : ℚ) = if u ≠ v then if w ≠ v then
          -5 * (FiniteFlagSampling.liftFactor ({v} : Finset (Fin 25)).card
            (({u} : Finset (Fin 25)) ∪ {w}).card *
            ((centered (adj v u) a : ℚ) * (centered (adj v w) (a+1) : ℚ))) else 0 else 0 := by
      by_cases hu : u = v <;> by_cases hw : w = v
      all_goals simp [summand, hu, hw, Ne.symm]
      by_cases h : u = w
      · subst w
        have key := scaled_pair u u
        simp at key ⊢
        linear_combination -((centered (adj v u) a : ℚ) *
          (centered (adj v u) (a+1) : ℚ)) * key
      · have key := scaled_pair u w
        simp [h] at key ⊢
        linear_combination -((centered (adj v u) a : ℚ) *
          (centered (adj v w) (a+1) : ℚ)) * key
    have diff : W \ {v} = W.filter (fun u => u ≠ v) := by ext; simp
    simp_rw [reduce, diff, sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases hu : u = v <;> simp [hu]
  · simp [hv, FiniteFlagSampling.sampledMoment]

theorem total_nonpositive (adj : Fin 25 → Fin 25 → Bool) (a : ℤ) :
    (∑ W ∈ FlagHistogram.samples, score adj W a) ≤ 0 := by
  have expand (W : Finset (Fin 25)) :
      (score adj W a : ℚ) =
      ∑ v : Fin 25, -5 * FiniteFlagSampling.sampledMoment W {v} 1
        (FiniteFlagSampling.centeredFlag 24 (mark adj v) true a)
        (FiniteFlagSampling.centeredFlag 24 (mark adj v) true (a+1)) := by
    simp_rw [← root_score, ← sum_filter]
    simp [score]
  have bound : (∑ W ∈ FlagHistogram.samples, (score adj W a : ℚ)) ≤ 0 := by
    simp_rw [expand]
    rw [sum_comm]
    apply sum_nonpos
    intro v _
    rw [← mul_sum]
    simpa [FlagHistogram.samples] using FiniteFlagSampling.integer_row_nonpositive
      (univ : Finset (Fin 25)) {v} (by simp) (subset_univ _) 1 (by simp)
      (mark adj v) true a 5
  exact_mod_cast bound

theorem atlasScore_eq (G : FlagHistogram.Graph) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) {W : Finset (Fin 25)} (h : W ∈ FlagHistogram.samples) (a : ℤ) :
    atlasScore (FlagHistogram.index G ht W) a = score (fun v w => decide (G.Adj v w)) W a := by
  classical
  let j := FlagHistogram.index G ht W
  obtain ⟨e⟩ := FlagHistogram.index_iso G ht h
  let f : Fin 7 ↪ Fin 25 := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have onto : univ.map f = W := by
    ext w
    constructor
    · rintro hw
      obtain ⟨i, -, rfl⟩ := mem_map.mp hw
      exact (e i).property
    · intro hw
      refine mem_map.mpr ⟨e.symm ⟨w,hw⟩, mem_univ _, ?_⟩
      change ((e (e.symm ⟨w,hw⟩)) : Fin 25) = w
      simp
  have edges (x y : Fin 7) :
      FiniteFlagAtlas.edgeBit (FiniteFlagAtlas.code j) x y = decide (G.Adj (f x) (f y)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← FiniteFlagAtlas.representative_adj]
    exact e.map_rel_iff.symm
  change atlasScore j a = _
  unfold atlasScore score
  conv_rhs => rw [← onto]
  simp only [sum_map]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro w _
  simp [summand, edges, f.injective.eq_iff]

#print axioms total_nonpositive
#print axioms atlasScore_eq
end FlagMomentOne
