import PositiveSupport
import SupportCore

/-! Saturate on the actual positive support of a weighted obstruction. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SaturatedPeak
open IndependentFace WeightedExtremum

/-- A witness with all its vertex weights positive and its triangle-free graph saturated. -/
structure Witness (threshold : ℝ) (budget : ℕ) where
  V : Type
  [fintype : Fintype V]
  graph : SimpleGraph V
  order : Fintype.card V ≤ budget
  triangleFree : graph.CliqueFree 3
  maximal : ∀ L : SimpleGraph V, graph ≤ L → L.CliqueFree 3 → L = graph
  b : ℝ
  w : V → ℝ
  above : threshold < b
  positive : ∀ i, 0 < w i
  peak : OptimalPeak graph b w

private theorem value_mono {V : Type} [Fintype V] {G K : SimpleGraph V} (le : G ≤ K)
    {w : V → ℝ} (nonneg : ∀ i, 0 ≤ w i) : value G w ≤ value K w := by
  apply (le_inf'_iff _ _).mpr
  intro c _
  apply (value_le G w c).trans
  unfold form
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (nonneg j)
  apply mul_le_mul_of_nonneg_right _ (nonneg i)
  by_cases hit : G.Adj i j ∧ c i = c j
  · simp [kernel, hit, le hit.1]
  · simp [kernel,hit]
    split <;> norm_num

private theorem descend (threshold : ℝ) (budget : ℕ) (N : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (z : V → ℝ),
      Fintype.card V = N → N ≤ budget → G.CliqueFree 3 → z ∈ stdSimplex ℝ V →
        threshold < value G z → Nonempty (Witness threshold budget) := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V inst G z hN size tf hz above
    obtain ⟨K, gle, sat⟩ := Finite.exists_le_maximal (p := fun H : SimpleGraph V ↦ H.CliqueFree 3) tf
    obtain ⟨b,w,improvement,pk⟩ := exists_optimal_peak K z hz
    have large := (above.trans_le (value_mono gle hz.1)).trans_le improvement
    by_cases pos : ∀ i, 0 < w i
    · exact ⟨{ V := V, graph := K, order := hN.trans_le size, triangleFree := sat.1,
               maximal := fun L inc tr ↦ le_antisymm (sat.2 tr inc) inc,
               b := b, w := w, above := large, positive := pos, peak := pk }⟩
    push Not at pos
    obtain ⟨v,hv⟩ := pos
    have zero : w v = 0 := le_antisymm hv (pk.1.1.1 v)
    let S := (univ : Finset V).erase v
    have off (i : V) (hi : i ∉ S) : w i = 0 := by
      have eq : i = v := by simpa [S] using hi
      simpa [eq] using zero
    have smaller : Fintype.card S < N := by
      rw [← hN, Fintype.card_coe]
      exact card_lt_card (erase_ssubset (mem_univ v))
    have truncated := PositiveSupport.restrict_peak pk S off
    have tri : (K.comap (fun i : S ↦ i.val)).CliqueFree 3 :=
      sat.1.comap (SimpleGraph.Embedding.induce (G := K) (S : Set V)).isContained
    exact ih _ smaller S _ _ rfl (smaller.le.trans size) tri truncated.1.1
      (large.trans_eq truncated.2.1.symm)

/-- Any weighted violation yields a triangle-free saturated positive peak with at
most the original number of vertices, for the very same violation threshold. -/
theorem of_weighted {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (z : V → ℝ) (hz : z ∈ stdSimplex ℝ V) (threshold : ℝ) (above : threshold < value G z) :
    Nonempty (Witness threshold (Fintype.card V)) :=
  descend _ _ _ V G z rfl le_rfl tf hz above

/-- A bad ordinary finite graph produces a saturated, fully positive weighted extremum
above the Erdős threshold. No density-tail result is needed. -/
theorem from_bad {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hc : Fintype.card V = 5*n) (tf : G.CliqueFree 3) (bad : ¬LeafBridge.Good G n) :
    Nonempty (Witness (2/25) (Fintype.card V)) := by
  obtain ⟨b,w,above,pk⟩ := WeightedExtremum.from_bad G n hn hc bad
  exact of_weighted G tf w pk.1.1 _ (above.trans_eq pk.2.1.symm)

/-- Every pair of nonadjacent distinct vertices has a common positive-weight neighbor. -/
theorem Witness.common {t : ℝ} {N : ℕ} (H : Witness t N) {u v : H.V}
    (ne : u ≠ v) (missing : ¬H.graph.Adj u v) : ∃ x, H.graph.Adj u x ∧ H.graph.Adj v x := by
  let := H.fintype
  exact OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.maximal_common_neighbor H.graph
    H.triangleFree H.maximal ne missing

/-- Every endomorphism of the saturated positive witness is injective. -/
theorem Witness.core {t : ℝ} {N : ℕ} (H : Witness t N)
    (φ : H.graph →g H.graph) : Function.Injective φ := by
  let := H.fintype
  exact fun {x y} ↦ SupportCore.injective_on_support H.peak.1 φ
    (fun _ _ _ _ h ↦ φ.map_adj h) (H.positive x).ne' (H.positive y).ne'

private def badOrder (t : ℝ) (k : ℕ) : Prop :=
  ∃ (U : Type) (inst : Fintype U), letI := inst
    ∃ (G : SimpleGraph U) (z : U → ℝ), Fintype.card U = k ∧
      G.CliqueFree 3 ∧ z ∈ stdSimplex ℝ U ∧ t < value G z

/-- A minimum-order weighted obstruction satisfies the conjectured bound on
every smaller triangle-free graph, with arbitrary simplex weights. -/
def SmallerSafe {t : ℝ} {N : ℕ} (H : Witness t N) : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), Fintype.card U < @Fintype.card H.V H.fintype →
    K.CliqueFree 3 → ∀ x ∈ stdSimplex ℝ U, value K x ≤ t

theorem minimal_of_weighted {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (z : V → ℝ) (hz : z ∈ stdSimplex ℝ V) (t : ℝ) (above : t < value G z) :
    ∃ H : Witness t (Fintype.card V), SmallerSafe H := by
  classical
  have start : badOrder t (Fintype.card V) := ⟨V,inferInstance,G,z,rfl,tf,hz,above⟩
  let has : ∃ k, badOrder t k := ⟨_,start⟩
  let m := Nat.find has
  have small : m ≤ Fintype.card V := Nat.find_min' has start
  obtain ⟨U,inst,K,x,card,tri,simplex,high⟩ := Nat.find_spec has
  let := inst
  obtain ⟨M⟩ := of_weighted K tri x simplex t high
  have bound : @Fintype.card M.V M.fintype ≤ m := M.order.trans card.le
  let T : Witness t (Fintype.card V) := { M with order := bound.trans small }
  refine ⟨T, ?_⟩
  intro A ai L less ltFree y hy
  by_contra! bad
  have earlier : Fintype.card A < m := less.trans_le bound
  exact Nat.find_min has earlier ⟨A,ai,L,y,rfl,ltFree,hy,bad⟩

theorem minimal_from_bad {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hc : Fintype.card V = 5*n) (tf : G.CliqueFree 3) (bad : ¬LeafBridge.Good G n) :
    ∃ H : Witness (2/25) (Fintype.card V), SmallerSafe H := by
  obtain ⟨b,w,above,pk⟩ := WeightedExtremum.from_bad G n hn hc bad
  exact minimal_of_weighted G tf w pk.1.1 _ (above.trans_eq pk.2.1.symm)

#print axioms minimal_from_bad
#print axioms Witness.common
#print axioms Witness.core
#print axioms from_bad
end Erdos23.SaturatedPeak
