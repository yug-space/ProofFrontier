import ApproxRamsey
import DensityEndpoint
import DominatingPair
import HomDefect
import RoundWitness
import StationaryCuts

/-! The weighted density band and cut restrictions hold on the same least-order support. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.WeightedObstruction
open WeightedExtremum WeightedNeighborhood WeightedTransfer SaturatedPeak

theorem strict_density (paper : LeafBridge.PublishedTails) {N : ℕ} (H : Witness (2/25) N) :
    letI := H.fintype
    2486/10000 < density H.graph H.w ∧ density H.graph H.w < 3197/10000 := by
  let := H.fintype
  apply DensityEndpoint.strict_band H.graph H.w H.positive H.peak.1.1 (H.above.trans_eq H.peak.2.1.symm)
  intro z nn bad
  rcases closed_band paper H.graph H.triangleFree z nn with bounded | ⟨lo,hi⟩
  · unfold Bounded at bounded
    linarith
  · constructor <;> linarith

/-- These simultaneous tests use the normalized weights of the same core throughout. -/
def Conditions {N : ℕ} (H : Witness (2/25) N) : Prop :=
  letI := H.fintype
  (2486/10000 < density H.graph H.w ∧ density H.graph H.w < 3197/10000) ∧
  (∀ i, 3 ≤ H.graph.degree i) ∧
  (∀ x y, ¬DominatingPair.Dominates H.graph x y) ∧
  (∀ {u r v}, H.graph.Adj u r → H.graph.Adj r v → u ≠ v →
    ∃ e : cycleGraph 5 ↪g H.graph, e 0 = u ∧ e 1 = r ∧ e 2 = v) ∧
  (∃ μ : StationaryCuts.Tight H.graph H.b H.w → ℝ, (∀ c, 0 ≤ μ c) ∧ (∑ c, μ c = 1) ∧
    ∀ i, ∑ c, μ c * IndependentRank.monoDegree H.graph c.val H.w i = H.b) ∧
  (∀ A : Finset H.V, (∀ i ∈ A, ∀ j ∈ A, ¬H.graph.Adj i j) → 2*(∑ i ∈ A, H.w i) ≤ 1) ∧
  (∀ (J : SimpleGraph H.V), J ≤ H.graph → ∀ t f, CounterRamseyCover.maps J t f →
    209/92500 < ApproxRamsey.omitted H.graph J H.w) ∧
  (∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.CliqueFree 3 →
    Fintype.card U < Fintype.card H.V → ∀ f : H.V → U,
    H.b - 2/25 ≤ HomDefect.defect H.graph K f H.w)

theorem necessary (paper : LeafBridge.PublishedTails) {N : ℕ}
    (H : Witness (2/25) N) (small : SmallerSafe H) : Conditions H := by
  let := H.fintype
  have band := strict_density paper H
  refine ⟨band,DominatingPair.degree_three H,DominatingPair.no_pair H,
    fun {_ _ _} ↦ DominatingPair.path_pentagon H,StationaryCuts.balanced H.peak H.positive,
    StationaryCuts.independent_half H.peak H.positive (lt_trans (by norm_num) H.above),?_,?_⟩
  · intro J sub t f maps
    exact ApproxRamsey.lacks_ramsey sub H.w H.peak.1.1.1 (H.above.trans_eq H.peak.2.1.symm)
      band.2.le t f maps
  · intro U _ K tf less f
    exact HomDefect.distance H small K tf less f

theorem general_iff (paper : LeafBridge.PublishedTails) :
    Erdos23.Statements.general ↔
      ¬ ∃ (N : ℕ) (H : Witness (2/25) N), SmallerSafe H ∧ Conditions H := by
  constructor
  · rintro gen ⟨N,H,_,_⟩
    let := H.fintype
    have h := of_general gen H.graph H.triangleFree H.w H.peak.1.1.1
    unfold Bounded at h
    rw [H.peak.2.1,H.peak.1.1.2] at h
    linarith only [h,H.above]
  · intro excludes
    apply general_iff_weighted.mpr
    intro U _ G tf w nn
    by_contra bad
    have pos : 0 < ∑ i, w i := by
      by_contra! nonpos
      have zero : ∀ i, w i = 0 := fun i ↦ le_antisymm
        ((single_le_sum (s := univ) (fun j _ ↦ nn j) (mem_univ i)).trans nonpos) (nn i)
      have h := value_le G w (fun _ ↦ false)
      simp [IndependentFace.form,zero] at h
      exact bad (by unfold Bounded; simp [zero] at *; linarith)
    let s := (∑ i, w i)⁻¹
    let z := fun i ↦ s*w i
    have simplex : z ∈ stdSimplex ℝ U := ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr pos.le) (nn i),
      by simp [z,s,← mul_sum,pos.ne']⟩
    have hi : (2/25)*(∑ i, w i)^2 < value G w := by unfold Bounded at bad; linarith
    have above : 2/25 < value G z := by
      rw [show value G z = s^2 * value G w from WeightApproximation.value_scale G w s]
      dsimp [s]
      rw [inv_pow,← div_eq_inv_mul]
      exact (lt_div_iff₀ (sq_pos_of_pos pos)).mpr hi
    obtain ⟨H,small⟩ := minimal_of_weighted G tf z simplex _ above
    exact excludes ⟨_,H,small,necessary paper H small⟩

#print axioms strict_density
#print axioms general_iff
end Erdos23.WeightedObstruction
