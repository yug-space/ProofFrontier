import AdversarialMiddle
import CounterRamseyCover
import PeakDegree
import SupportCore
import PositiveSupport
import MinimalDegree

/-! A weighted target for the remaining middle-density case of Erdős 23. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23.ExtremalMiddle
open LeafBridge AdversarialMiddle

/-- Equivalent cut colourings that agree on the measured degrees count only once. -/
def RichProfiles {V : Type} [Fintype V] (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) : Prop :=
  ∀ (root : V) (I : Finset V), (∀ i ∈ I, w i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    I.card ≤ (univ.image (fun (c : IndependentRank.Active G b w root) (i : I) ↦
      IndependentRank.monoDegree G c.val w i)).card

/-- All quantities below refer to the same finite graph. Zero weights are allowed. -/
abbrev Remaining : Prop := ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
  5 ≤ n → Fintype.card V = 5*n → G.CliqueFree 3 →
  (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
  Band n G.edgeFinset.card → Residual G n → Conditions G n → ¬ BinaryLabel G →
  (¬ ∃ t f, CounterRamseyCover.maps G t f) →
  ∀ (b : ℝ) (w : V → ℝ), 2/25 < b → WeightedExtremum.OptimalPeak G b w →
  (∀ φ : G.induce {i | w i ≠ 0} →g G.induce {i | w i ≠ 0}, Function.Injective φ) →
  (∀ i, 0 < w i → 2*b ≤ PeakDegree.degree G w i) →
  (∀ (S : Finset V), (∀ i ∉ S, w i = 0) →
    RichProfiles (G.comap fun i : S ↦ i.val) b (fun i ↦ w i)) → False

theorem general_of_weighted_remaining (paper : PublishedTails) (step : Remaining) :
    Erdos23.Statements.general := by
  apply general_of_remaining_without_binary paper
  intro n V _ G hn hc tf maximal band residual cond noBinary
  by_contra bad
  have noRamsey : ¬ ∃ t f, CounterRamseyCover.maps G t f := by
    rintro ⟨t,f,mapped⟩
    exact bad (CounterRamseyCover.good G t f mapped n hc tf paper)
  obtain ⟨b,w,gt,peak⟩ := WeightedExtremum.from_bad G n (by omega) hc bad
  exact step n V G hn hc tf maximal band residual cond noBinary noRamsey b w gt peak
    (SupportCore.support_core peak.1) (PeakDegree.degree_lower peak) (fun S off ↦
      IndependentRank.distinct_profile_count (PositiveSupport.restrict_peak peak S off))

/-- A density-independent target. The support, its weights and maximality all
refer to one graph; its order need not be a multiple of five. -/
def CoreBound : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (b : ℝ) (w : V → ℝ),
  G.CliqueFree 3 → (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
  (∀ i, 0 < w i) → WeightedExtremum.OptimalPeak G b w →
  (∀ f : G →g G, Function.Injective f) → (∀ i, 2*b ≤ PeakDegree.degree G w i) →
  RichProfiles G b w →
  (∀ (U : Type) [Fintype U] (K : SimpleGraph U), Fintype.card U < Fintype.card V →
    K.CliqueFree 3 → ∀ x ∈ stdSimplex ℝ U, WeightedExtremum.value K x ≤ 2/25) →
  (∀ i, w i < 1 → b ≤ (2/25)*(1-w i)^2 + w i*PeakDegree.degree G w i) → b ≤ 2/25

theorem general_of_core_bound (step : CoreBound) : Erdos23.Statements.general := by
  classical
  intro n V _ hc G tf
  suffices good : Good G n by
    obtain ⟨S,small⟩ := good
    obtain ⟨H,sub,bip,cut⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G S
    exact ⟨H,sub,bip,cut.trans_le small⟩
  by_cases hz : n = 0
  · subst n
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hc)
    have empty : G = ⊥ := by ext v; exact isEmptyElim v
    exact ⟨∅,by simp [empty]⟩
  by_contra bad
  obtain ⟨W,small⟩ := SaturatedPeak.minimal_from_bad G n (Nat.pos_of_ne_zero hz) hc tf bad
  let _ := W.fintype
  apply W.above.not_ge
  apply step W.V W.graph W.b W.w W.triangleFree W.maximal W.positive W.peak
  · exact W.core
  · exact fun i ↦ PeakDegree.degree_lower W.peak i (W.positive i)
  · exact IndependentRank.distinct_profile_count W.peak
  · exact small
  · exact MinimalDegree.deletion_bound W small

#print axioms general_of_core_bound
#print axioms general_of_weighted_remaining
end Erdos23.ExtremalMiddle
