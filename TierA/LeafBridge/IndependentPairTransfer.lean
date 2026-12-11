import CutInterpolation
import IndependentPairMinimax
import DominatingPair

/-! A two-cut certificate on the two faces obtained by transferring all mass
between two nonadjacent vertices. The costs count each monochromatic edge twice. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.IndependentPairTransfer
open IndependentFace WeightedExtremum CutInterpolation
variable {V : Type} [Fintype V]

def Certificate (G : SimpleGraph V) (x y : V → ℝ) (K : ℝ) : Prop :=
  ∃ (c d : V → Bool) (p : ℝ), p ∈ Set.Icc 0 1 ∧
    p*form G c x x + (1-p)*form G d x x ≤ K ∧
    p*form G c y y + (1-p)*form G d y y ≤ K

theorem segment_iff (G : SimpleGraph V) {x y : V → ℝ} (ind : IndependentChange G x y) (K : ℝ) :
    (∀ t ∈ Set.Icc 0 1, value G (mix x y t) ≤ K) ↔ Certificate G x y K := by
  have att (v : V → ℝ) : value G v ≤ K ↔ ∃ c, form G c v v ≤ K := by
    constructor
    · intro h
      obtain ⟨c,_,hc⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
        (fun c ↦ form G c v v)
      exact ⟨c, hc ▸ h⟩
    · rintro ⟨c,h⟩
      exact (value_le G v c).trans h
  simp only [att,affine G _ ind]
  exact IndependentPairMinimax.two_cut_iff _ _ _

/-- Testing just a subinterval uses its two endpoint costs. In particular the
density cutoffs may be applied first since the density itself is affine. -/
theorem subsegment_iff (G : SimpleGraph V) {x y : V → ℝ} (ind : IndependentChange G x y)
    (l r K : ℝ) :
    (∀ t ∈ Set.Icc 0 1, value G (mix x y ((1-t)*l+t*r)) ≤ K) ↔
      Certificate G (mix x y l) (mix x y r) K := by
  have small : IndependentChange G (mix x y l) (mix x y r) := by
    intro i j edge
    rcases ind i j edge with hi|hj
    · left
      simp only [mix,hi]
      ring
    · right
      simp only [mix,hj]
      ring
  have compose (t : ℝ) : mix (mix x y l) (mix x y r) t = mix x y ((1-t)*l+t*r) := by
    funext i
    simp only [mix]
    ring
  simpa only [compose] using segment_iff G small K

/-- When neither endpoint's good cut works at the other endpoint, two cuts
still suffice precisely when their opposite excesses fit the two margins. -/
theorem certificate_iff_margins (G : SimpleGraph V) (x y : V → ℝ) (K : ℝ) :
    let A := fun c ↦ form G c x x
    let B := fun c ↦ form G c y y
    Certificate G x y K ↔
      (∃ c, A c ≤ K ∧ B c ≤ K) ∨
      ∃ c d, A c ≤ K ∧ K < B c ∧ K < A d ∧ B d ≤ K ∧
        (A d-K)*(B c-K) ≤ (K-A c)*(K-B d) := by
  intro A B
  constructor
  · rintro ⟨c,d,p,hp,ha,hb⟩
    change p*A c+(1-p)*A d ≤ K at ha
    change p*B c+(1-p)*B d ≤ K at hb
    by_cases both : ∃ c, A c ≤ K ∧ B c ≤ K
    · exact Or.inl both
    right
    have extract (u v : V → Bool) (q : ℝ) (hq : q ∈ Set.Icc 0 1)
        (first : A u ≤ K) (h1 : q*A u+(1-q)*A v ≤ K) (h2 : q*B u+(1-q)*B v ≤ K) :
        ∃ c d, A c ≤ K ∧ K < B c ∧ K < A d ∧ B d ≤ K ∧
          (A d-K)*(B c-K) ≤ (K-A c)*(K-B d) := by
      have bu : K < B u := lt_of_not_ge (fun hu ↦ both ⟨u,first,hu⟩)
      have bv : B v ≤ K := by
        by_contra! bad
        have mid := min_le_left (B u) (B v)
        have last := min_le_right (B u) (B v)
        have up := add_le_add (mul_le_mul_of_nonneg_left mid hq.1)
          (mul_le_mul_of_nonneg_left last (sub_nonneg.mpr hq.2))
        nlinarith only [up,h2,lt_min bu bad]
      have av : K < A v := lt_of_not_ge (fun hv ↦ both ⟨v,hv,bv⟩)
      refine ⟨u,v,first,bu,av,bv,?_⟩
      have : 0 ≤ B u-B v := by linarith
      have : 0 ≤ A v-A u := by linarith
      linear_combination (B u-B v)*h1 + (A v-A u)*h2
    by_cases ac : A c ≤ K
    · exact extract c d p hp ac ha hb
    have ad : A d ≤ K := by
      by_contra! high
      have up := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (A c) (A d)) hp.1)
        (mul_le_mul_of_nonneg_left (min_le_right (A c) (A d)) (sub_nonneg.mpr hp.2))
      nlinarith only [up,ha,lt_min (lt_of_not_ge ac) high]
    apply extract d c (1-p) ⟨sub_nonneg.mpr hp.2,by linarith [hp.1]⟩ ad <;> linarith
  · rintro (⟨c,ha,hb⟩|⟨c,d,ac,bc,ad,bd,prod⟩)
    · exact ⟨c,c,1,⟨by norm_num,le_rfl⟩,by simpa using ha,by simpa using hb⟩
    let p := (A d-K)/(A d-A c)
    have den : 0<A d-A c := by linarith
    have eq : p*(A d-A c)=A d-K := div_mul_cancel₀ _ den.ne'
    have hp : p ∈ Set.Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ad.le) den.le,(div_le_one den).2 (by linarith)⟩
    refine ⟨c,d,p,hp,?_,?_⟩
    · change p*A c+(1-p)*A d ≤ K
      linarith
    · change p*B c+(1-p)*B d ≤ K
      apply (le_of_mul_le_mul_right _ den)
      linear_combination prod + (B c-B d)*eq

/-- Move all mass at a to b. -/
noncomputable def collapse (w : V → ℝ) (a b i : V) : ℝ :=
  w i + (if b=i then w a else 0) - (if a=i then w a else 0)

theorem collapse_simplex {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V) {a b : V} (ne : a≠b) :
    collapse w a b ∈ stdSimplex ℝ V := by
  refine ⟨fun i ↦ ?_,?_⟩
  · by_cases ai : a=i
    · subst i
      simp [collapse,ne.symm]
    · by_cases bi : b=i <;> simp [collapse,ai,bi,hw.1,add_nonneg]
  · simp [collapse,sum_sub_distrib,sum_add_distrib,hw.2]

omit [Fintype V] in
theorem independent (G : SimpleGraph V) (w : V → ℝ) {a b : V} (miss : ¬G.Adj a b) :
    IndependentChange G (collapse w a b) (collapse w b a) := by
  intro i j edge
  by_cases i1 : a=i ∨ b=i
  · right
    have j1 : a≠j ∧ b≠j := by
      rcases i1 with h|h <;> subst i <;> constructor <;> rintro rfl
      · exact edge.ne rfl
      · exact miss edge
      · exact miss edge.symm
      · exact edge.ne rfl
    simp [collapse,j1.1,j1.2]
  · push Not at i1
    exact Or.inl (by simp [collapse,i1.1,i1.2])

omit [Fintype V] in
theorem recover (w : V → ℝ) {a b : V} (ne : a≠b) (pos : w a+w b≠0) :
    mix (collapse w a b) (collapse w b a) (w a/(w a+w b)) = w := by
  funext i
  by_cases ai : a=i
  · subst i
    simp [mix,collapse,ne.symm]
    field_simp
  · by_cases bi : b=i
    · subst i
      simp [mix,collapse,ne]
      field_simp [pos]
      ring
    · simp [mix,collapse,ai,bi]
      ring

/-- Each endpoint has a good cut in a counterexample of least order because
it has one fewer positive vertex. -/
theorem face_safe {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (small : SaturatedPeak.SmallerSafe H) {a b : H.V} (ne : a≠b) :
    letI := H.fintype
    value H.graph (collapse H.w a b) ≤ K := by
  classical
  let := H.fintype
  let x := collapse H.w a b
  have unit : x ∈ stdSimplex ℝ H.V := collapse_simplex H.peak.1.1 ne
  have at_a : x a = 0 := by simp [x,collapse,ne.symm]
  let S := (univ : Finset H.V).erase a
  have off : ∀ i ∉ S, x i=0 := by simpa [S] using at_a
  have mass : (∑ j : S, x j.val) = 1 := by
    rw [←sum_subtype S (fun _ ↦ Iff.rfl)]
    simp [S,at_a,unit.2]
  rw [PositiveSupport.value_restrict H.graph S x off]
  apply small
  · rw [Fintype.card_coe]
    exact (card_lt_card (erase_ssubset (mem_univ a))).trans_eq card_univ
  · exact H.triangleFree.comap (SimpleGraph.Embedding.induce (G := H.graph) (S : Set H.V)).isContained
  · exact ⟨fun j ↦ unit.1 j.val,mass⟩

/-- On every nonedge of a strict obstruction, all pairs of cuts that work at
opposite faces strictly fail the product-of-margins inequality. -/
theorem obstruction_margins {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    {a b : H.V} (ne : a≠b) (miss : ¬H.graph.Adj a b) :
    letI := H.fintype
    let x := collapse H.w a b
    let y := collapse H.w b a
    let A := fun c ↦ form H.graph c x x
    let B := fun c ↦ form H.graph c y y
    ∀ c d, A c ≤ K → B d ≤ K →
      K < B c ∧ K < A d ∧ (K-A c)*(K-B d) < (A d-K)*(B c-K) := by
  let := H.fintype
  intro x y A B c d ac bd
  have no : ¬Certificate H.graph x y K := by
    intro cert
    have seg := (segment_iff H.graph (independent H.graph H.w miss) _).2 cert
    have pos := add_pos (H.positive a) (H.positive b)
    have bound := seg (H.w a/(H.w a+H.w b)) ⟨div_nonneg (H.positive a).le pos.le,
      (div_le_one pos).2 (le_add_of_nonneg_right (H.positive b).le)⟩
    rw [recover _ ne pos.ne',H.peak.2.1] at bound
    exact H.above.not_ge bound
  have test := (certificate_iff_margins H.graph x y K).2
  have bc : K<B c := lt_of_not_ge (fun h ↦ no (test (Or.inl ⟨c,ac,h⟩)))
  have ad : K<A d := lt_of_not_ge (fun h ↦ no (test (Or.inl ⟨d,h,bd⟩)))
  exact ⟨bc,ad,lt_of_not_ge (fun h ↦ no (test (Or.inr ⟨c,d,ac,bc,ad,bd,h⟩)))⟩

/-- Every strict obstruction contains a nonedge with positive mass on both ends.
The two-face certificate is therefore equivalent to the original finite conjecture. -/
theorem general_iff : Erdos23.Statements.general ↔
    ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.CliqueFree 3 →
      ∀ (w : U → ℝ), w ∈ stdSimplex ℝ U → ∀ (a b : U), a≠b → ¬G.Adj a b →
        Certificate G (collapse w a b) (collapse w b a) (2/25) := by
  constructor
  · intro gen U inst G tf w hw a b ne miss
    apply (segment_iff G (independent G w miss) _).1
    intro t ht
    have unit := simplex (collapse_simplex hw ne) (collapse_simplex hw ne.symm) ht
    have h := WeightedTransfer.of_general gen G tf _ unit.1
    unfold WeightedTransfer.Bounded at h
    rw [unit.2] at h
    linarith
  · intro cert n U inst order G tf
    suffices good : LeafBridge.Good G n by
      obtain ⟨S,hs⟩ := good
      obtain ⟨K,sub,bip,del⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G S
      exact ⟨K,sub,bip,del.trans_le hs⟩
    by_cases zero : n=0
    · subst n
      have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by simpa using order)
      have empty : G = ⊥ := by ext v; exact isEmptyElim v
      exact ⟨∅,by simp [empty]⟩
    by_contra bad
    obtain ⟨H⟩ := SaturatedPeak.from_bad G n (Nat.pos_of_ne_zero zero) order tf bad
    let := H.fintype
    have unit := H.peak.1.1
    cases isEmpty_or_nonempty H.V with
    | inl empty => simpa using unit.2
    | inr inhabited =>
      let a := Classical.choice inhabited
      have miss := DominatingPair.no_pair H a a
      unfold DominatingPair.Dominates at miss
      push Not at miss
      obtain ⟨b,ne,_,ab,_⟩ := miss
      have seg := (segment_iff H.graph (independent H.graph H.w ab) _).2
        (cert _ H.graph H.triangleFree H.w unit a b ne.symm ab)
      have pos := add_pos (H.positive a) (H.positive b)
      have bound := seg (H.w a/(H.w a+H.w b)) ⟨div_nonneg (H.positive a).le pos.le,
        (div_le_one pos).2 (le_add_of_nonneg_right (H.positive b).le)⟩
      rw [recover _ ne.symm pos.ne',H.peak.2.1] at bound
      exact H.above.not_ge bound

#print axioms face_safe
#print axioms obstruction_margins
#print axioms subsegment_iff
#print axioms certificate_iff_margins
#print axioms segment_iff
#print axioms general_iff
end Erdos23.IndependentPairTransfer
