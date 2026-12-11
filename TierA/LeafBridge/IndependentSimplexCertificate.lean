import IndependentPairTransfer
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! Exact finite cut mixtures for jointly redistributing mass on an independent set. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.IndependentSimplexCertificate
open WeightedExtremum IndependentFace

variable {C I V : Type} [Fintype C] [Fintype I] [Fintype V]

private def payoff (A : C → I → ℝ) (q : C → ℝ) (p : I → ℝ) :=
  ∑ c, q c * ∑ i, p i * A c i

private theorem simplex_nonempty (T : Type) [Fintype T] [Nonempty T] :
    (stdSimplex ℝ T).Nonempty := ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary T)⟩

/-- A finite payoff matrix admits a probability mixture of rows meeting every column
budget if and only if every distribution on columns admits a single row meeting the budget. -/
theorem matrix_iff [Nonempty C] [Nonempty I] (A : C → I → ℝ) (K : ℝ) :
    (∀ p ∈ stdSimplex ℝ I, ∃ c, ∑ i, p i * A c i ≤ K) ↔
      ∃ q ∈ stdSimplex ℝ C, ∀ i, ∑ c, q c * A c i ≤ K := by
  have left (p : I → ℝ) : ConvexOn ℝ (stdSimplex ℝ C) (fun q ↦ payoff A q p) := by
    refine ⟨convex_stdSimplex _ _,fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [payoff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,←mul_sum]
  have right (q : C → ℝ) : ConcaveOn ℝ (stdSimplex ℝ I) (payoff A q) := by
    refine ⟨convex_stdSimplex _ _,fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [payoff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,←mul_sum,mul_add]
    rw [←sum_add_distrib]
    simp only [mul_sum, sum_add_distrib]
    ring_nf
  have lc (p : I → ℝ) : Continuous (fun q ↦ payoff A q p) := by unfold payoff; fun_prop
  have rc (q : C → ℝ) : Continuous (payoff A q) := by unfold payoff; fun_prop
  constructor
  · intro test
    obtain ⟨q,hq,p,hp,saddle⟩ := Sion.exists_isSaddlePointOn (f:=payoff A)
      (simplex_nonempty C) (convex_stdSimplex _ _) (isCompact_stdSimplex ℝ C)
      (fun p _ ↦ (lc p).lowerSemicontinuous.lowerSemicontinuousOn _)
      (fun p _ ↦ (left p).quasiconvexOn)
      (convex_stdSimplex _ _) (simplex_nonempty I) (isCompact_stdSimplex ℝ I)
      (fun q _ ↦ (rc q).upperSemicontinuous.upperSemicontinuousOn _)
      (fun q _ ↦ (right q).quasiconcaveOn)
    obtain ⟨c,good⟩ := test p hp
    refine ⟨q,hq,fun i ↦ ?_⟩
    have h := saddle _ (single_mem_stdSimplex ℝ c) _ (single_mem_stdSimplex ℝ i)
    simpa [payoff,Pi.single_apply] using h.trans (by simpa [payoff,Pi.single_apply] using good :
      payoff A (Pi.single c 1) p ≤ K)
  · rintro ⟨q,hq,good⟩ p hp
    obtain ⟨c,_,mc⟩ := exists_mem_eq_inf' (s := (univ : Finset C)) univ_nonempty
      (fun c ↦ ∑ i, p i * A c i)
    refine ⟨c,?_⟩
    have lo (d : C) : (∑ i, p i * A c i) ≤ ∑ i, p i * A d i :=
      mc ▸ inf'_le _ (mem_univ d)
    calc
      _ = ∑ d, q d * ∑ i, p i * A c i := by rw [←sum_mul,hq.2,one_mul]
      _ ≤ payoff A q p := sum_le_sum (fun d _ ↦ mul_le_mul_of_nonneg_left (lo d) (hq.1 d))
      _ = ∑ i, p i * ∑ d, q d * A d i := by
        simp only [payoff,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun d _ ↦ by ring
      _ ≤ ∑ i, p i*K := sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (good i) (hp.1 i))
      _ = K := by rw [←sum_mul,hp.2,one_mul]

/-- Only as many cuts as concentrated faces are required. Helly's theorem
applies in the simplex with one redundant coordinate removed. -/
theorem sparse_matrix [Nonempty C] [Nonempty I] (A : C → I → ℝ) (K : ℝ)
    (good : ∀ p ∈ stdSimplex ℝ I, ∃ c, ∑ i, p i*A c i ≤ K) :
    ∃ s : Finset C, s.card≤Fintype.card I ∧
      ∃ μ ∈ stdSimplex ℝ s, ∀ i, ∑ c : s, μ c * A c i ≤ K := by
  classical
  let i₀ := Classical.arbitrary I
  let J := {i : I // i≠i₀}
  let fill (x : J → ℝ) (i : I) := if h : i=i₀ then 1-∑ j, x j else x ⟨i,h⟩
  have fills (p : I → ℝ) (hp : p∈stdSimplex ℝ I) : fill (fun j ↦ p j.val)=p := by
    funext i
    by_cases eq : i=i₀
    · subst i
      have h := univ.sum_erase_add p (mem_univ i₀)
      have erase : (∑ j : J, p j.val) = ∑ j ∈ univ.erase i₀, p j := by
        rw [sum_subtype _ (fun j ↦ show j ∈ univ.erase i₀ ↔ j≠i₀ by simp)]
      simp only [fill,dif_pos rfl,erase]
      linarith only [h,hp.2]
    · simp [fill,eq]
  have preserves (x y : J → ℝ) (a b : ℝ) (one : a+b=1) :
      fill (a • x+b • y)=a • fill x+b • fill y := by
    funext i
    by_cases eq : i=i₀
    · simp only [fill,dif_pos eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
      linarith
    · simp [fill,eq]
  let bad (c : C) := {x : J → ℝ | fill x ∈ stdSimplex ℝ I ∧ K < ∑ i, fill x i*A c i}
  have convex (c : C) : Convex ℝ (bad c) := by
    intro x hx y hy a b ha hb hab
    change fill x ∈ _ ∧ _ at hx
    change fill y ∈ _ ∧ _ at hy
    change fill _ ∈ _ ∧ _
    rw [preserves x y a b hab]
    refine ⟨convex_stdSimplex _ _ hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    exact convex_Ioi K hx.2 hy.2 ha hb hab
  have dim : Module.finrank ℝ (J → ℝ)+1=Fintype.card I := by
    rw [Module.finrank_pi]
    have total := Fintype.card_subtype_compl (fun i : I ↦ i=i₀)
    change Fintype.card J = _ at total
    simp only [Fintype.card_unique] at total
    have := Fintype.card_pos (α:=I)
    omega
  have clash : ¬(⋂ c ∈ (univ : Finset C), bad c).Nonempty := by
    rintro ⟨x,hx⟩
    have h : ∀ c, x∈bad c := by simpa using hx
    obtain ⟨c,works⟩ := good (fill x) (h (Classical.arbitrary C)).1
    exact (h c).2.not_ge works
  by_contra! no
  apply clash
  apply Convex.helly_theorem' (𝕜:=ℝ) (fun c _ ↦ convex c)
  intro s _ size
  rw [dim] at size
  by_cases ne : s.Nonempty
  · have := ne.to_subtype
    have fail := mt (matrix_iff (fun c : s ↦ A c.val) K).mp (by simpa using no s size)
    push Not at fail
    obtain ⟨p,hp,hard⟩ := fail
    refine ⟨fun j ↦ p j.val,?_⟩
    simp only [Set.mem_iInter]
    exact fun c hc ↦ by
      change fill (fun j ↦ p j.val) ∈ _ ∧ _
      rw [fills p hp]
      exact ⟨hp,hard ⟨c,hc⟩⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- Redistribute a fixed mass on a prescribed vertex set. Outside weights stay fixed. -/
noncomputable def redistribute (w : V → ℝ) (S : Finset V) (M : ℝ) (p : S → ℝ) (i : V) : ℝ :=
  if h : i ∈ S then M*p ⟨i,h⟩ else w i

/-- All of the variable mass is concentrated at one vertex. -/
noncomputable def face (w : V → ℝ) (S : Finset V) (M : ℝ) (t : S) : V → ℝ :=
  redistribute w S M (Pi.single t 1)

def Certificate (G : SimpleGraph V) (x : I → V → ℝ) (K : ℝ) : Prop :=
  ∃ q ∈ stdSimplex ℝ (V → Bool), ∀ i, ∑ c, q c * form G c (x i) (x i) ≤ K

/-- A general family of weight vectors is affine for cut loss when every edge
has at least one endpoint constant across the family. -/
theorem affine (G : SimpleGraph V) (c : V → Bool) (x : I → V → ℝ)
    (p : I → ℝ) (hp : p ∈ stdSimplex ℝ I)
    (fixed : ∀ i j, G.Adj i j → (∃ a, ∀ s, x s i=a) ∨ (∃ b, ∀ s, x s j=b)) :
    let z := fun v ↦ ∑ s, p s * x s v
    form G c z z = ∑ s, p s * form G c (x s) (x s) := by
  let z := fun v ↦ ∑ s, p s * x s v
  have fixedAt (i : V) (a : ℝ) (h : ∀ s, x s i=a) : z i=a := by
    simp only [z,h,←sum_mul,hp.2,one_mul]
  have cell (i j : V) : kernel G c i j*z i*z j =
      ∑ s, p s*(kernel G c i j*x s i*x s j) := by
    by_cases e : G.Adj i j
    · rcases fixed i j e with ⟨a,ha⟩|⟨b,hb⟩
      · rw [fixedAt i a ha]
        simp only [z,ha,mul_sum]
        exact sum_congr rfl fun s _ ↦ by ring
      · rw [fixedAt j b hb]
        simp only [z,hb,mul_sum,sum_mul]
        exact sum_congr rfl fun s _ ↦ by ring
    · simp [kernel,e]
  change form G c z z=_
  simp only [form,mul_sum]
  calc
    _ = ∑ i : V, ∑ j : V, ∑ s : I, p s*(kernel G c i j*x s i*x s j) :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ cell i j
    _ = _ := by
      rw [sum_comm (s:=univ) (t:=univ (α:=V)) (f:=fun s i ↦ ∑ j, p s*(kernel G c i j*x s i*x s j))]
      exact sum_congr rfl (fun i _ ↦ sum_comm)

private theorem attained (G : SimpleGraph V) (w : V → ℝ) (K : ℝ) :
    value G w ≤ K ↔ ∃ c, form G c w w ≤ K := by
  constructor
  · intro h
    obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
      (fun c ↦ form G c w w)
    exact ⟨c,eq ▸ h⟩
  · rintro ⟨c,h⟩
    exact (value_le G w c).trans h

/-- For any specified finite list of independent-face weight vectors, one
common cut mixture suffices exactly when all their convex combinations are safe. -/
theorem family_iff [Nonempty I] (G : SimpleGraph V) (x : I → V → ℝ) (K : ℝ)
    (fixed : ∀ i j, G.Adj i j → (∃ a, ∀ s, x s i=a) ∨ (∃ b, ∀ s, x s j=b)) :
    (∀ p ∈ stdSimplex ℝ I, value G (fun v ↦ ∑ s, p s*x s v) ≤ K) ↔ Certificate G x K := by
  unfold Certificate
  rw [← matrix_iff]
  apply forall_congr' (fun p ↦ forall_congr' fun hp ↦ ?_)
  rw [attained]
  simp only [affine G _ x p hp fixed]

omit [Fintype V] in
theorem barycenter (w : V → ℝ) (S : Finset V) (M : ℝ) (p : S → ℝ)
    (hp : p ∈ stdSimplex ℝ S) :
    (fun i ↦ ∑ s, p s*face w S M s i) = redistribute w S M p := by
  funext i
  by_cases hi : i∈S
  · simp [face,redistribute,hi,Pi.single_apply,mul_ite,mul_comm]
  · simp only [face,redistribute,dif_neg hi,←sum_mul,hp.2,one_mul]

/-- The concentrated faces give a simultaneous certificate for all independent
redistributions, for any fixed mass and arbitrary outside weights. -/
theorem simplex_iff (G : SimpleGraph V) (S : Finset V) (ne : S.Nonempty)
    (ind : ∀ i∈S, ∀ j∈S, ¬G.Adj i j) (w : V → ℝ) (M K : ℝ) :
    (∀ p ∈ stdSimplex ℝ S, value G (redistribute w S M p) ≤ K) ↔
      Certificate G (face w S M) K := by
  have := ne.to_subtype
  have fixed (i j : V) (e : G.Adj i j) :
      (∃ a, ∀ s, face w S M s i=a) ∨ (∃ b, ∀ s, face w S M s j=b) := by
    by_cases hi : i∈S
    · have hj : j∉S := fun hj ↦ ind i hi j hj e
      exact Or.inr ⟨w j,fun s ↦ by simp [face,redistribute,hj]⟩
    · exact Or.inl ⟨w i,fun s ↦ by simp [face,redistribute,hi]⟩
  rw [← family_iff G _ K fixed]
  exact forall_congr' (fun p ↦ forall_congr' fun hp ↦ by rw [barycenter _ _ _ _ hp])

/-- Total mass on the redistributable set. -/
def mass (w : V → ℝ) (S : Finset V) : ℝ := ∑ i : S, w i

theorem redistribute_simplex (w : V → ℝ) (hw : w∈stdSimplex ℝ V) (S : Finset V)
    (p : S → ℝ) (hp : p∈stdSimplex ℝ S) :
    redistribute w S (mass w S) p ∈ stdSimplex ℝ V := by
  have pos : 0≤mass w S := sum_nonneg (fun i _ ↦ hw.1 i)
  refine ⟨fun i ↦ ?_,?_⟩
  · by_cases hi : i∈S <;> simp [redistribute,hi,hp.1,hw.1,pos,mul_nonneg]
  · rw [← hw.2,← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i∈S),
      ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i∈S) w]
    have on (i : S) : redistribute w S (mass w S) p i = mass w S * p i := dif_pos i.property
    have off (i : {i // i∉S}) : redistribute w S (mass w S) p i = w i := dif_neg i.property
    simp only [on,off,←mul_sum]
    congr 1
    convert! mul_one (mass w S) using 2
    convert! hp.2 using 1
    all_goals
      first | unfold mass
            | skip
      apply sum_congr _ (fun _ _ ↦ rfl)
      ext i
      simp

attribute [local instance] SaturatedPeak.Witness.fintype

private theorem safe_zero {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (small : SaturatedPeak.SmallerSafe H) (x : H.V → ℝ)
    (hx : x ∈ stdSimplex ℝ H.V) (u : H.V) (zero : x u=0) : value H.graph x ≤ K := by
  classical
  let S := (univ : Finset H.V).erase u
  have off : ∀ i ∉ S, x i=0 := by simpa [S] using zero
  have sum : (∑ j : S, x j.val) = 1 := by
    rw [←sum_subtype S (fun _ ↦ Iff.rfl)]
    simp [S,zero,hx.2]
  rw [PositiveSupport.value_restrict H.graph S x off]
  apply small
  · rw [Fintype.card_coe]
    exact (card_lt_card (erase_ssubset (mem_univ u))).trans_eq card_univ
  · exact H.triangleFree.comap (SimpleGraph.Embedding.induce (G := H.graph) (S : Set H.V)).isContained
  · exact ⟨fun j ↦ hx.1 j.val,sum⟩

omit [Fintype V] in
private theorem constant_endpoint (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ i∈S, ∀ j∈S, ¬G.Adj i j) (w : V → ℝ) (M : ℝ) {T : Type}
    (embed : T → S) (i j : V) (e : G.Adj i j) :
    (∃ a, ∀ s, face w S M (embed s) i=a) ∨ (∃ b, ∀ s, face w S M (embed s) j=b) := by
  by_cases hi : i∈S
  · have hj : j∉S := fun hj ↦ ind i hi j hj e
    exact Or.inr ⟨w j,fun s ↦ by simp [face,redistribute,hj]⟩
  · exact Or.inl ⟨w i,fun s ↦ by simp [face,redistribute,hi]⟩

/-- In a minimal obstruction any one concentrated face may be omitted. A
single cut mixture then covers every remaining concentrated face simultaneously. -/
theorem omit_one {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (small : SaturatedPeak.SmallerSafe H) (S : Finset H.V) (size : 1<S.card)
    (ind : ∀ i∈S, ∀ j∈S, ¬H.graph.Adj i j) (u : S) :
    ∃ q ∈ stdSimplex ℝ (H.V → Bool), ∀ t : S, t≠u →
      ∑ c, q c * form H.graph c (face H.w S (mass H.w S) t) (face H.w S (mass H.w S) t) ≤ K := by
  classical
  let T := S.erase u.val
  have ht : T.Nonempty := (one_lt_card_iff_nontrivial.mp size).erase_nonempty
  let : Nonempty T := ht.to_subtype
  let embed (t : T) : S := ⟨t.val,(mem_erase.mp t.property).2⟩
  let x (t : T) := face H.w S (mass H.w S) (embed t)
  have hx (t : T) : x t ∈ stdSimplex ℝ H.V :=
    redistribute_simplex H.w H.peak.1.1 S _ (single_mem_stdSimplex _ _)
  have vanish (t : T) : x t u.val=0 := by
    have ne : u≠embed t := fun h ↦ (mem_erase.mp t.property).1 (congrArg Subtype.val h).symm
    simp [x,face,redistribute,u.property,ne]
  have cert := (family_iff H.graph x K
    (constant_endpoint H.graph S ind H.w _ embed)).1 (by
    intro p hp
    apply safe_zero H small _ _ u.val
    · simp [vanish]
    · constructor
      · exact fun i ↦ sum_nonneg (fun t _ ↦ mul_nonneg (hp.1 t) ((hx t).1 i))
      · rw [sum_comm]; simp only [←mul_sum,(hx _).2,mul_one,hp.2])
  obtain ⟨q,hq,works⟩ := cert
  refine ⟨q,hq,fun t ne ↦ ?_⟩
  exact works ⟨t.val,mem_erase.mpr ⟨fun eq ↦ ne (Subtype.ext eq),t.property⟩⟩

/-- At a positive obstruction, every cut mixture has average concentrated-face cost
at least the peak value under the original conditional mass distribution. -/
theorem peak_floor {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (S : Finset H.V) (nonempty : S.Nonempty) (ind : ∀ i∈S, ∀ j∈S, ¬H.graph.Adj i j)
    (q : (H.V → Bool) → ℝ) (hq : q∈stdSimplex ℝ (H.V → Bool)) :
    H.b * mass H.w S ≤ ∑ t : S, H.w t *
      ∑ c, q c * form H.graph c (face H.w S (mass H.w S) t) (face H.w S (mass H.w S) t) := by
  let : Nonempty S := nonempty.to_subtype
  let M := mass H.w S
  let p (i : S) := H.w i/M
  have pos : 0<M := Finset.sum_pos (fun t _ ↦ H.positive t) univ_nonempty
  have one : p∈stdSimplex ℝ S := ⟨fun i ↦ div_nonneg (H.positive i).le pos.le,by
    simp only [p,←sum_div]; exact div_self pos.ne'⟩
  let x := face H.w S M
  have recover : redistribute H.w S M p = H.w := by
    funext i
    by_cases hi : i∈S
    · simp only [redistribute,dif_pos hi,p]; field_simp [pos.ne']
    · exact dif_neg hi
  have ident (c : H.V → Bool) : form H.graph c H.w H.w = ∑ s : S, p s*form H.graph c (x s) (x s) := by
    have f := affine H.graph c x p one (constant_endpoint H.graph S ind H.w M id)
    simpa only [x,barycenter _ _ _ _ one,recover] using f
  have lower := sum_le_sum (s:=univ) (fun c _ ↦
    mul_le_mul_of_nonneg_left ((H.peak.1.2.1 c).trans_eq (ident c)) (hq.1 c))
  rw [←sum_mul,hq.2,one_mul] at lower
  have bound := mul_le_mul_of_nonneg_right lower pos.le
  rw [sum_mul] at bound
  calc
    _ ≤ _ := bound
    _ = _ := by
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro c _
      change q c*(H.w i/M*form H.graph c (x i) (x i))*M=
        H.w i*(q c*form H.graph c (x i) (x i))
      field_simp

/-- Quantitative failure on the one omitted face. The excess on this face
must absorb the full gap between the conjecture and the positive extremum. -/
theorem omitted_gap {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (S : Finset H.V) (ind : ∀ i∈S, ∀ j∈S, ¬H.graph.Adj i j) (u : S)
    (q : (H.V → Bool) → ℝ) (hq : q∈stdSimplex ℝ (H.V → Bool)) :
    let cost (t : S) := ∑ c, q c * form H.graph c (face H.w S (mass H.w S) t)
      (face H.w S (mass H.w S) t)
    (∀ t≠u, cost t ≤ K) → (H.b-K)*mass H.w S ≤ H.w u*(cost u-K) := by
  intro cost good
  have total := peak_floor H S ⟨u.val,u.property⟩ ind q hq
  change H.b * mass H.w S ≤ ∑ t : S, H.w t*cost t at total
  let R := (univ : Finset S).erase u
  have safe := sum_le_sum (s:=R) (fun t ht ↦ mul_le_mul_of_nonneg_left
    (good t (mem_erase.mp ht).1) (H.positive t).le)
  have eq := sum_erase_add (s:=(univ : Finset S)) (fun t ↦ H.w t*cost t) (mem_univ u)
  have sum := sum_erase_add (s:=(univ : Finset S)) (fun t ↦ H.w t.val) (mem_univ u)
  change ∑ t∈R, H.w t*cost t ≤ ∑ t∈R, H.w t*K at safe
  rw [←sum_mul] at safe
  change (∑ t∈R,H.w t*cost t)+H.w u*cost u=∑ t:S,H.w t*cost t at eq
  change (∑ t∈R,H.w t)+H.w u=mass H.w S at sum
  nlinarith only [total,safe,eq,congrArg (·*K) sum]

/-- At a positive strict obstruction no common mixture covers all the concentrated faces. -/
theorem no_certificate {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (S : Finset H.V) (ne : S.Nonempty) (ind : ∀ i∈S, ∀ j∈S, ¬H.graph.Adj i j) :
    ¬Certificate H.graph (face H.w S (mass H.w S)) K := by
  rintro ⟨q,hq,all⟩
  have floor := peak_floor H S ne ind q hq
  have cap := sum_le_sum (s:=univ) (fun t _ ↦ mul_le_mul_of_nonneg_left (all t) (H.positive t).le)
  rw [←sum_mul] at cap
  let : Nonempty S := ne.to_subtype
  have pos : 0<mass H.w S := Finset.sum_pos (fun i _ ↦ H.positive i) univ_nonempty
  exact (not_le_of_gt (mul_lt_mul_of_pos_right H.above pos)) (by
    simpa only [mass,mul_comm K] using floor.trans cap)

/-- The omitted-face mixtures in a minimal obstruction produce an invertible
matrix. Every off-diagonal entry is nonpositive and every row sum is positive. -/
theorem nonsingular_omissions {K : ℝ} {N : ℕ} (H : SaturatedPeak.Witness K N)
    (small : SaturatedPeak.SmallerSafe H) (S : Finset H.V) (size : 1<S.card)
    (ind : ∀ i∈S, ∀ j∈S, ¬H.graph.Adj i j) :
    ∃ q : S → (H.V → Bool) → ℝ, (∀ u, q u ∈ stdSimplex ℝ (H.V → Bool)) ∧
      let M : Matrix S S ℝ := fun u t ↦ H.w t *
        ((∑ c, q u c * form H.graph c (face H.w S (mass H.w S) t)
          (face H.w S (mass H.w S) t))-K)
      (∀ u t, t≠u → M u t≤0) ∧ (∀ u, (H.b-K)*mass H.w S ≤ ∑ t, M u t) ∧ M.det≠0 := by
  choose q hq good using omit_one H small S size ind
  refine ⟨q,hq,?_⟩
  intro M
  have off (u t : S) (ne : t≠u) : M u t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (H.positive t).le (sub_nonpos.mpr (good u t ne))
  have row (u : S) : (H.b-K)*mass H.w S ≤ ∑ t, M u t := by
    have h := peak_floor H S ⟨u.val,u.property⟩ ind (q u) (hq u)
    simp only [M,mul_sub,sum_sub_distrib,←sum_mul,sub_mul]
    unfold mass at h ⊢
    linarith only [h,mul_comm K (∑ t : S, H.w t)]
  refine ⟨off,row,det_ne_zero_of_sum_row_lt_diag fun u ↦ ?_⟩
  let : Nonempty S := ⟨u⟩
  have pos : 0<mass H.w S := Finset.sum_pos (fun t _ ↦ H.positive t) univ_nonempty
  have positive := (mul_pos (sub_pos.mpr H.above) pos).trans_le (row u)
  have split := univ.sum_erase_add (M u) (mem_univ u)
  have absSum : (∑ j∈univ.erase u, ‖M u j‖) = -(∑ j∈univ.erase u, M u j) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun j hj ↦ abs_of_nonpos (off u j (mem_erase.mp hj).1)
  rw [absSum]
  exact (by linarith only [positive,split] : -(∑ j∈univ.erase u, M u j)<M u u).trans_le
    (le_abs_self _)

/-- The graph certificate can be chosen with at most one cut per concentrated face. -/
theorem sparse_simplex (G : SimpleGraph V) (S : Finset V) (ne : S.Nonempty)
    (ind : ∀ i∈S, ∀ j∈S, ¬G.Adj i j) (w : V → ℝ) (M K : ℝ)
    (good : ∀ p ∈ stdSimplex ℝ S, value G (redistribute w S M p) ≤ K) :
    ∃ cuts : Finset (V → Bool), cuts.card ≤ S.card ∧ ∃ q ∈ stdSimplex ℝ cuts,
      ∀ i : S, ∑ c : cuts, q c * form G c.val (face w S M i) (face w S M i) ≤ K := by
  have := ne.to_subtype
  let A (c : V → Bool) (i : S) := form G c (face w S M i) (face w S M i)
  have all := (simplex_iff G S ne ind w M K).mp good
  obtain ⟨s,size,q,hq,ok⟩ := sparse_matrix A K ((matrix_iff A K).mpr all)
  exact ⟨s,by simpa using size,q,hq,ok⟩

/-- The original finite conjecture is equivalent to producing one common certificate
for the concentrated faces of just one neighborhood in every triangle-free graph
of minimum degree three, for each nonnegative normalized weighting. -/
theorem neighborhood_iff : Erdos23.Statements.general ↔
    ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U), G.CliqueFree 3 →
      (∀ r, 3≤G.degree r) → ∀ w ∈ stdSimplex ℝ U, ∃ r : U,
        let S := G.neighborFinset r
        Certificate G (face w S (mass w S)) (2/25) := by
  constructor
  · intro gen U inst inhabited G tf degree w hw
    let r := Classical.arbitrary U
    let S := G.neighborFinset r
    have ne : S.Nonempty := card_pos.mp (by
      change 0<(G.neighborFinset r).card
      rw [card_neighborFinset_eq_degree]
      have := degree r; omega)
    refine ⟨r,(simplex_iff G S ne (fun i hi j hj ↦ OMA.R_Erdos23_erdos_23_R2.tri tf
      ((G.mem_neighborFinset r _).mp hi) ((G.mem_neighborFinset r _).mp hj)) w _ _).1 ?_⟩
    intro p hp
    have unit := redistribute_simplex w hw S p hp
    have bound := WeightedTransfer.of_general gen G tf _ unit.1
    unfold WeightedTransfer.Bounded at bound
    rw [unit.2] at bound
    change value G (redistribute w S (mass w S) p) ≤ 2 / 25
    linarith
  · intro test n U inst order G tf
    by_contra! bad
    have ng : ¬LeafBridge.Good G n := by
      rintro ⟨s,hs⟩
      obtain ⟨L,sub,bip,loss⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G s
      exact (bad L sub bip).not_ge (loss.trans_le hs)
    have nz : n≠0 := by
      rintro rfl
      let : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
      have void : G=⊥ := by ext v; exact isEmptyElim v
      exact ng ⟨∅,by simp [void]⟩
    obtain ⟨H⟩ := SaturatedPeak.from_bad G n (Nat.pos_of_ne_zero nz) order tf ng
    have inhabited : Nonempty H.V := by
      cases isEmpty_or_nonempty H.V with
      | inl empty => have unit := H.peak.1.1.2; simp at unit
      | inr nonempty => exact nonempty
    obtain ⟨r,cert⟩ := test H.V H.graph H.triangleFree (DominatingPair.degree_three H) H.w H.peak.1.1
    have size := DominatingPair.degree_three H r
    have ne : (H.graph.neighborFinset r).Nonempty := card_pos.mp (by
      rw [card_neighborFinset_eq_degree]; omega)
    exact no_certificate H _ ne (fun i hi j hj ↦ OMA.R_Erdos23_erdos_23_R2.tri H.triangleFree
      ((H.graph.mem_neighborFinset r _).mp hi) ((H.graph.mem_neighborFinset r _).mp hj)) cert

#print axioms sparse_simplex
#print axioms neighborhood_iff
#print axioms no_certificate
#print axioms nonsingular_omissions

#print axioms omit_one
#print axioms peak_floor
#print axioms omitted_gap
#print axioms sparse_matrix
#print axioms affine
#print axioms simplex_iff
#print axioms matrix_iff
end Erdos23.IndependentSimplexCertificate
