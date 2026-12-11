import SeparatorFour

/-! Embedding an arbitrary k-colorable instance on one shore of a saturated
triangle-free graph with a separator of size 2k and a single edge on the other shore. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SeparatorLift
open WeightedExtremum WeightedTransfer HomDefect IndependentFace
variable {V : Type} {k : ℕ}
abbrev Carrier (V : Type) (k : ℕ) := V ⊕ (Bool ⊕ (Fin k × Bool))
private def root (b : Bool) : Carrier V k := .inr (.inl b)
private def anchor (i : Fin k) (b : Bool) : Carrier V k := .inr (.inr (i,b))

private def rel (G : SimpleGraph V) (c : V → Fin k) : Carrier V k → Carrier V k → Prop
  | .inl u,.inl v => G.Adj u v
  | .inl v,.inr (.inr (i,_)) | .inr (.inr (i,_)),.inl v => c v=i
  | .inr (.inl a),.inr (.inl b) => a ≠ b
  | .inr (.inl b),.inr (.inr (_,s)) | .inr (.inr (_,s)),.inr (.inl b) => b=s
  | _,_ => False

private def lift (G : SimpleGraph V) (c : V → Fin k) : SimpleGraph (Carrier V k) where
  Adj := rel G c
  symm := ⟨by rintro (u|a|⟨i,b⟩) (v|d|⟨j,s⟩) h <;> simp_all [rel,G.adj_comm,ne_comm]⟩
  loopless := ⟨by rintro (u|a|⟨i,b⟩) <;> simp [rel]⟩

private theorem lift_free {G : SimpleGraph V} (tf : G.CliqueFree 3) (c : V → Fin k)
    (proper : ∀ i j, G.Adj i j → c i ≠ c j) : (lift G c).CliqueFree 3 := by
  intro T clique
  obtain ⟨i,j,l,ij,il,jl,_⟩ := is3Clique_iff.mp clique
  change rel G c i j at ij
  change rel G c i l at il
  change rel G c j l at jl
  have tri := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf
  have bits : ∀ a b d : Bool, a ≠ b → a ≠ d → b ≠ d → False := by decide
  rcases i with i|a|⟨i,a⟩ <;> rcases j with j|b|⟨j,b⟩ <;> rcases l with l|d|⟨l,d⟩ <;>
    simp_all only [rel] <;> first | exact tri ij il jl | exact bits _ _ _ ij il jl | grind

private def mark : Carrier V k → Option Bool
  | .inl _ => some false
  | .inr (.inl _) => some true
  | .inr (.inr _) => none

private theorem count [Fintype V] :
    (univ.filter (fun z : Carrier V k ↦ mark z=none)).card = 2*k := by
  let S := univ.filter (fun z : Carrier V k ↦ mark z=none)
  let f : Fin k × Bool → Carrier V k := fun x ↦ .inr (.inr x)
  have eq : S=univ.image f := by
    ext z
    change z ∈ univ.filter _ ↔ z ∈ univ.image f
    simp only [mem_filter,mem_univ,true_and,mem_image]
    rcases z with v|b|⟨i,b⟩ <;> simp [mark,f]
  have inj : Function.Injective f := by intro i j eq; simpa [f] using eq
  change S.card=_
  rw [eq,card_image_of_injective _ inj]
  simp [Nat.mul_comm]

/-- Testing the weighted bound on saturated graphs with a single-edge shore
and exactly 2k separator vertices. -/
def EdgeSeparators (k : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.CliqueFree 3 →
    (∀ J : SimpleGraph U, K ≤ J → J.CliqueFree 3 → J = K) →
    ∀ S : SeparatorFour.Separation K, (univ.filter (fun z ↦ S.shore z=none)).card=2*k →
      (∀ z, S.shore z=some true → z=S.right false ∨ z=S.right true) →
      ∀ w : U → ℝ, (∀ u, 0 ≤ w u) → Bounded K w

theorem saturated_lift [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3) (c : V → Fin k)
    (proper : ∀ u v, G.Adj u v → c u ≠ c v) {u v : V} (uv : G.Adj u v) :
    ∃ K : SimpleGraph (Carrier V k), K.CliqueFree 3 ∧
      (∀ J : SimpleGraph (Carrier V k), K ≤ J → J.CliqueFree 3 → J = K) ∧
      (∀ x y, G.Adj x y → K.Adj (.inl x) (.inl y)) ∧
      ∃ S : SeparatorFour.Separation K, (univ.filter (fun z ↦ S.shore z=none)).card=2*k ∧
        ∀ z, S.shore z=some true → z=S.right false ∨ z=S.right true := by
  classical
  obtain ⟨K,inc,maxi⟩ := Finite.exists_le_maximal (p := fun J : SimpleGraph (Carrier V k) ↦
    J.CliqueFree 3) (lift_free tf c proper)
  have free := maxi.1
  have cross (x : V) (b : Bool) : ¬K.Adj (.inl x) (root b) := by
    have a : K.Adj (.inl x) (anchor (c x) b) := inc (by exact rfl : (lift G c).Adj _ _)
    have t : K.Adj (root b) (anchor (c x) b) := inc (by exact rfl : (lift G c).Adj _ _)
    exact fun e ↦ OMA.R_Erdos23_erdos_23_R2.tri free e a t
  let S : SeparatorFour.Separation K := {
    shore := mark
    apart := by
      rintro (i|a|⟨i,a⟩) (j|b|⟨j,b⟩) hi hj <;> simp [mark] at hi hj
      exact cross _ _
    left := fun b ↦ if b then .inl v else .inl u
    right := root
    left_on := by intro b; cases b <;> rfl
    right_on := fun _ ↦ rfl
    left_edge := inc (by exact uv : (lift G c).Adj (.inl u) (.inl v))
    right_edge := inc (by exact Bool.false_ne_true : (lift G c).Adj (root false) (root true)) }
  refine ⟨K,free,fun J le tr ↦ le_antisymm (maxi.2 tr le) le,?_,S,count,?_⟩
  · exact fun x y xy ↦ inc (show (lift G c).Adj (.inl x) (.inl y) from xy)
  · rintro (i|b|⟨i,b⟩) h <;> simp [S,mark,root] at *

/-- An affirmative answer for this separator size implies the weighted conjecture
for every triangle-free k-colorable graph, with no density or saturation assumption. -/
theorem colorable_of_separators [Fintype V] (safe : EdgeSeparators k) (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (c : V → Fin k) (proper : ∀ u v, G.Adj u v → c u ≠ c v)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : Bounded G w := by
  classical
  by_cases nonempty : ∃ u v, G.Adj u v
  · obtain ⟨u,v,uv⟩ := nonempty
    obtain ⟨K,free,maxi,respects,S,size,single⟩ := saturated_lift G tf c proper uv
    exact WeightedCover.hom_bound G K Sum.inl respects (safe _ K free maxi S size single) w nn
  · have none : ∀ u v, ¬G.Adj u v := by simpa using nonempty
    have low := value_le G w (fun _ ↦ false)
    simp [form,kernel,none] at low
    unfold Bounded
    nlinarith only [low,sq_nonneg (∑ i, w i)]

/-- Erdős #23 is equivalent to its weighted single-edge-shore cases over all
separator sizes 2k. At k=3 the restricted family already tests every tripartite instance. -/
theorem general_iff : Erdos23.Statements.general ↔ ∀ k, EdgeSeparators k := by
  constructor
  · intro h k U _ K free _ _ _ _ w nn
    exact WeightedTransfer.of_general h K free w nn
  · intro h
    apply WeightedTransfer.general_iff_weighted.mpr
    intro U inst K tf w nn
    let c := Fintype.equivFin U
    exact colorable_of_separators (h _) K tf c (fun i j e eq ↦ e.ne (c.injective eq)) w nn

/-- The same restricted statement using ordinary finite graphs of order exactly 5n. -/
def FiniteEdgeSeparators (k : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.CliqueFree 3 →
    (∀ J : SimpleGraph U, K ≤ J → J.CliqueFree 3 → J = K) →
    ∀ S : SeparatorFour.Separation K, (univ.filter (fun z ↦ S.shore z=none)).card=2*k →
      (∀ z, S.shore z=some true → z=S.right false ∨ z=S.right true) →
      ∀ n, Fintype.card U=5*n → LeafBridge.Good K n

private theorem restrict_cut {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A)
    (K : SimpleGraph (A ⊕ B)) (inc : ∀ i j, G.Adj i j → K.Adj (.inl i) (.inl j))
    (f : A ⊕ B → Bool) : Blowup.loss G (f ∘ Sum.inl) ≤ Blowup.loss K f := by
  let term (i j : A ⊕ B) : ℕ := if K.Adj i j ∧ f i=f j then 1 else 0
  have row (i : A) : (∑ j : A, if G.Adj i j ∧ f (.inl i)=f (.inl j) then 1 else 0) ≤
      ∑ j : A ⊕ B, term (.inl i) j := by
    rw [Fintype.sum_sum_type]
    apply le_add_right (b := ∑ j : A, term (.inl i) (.inl j)) ?_
    apply sum_le_sum
    intro j _
    by_cases h : G.Adj i j ∧ f (.inl i)=f (.inl j)
    · simp [term,h,inc i j h.1]
    · simp [h]
  unfold Blowup.loss
  rw [Fintype.sum_sum_type]
  exact (sum_le_sum (fun i _ ↦ row i)).trans (Nat.le_add_right _ _)

/-- Blow up the input before adding separator vertices. A finite violation
grows quadratically, while the fixed added vertices cost only linearly in the target. -/
theorem finite_colorable [Fintype V] (safe : FiniteEdgeSeparators k) (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (c : V → Fin k) (proper : ∀ i j, G.Adj i j → c i ≠ c j)
    (n : ℕ) (order : Fintype.card V=5*n) : LeafBridge.Good G n := by
  classical
  rw [LeafBridge.good_iff]
  by_cases has : ∃ u v, G.Adj u v
  swap
  · have none : ∀ u v, ¬G.Adj u v := by simpa using has
    exact ⟨fun _ ↦ false,by simp [Blowup.loss,none]⟩
  obtain ⟨u,v,uv⟩ := has
  let M := 2*k+2
  let t := 4*n*M+2*M^2+1
  have pos : 0<t := by dsimp [t]; omega
  let : NeZero t := ⟨pos.ne'⟩
  let T := ZMod t
  let P := (V × T) ⊕ Fin (4*M)
  let proj : P → V := Sum.elim Prod.fst (fun _ ↦ u)
  let J := G.comap proj
  have free : J.CliqueFree 3 := by
    intro A clique
    obtain ⟨a,b,d,ab,ad,bd,_⟩ := is3Clique_iff.mp clique
    exact @OMA.R_Erdos23_erdos_23_R2.tri _ G tf (proj a) (proj b) (proj d) ab ad bd
  have e : J.Adj (.inl (u,0)) (.inl (v,0)) := uv
  obtain ⟨K,tri,maxi,inc,S,size,single⟩ := saturated_lift J free (c ∘ proj)
    (fun i j h ↦ proper (proj i) (proj j) h) e
  have ct : Fintype.card (Carrier P k)=5*(n*t+M) := by
    simp [Carrier,P,T,order,M,Fintype.card_prod]
    ring
  obtain ⟨cut,hcut⟩ := (LeafBridge.good_iff K _).mp (safe _ K tri maxi S size single _ ct)
  have b₁ := restrict_cut J K inc cut
  let J₀ := G.comap (Prod.fst : V × T → V)
  have b₂ := restrict_cut J₀ J (fun _ _ h ↦ h) (cut ∘ Sum.inl)
  obtain ⟨s,hs⟩ := Blowup.choose_section G ((cut ∘ Sum.inl) ∘ Sum.inl : V × T → Bool)
  have final := hs.trans (b₂.trans (b₁.trans hcut))
  rw [show Fintype.card T = t from ZMod.card t] at final
  refine ⟨fun i ↦ cut (.inl (.inl (i,s i))),?_⟩
  by_contra! bad
  have lower : t^2*(2*n^2+1) ≤ t^2*Blowup.loss G (fun i ↦ cut (.inl (.inl (i,s i)))) :=
    Nat.mul_le_mul_left _ bad
  have grow : (4*n*M)*t+2*M^2 < t^2 := by
    have a := Nat.mul_le_mul_left (2*M^2) (show 1≤t from pos)
    have b : (4*n*M+2*M^2)*t < t*t := Nat.mul_lt_mul_of_pos_right (by dsimp [t]; omega) pos
    nlinarith only [a,b]
  nlinarith only [lower.trans final,grow]

theorem finite_general_iff : Erdos23.Statements.general ↔ ∀ k, FiniteEdgeSeparators k := by
  classical
  constructor
  · intro h k U _ K tf _ _ _ _ n order
    obtain ⟨L,_,bip,del⟩ := h n U order K tf
    have sm := WeightApproximation.of_subgraph K L bip n del
    rw [LeafBridge.good_iff]
    obtain ⟨c,hc⟩ := (show ∃ c, Blowup.minimum K = Blowup.loss K c from ⟨_,rfl⟩)
    exact ⟨c,hc ▸ sm⟩
  · intro h n U _ order K tf
    let c := Fintype.equivFin U
    obtain ⟨S,hs⟩ := finite_colorable (h _) K tf c (fun _ _ a e ↦ a.ne (c.injective e)) n order
    obtain ⟨L,sub,bip,del⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph K S
    exact ⟨L,sub,bip,del.trans_le hs⟩

#print axioms saturated_lift
#print axioms finite_colorable
#print axioms finite_general_iff
#print axioms colorable_of_separators
#print axioms general_iff
end Erdos23.SeparatorLift
