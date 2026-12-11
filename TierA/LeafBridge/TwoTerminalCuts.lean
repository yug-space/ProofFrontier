import DominatingPair
import SeparatorFour
import PentagonForest

/-! Two-vertex deletions in saturated obstructions, and simultaneous boundary
labels for triangle-free graphs with a partial 2-tree completion. -/
open Finset SimpleGraph
namespace Erdos23.TwoTerminalCuts
open WeightedExtremum WeightedNeighborhood SaturatedPeak

/-- A non-dominating pair leaves a center whose entire two-step neighborhood
survives deletion of the pair. Vertices are measured in the induced remainder. -/
theorem radius_after_pair {N : ℕ} (H : Witness (2/25) N) (a b : H.V) :
    let S := {x : H.V | x≠a ∧ x≠b}
    let K := H.graph.induce S
    ∃ r : S, ∀ x : S, x=r ∨ K.Adj r x ∨ ∃ z : S, K.Adj r z ∧ K.Adj z x := by
  classical
  have nd := DominatingPair.no_pair H a b
  unfold DominatingPair.Dominates at nd
  push Not at nd
  obtain ⟨r,ra,rb,na,nb⟩ := nd
  refine ⟨⟨r,ra,rb⟩,fun x ↦ ?_⟩
  by_cases eq : x.val=r
  · exact Or.inl (Subtype.ext eq)
  by_cases e : H.graph.Adj r x
  · exact Or.inr (Or.inl e)
  obtain ⟨z,rz,xz⟩ := H.common (Ne.symm eq) e
  have za : z≠a := fun h ↦ na (h ▸ rz.symm)
  have zb : z≠b := fun h ↦ nb (h ▸ rz.symm)
  exact Or.inr (Or.inr ⟨⟨z,za,zb⟩,rz,xz.symm⟩)

/-- The selected positive obstruction remains connected after deleting any two
vertices, including a repeated deletion. -/
theorem connected_after_pair {N : ℕ} (H : Witness (2/25) N) (a b : H.V) :
    (H.graph.induce {x : H.V | x≠a ∧ x≠b}).Connected := by
  obtain ⟨r,all⟩ := radius_after_pair H a b
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨r,fun x ↦ ?_⟩
  rcases all x with rfl|edge|⟨z,e,f⟩
  · exact Reachable.rfl
  · exact edge.reachable
  · exact e.reachable.trans f.reachable

private def target (p : Bool) : ℕ := if p then 0 else 1

private theorem single_color : ∀ (a : Fin 16) (p : Bool),
    ∃ c : Fin 16, DefenderClebsch.penalty a c=target p := by decide +kernel

private theorem pair_color : ∀ (a b : Fin 16) (p q : Bool), DefenderClebsch.penalty a b≠2 →
    ¬(DefenderClebsch.penalty a b=0 ∧ p=true ∧ q=true) →
    ∃ c : Fin 16, DefenderClebsch.penalty a c=target p ∧ DefenderClebsch.penalty b c=target q := by
  decide +kernel

private theorem reverse_color : ∀ a b : Fin 16,
    DefenderClebsch.penalty a b=DefenderClebsch.penalty b a := by decide +kernel

open scoped Classical
variable {V : Type} [Fintype V]

/-- A completion and elimination order witnessing treewidth at most two. In the
construction order each vertex has at most two earlier neighbors in the completion,
and those earlier neighbors are adjacent to one another. -/
structure WidthTwo (G : SimpleGraph V) where
  completion : SimpleGraph V
  sub : G ≤ completion
  rank : V ≃ Fin (Fintype.card V)
  small : ∀ x, (univ.filter (fun u ↦ rank u<rank x ∧ completion.Adj u x)).card≤2
  clique : ∀ x u v, rank u<rank x → completion.Adj u x → rank v<rank x →
    completion.Adj v x → u≠v → completion.Adj u v

private noncomputable def req (G : SimpleGraph V) (u v : V) := target (decide (G.Adj u v))

omit [Fintype V] in
private theorem local_extension (G : SimpleGraph V) (tf : G.CliqueFree 3) (x : V)
    (S : Finset V) (size : S.card≤2) (f : V → Fin 16)
    (pair : ∀ u ∈ S, ∀ v ∈ S, u≠v → DefenderClebsch.penalty (f u) (f v)=req G u v) :
    ∃ c : Fin 16, ∀ u ∈ S, DefenderClebsch.penalty (f u) c=req G u x := by
  rcases S.eq_empty_or_nonempty with e|⟨a,ha⟩
  · exact ⟨0,by simp [e]⟩
  have few : (S.erase a).card≤1 := by rw [card_erase_of_mem ha]; omega
  rcases (S.erase a).eq_empty_or_nonempty with empty|⟨b,hb⟩
  · obtain ⟨c,ok⟩ := single_color (f a) (decide (G.Adj a x))
    refine ⟨c,fun u hu ↦ ?_⟩
    obtain rfl : u=a := by
      by_contra ne
      have hit := mem_erase.mpr ⟨ne,hu⟩
      simp [empty] at hit
    exact ok
  have ba := (mem_erase.mp hb).1
  have endPair := pair a ha b (mem_erase.mp hb).2 (Ne.symm ba)
  have ne : DefenderClebsch.penalty (f a) (f b)≠2 := by
    rw [endPair]; by_cases ab : G.Adj a b <;> simp [req,target,ab]
  have allowed : ¬(DefenderClebsch.penalty (f a) (f b)=0 ∧ decide (G.Adj a x)=true ∧
        decide (G.Adj b x)=true) := by
    rintro ⟨zero,ax,bx⟩
    by_cases ab : G.Adj a b
    · exact OMA.R_Erdos23_erdos_23_R2.tri tf ab (of_decide_eq_true ax) (of_decide_eq_true bx)
    · simp [endPair,req,target,ab] at zero
  obtain ⟨c,ca,cb⟩ := pair_color (f a) (f b) _ _ ne allowed
  refine ⟨c,fun u hu ↦ ?_⟩
  by_cases eq : u=a
  · exact eq ▸ ca
  · exact (card_le_one.mp few u (mem_erase.mpr ⟨eq,hu⟩) b hb) ▸ cb

/-- Each completion edge maps to an adjacent pair of Clebsch vertices exactly
when it is a graph edge, and its endpoints always receive distinct colors. -/
theorem completion_labels (G : SimpleGraph V) (tf : G.CliqueFree 3) (h : WidthTwo G) :
    ∃ f : V → Fin 16, ∀ u v, h.completion.Adj u v →
      DefenderClebsch.penalty (f u) (f v)=if G.Adj u v then 0 else 1 := by
  let r (u : V) := (h.rank u).val
  let P (n : ℕ) := ∃ f : V → Fin 16, ∀ u v, r u<n → r v<n → h.completion.Adj u v →
    DefenderClebsch.penalty (f u) (f v)=req G u v
  have done : ∀ n, P n := by
    intro n
    induction n with
    | zero => exact ⟨fun _ ↦ 0,by simp⟩
    | succ n ih =>
      obtain ⟨f,old⟩ := ih
      by_cases ex : ∃ x, r x=n
      · obtain ⟨x,hx⟩ := ex
        let S := univ.filter (fun u ↦ h.rank u<h.rank x ∧ h.completion.Adj u x)
        have sm (u) (hu : u∈S) : r u<n := hx ▸ (mem_filter.mp hu).2.1
        have adj (u) (hu : u∈S) : h.completion.Adj u x := (mem_filter.mp hu).2.2
        have inside := local_extension G tf x S (h.small x) f (fun u hu v hv ne ↦
          old u v (sm u hu) (sm v hv) (h.clique x u v (mem_filter.mp hu).2.1 (adj u hu)
            (mem_filter.mp hv).2.1 (adj v hv) ne))
        obtain ⟨c,hit⟩ := inside
        let d (u : V) := if u=x then c else f u
        have before (u) (le : r u<n+1) (ne : u≠x) : r u<n := by
          have diff : r u≠r x := fun e ↦ ne (h.rank.injective (Fin.ext e))
          omega
        have edgeTo (u) (le : r u<n+1) (ne : u≠x) (ux : h.completion.Adj u x) :
            DefenderClebsch.penalty (d u) (d x)=req G u x := by
          have hu : u∈S := mem_filter.mpr ⟨mem_univ _,(show r u<r x by rw [hx]; exact before u le ne),ux⟩
          simpa [d,ne] using hit u hu
        refine ⟨d,fun u v hu hv e ↦ ?_⟩
        by_cases a : u=x
        · subst u
          rw [reverse_color,show req G x v=req G v x by simp [req,G.adj_comm x v]]
          exact edgeTo v hv e.ne.symm e.symm
        by_cases b : v=x
        · subst v; exact edgeTo u hu a e
        simpa [d,a,b] using old u v (before u hu a) (before v hv b) e
      · push Not at ex
        exact ⟨f,fun u v hu hv e ↦ old u v (by have := ex u; omega) (by have := ex v; omega) e⟩
  obtain ⟨f,hf⟩ := done (Fintype.card V)
  refine ⟨f,fun u v e ↦ ?_⟩
  have p := hf u v (h.rank u).isLt (h.rank v).isLt e
  by_cases g : G.Adj u v <;> simp_all [req,target]

/-- The sharp cut bound for triangle-free partial 2-trees, for every normalized
weight vector and without external density estimates. -/
theorem width_two_weighted (G : SimpleGraph V) (tf : G.CliqueFree 3) (h : WidthTwo G)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w≤2/25 := by
  obtain ⟨f,hf⟩ := completion_labels G tf h
  apply one_fifth G tf w hw
  exact SeparatorFour.fifth w hw.1 f fun u v e ↦ by simpa [e] using hf u v (h.sub e)

section Gluing
open PentagonForest

/-- The number of the five cuts leaving the terminals on the same side. -/
def agreements (x y : I → Bool) := (univ.filter (fun k ↦ x k=y k)).card

/-- A signed permutation aligns both pairs of terminal words exactly when
they have the same number of agreeing coordinates. -/
theorem align {a b c d : I → Bool} (count : agreements a b=agreements c d) :
    ∃ f : Frame, f.eval c=a ∧ f.eval d=b := by
  let A (i : I) := a i=b i
  let B (i : I) := c i=d i
  have card : Fintype.card {i // A i}=Fintype.card {i // B i} := by
    simpa only [Fintype.card_subtype, A, B, agreements] using count
  let e := Fintype.equivOfCardEq card
  let t := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl A B card)
  let p : Equiv.Perm I := (Equiv.sumCompl A).symm.trans ((e.sumCongr t).trans (Equiv.sumCompl B))
  have matchP (i : I) : A i ↔ B (p i) := by
    by_cases h : A i
    · have eq : p i=(e ⟨i,h⟩).val := by simp [p,Equiv.sumCompl_symm_apply_of_pos h]
      rw [eq]; exact iff_of_true h (e ⟨i,h⟩).property
    · have eq : p i=(t ⟨i,h⟩).val := by simp [p,Equiv.sumCompl_symm_apply_of_neg h]
      rw [eq]; exact iff_of_false h (t ⟨i,h⟩).property
  let f : Frame := ⟨p, fun i ↦ (c (p i)).xor (a i)⟩
  refine ⟨f,funext fun i ↦ ?_,funext fun i ↦ ?_⟩
  · change (c (p i)).xor ((c (p i)).xor (a i))=a i
    cases c (p i) <;> cases a i <;> rfl
  · have eq : (a i=b i) ↔ (c (p i)=d (p i)) := by simpa [A,B] using matchP i
    change (d (p i)).xor ((c (p i)).xor (a i))=b i
    revert eq; cases a i <;> cases b i <;> cases c (p i) <;> cases d (p i) <;> decide

omit [Fintype V] in
/-- The pieces can be arbitrary graphs. A five-cut certificate on each piece
glues whenever its terminal agreement count matches the other piece's count. -/
theorem glue_two (G : SimpleGraph V) (S T : Set V) (a b : V)
    (overlap : ∀ u∈S, u∈T → u=a ∨ u=b)
    (cover : ∀ u v, G.Adj u v → (u∈S ∧ v∈S) ∨ (u∈T ∧ v∈T))
    (L R : V → I → Bool)
    (left : ∀ u∈S, ∀ v∈S, G.Adj u v → Once (L u) (L v))
    (right : ∀ u∈T, ∀ v∈T, G.Adj u v → Once (R u) (R v))
    (compatible : agreements (L a) (L b)=agreements (R a) (R b)) :
    ∃ F : V → I → Bool, ∀ u v, G.Adj u v → Once (F u) (F v) := by
  obtain ⟨f,fa,fb⟩ := align compatible
  let F (u : V) := if u∈S then L u else f.eval (R u)
  have onL (u) (hu : u∈S) : F u=L u := if_pos hu
  have onR (u) (hu : u∈T) : F u=f.eval (R u) := by
    by_cases uh : u∈S
    · rw [onL u uh]
      rcases overlap u uh hu with rfl|rfl
      · exact fa.symm
      · exact fb.symm
    · exact if_neg uh
  refine ⟨F,fun u v e ↦ ?_⟩
  rcases cover u v e with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [onL u hu,onL v hv]; exact left u hu v hv e
  · rw [onR u hu,onR v hv]; exact f.preserves (right u hu v hv e)

private def code (x : I → Bool) : Fin 16 :=
  let p := x 0 ^^ x 1 ^^ x 2 ^^ x 3
  Fin.ofNat 16 ((x 0 ^^ p).toNat + 2*(x 1 ^^ p).toNat + 4*(x 2 ^^ p).toNat + 8*(x 3 ^^ p).toNat)

private theorem code_edge : ∀ x y : I → Bool, agreements x y ≤ 1 →
    DefenderClebsch.penalty (code x) (code y)=0 := by
  decide +kernel

private theorem once_count (x y : I → Bool) : Once x y ↔ agreements x y≤1 := by
  unfold Once agreements
  rw [card_le_one]
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h i hi j hj ↦ h i j hi hj, fun h i j hi hj ↦ h i hi j hj⟩

omit [Fintype V] in
/-- All five-cut edge certificates are equivalent to graph homomorphisms into
the Clebsch graph. The parity of the first four bits supplies the fifth bit. -/
theorem five_iff_clebsch (G : SimpleGraph V) :
    (∃ L : V → I → Bool, ∀ i j, G.Adj i j → Once (L i) (L j)) ↔
    ∃ f : V → Fin 16, ∀ i j, G.Adj i j → DefenderClebsch.penalty (f i) (f j)=0 := by
  constructor
  · rintro ⟨L,cut⟩
    exact ⟨code ∘ L,fun i j e ↦ code_edge _ _ ((once_count _ _).mp (cut i j e))⟩
  · rintro ⟨f,label⟩
    refine ⟨fun i k ↦ DefenderClebsch.colour k (f i),fun i j e ↦ (once_count _ _).mpr ?_⟩
    rw [agreements,card_filter,DefenderClebsch.cover,label i j e]

omit [Fintype V] in
/-- An edge-sum of two five-cut-certifiable graphs is always five-cut-certifiable.
Normalization makes every edge agree exactly once on both sides. -/
theorem glue_edge (G : SimpleGraph V) (S T : Set V) (a b : V)
    (overlap : ∀ u∈S, u∈T → u=a ∨ u=b)
    (cover : ∀ u v, G.Adj u v → (u∈S ∧ v∈S) ∨ (u∈T ∧ v∈T))
    (ab : G.Adj a b) (shared : a∈S ∧ b∈S ∧ a∈T ∧ b∈T)
    (L R : V → I → Bool)
    (left : ∀ u∈S, ∀ v∈S, G.Adj u v → Once (L u) (L v))
    (right : ∀ u∈T, ∀ v∈T, G.Adj u v → Once (R u) (R v)) :
    ∃ F : V → I → Bool, ∀ u v, G.Adj u v → Once (F u) (F v) := by
  let norm (x : I → Bool) (k : I) := DefenderClebsch.colour k (code x)
  have exactOne (x y : I → Bool) (o : Once x y) : agreements (norm x) (norm y)=1 := by
    change agreements (fun k ↦ DefenderClebsch.colour k (code x)) (fun k ↦ DefenderClebsch.colour k (code y))=1
    rw [agreements,card_filter,DefenderClebsch.cover,code_edge x y ((once_count _ _).mp o)]
  have good (x y : I → Bool) (o : Once x y) : Once (norm x) (norm y) :=
    (once_count _ _).mpr (exactOne x y o).le
  exact glue_two G S T a b overlap cover (norm ∘ L) (norm ∘ R)
    (fun u hu v hv e ↦ good _ _ (left u hu v hv e))
    (fun u hu v hv e ↦ good _ _ (right u hu v hv e))
    ((exactOne _ _ (left _ shared.1 _ shared.2.1 ab)).trans
      (exactOne _ _ (right _ shared.2.2.1 _ shared.2.2.2 ab)).symm)

end Gluing

section Lifts

variable {k : ℕ}
abbrev Carrier (V : Type) (k : ℕ) := V ⊕ Option (Fin k)
def center : Carrier V k := .inr none
def anchor (i : Fin k) : Carrier V k := .inr (some i)

private def rel (G : SimpleGraph V) (c : V → Fin k) : Carrier V k → Carrier V k → Prop
  | .inl u,.inl v => G.Adj u v
  | .inl v,.inr (some i) | .inr (some i),.inl v => c v=i
  | .inr none,.inr (some _) | .inr (some _),.inr none => True
  | _,_ => False

private def lift (G : SimpleGraph V) (c : V → Fin k) : SimpleGraph (Carrier V k) where
  Adj := rel G c
  symm := ⟨by rintro (u|_|i) (v|_|j) h <;> simp_all [rel,G.adj_comm]⟩
  loopless := ⟨by rintro (u|_|i) <;> simp [rel]⟩

omit [Fintype V] in
private theorem lift_free {G : SimpleGraph V} (tf : G.CliqueFree 3) (c : V → Fin k)
    (proper : ∀ i j, G.Adj i j → c i ≠ c j) : (lift G c).CliqueFree 3 := by
  intro T clique
  obtain ⟨i,j,l,ij,il,jl,_⟩ := is3Clique_iff.mp clique
  change rel G c i j at ij
  change rel G c i l at il
  change rel G c j l at jl
  have tri := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf
  rcases i with i|_|i <;> rcases j with j|_|j <;> rcases l with l|_|l <;>
    simp_all only [rel] <;> first | exact tri ij il jl | grind

/-- In an edge-maximal triangle-free extension, the center has exactly the k
designated neighbors. Their deletion isolates it from every input vertex. -/
theorem singleton_lift (G : SimpleGraph V) (tf : G.CliqueFree 3) (c : V → Fin k)
    (proper : ∀ i j, G.Adj i j → c i ≠ c j) :
    ∃ K : SimpleGraph (Carrier V k), K.CliqueFree 3 ∧
      (∀ J : SimpleGraph (Carrier V k), K ≤ J → J.CliqueFree 3 → J=K) ∧
      (∀ x y, G.Adj x y → K.Adj (.inl x) (.inl y)) ∧
      (∀ x, K.Adj center x ↔ ∃ i : Fin k, x=anchor i) ∧ K.degree center=k := by
  classical
  obtain ⟨K,inc,maxi⟩ := Finite.exists_le_maximal (p := fun J : SimpleGraph (Carrier V k) ↦
    J.CliqueFree 3) (lift_free tf c proper)
  have hits (i : Fin k) : K.Adj center (anchor i) := inc (by trivial : (lift G c).Adj _ _)
  have avoids (x : V) : ¬K.Adj center (.inl x) := by
    have own : K.Adj (.inl x) (anchor (c x)) := inc (by rfl : (lift G c).Adj _ _)
    exact fun e ↦ OMA.R_Erdos23_erdos_23_R2.tri maxi.1 e (hits (c x)) own
  have exactN (x : Carrier V k) : K.Adj center x ↔ ∃ i : Fin k, x=anchor i := by
    rcases x with x|_|i
    · simp [avoids,anchor]
    · simp [center,anchor]
    · exact iff_of_true (hits i) ⟨i,rfl⟩
  refine ⟨K,maxi.1,fun J le tr ↦ le_antisymm (maxi.2 tr le) le,
    fun x y e ↦ inc (show (lift G c).Adj (.inl x) (.inl y) from e),exactN,?_⟩
  have eq : K.neighborFinset center = univ.image (anchor (V:=V) (k:=k)) := by
    ext x
    simp [exactN,eq_comm]
  have inj : Function.Injective (anchor (V:=V) (k:=k)) := by intro i j h; simpa [anchor] using h
  rw [←card_neighborFinset_eq_degree,eq,card_image_of_injective _ inj]
  simp

/-- Weighted Erdős bound on edge-maximal triangle-free hosts with a chosen
degree-k vertex. -/
def DegreeHosts (k : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.CliqueFree 3 →
    (∀ J : SimpleGraph U, K ≤ J → J.CliqueFree 3 → J=K) → ∀ v, K.degree v=k →
    ∀ w : U → ℝ, (∀ i, 0≤w i) → WeightedTransfer.Bounded K w

/-- A sharp weighted bound on all such hosts would prove the conjecture for all
properly k-colored triangle-free input graphs. -/
theorem colorable_of_degree_hosts (h : DegreeHosts k) (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (c : V → Fin k) (proper : ∀ i j, G.Adj i j → c i≠c j)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) : WeightedTransfer.Bounded G w := by
  obtain ⟨K,free,maxi,maps,_,degree⟩ := singleton_lift G tf c proper
  exact WeightedCover.hom_bound G K Sum.inl maps (h _ K free maxi center degree) w nn

end Lifts

#print axioms five_iff_clebsch
#print axioms glue_edge
#print axioms align
#print axioms glue_two
#print axioms singleton_lift
#print axioms colorable_of_degree_hosts
#print axioms radius_after_pair
#print axioms connected_after_pair
#print axioms completion_labels
#print axioms width_two_weighted
end Erdos23.TwoTerminalCuts
