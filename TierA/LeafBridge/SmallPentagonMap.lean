import SmallPentagonLift
import SmallPentagonGraph

/-! Lifting the pentagon profile templates to graphs at unit weights. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SmallPentagonMap
open SmallPentagonTransversal SmallPentagonLift SmallPentagonGraph WeightedExtremum IndependentFace
open SmallPentagonLift.Node

def fixed (k : Case) (u : Node) : Bool :=
  match u with
  | .anchor _ => true
  | .double _ => false
  | .x => k.count ≠ 0
  | .y => k.count = 2
  | .held _ => k.recorded = 2

def expected (k : Case) (u : Node) : Profile :=
  match center k u with
  | some i => .regular i
  | none => ((singletonType k (u == .y)).map Profile.single).getD .blank

private def doubleNode : Node → Bool | .double _ => true | _ => false

/-- Conditions on a pair of named types forced by an actual edge. -/
private def compatible (k : Case) (u v : Node) : Prop :=
  (fixed k u || doubleNode u) ∧ (fixed k v || doubleNode v) ∧
  (∀ i, ¬(sees (expected k u) i=true ∧ sees (expected k v) i=true)) ∧
  (∀ i, u=.anchor i → sees (expected k v) i=true) ∧
  (∀ i, v=.anchor i → sees (expected k u) i=true) ∧
  (fixed k u=true → u ≠ v) ∧
  (∀ t, ¬(u=.x ∧ v=.held t)) ∧ (∀ t, ¬(v=.x ∧ u=.held t))

private instance (k : Case) (u v : Node) : Decidable (compatible k u v) := by
  unfold compatible
  infer_instance

private theorem compat (k : Case) : ∀ u v, compatible k u v → linked k u v=true := by
  cases k with
  | regular => decide +kernel
  | blank => decide +kernel
  | one i => revert i; decide +kernel
  | two i j => revert i j; decide +kernel
  | misses i j => revert i j; decide +kernel

private theorem mass (k : Case) (z : Five) : (∑ u, weight k z u) = z.total+5+k.count+k.recorded := by
  let all : List Node :=
    [.anchor 0, .anchor 1, .anchor 2, .anchor 3, .anchor 4,
     .double 0, .double 1, .double 2, .double 3, .double 4, .x, .y, .held false,.held true]
  have un : (univ : Finset Node)=all.toFinset := by decide +kernel
  have nd : all.Nodup := by decide +kernel
  rw [un,List.sum_toFinset _ nd]
  cases k <;> simp [all,weight,entry,Case.recorded,Case.count,Five.total] <;> omega

variable {V : Type}

/-- Named anchors and exceptions are represented by distinct actual vertices.
All other vertices have a regular two-neighbor signature. -/
structure Placement (G : SimpleGraph V) (S : Finset V) (p : Fin 5 ≃ S) (k : Case) where
  place : {u : Node // fixed k u=true} ↪ V
  anchor_eq : ∀ i, place ⟨.anchor i,rfl⟩ = (p i).val
  profile : ∀ u, signature G (fun i ↦ (p i).val) (place u) = expected k u.val
  regular_rest : ∀ v, (∀ u, place u ≠ v) → ∃ i, signature G (fun j ↦ (p j).val) v = .regular i
  missing : ∀ (hx : fixed k .x=true) (t : Bool) (ht : fixed k (.held t)=true),
    ¬G.Adj (place ⟨.x,hx⟩) (place ⟨.held t,ht⟩)

private noncomputable def assign {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (v : V) : Node :=
  if h : ∃ u, D.place u=v then h.choose.val else .double ((D.regular_rest v (not_exists.mp h)).choose)

private theorem assigned {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (u) : assign D (D.place u)=u.val := by
  have h : ∃ t, D.place t = D.place u := ⟨u,rfl⟩
  simp only [assign,dif_pos h]
  exact congrArg Subtype.val (D.place.injective h.choose_spec)

private theorem fixed_iff {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (u) (v : V) : assign D v=u.val ↔ v=D.place u := by
  constructor
  · intro eq
    by_cases h : ∃ t, D.place t=v
    · simp only [assign,dif_pos h] at eq
      exact h.choose_spec.symm.trans (congrArg D.place (Subtype.ext eq))
    · simp only [assign,dif_neg h] at eq
      have bad := u.property
      rw [←eq] at bad
      contradiction
  · rintro rfl
    exact assigned D u

private theorem active {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (v : V) : (fixed k (assign D v) || doubleNode (assign D v))=true := by
  unfold assign
  split
  · rename_i h
    simp [h.choose.property]
  · rfl

private theorem signature_assign {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (v : V) : signature G (fun j ↦ (p j).val) v = expected k (assign D v) := by
  unfold assign
  split
  · rename_i h
    exact (congrArg (signature G (fun j ↦ (p j).val)) h.choose_spec.symm).trans (D.profile h.choose)
  · rename_i h
    exact (D.regular_rest v (not_exists.mp h)).choose_spec

private theorem map_edges {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (tf : G.CliqueFree 3) (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val)
    {a b : V} (ab : G.Adj a b) : (template k).Adj (assign D a) (assign D b) := by
  have bit (v : V) (i : Fin 5) :
      sees (expected k (assign D v)) i=true ↔ G.Adj (p i).val v := by
    rw [←signature_assign D, signature_spec G tf (fun j ↦ (p j).val) cycle]
    simp
  have anc (v : V) (i : Fin 5) (eq : assign D v = .anchor i) : v=(p i).val :=
    ((fixed_iff D ⟨.anchor i,rfl⟩ v).mp eq).trans (D.anchor_eq i)
  have forbidden (v w : V) (vw : G.Adj v w) (t : Bool) (hv : assign D v=.x)
      (hw : assign D w=.held t) : False := by
    have ax := active D v
    have ah := active D w
    rw [hv] at ax
    rw [hw] at ah
    simp only [doubleNode,Bool.or_false] at ax ah
    exact D.missing ax t ah (((fixed_iff D ⟨.x,ax⟩ v).mp hv) ▸ ((fixed_iff D ⟨.held t,ah⟩ w).mp hw) ▸ vw)
  apply compat
  refine ⟨active D a,active D b,?_,?_,?_,?_,?_,?_⟩
  · rintro i ⟨av,bv⟩
    exact OMA.R_Erdos23_erdos_23_R2.tri tf ((bit _ _).mp av) ((bit _ _).mp bv) ab
  · intro i h
    exact (bit _ _).mpr (anc _ _ h ▸ ab)
  · intro i h
    exact (bit _ _).mpr (anc _ _ h ▸ ab.symm)
  · intro f eq
    let u := (⟨assign D a,f⟩ : {u : Node // fixed k u=true})
    exact ab.ne (((fixed_iff D u a).mp rfl).trans ((fixed_iff D u b).mp eq.symm).symm)
  · rintro t ⟨ax,bh⟩
    exact forbidden a b ab t ax bh
  · rintro t ⟨bx,ah⟩
    exact forbidden b a ab.symm t bx ah


variable [Fintype V]

/-- Pull the model cut back along its named profile map. -/
theorem placed {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (D : Placement G S p k) (tf : G.CliqueFree 3) (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (n : ℕ) (small : n=2 ∨ n=3) (order : Fintype.card V=5*n)
    (blank : k ≠ .blank ∨ n=2) : LeafBridge.Good G n := by
  let f := assign D
  let size := fun u : Node ↦ (univ.filter (fun v ↦ f v=u)).card
  let d := fun i ↦ size (.double i)
  let z : Five := ⟨d 0,d 1,d 2,d 3,d 4⟩
  have wd (i : Fin 5) : d i=entry z i := by fin_cases i <;> rfl
  have named (u : Node) (nu : fixed k u=true) : size u=1 := by
    have eq : univ.filter (fun v ↦ f v=u) = {D.place ⟨u,nu⟩} := by
      ext v
      simpa [f] using fixed_iff D ⟨u,nu⟩ v
    simp [size,eq]
  have unused (u : Node) (nu : fixed k u=false) (du : doubleNode u=false) : size u=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v mem
    have h : f v=u := (mem_filter.mp mem).2
    have av := active D v
    change (fixed k (f v) || doubleNode (f v))=true at av
    simp [h,nu,du] at av
  have nond (u : Node) (nu : doubleNode u=false) : size u=weight k z u := by
    have idea : weight k z u = (if fixed k u then 1 else 0) := by
      cases u <;> cases k <;> simp_all [doubleNode,weight,Case.count,Case.recorded,fixed]
    rw [idea]
    cases h : fixed k u with
    | false => exact unused u h nu
    | true => exact named u h
  have counts (u : Node) : size u=weight k z u := by
    cases u with
    | double i => exact wd i
    | _ => apply nond; rfl
  have load (u : Node) : HomDefect.load f (fun _ ↦ 1) u = (weight k z u:ℝ) := by
    rw [←counts]
    simp only [HomDefect.load,size,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro v _
    by_cases h : f v=u <;> simp [h]
  have total := HomDefect.sum_load f (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [load,mul_one,sum_const,card_univ,nsmul_eq_mul,order] at total
  have m : z.total+5+k.count+k.recorded=5*n := by
    rw [←mass]
    exact_mod_cast total
  have up := HomDefect.pullback G (template k) f (fun _ ↦ 1) (by simp)
  have no : HomDefect.defect G (template k) f (fun _ ↦ 1)=0 := by
    have off (i j : V) : ¬(G.Adj i j ∧ ¬(template k).Adj (f i) (f j)) :=
      fun h ↦ h.2 (map_edges D tf cycle h.1)
    simp [HomDefect.defect,off]
  rw [no,add_zero,funext load] at up
  have bound := up.trans (model_bound n small k z blank m)
  apply PentagonPackingDensity.good_of_unit_bound G order
  simp only [WeightedTransfer.Bounded,sum_const,card_univ,nsmul_eq_mul,mul_one,order]
  push_cast
  linarith

#print axioms placed

inductive Slot | a | b | l | r deriving DecidableEq

private def tag : Slot → Node | .a => .x | .b => .y | .l => .held false | .r => .held true

private def live (k : Case) (s : Slot) : Prop := fixed k (tag s)=true

private theorem fixed_cases (k : Case) : ∀ u : Node, fixed k u=true →
    (∃ i, u=.anchor i) ∨ (∃ s : Slot, live k s ∧ u=tag s) := by
  intro u hu
  cases u with
  | anchor i => exact Or.inl ⟨i,rfl⟩
  | double i => contradiction
  | x => exact Or.inr ⟨.a,hu,rfl⟩
  | y => exact Or.inr ⟨.b,hu,rfl⟩
  | held t =>
    cases t
    · exact Or.inr ⟨.l,hu,rfl⟩
    · exact Or.inr ⟨.r,hu,rfl⟩

private def fromSlots {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S} {k : Case}
    (tf : G.CliqueFree 3) (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (q : Slot → ↥(Sᶜ))
    (unique : ∀ s, live k s → ∀ t, live k t → q s = q t → s=t)
    (sig : ∀ s, live k s → signature G (fun i ↦ (p i).val) (q s).val = expected k (tag s))
    (ord : ∀ v : ↥(Sᶜ), (∀ s, live k s → q s ≠ v) →
      ∃ i, signature G (fun j ↦ (p j).val) v.val = .regular i)
    (miss : ∀ t : Bool, k.recorded=2 → ¬G.Adj (q .a).val (q (if t then .r else .l)).val) :
    Placement G S p k := by
  let g : Node → V := fun u ↦ match u with
    | .anchor i | .double i => (p i).val
    | .x => (q .a).val | .y => (q .b).val
    | .held t => (q (if t then .r else .l)).val
  have gt (s : Slot) : g (tag s) = (q s).val := by cases s <;> rfl
  have gi {u v : Node} (hu : fixed k u=true) (hv : fixed k v=true) (eq : g u=g v) : u=v := by
    rcases fixed_cases k u hu with ⟨i,rfl⟩|⟨s,hs,rfl⟩ <;>
      rcases fixed_cases k v hv with ⟨j,rfl⟩|⟨t,ht,rfl⟩
    · exact congrArg Node.anchor (p.injective (Subtype.ext eq))
    · rw [gt] at eq
      exact ((mem_compl.mp (q t).property) (eq ▸ (p i).property)).elim
    · rw [gt] at eq
      exact ((mem_compl.mp (q s).property) (eq.symm ▸ (p j).property)).elim
    · exact congrArg tag (unique s hs t ht (Subtype.ext ((gt s).symm.trans (eq.trans (gt t)))))
  let emb : {u : Node // fixed k u=true} ↪ V :=
    ⟨fun u ↦ g u.val,fun u v eq ↦ Subtype.ext (gi u.property v.property eq)⟩
  refine ⟨emb,fun _ ↦ rfl,?_,?_,?_⟩
  · rintro ⟨u,hu⟩
    rcases fixed_cases k u hu with ⟨i,rfl⟩|⟨s,hs,rfl⟩
    · exact anchor_profile G tf _ cyc i
    · change signature G _ (g (tag s))=_
      rw [gt]
      exact sig s hs
  · intro v free
    have vout : v∉S := by
      intro inside
      let v' : S := ⟨v,inside⟩
      have h := free ⟨.anchor (p.symm v'),rfl⟩
      exact h (congrArg Subtype.val (p.apply_symm_apply v'))
    apply ord ⟨v,mem_compl.mpr vout⟩
    intro s hs eq
    exact free ⟨tag s,hs⟩ ((gt s).trans (congrArg Subtype.val eq))
  · intro _ t ht
    apply miss t
    simpa [fixed] using ht


private noncomputable abbrev outside {S : Finset V} (G : SimpleGraph V) (p : Fin 5 ≃ S) (v : ↥(Sᶜ)) :=
  signature G (fun i ↦ (p i).val) v.val

private def oneSlot {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S}
    (tf : G.CliqueFree 3) (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (k : Case) (only : k=.blank ∨ ∃ i, k=.one i) (a : ↥(Sᶜ))
    (sa : outside G p a = expected k .x)
    (ord : ∀ v : ↥(Sᶜ), v≠a → ∃ i, outside G p v=.regular i) : Placement G S p k := by
  have activeSlot (s : Slot) : live k s ↔ s=.a := by
    rcases only with rfl|⟨i,rfl⟩ <;> cases s <;> simp [live,tag,fixed,Case.count,Case.recorded]
  apply fromSlots tf cyc (fun _ ↦ a)
  · intro s hs t ht _
    exact ((activeSlot _).mp hs).trans ((activeSlot _).mp ht).symm
  · intro s hs
    obtain rfl := (activeSlot _).mp hs
    exact sa
  · intro v free
    exact ord v (Ne.symm (free .a ((activeSlot _).mpr rfl)))
  · intro t ht
    rcases only with rfl|⟨i,rfl⟩ <;> contradiction

private def twoSlots {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S}
    (tf : G.CliqueFree 3) (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (i j : Fin 5) (a b : ↥(Sᶜ)) (ne : a≠b)
    (sa : outside G p a=.single i) (sb : outside G p b=.single j)
    (ord : ∀ v : ↥(Sᶜ), v≠a → v≠b → ∃ m, outside G p v=.regular m) :
    Placement G S p (.two i j) := by
  let q := fun s : Slot ↦ if s=.a then a else b
  have activeSlot (s : Slot) : live (.two i j) s ↔ (s=.a ∨ s=.b) := by
    cases s <;> simp [live,tag,fixed,Case.count,Case.recorded]
  apply fromSlots tf cyc q
  · intro s hs t ht eq
    rcases (activeSlot _).mp hs with rfl|rfl <;> rcases (activeSlot _).mp ht with rfl|rfl <;>
      simp_all [q, ne.symm]
  · intro s hs
    rcases (activeSlot _).mp hs with rfl|rfl
    · exact sa
    · exact sb
  · intro v free
    exact ord v (Ne.symm (free .a ((activeSlot _).mpr (.inl rfl))))
      (Ne.symm (free .b ((activeSlot _).mpr (.inr rfl))))
  · intro t h
    contradiction

private def blankSlots {G : SimpleGraph V} {S : Finset V} {p : Fin 5 ≃ S}
    (tf : G.CliqueFree 3) (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (i j : Fin 5) (a l r : ↥(Sᶜ)) (al : a≠l) (ar : a≠r) (lr : l≠r)
    (sa : outside G p a=.blank) (sl : outside G p l=.regular i) (sr : outside G p r=.regular j)
    (nl : ¬G.Adj a.val l.val) (nr : ¬G.Adj a.val r.val)
    (ord : ∀ v : ↥(Sᶜ), v≠a → ∃ m, outside G p v=.regular m) : Placement G S p (.misses i j) := by
  let q : Slot → ↥(Sᶜ) := fun s ↦ match s with | .l => l | .r => r | _ => a
  have activeSlot (s : Slot) : live (.misses i j) s ↔ (s=.a ∨ s=.l ∨ s=.r) := by
    cases s <;> simp [live,tag,fixed,Case.count,Case.recorded]
  apply fromSlots tf cyc q
  · intro s hs t ht eq
    rcases (activeSlot _).mp hs with rfl|rfl|rfl <;> rcases (activeSlot _).mp ht with rfl|rfl|rfl <;>
      simp_all [q,al.symm,ar.symm,lr.symm]
  · intro s hs
    rcases (activeSlot _).mp hs with rfl|rfl|rfl
    · exact sa
    · exact sl
    · exact sr
  · intro v free
    exact ord v (Ne.symm (free .a ((activeSlot _).mpr (.inl rfl))))
  · intro t _
    cases t
    · exact nl
    · exact nr


/-- The full low- and high-incidence proof at orders ten and fifteen. -/
theorem small (G : SimpleGraph V) (tf : G.CliqueFree 3) (S : Finset V) (p : Fin 5 ≃ S)
    (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (c : ↥(Sᶜ) → Bool) (proper : ∀ v w : ↥(Sᶜ), G.Adj v.val w.val → c v≠c w)
    (n : ℕ) (sn : n=2 ∨ n=3) (order : Fintype.card V=5*n) : LeafBridge.Good G n := by
  by_cases lo : incidences G S p < 2*n^2
  · exact low G tf S p cyc c proper n lo
  let sig := outside G p
  let A := univ.filter fun v : ↥(Sᶜ) ↦ singleCount (sig v)=1
  let B := univ.filter fun v : ↥(Sᶜ) ↦ blankCount (sig v)=1
  have ca : A.card=∑ v, singleCount (sig v) := by
    unfold A
    rw [card_filter]
    exact sum_congr rfl fun v _ ↦ by cases sig v <;> rfl
  have cb : B.card=∑ v, blankCount (sig v) := by
    unfold B
    rw [card_filter]
    exact sum_congr rfl fun v _ ↦ by cases sig v <;> rfl
  have total : A.card+2*B.card ≤ 2 := by
    rw [ca,cb]
    exact deficit G S p n sn order (le_of_not_gt lo)
  have amem {v} (h : v∈A) : ∃ i, sig v=.single i := by
    have eq := (mem_filter.mp h).2
    cases hs : sig v with
    | single i => exact ⟨i,rfl⟩
    | regular i => rw [hs] at eq; contradiction
    | blank => rw [hs] at eq; contradiction
  have bmem {v} (h : v∈B) : sig v=.blank := by
    have eq := (mem_filter.mp h).2
    cases hs : sig v with
    | blank => rfl
    | single i => rw [hs] at eq; contradiction
    | regular i => rw [hs] at eq; contradiction
  have other (v) (ha : v∉A) (hb : v∉B) : ∃ i, sig v=.regular i := by
    cases hs : sig v with
    | regular i => exact ⟨i,rfl⟩
    | single i => exact (ha ((mem_filter.mpr ⟨mem_univ _,by rw [hs]; rfl⟩))).elim
    | blank => exact (hb ((mem_filter.mpr ⟨mem_univ _,by rw [hs]; rfl⟩))).elim
  by_cases blank : B.card=0
  · have be := card_eq_zero.mp blank
    have reg (v) (na : v∉A) := other v na (be ▸ notMem_empty _)
    rcases (show A.card=0 ∨ A.card=1 ∨ A.card=2 by omega) with ac|ac|ac
    · apply regular G tf (fun j ↦ (p j).val) cyc _ n order
      intro v
      by_cases vs : v∈S
      · let j := p.symm ⟨v,vs⟩
        have eq : (p j).val = v := congrArg Subtype.val (p.apply_symm_apply ⟨v,vs⟩)
        exact ⟨j,eq ▸ anchor_profile G tf (fun a ↦ (p a).val) cyc j⟩
      · exact reg ⟨v,mem_compl.mpr vs⟩ (card_eq_zero.mp ac ▸ notMem_empty _)
    · obtain ⟨a,ae⟩ := card_eq_one.mp ac
      obtain ⟨i,si⟩ := amem (v:=a) (by simp [ae])
      let rep := oneSlot tf cyc (.one i) (.inr ⟨i,rfl⟩) a si
        (fun v ne ↦ reg v (by simpa [ae] using ne))
      exact placed rep tf cyc n sn order (.inl (by simp))
    · obtain ⟨a,b,ne,ae⟩ := card_eq_two.mp ac
      obtain ⟨i,si⟩ := amem (v:=a) (by simp [ae])
      obtain ⟨j,sj⟩ := amem (v:=b) (by simp [ae])
      let rep := twoSlots tf cyc i j a b ne si sj
        (fun v va vb ↦ reg v (by simp [ae,va,vb]))
      exact placed rep tf cyc n sn order (.inl (by simp))
  · have ae := card_eq_zero.mp (show A.card=0 by omega)
    obtain ⟨a,be⟩ := card_eq_one.mp (show B.card=1 by omega)
    have sa := bmem (v:=a) (by simp [be])
    have reg (v) (va : v≠a) := other v (ae ▸ notMem_empty _) (by simpa [be] using va)
    rcases sn with rfl|rfl
    · exact placed (oneSlot tf cyc .blank (.inl rfl) a sa reg) tf cyc 2 (.inl rfl) order (.inr rfl)
    · by_cases few : (rest G S a.val).card ≤ 1
      · exact high_blank G tf S p cyc a.val few
      obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (lt_of_not_ge few)
      have uh := mem_filter.mp hu
      have vh := mem_filter.mp hv
      let l : ↥(Sᶜ) := ⟨u,uh.1⟩
      let r : ↥(Sᶜ) := ⟨v,vh.1⟩
      have al : a≠l := fun h ↦ uh.2.1 (congrArg Subtype.val h.symm)
      have ar : a≠r := fun h ↦ vh.2.1 (congrArg Subtype.val h.symm)
      have lr : l≠r := fun h ↦ ne (congrArg Subtype.val h)
      obtain ⟨i,si⟩ := reg l al.symm
      obtain ⟨j,sj⟩ := reg r ar.symm
      let rep := blankSlots tf cyc i j a l r al ar lr sa si sj uh.2.2 vh.2.2 reg
      exact placed rep tf cyc 3 (.inr rfl) order (.inl (by simp))

#print axioms small
end Erdos23.SmallPentagonMap
