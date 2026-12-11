import SeparatorFour
import SeparatorFiveTemplates
import EdgePivot

/-! A five-vertex set with two neighbours at each outside vertex controls weighted cut loss. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SeparatorProfiles
open SeparatorFiveTemplates WeightedNeighborhood WeightedExtremum IndependentFace

private def encode {n : ℕ} (f : Fin n → Bool) : Fin (2^n) :=
  let b := BitVec.ofBoolListLE (List.ofFn f)
  ⟨b.toNat,by simpa [b] using b.isLt⟩

private theorem read_bit {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (encode f).val.testBit i.val = f i := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD]

private def pairs : Fin 10 → Base × Base :=
  ![(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)]

variable {V : Type} (G : SimpleGraph V) (p : Base → V)

/-- The five chosen vertices and each vertex with two distinct adjacent indices. -/
def Covered (v : V) : Prop :=
  (∃ i, p i=v) ∨ ∃ i j, i < j ∧ G.Adj v (p i) ∧ G.Adj v (p j)

private noncomputable def code : Code :=
  encode (fun k : Fin 10 ↦ decide (G.Adj (p (pairs k).1) (p (pairs k).2)))

private theorem base_spec (i j : Base) : baseEdge (code G p) i j = decide (G.Adj (p i) (p j)) := by
  let f := fun k : Fin 10 ↦ decide (G.Adj (p (pairs k).1) (p (pairs k).2))
  have bit (k : Fin 10) : (code G p).val.testBit k.val = f k := read_bit f k
  have table : ∀ i j : Base, i ≠ j → ∃ k, k.val = (max i.val j.val)*((max i.val j.val)-1)/2 + min i.val j.val ∧
      (pairs k = (i,j) ∨ pairs k = (j,i)) := by decide +kernel
  by_cases same : i=j
  · subst j; simp [baseEdge]
  obtain ⟨k,hk,ord⟩ := table _ _ same
  simp only [baseEdge,← hk,bit]
  rcases ord with ord|ord <;> simp [f,ord,same,G.adj_comm (p j) (p i)]

private theorem base_tf (tf : G.CliqueFree 3) : triangleFree (code G p) = true := by
  simp only [triangleFree,List.all_eq_true,List.mem_finRange,forall_const,base_spec,
    Bool.not_eq_true']
  intro i j k
  by_cases a : G.Adj (p i) (p j) <;> by_cases b : G.Adj (p j) (p k) <;>
    by_cases c : G.Adj (p k) (p i) <;> simp_all
  exact OMA.R_Erdos23_erdos_23_R2.tri tf a c.symm b

private noncomputable def profile (v : V) : Mask := encode (fun i ↦ decide (G.Adj v (p i)))

private theorem good_profile (tf : G.CliqueFree 3) (v : V)
    (two : ∃ i j, i < j ∧ G.Adj v (p i) ∧ G.Adj v (p j)) :
    valid (code G p) (profile G p v) = true := by
  simp only [valid,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,List.mem_finRange,
    true_and,forall_const,profile,read_bit,base_spec,decide_eq_true_eq]
  refine ⟨two.imp (fun i ⟨j,h,a,b⟩ ↦ ⟨j,⟨h,a⟩,b⟩),?_⟩
  intro i j
  by_cases a : G.Adj v (p i) <;> by_cases b : G.Adj v (p j) <;>
    simp [a,b]
  exact OMA.R_Erdos23_erdos_23_R2.tri tf a b

private def baseIndex (i : Base) : Vertex := ⟨i.val,by omega⟩
private def outerIndex (m : Mask) : Vertex := ⟨5+m.val,by omega⟩
private theorem disjoint_masks : ∀ m n : Mask, (∀ i : Base, ¬(m.val.testBit i.val = true ∧
    n.val.testBit i.val = true)) → m.val &&& n.val = 0 := by decide +kernel

/-- A single labeling respects all edges with two covered endpoints, even if
the five vertices fail to cover the whole graph. -/
theorem representation (tf : G.CliqueFree 3) :
    ∃ (d : Code) (f : V → Vertex), triangleFree d = true ∧
      ∀ u v, Covered G p u → Covered G p v → G.Adj u v → edge d (f u) (f v) = true := by
  classical
  let f (v : V) := if h : ∃ i, p i=v then baseIndex h.choose else outerIndex (profile G p v)
  refine ⟨code G p,f,base_tf G p tf,?_⟩
  intro u v hu hv uv
  have uf {i} : (profile G p u).val.testBit i.val = decide (G.Adj u (p i)) :=
    read_bit _ _
  have vf {i} : (profile G p v).val.testBit i.val = decide (G.Adj v (p i)) :=
    read_bit _ _
  by_cases U : ∃ i, p i=u <;> by_cases W : ∃ j, p j=v
  · simp [f,U,W,SeparatorFiveTemplates.edge,baseIndex,base_spec,U.choose_spec,W.choose_spec,uv]
  · have validv := good_profile G p tf v (hv.resolve_left W)
    simp [f,U,W,SeparatorFiveTemplates.edge,baseIndex,outerIndex,validv,vf,U.choose_spec,uv.symm]
  · have validu := good_profile G p tf u (hu.resolve_left U)
    simp [f,U,W,SeparatorFiveTemplates.edge,baseIndex,outerIndex,validu,uf,W.choose_spec,uv]
  · have no := disjoint_masks (profile G p u) (profile G p v) (fun i ⟨a,b⟩ ↦
      OMA.R_Erdos23_erdos_23_R2.tri tf uv (of_decide_eq_true ((uf).symm ▸ a))
        (of_decide_eq_true ((vf).symm ▸ b)))
    have validu := good_profile G p tf u (hu.resolve_left U)
    have validv := good_profile G p tf v (hv.resolve_left W)
    simp [f,U,W,SeparatorFiveTemplates.edge,outerIndex,validu,validv,no]



variable [Fintype V]

/-- A precision bound for extending any weighted cut on a subset. Color the
remaining vertices fairly and independently. -/
theorem fair_extension (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset V) :
    let z := fun i ↦ if i ∈ S then w i else 0
    2*value G w ≤ 2*value G z + density G w - density G z := by
  classical
  let z := fun i ↦ if i ∈ S then w i else 0
  obtain ⟨c,_,best⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c z z)
  change value G z = form G c z z at best
  let t (i : V) : ℝ := if i ∈ S then (if c i then 1 else 0) else 1/2
  let x := fun i ↦ t i*w i
  let y := fun i ↦ (1-t i)*w i
  have box (i : V) : 0 ≤ t i ∧ t i ≤ 1 := by
    by_cases h : i ∈ S <;> cases e : c i <;> norm_num [t,h,e]
  have h := EdgePivot.fractional_cut G x y (fun i ↦ mul_nonneg (box i).1 (nn i))
    (fun i ↦ mul_nonneg (sub_nonneg.mpr (box i).2) (nn i))
  have split : (fun i ↦ x i+y i) = w := by funext i; dsimp [x,y]; ring
  rw [split] at h
  have cell (i j : V) : 2*(x i*(adj G i j*x j)+y i*(adj G i j*y j)) =
      2*(kernel G c i j*z i*z j) + w i*(adj G i j*w j) - z i*(adj G i j*z j) := by
    by_cases edge : G.Adj i j <;> by_cases a : i ∈ S <;> by_cases b : j ∈ S <;>
      cases ci : c i <;> cases cj : c j <;> simp [adj,kernel,z,t,x,y,edge,a,b,ci,cj] <;> ring
  have eq := congrArg (fun f : V → V → ℝ ↦ ∑ i, ∑ j, f i j) (funext fun i ↦ funext (cell i))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at eq
  change 2*(density G x+density G y) = 2*form G c z z + density G w - density G z at eq
  change 2*value G w ≤ 2*value G z + density G w - density G z
  linarith only [best,h,eq]

/-- An edge on each shore forces every outside vertex to see two distinct
vertices in the separator in a graph of diameter at most two. -/
theorem separator_covers (S : SeparatorFour.Separation G)
    (near : ∀ {u v : V}, u ≠ v → ¬G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (tf : G.CliqueFree 3) (exactly : (univ.filter (fun v ↦ S.shore v = none)).card = 5) :
    ∃ p : Base → V, ∀ v, Covered G p v := by
  classical
  let Z := univ.filter (fun v ↦ S.shore v = none)
  let e : Z ≃ Base := Fintype.equivFinOfCardEq ((Fintype.card_coe Z).trans exactly)
  let p (i : Base) : V := (e.symm i).val
  have capture (v : V) (h : S.shore v = none) : ∃ i, p i=v := by
    let z : Z := ⟨v,by simpa [Z] using h⟩
    exact ⟨e z,by simp [p,z]⟩
  have tri := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf
  have make {v} {r : Bool → V} (re : G.Adj (r false) (r true))
      (hit : ∀ i, ∃ z, S.shore z = none ∧ G.Adj v z ∧ G.Adj (r i) z) : Covered G p v := by
    obtain ⟨x,hx,vx,ax⟩ := hit false
    obtain ⟨y,hy,vy,by'⟩ := hit true
    obtain ⟨i,rfl⟩ := capture x hx
    obtain ⟨j,rfl⟩ := capture y hy
    have ne : i≠j := by rintro rfl; exact tri re ax by'
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact Or.inr ⟨i,j,lt,vx,vy⟩
    · exact Or.inr ⟨j,i,gt,vy,vx⟩
  refine ⟨p,fun v ↦ ?_⟩
  cases hs : S.shore v with
  | none => exact Or.inl (capture v hs)
  | some c =>
    cases c
    · exact make S.right_edge (fun i ↦ SeparatorFour.across S near hs (S.right_on i))
    · apply make S.left_edge
      intro i
      obtain ⟨z,h,a,b⟩ := SeparatorFour.across S near (S.left_on i) hs
      exact ⟨z,h,b,a⟩

/-- An induced subgraph that already has a quarter cover retains its advantage
on extension. Only half the omitted edge mass is charged to the final cut. -/
theorem extend_quarter (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset V)
    (quarter : 4*value (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i.val) ≤
      density (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i.val)) :
    4*value G w ≤ 2*density G w - density G (fun i ↦ if i ∈ S then w i else 0) := by
  let inc := fun i : S ↦ i.val
  let z := fun i ↦ if i ∈ S then w i else 0
  have eq : HomDefect.load inc (fun i ↦ w i.val) = z := by
    funext j
    change (∑ i : S, if i.val=j then w i.val else 0) = _
    rw [← sum_subtype S (fun _ ↦ Iff.rfl) (fun i ↦ if i=j then w i else 0)]
    simp [z]
  change 4*value (G.comap inc) (fun i ↦ w i.val) ≤ density (G.comap inc) (fun i ↦ w i.val) at quarter
  rw [RealTwins.value_comap _ _ _ (fun i ↦ nn _),RealTwins.density_comap,eq] at quarter
  have h := fair_extension G w nn S
  change 2*value G w ≤ 2*value G z + density G w - density G z at h
  change 4*value G w ≤ 2*density G w-density G z
  linarith only [quarter,h]

/-- All graphs whose outside vertices each see two of five anchors have a
universal quarter cover, whether or not they possess any small separator. -/
theorem quarter (tf : G.CliqueFree 3) (all : ∀ v, Covered G p v)
    (w : V → ℝ) (nn : ∀ v, 0 ≤ w v) : 4*value G w ≤ density G w := by
  obtain ⟨d,f,free,edges⟩ := representation G p tf
  exact SeparatorFiveTemplates.quarter d free G f (fun u v ↦ edges u v (all u) (all v)) w nn

theorem covered_bound (paper : LeafBridge.PublishedTails) (tf : G.CliqueFree 3)
    (all : ∀ v, Covered G p v) (w : V → ℝ) (nn : ∀ v, 0 ≤ w v) : WeightedTransfer.Bounded G w := by
  apply WeightedCover.stable_quarter paper (G := G) (J := G) le_rfl tf w nn (quarter G p tf all w nn)
  simp [ApproxRamsey.omitted,sq_nonneg]

/-- Every choice of five anchors gives a cut estimate, even with uncovered vertices. -/
theorem robust (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ v, 0 ≤ w v) :
    4*value G w ≤ 2*density G w - density G (fun i ↦ if Covered G p i then w i else 0) := by
  classical
  let S := univ.filter (Covered G p)
  obtain ⟨d,f,free,edges⟩ := representation G p tf
  let K := G.comap (fun i : S ↦ i.val)
  have yes (i : S) : Covered G p i := (mem_filter.mp i.property).2
  have q := SeparatorFiveTemplates.quarter d free K (fun i ↦ f i.val)
    (fun i j ↦ edges i j (yes i) (yes j)) (fun i ↦ w i.val) (fun i ↦ nn i.val)
  simpa [S] using extend_quarter G w nn S q

/-- In a strict counterexample, deleting the uncovered vertices loses more than
8/25 minus the total density, in normalized ordered units. -/
theorem missing_mass (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ v, 0 ≤ w v)
    (bad : 2/25 < value G w) :
    8/25 - density G w < density G w - density G (fun i ↦ if Covered G p i then w i else 0) := by
  linarith only [robust G p tf w nn,bad]

/-- The conjectured deletion bound for a diameter-two graph whose separator of
size at most five leaves edges in two different shores. -/
theorem separator_bound (paper : LeafBridge.PublishedTails) (S : SeparatorFour.Separation G)
    (near : ∀ {u v : V}, u ≠ v → ¬G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (tf : G.CliqueFree 3) (size : (univ.filter (fun z ↦ S.shore z=none)).card ≤ 5)
    (w : V → ℝ) (unit : w ∈ stdSimplex ℝ V) : value G w ≤ 2/25 := by
  rcases lt_or_eq_of_le size with lt | eq
  · exact SeparatorFour.bound tf S near (by omega) w unit
  · obtain ⟨p,yes⟩ := separator_covers G S near tf eq
    have h := covered_bound G p paper tf yes w unit.1
    unfold WeightedTransfer.Bounded at h
    rw [unit.2] at h
    linarith

theorem necessary (paper : LeafBridge.PublishedTails) {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (S : SeparatorFour.Separation H.graph) : letI := H.fintype
    6 ≤ (univ.filter (fun z ↦ S.shore z = none)).card := by
  let := H.fintype
  by_contra! small
  have h := separator_bound H.graph paper S (fun ne miss ↦ H.common ne miss) H.triangleFree
    (by omega) H.w H.peak.1.1
  rw [H.peak.2.1] at h
  exact H.above.not_ge h

/-- The original finite subgraph conclusion for the five-anchor class. -/
theorem finite (paper : LeafBridge.PublishedTails) (tf : G.CliqueFree 3)
    (all : ∀ v, Covered G p v) (n : ℕ) (order : Fintype.card V=5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  have good : LeafBridge.Good G n := by
    let : Nonempty V := ⟨p 0⟩
    have positive := Fintype.card_pos (α := V)
    by_contra bad
    obtain ⟨b,w,above,peak⟩ := WeightedExtremum.from_bad G n (by omega) order bad
    have h := covered_bound G p paper tf all w peak.1.1.1
    unfold WeightedTransfer.Bounded at h
    rw [peak.2.1,peak.1.1.2] at h
    linarith
  obtain ⟨T,h⟩ := good
  obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bip,removed.trans_le h⟩

#print axioms finite
#print axioms quarter
#print axioms covered_bound
#print axioms robust
#print axioms missing_mass
#print axioms separator_bound
#print axioms necessary
#print axioms representation
#print axioms fair_extension
#print axioms separator_covers
#print axioms extend_quarter
end Erdos23.SeparatorProfiles
