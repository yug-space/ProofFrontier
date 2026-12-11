import WeightedCover
import DefenderClebsch
import WeightedObstruction

/-! A four-vertex separator between two edges forces a homomorphism to the Clebsch
graph in every triangle-free graph of diameter at most two. -/
open Finset SimpleGraph
namespace Erdos23.SeparatorFour

abbrev Index := Fin 4
abbrev Pattern := Index → Bool

private def diagonal (a b : Bool) : Index := ⟨a.toNat + 2*b.toNat, by cases a <;> cases b <;> decide⟩
private def mask (f : Pattern) : Fin 16 :=
  ⟨(f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat, by
    have h (i : Index) : (f i).toNat ≤ 1 := by cases f i <;> decide
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    omega⟩
private def baseLabel : Index → Index → Fin 16 := ![
  ![0,5,12,11], ![0,10,7,1], ![0,12,13,10], ![0,5,13,8]]
private def outerLabel : Index → Fin 16 → Fin 16 := ![
  ![4,4,4,1,4,8,13,4,4,15,10,4,3,4,4,4],
  ![8,8,8,2,8,15,8,8,5,0,14,0,3,0,5,0],
  ![8,8,8,4,2,15,0,0,8,8,14,8,5,2,0,0],
  ![1,1,1,1,15,15,0,0,7,0,7,0,9,0,0,0]]
private def baseEdge (a b : Bool) (i j : Index) : Prop :=
  (a = true ∧ ((i=0 ∧ j=3) ∨ (i=3 ∧ j=0))) ∨ (b = true ∧ ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)))
private def valid (a b : Bool) (f : Pattern) : Prop :=
  (a = true → ¬ (f 0 = true ∧ f 3 = true)) ∧ (b = true → ¬ (f 1 = true ∧ f 2 = true))
private def rows (f : Pattern) : Prop := (f 0 || f 1) ∧ (f 2 || f 3)
private def cols (f : Pattern) : Prop := (f 0 || f 2) ∧ (f 1 || f 3)
private abbrev rel := fun (i j : Fin 16) ↦ DefenderClebsch.penalty i j = 0

private theorem base_table : ∀ a b i j, baseEdge a b i j →
    rel (baseLabel (diagonal a b) i) (baseLabel (diagonal a b) j) := by
  unfold baseEdge
  decide +kernel

private theorem outer_table : ∀ a b (f : Pattern) i, valid a b f → f i = true →
    rel (baseLabel (diagonal a b) i) (outerLabel (diagonal a b) (mask f)) := by
  unfold valid
  decide +kernel

set_option synthInstance.maxSize 8192 in
private theorem pair_table : ∀ a b (f g : Pattern), valid a b f → valid a b g →
    (∀ i, ¬(f i = true ∧ g i = true)) →
    ((rows f ∧ rows g) ∨ (cols f ∧ cols g)) →
    rel (outerLabel (diagonal a b) (mask f)) (outerLabel (diagonal a b) (mask g)) := by
  unfold valid rows cols
  decide +kernel

private theorem rel_symm : ∀ u v, rel u v → rel v u := by decide +kernel

/-- Deleting the vertices marked none separates the false and true shores, each
of which contains an edge. -/
structure Separation {V : Type} (G : SimpleGraph V) where
  shore : V → Option Bool
  apart : ∀ u v, shore u = some false → shore v = some true → ¬G.Adj u v
  left : Bool → V
  right : Bool → V
  left_on : ∀ i, shore (left i) = some false
  right_on : ∀ i, shore (right i) = some true
  left_edge : G.Adj (left false) (left true)
  right_edge : G.Adj (right false) (right true)

open scoped Classical
variable {V : Type} {G : SimpleGraph V}

/-- At diameter two any pair of vertices on opposite shores has a common
neighbor among the deleted vertices. -/
theorem across (S : Separation G)
    (near : ∀ {u v : V}, u ≠ v → ¬G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    {u v} (hu : S.shore u = some false) (hv : S.shore v = some true) :
    ∃ z, S.shore z = none ∧ G.Adj u z ∧ G.Adj v z := by
  have ne : u ≠ v := by intro eq; subst v; simp_all
  obtain ⟨z,uz,vz⟩ := near ne (S.apart _ _ hu hv)
  refine ⟨z,?_,uz,vz⟩
  cases ss : S.shore z with
  | none => rfl
  | some c =>
    cases c
    · exact (S.apart _ _ ss hv vz.symm).elim
    · exact (S.apart _ _ hu ss uz).elim

private def rowRoot : Index → Bool := ![false,false,true,true]
private def colRoot : Index → Bool := ![false,true,false,true]

private theorem root_edge {T : Type} {K : SimpleGraph T} (p : Bool → T)
    (e : K.Adj (p false) (p true)) {i j : Bool} (h : i ≠ j) : K.Adj (p i) (p j) := by
  cases i <;> cases j <;> simp_all [K.adj_comm]

variable [Fintype V]

/-- Each of the four pairs of endpoints forces its own separator vertex. -/
private theorem anchors (tf : G.CliqueFree 3) (S : Separation G)
    (near : ∀ {u v : V}, u ≠ v → ¬G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (size : (univ.filter (fun z ↦ S.shore z = none)).card ≤ 4) :
    ∃ p : Index → V, Function.Injective p ∧ (∀ z, S.shore z = none ↔ ∃ i, p i=z) ∧
      (∀ i, G.Adj (S.left (rowRoot i)) (p i)) ∧ (∀ i, G.Adj (S.right (colRoot i)) (p i)) := by
  classical
  choose p hs hl hr using fun i : Index ↦
    across S near (S.left_on (rowRoot i)) (S.right_on (colRoot i))
  have tri := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf
  have inj : Function.Injective p := by
    intro i j eq
    have row : rowRoot i = rowRoot j := by
      by_contra no
      exact tri (root_edge _ S.left_edge no) (hl i) (eq ▸ hl j)
    have col : colRoot i = colRoot j := by
      by_contra no
      exact tri (root_edge _ S.right_edge no) (hr i) (eq ▸ hr j)
    have tab : ∀ i j, rowRoot i = rowRoot j → colRoot i = colRoot j → i=j := by decide +kernel
    exact tab i j row col
  let Z := univ.filter (fun z ↦ S.shore z = none)
  have sub : univ.image p ⊆ Z := by intro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; simp [Z,hs]
  have eq : Z = univ.image p := Finset.eq_of_subset_of_card_le sub (by simpa [card_image_of_injective _ inj] using size) |>.symm
  refine ⟨p,inj,?_,hl,hr⟩
  intro z
  simpa [Z] using (show z ∈ Z ↔ z ∈ univ.image p by rw [eq])

/-- A four-vertex separator between edges in a triangle-free graph of diameter
at most two gives a Clebsch labeling of the entire graph. -/
theorem clebsch (tf : G.CliqueFree 3) (S : Separation G)
    (near : ∀ {u v : V}, u ≠ v → ¬G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (size : (univ.filter (fun z ↦ S.shore z = none)).card ≤ 4) :
    ∃ f : V → Fin 16, ∀ u v, G.Adj u v → DefenderClebsch.penalty (f u) (f v) = 0 := by
  classical
  obtain ⟨p,inj,root,hl,hr⟩ := anchors tf S near size
  let a := decide (G.Adj (p 0) (p 3))
  let b := decide (G.Adj (p 1) (p 2))
  let d := diagonal a b
  let pat (v : V) : Pattern := fun i ↦ decide (G.Adj v (p i))
  let f (v : V) := if h : ∃ i, p i=v then baseLabel d h.choose else outerLabel d (mask (pat v))
  have tri := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf
  have atRoot (i : Index) : f (p i) = baseLabel d i := by
    have h : ∃ j, p j=p i := ⟨i,rfl⟩
    simp only [f,dif_pos h,inj h.choose_spec]
  have outside (v : V) (h : S.shore v ≠ none) : f v = outerLabel d (mask (pat v)) := by
    have no : ¬ ∃ i, p i=v := fun w ↦ h ((root v).mpr w)
    exact dif_neg no
  have good (v : V) : valid a b (pat v) := by
    constructor
    · intro e h
      exact tri (of_decide_eq_true h.1) (of_decide_eq_true h.2) (of_decide_eq_true e)
    · intro e h
      exact tri (of_decide_eq_true h.1) (of_decide_eq_true h.2) (of_decide_eq_true e)
  have rowCover {v : V} (side : S.shore v = some true) : rows (pat v) := by
    have hit (i : Bool) : ∃ k, rowRoot k=i ∧ pat v k = true := by
      obtain ⟨z,inS,edge,vz⟩ := across S near (S.left_on i) side
      obtain ⟨k,rfl⟩ := (root z).mp inS
      refine ⟨k,?_,decide_eq_true vz⟩
      by_contra no
      exact tri (root_edge _ S.left_edge no) (hl k) edge
    have table : ∀ f : Pattern, (∀ i, ∃ k, rowRoot k=i ∧ f k = true) → rows f := by
      unfold rows; decide +kernel
    exact table _ hit
  have colCover {v : V} (side : S.shore v = some false) : cols (pat v) := by
    have hit (i : Bool) : ∃ k, colRoot k=i ∧ pat v k = true := by
      obtain ⟨z,inS,vz,edge⟩ := across S near side (S.right_on i)
      obtain ⟨k,rfl⟩ := (root z).mp inS
      refine ⟨k,?_,decide_eq_true vz⟩
      by_contra no
      exact tri (root_edge _ S.right_edge no) (hr k) edge
    have table : ∀ f : Pattern, (∀ i, ∃ k, colRoot k=i ∧ f k = true) → cols f := by
      unfold cols; decide +kernel
    exact table _ hit
  have bases {i j} (e : G.Adj (p i) (p j)) : baseEdge a b i j := by
    have r : rowRoot i ≠ rowRoot j := fun eq ↦ tri (hl i) (eq ▸ hl j) e
    have c : colRoot i ≠ colRoot j := fun eq ↦ tri (hr i) (eq ▸ hr j) e
    have pairs : ∀ i j, rowRoot i ≠ rowRoot j → colRoot i ≠ colRoot j →
        ((i=0 ∧ j=3) ∨ (i=3 ∧ j=0)) ∨ ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) := by decide +kernel
    rcases pairs _ _ r c with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [baseEdge,a,b,e,e.symm]
  refine ⟨f,fun u v e ↦ ?_⟩
  by_cases hu : S.shore u = none
  · obtain ⟨i,rfl⟩ := (root _).mp hu
    rw [atRoot]
    by_cases hv : S.shore v = none
    · obtain ⟨j,rfl⟩ := (root _).mp hv
      rw [atRoot]
      exact base_table a b i j (bases e)
    · rw [outside v hv]
      exact outer_table a b (pat v) i (good v) (decide_eq_true e.symm)
  by_cases hv : S.shore v = none
  · obtain ⟨j,rfl⟩ := (root _).mp hv
    rw [atRoot,outside u hu]
    exact rel_symm _ _ (outer_table a b (pat u) j (good u) (decide_eq_true e))
  rw [outside u hu,outside v hv]
  apply pair_table a b _ _ (good u) (good v)
  · rintro i ⟨h,k⟩
    exact tri e (of_decide_eq_true h) (of_decide_eq_true k)
  · obtain ⟨su,hs⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨sv,ht⟩ := Option.ne_none_iff_exists'.mp hv
    cases su <;> cases sv
    · exact Or.inr ⟨colCover hs,colCover ht⟩
    · exact (S.apart _ _ hs ht e).elim
    · exact (S.apart _ _ ht hs e.symm).elim
    · exact Or.inl ⟨rowCover hs,rowCover ht⟩

private def fiveCuts : CounterRamseyCover.Certificate :=
  [(38550,1),(39270,1),(42330,1),(49980,1),(27030,1)]

/-- Any graph labeled into the Clebsch graph has a cut losing at most one
fifth of the edge mass for arbitrary nonnegative real vertex weights. -/
theorem fifth (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (f : V → Fin 16)
    (edges : ∀ u v, G.Adj u v → DefenderClebsch.penalty (f u) (f v) = 0) :
    5*WeightedExtremum.value G w ≤ WeightedNeighborhood.density G w := by
  have test : ∀ i j : Fin 16, rel i j → CounterRamseyCover.score i.val j.val fiveCuts ≤ 1 := by
    decide +kernel
  have h := ApproxRamsey.cover G (fun v ↦ (f v).val) w nn fiveCuts 1
    (fun i j e ↦ test _ _ (edges _ _ e))
  have total : CounterRamseyCover.mass fiveCuts = 5 := by decide +kernel
  simpa [total] using h

/-- The sharp Erdős bound on the separator class is independent of the
published density tails. We use normalized real weights. -/
theorem bound (tf : G.CliqueFree 3) (S : Separation G)
    (near : ∀ {u v : V}, u ≠ v → ¬G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (size : (univ.filter (fun z ↦ S.shore z = none)).card ≤ 4)
    (w : V → ℝ) (unit : w ∈ stdSimplex ℝ V) : WeightedExtremum.value G w ≤ 2/25 := by
  obtain ⟨f,edges⟩ := clebsch tf S near size
  exact WeightedNeighborhood.one_fifth G tf w unit (fifth w unit.1 f edges)

/-- In a saturated positive obstruction at least five vertices separate
any two anticomplete shores that both contain an edge. -/
theorem necessary {N : ℕ} (H : SaturatedPeak.Witness (2/25) N) (S : Separation H.graph) :
    letI := H.fintype
    5 ≤ (univ.filter (fun z ↦ S.shore z = none)).card := by
  let := H.fintype
  by_contra! small
  have h := bound H.triangleFree S (fun ne miss ↦ H.common ne miss) (by omega) H.w H.peak.1.1
  rw [H.peak.2.1] at h
  exact H.above.not_ge h

#print axioms clebsch
#print axioms fifth
#print axioms bound
#print axioms necessary
end Erdos23.SeparatorFour
