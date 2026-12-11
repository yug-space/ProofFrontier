import Blowup

/-! The bipartite core of the maximal 4200-vertex neighborhood-cut obstruction. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.DefenderBarrier

abbrev Side := Fin 7
abbrev Core := Side ⊕ Side

/-- Rows of the nonzero binary three-dimensional dot-product incidence matrix. -/
def rows : Side → ℕ := ![85,102,51,120,45,30,75]
def link (a b : Side) : Bool := (rows a).testBit b.val

theorem link_comm : ∀ a b, link a b = link b a := by decide +kernel

def core : SimpleGraph Core where
  Adj u v := match u,v with
    | .inl a,.inr b => link a b = true
    | .inr b,.inl a => link a b = true
    | _,_ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

def ones (c : Side → Bool) : ℕ := (univ.filter (fun i ↦ c i)).card

def columnLoss (c : Side → Bool) (j : Side) (b : Bool) : ℕ :=
  ∑ i, if link i j = true ∧ c i = b then 1 else 0

def crossLoss (x y : Side → Bool) : ℕ := ∑ j, columnLoss x j (y j)

/-- Once two to five rows are selected, even optimizing every column separately costs eight. -/
theorem columns_bound : ∀ x : Side → Bool, 2 ≤ ones x → ones x ≤ 5 →
    8 ≤ ∑ j, min (columnLoss x j false) (columnLoss x j true) := by
  decide +kernel

theorem small_support : ∀ x : Side → Bool, ones x ≤ 1 → ∀ y : Side → Bool, ones y ≤ 1 →
    8 ≤ crossLoss x y := by decide +kernel

theorem crossLoss_comm (x y : Side → Bool) : crossLoss x y = crossLoss y x := by
  unfold crossLoss columnLoss
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [link_comm i j, eq_comm (a := x i) (b := y j)]

theorem core_bound (x y : Side → Bool) (hx : ones x ≤ 5) (hy : ones y ≤ 5) :
    8 ≤ crossLoss x y := by
  have bigger (x y : Side → Bool) (lo : 2 ≤ ones x) (hi : ones x ≤ 5) : 8 ≤ crossLoss x y := by
    refine (columns_bound x lo hi).trans (sum_le_sum fun j _ ↦ ?_)
    cases y j
    · exact min_le_left .. 
    · exact min_le_right ..
  by_cases xbig : 2 ≤ ones x
  · exact bigger x y xbig hx
  by_cases ybig : 2 ≤ ones y
  · rw [crossLoss_comm]
    exact bigger y x ybig hy
  exact small_support x (by omega) y (by omega)

/-- The sum of the directed monochromatic edges of the 14-vertex core is twice the cross loss. -/
theorem oriented_count (c : Core → Bool) :
    Blowup.loss core c = 2 * crossLoss (c ∘ Sum.inl) (c ∘ Sum.inr) := by
  classical
  simp only [Blowup.loss, Fintype.sum_sum_type]
  simp only [core, false_and, ↓reduceIte, sum_const_zero, zero_add, add_zero]
  rw [two_mul]
  congr 1
  · unfold crossLoss columnLoss
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    by_cases h : link i j = true ∧ c (.inl i) = c (.inr j) <;> simp [Function.comp_apply, h]
  · unfold crossLoss columnLoss
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, eq_comm (a := c (.inr j)) (b := c (.inl i))]

/-- The 297-fold core blow-up admits arbitrary assignments within each twin class.
If true appears in at most five classes on either side, 705672 unordered core edges are lost. -/
theorem blowup_barrier {A : Type} [Fintype A] [AddCommGroup A] (c : Core × A → Bool)
    (hL : (univ.filter (fun i : Side ↦ ∃ j, c (.inl i,j) = true)).card ≤ 5)
    (hR : (univ.filter (fun i : Side ↦ ∃ j, c (.inr i,j) = true)).card ≤ 5) :
    Fintype.card A ^ 2 * 16 ≤ Blowup.loss (core.comap Prod.fst) c := by
  classical
  obtain ⟨s, hs⟩ := Blowup.choose_section core c
  let col := fun u ↦ c (u, s u)
  have h (e : Side → Core) : ones (col ∘ e) ≤
      (univ.filter (fun i : Side ↦ ∃ j, c (e i,j) = true)).card := by
    apply card_le_card
    intro i hi
    simp only [Function.comp_apply, mem_filter, mem_univ, true_and] at *
    exact ⟨_,hi⟩
  have bound := core_bound (col ∘ Sum.inl) (col ∘ Sum.inr) ((h _).trans hL) ((h _).trans hR)
  have ordered : 16 ≤ Blowup.loss core col := by rw [oriented_count]; omega
  exact (Nat.mul_le_mul_left _ ordered).trans hs

#print axioms blowup_barrier

abbrev Light := Fin 42
abbrev Class := Core ⊕ Light
abbrev Fibre := ZMod 297
abbrev Vertex := (Core × Fibre) ⊕ Light

/-- Each of the 21 missing dot-product pairs occurs in each connector colour. -/
def endA (u : Light) : Side := ⟨u.val % 21 / 3, by omega⟩
def endB (u : Light) : Side :=
  (![1,3,5,0,3,4,2,3,6,0,1,2,1,4,6,0,5,6,2,4,5] : Fin 21 → Side) ⟨u.val%21, by omega⟩

def rel : Class → Class → Bool
  | .inl (.inl a), .inl (.inr b) | .inl (.inr b), .inl (.inl a) => link a b
  | .inl (.inl _), .inl (.inl _) | .inl (.inr _), .inl (.inr _) => false
  | .inl (.inl a), .inr u | .inr u, .inl (.inl a) => a == endA u
  | .inl (.inr b), .inr u | .inr u, .inl (.inr b) => b == endB u
  | .inr u, .inr v =>
    ((u.val < 21) != (v.val < 21)) && (endA u != endA v) && (endB u != endB v)

def quotient : SimpleGraph Class where
  Adj a b := rel a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

def project : Vertex → Class
  | .inl (x,_) => .inl x
  | .inr p => .inr p

def graph : SimpleGraph Vertex := quotient.comap project

theorem order : Fintype.card Vertex = 4200 := by simp [Vertex, Core, Side, Fibre, Light]

def weightedSum (f : Class → ℕ) : ℕ := 297 * (∑ i : Core, f (.inl i)) + ∑ j : Light, f (.inr j)

private theorem sum_project (f : Class → ℕ) : (∑ v : Vertex, f (project v)) = weightedSum f := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, project, weightedSum, Fibre, mul_add, mul_sum]

def entry (c : Class → Bool) (a b : Class) : ℕ :=
  if rel a b = true ∧ c a = c b then 1 else 0

theorem lifted_loss (c : Class → Bool) : Blowup.loss graph (c ∘ project) =
    weightedSum (fun a ↦ weightedSum (entry c a)) := by
  classical
  have h (u v : Vertex) : (if graph.Adj u v ∧ (c ∘ project) u = (c ∘ project) v then 1 else 0) =
      entry c (project u) (project v) := by
    by_cases h : rel (project u) (project v) = true ∧ c (project u) = c (project v) <;>
      simp [graph, quotient, entry, Function.comp_apply, h]
  simp only [Blowup.loss, h, sum_project]
  exact sum_project (fun a ↦ weightedSum (entry c a))

/-- Colour the two heavy sides oppositely and the two light halves oppositely. -/
def natural : Class → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => true
  | .inr u => decide (21 ≤ u.val)

theorem natural_loss : Blowup.loss graph (natural ∘ project) = 24948 := by
  rw [lifted_loss]
  decide +kernel

theorem size : graph.edgeFinset.card = 2495136 := by
  classical
  have h := lifted_loss (fun _ ↦ false)
  have v : weightedSum (fun a ↦ weightedSum (entry (fun _ ↦ false) a)) = 4990272 := by
    decide +kernel
  rw [v, Blowup.twice_edges] at h
  simp only [Function.comp_apply, implies_true, filter_true_of_mem] at h
  omega

set_option maxRecDepth 8192 in
private theorem quotient_tri : ∀ i j : Class, rel i j = true →
    ∀ k : Class, rel i k = true → rel j k = false := by decide +kernel

set_option maxRecDepth 8192 in
private theorem quotient_common : ∀ i j : Class, rel i j = false →
    ∃ k : Class, rel i k = true ∧ rel j k = true := by decide +kernel

theorem triangle_free : graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hs
  have h := quotient_tri (project x) (project y) xy (project z) xz
  change rel (project y) (project z) = true at yz
  simp_all

theorem maximal (L : SimpleGraph Vertex) (hle : graph ≤ L) (htf : L.CliqueFree 3) : L = graph := by
  apply le_antisymm _ hle
  intro u v adj
  by_contra missing
  have h : rel (project u) (project v) = false := Bool.eq_false_iff.mpr missing
  obtain ⟨k, hu, hv⟩ := quotient_common (project u) (project v) h
  obtain ⟨w, rfl⟩ : ∃ w : Vertex, project w = k := by
    cases k with
    | inl x => exact ⟨.inl (x,0),rfl⟩
    | inr i => exact ⟨.inr i,rfl⟩
  exact OMA.R_Erdos23_erdos_23_R2.tri htf adj (hle hu) (hle hv)

set_option maxRecDepth 8192 in
private theorem small_union : ∀ i j : Class, rel i j = true →
    (univ.filter (fun a : Side ↦ rel (.inl (.inl a)) i || rel (.inl (.inl a)) j)).card ≤ 5 ∧
    (univ.filter (fun b : Side ↦ rel (.inl (.inr b)) i || rel (.inl (.inr b)) j)).card ≤ 5 := by
  decide +kernel

private theorem adj_core (u v : Core × Fibre) :
    graph.Adj (.inl u) (.inl v) ↔ (core.comap Prod.fst).Adj u v := by
  rcases u with ⟨a,i⟩; rcases v with ⟨b,j⟩
  cases a <;> cases b <;> simp [graph, quotient, project, rel, core]

private theorem core_le (c : Vertex → Bool) :
    Blowup.loss (core.comap Prod.fst) (c ∘ Sum.inl) ≤ Blowup.loss graph c := by
  classical
  simp only [Blowup.loss, Fintype.sum_sum_type, sum_add_distrib]
  calc
    _ = ∑ u : Core × Fibre, ∑ v : Core × Fibre,
        (if graph.Adj (.inl u) (.inl v) ∧ c (.inl u) = c (.inl v) then 1 else 0) := by
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      simp only [Function.comp_apply, adj_core]
      by_cases z : (core.comap Prod.fst).Adj u v ∧ c (.inl u) = c (.inl v) <;> simp [z]
    _ ≤ _ := by omega

/-- Every cut whose true class is supported on the two neighbourhoods fails the target,
including all colourings that split twins within a heavy class. -/
theorem neighborhood_cut_fails {a b : Vertex} (edge : graph.Adj a b) (c : Vertex → Bool)
    (supported : ∀ u, c u = true → graph.Adj u a ∨ graph.Adj u b) :
    1411344 ≤ Blowup.loss graph c := by
  classical
  have thin (e : Side → Core) :
      (univ.filter (fun i : Side ↦ ∃ j : Fibre, c (.inl (e i,j)) = true)).card ≤
      (univ.filter (fun i : Side ↦ rel (.inl (e i)) (project a) || rel (.inl (e i)) (project b))).card := by
    apply card_le_card
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    have hh := supported _ hj
    exact mem_filter.mpr ⟨mem_univ _, Bool.or_eq_true_iff.mpr hh⟩
  have narrow := small_union (project a) (project b) edge
  have h := blowup_barrier (c ∘ Sum.inl) ((thin _).trans narrow.1) ((thin _).trans narrow.2)
  exact (show 1411344 ≤ _ by simpa only [Fibre, ZMod.card, show (297:ℕ)^2*16 = 1411344 by norm_num] using h).trans (core_le c)

#print axioms triangle_free
#print axioms maximal
#print axioms size
#print axioms natural_loss
#print axioms neighborhood_cut_fails

end Erdos23.DefenderBarrier
