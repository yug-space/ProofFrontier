import LeafBridge

/-! Five cuts associated with an arbitrary approximate labeling into the Clebsch graph. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23.DefenderClebsch

/-- An edge pays zero on a Clebsch edge, one on a nonedge, and two on a collapsed pair. -/
def penalty (a b : Fin 16) : ℕ :=
  if a = b then 2 else if [1, 2, 4, 8, 15].contains (a.val ^^^ b.val) then 0 else 1

private theorem penalty_comm (a b : Fin 16) : penalty a b = penalty b a := by
  by_cases h : a = b
  · subst b; rfl
  · simp [penalty, h, Ne.symm h, Nat.xor_comm a.val b.val]

def edgePenalty {V : Type} (f : V → Fin 16) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ penalty (f u) (f v), fun _ _ ↦ penalty_comm _ _⟩

def colour (k : Fin 5) (a : Fin 16) : Bool :=
  decide (((if k = 0 then 0 else a.val % 2) + (if k = 1 then 0 else a.val / 2 % 2) +
    (if k = 2 then 0 else a.val / 4 % 2) + (if k = 3 then 0 else a.val / 8 % 2)) % 2 = 0)

/-- The five characters distinguish the three edge types exactly. -/
theorem cover : ∀ a b : Fin 16,
    (∑ k : Fin 5, if colour k a = colour k b then 1 else 0) = 1 + 2 * penalty a b := by
  decide +kernel

noncomputable def mono {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) :=
  (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card

/-- The total number of uncut edges across the five character cuts.
The right hand side counts each collapsed edge five times, each distinct
nonadjacent image three times and each preserved Clebsch edge once. -/
theorem five_cuts_sum {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → Fin 16) :
    (∑ k : Fin 5, mono G (univ.filter (fun v ↦ colour k (f v)))) =
      G.edgeFinset.card + 2 * ∑ e ∈ G.edgeFinset, edgePenalty f e := by
  classical
  let S (k : Fin 5) : Finset V := univ.filter (fun v ↦ colour k (f v))
  calc
    _ = ∑ k : Fin 5, ∑ e ∈ G.edgeFinset,
        if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k) then 1 else 0 :=
      sum_congr rfl fun _ _ ↦ card_filter _ _
    _ = ∑ e ∈ G.edgeFinset, ∑ k : Fin 5,
        if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k) then 1 else 0 := sum_comm
    _ = ∑ e ∈ G.edgeFinset, (1 + 2 * edgePenalty f e) := by
      refine sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | h u v =>
        have hc (k : Fin 5) : (∀ x ∈ s(u,v), ∀ y ∈ s(u,v), (x ∈ S k ↔ y ∈ S k)) ↔
            colour k (f u) = colour k (f v) := by
          rw [OMA.R_Erdos23_erdos_23_R2.same_mk]
          simp [S]
        simpa only [hc, edgePenalty, Sym2.lift_mk] using cover (f u) (f v)
    _ = _ := by simp [sum_add_distrib, mul_sum]

/-- Any approximate Clebsch labeling whose total penalty meets the budget yields a good cut. -/
theorem good_of_penalty {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → Fin 16) (n : ℕ)
    (h : G.edgeFinset.card + 2 * ∑ e ∈ G.edgeFinset, edgePenalty f e ≤ 5 * n ^ 2) :
    LeafBridge.Good G n := by
  classical
  by_contra bad
  have hbad (S : Finset V) : n ^ 2 + 1 ≤ mono G S := by
    by_contra! le
    exact bad ⟨S, Nat.le_of_lt_succ le⟩
  have hsum := sum_le_sum (s := (univ : Finset (Fin 5)))
    (fun k _ ↦ hbad (univ.filter (fun v ↦ colour k (f v))))
  rw [five_cuts_sum] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- In the middle band, every putative bad graph has substantial weighted defects for every
Clebsch labeling. For order 5n their count exceeds 803/40000 of the squared order. -/
theorem residual_distance {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → Fin 16) (n : ℕ)
    (band : LeafBridge.Band n G.edgeFinset.card) (bad : ¬ LeafBridge.Good G n) :
    803 * n ^ 2 < 1600 * ∑ e ∈ G.edgeFinset, edgePenalty f e := by
  have hi := band.2
  have cap := mt (good_of_penalty G f n) bad
  omega

#print axioms residual_distance

/-- Profiles 0–4 have two pentagon neighbours, 5–9 have one, and 10 has none. -/
def base : Fin 11 → Fin 16 := ![0,1,5,10,2,15,9,7,11,6,12]
def alternate : Fin 11 → Fin 16 := ![3,4,14,13,8,15,9,7,11,6,12]
def roots : Fin 5 → Fin 16 := ![0,1,5,10,2]
def compatible (a b : Fin 11) : Prop :=
  ∀ k : Fin 5, ¬ (penalty (base a) (roots k) = 0 ∧ penalty (base b) (roots k) = 0)
def chosen (a : Fin 11) (flip : Bool) : Fin 16 :=
  if flip then alternate a else base a

/-- Marginal improvement from switching the first endpoint, while the second stays at base. -/
def profit (a b : Fin 11) (flip : Bool) : ℤ :=
  (penalty (base a) (base b) : ℤ) - penalty (chosen a flip) (base b)

def overlap (a b : Fin 11) (i j : Bool) : ℤ :=
  if a.val < 5 ∧ b.val < 5 ∧ i = true ∧ j = true then 1 else 0

/-- Two neighbouring vertices of a triangle-free graph have compatible profiles. On each
compatible edge the only interaction penalty is one when both double types switch to twins. -/
theorem two_switch_identity : ∀ (a b : Fin 11), compatible a b → ∀ i j : Bool,
    (penalty (chosen a i) (chosen b j) : ℤ) + profit a b i + profit b a j =
      penalty (base a) (base b) + overlap a b i j := by
  unfold compatible
  decide +kernel

/-- The effect of a twin switch equals minus one on the matching singleton, plus one on the
two distant singletons and the empty class, and zero on the remaining compatible classes. -/
theorem profit_formula : ∀ a b : Fin 11, compatible a b → profit a b true =
    (if a.val ≥ 5 then 0 else if b.val = 10 then 1 else if b.val = 5+a.val then -1
     else if b.val = 5+(a.val+2)%5 ∨ b.val = 5+(a.val+3)%5 then 1 else 0) := by
  unfold compatible
  decide +kernel

/-- The edge-level formula summed over any finite list of oriented representatives for the
edges. Each internal edge of the switched double vertices costs exactly one interaction unit. -/
theorem pentagon_switch_sum {V : Type} (edges : Finset (V × V)) (profile : V → Fin 11)
    (flip : V → Bool) (ht : ∀ e ∈ edges, compatible (profile e.1) (profile e.2)) :
    (∑ e ∈ edges, (penalty (chosen (profile e.1) (flip e.1))
      (chosen (profile e.2) (flip e.2)) : ℤ)) +
    (∑ e ∈ edges, (profit (profile e.1) (profile e.2) (flip e.1) +
      profit (profile e.2) (profile e.1) (flip e.2))) =
    (∑ e ∈ edges, (penalty (base (profile e.1)) (base (profile e.2)) : ℤ)) +
    ∑ e ∈ edges, overlap (profile e.1) (profile e.2) (flip e.1) (flip e.2) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  simpa [add_assoc] using
    two_switch_identity _ _ (ht e he) (flip e.1) (flip e.2)

#print axioms pentagon_switch_sum


/-- The closed codegree estimate underlying the 16-probe criterion. -/
def templateNeighbors (a : Fin 16) : Finset (Fin 16) := univ.filter (fun j ↦ penalty a j = 0)

theorem codegree_covers_penalty : ∀ a b : Fin 16, 2 * penalty a b ≤
    ((templateNeighbors a) ∩ (templateNeighbors b)).card := by decide +kernel

/-- The number of required anchor neighbours absent at vertex u. The probes may repeat. -/
noncomputable def deficit {V : Type} (G : SimpleGraph V) (probe : Fin 16 → V)
    (f : V → Fin 16) (u : V) : ℕ :=
  ((templateNeighbors (f u)).filter (fun k ↦ ¬ G.Adj u (probe k))).card

/-- A shared label-neighbour of the endpoints of an edge must be absent at one endpoint. -/
theorem penalty_le_deficit {V : Type} (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (probe : Fin 16 → V) (f : V → Fin 16) {u v : V} (adj : G.Adj u v) :
    2 * penalty (f u) (f v) ≤ deficit G probe f u + deficit G probe f v := by
  classical
  let missing (x : V) := (templateNeighbors (f x)).filter (fun k ↦ ¬ G.Adj x (probe k))
  have incl : templateNeighbors (f u) ∩ templateNeighbors (f v) ⊆ missing u ∪ missing v := by
    intro k hk
    obtain ⟨hu, hv⟩ := mem_inter.mp hk
    by_cases h : G.Adj u (probe k)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, OMA.R_Erdos23_erdos_23_R2.tri tf adj h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, h⟩)
  exact (codegree_covers_penalty _ _).trans
    ((card_le_card incl).trans (card_union_le (missing u) (missing v)))

/-- The sum of weighted deficits counts each missing incidence once per incident graph edge. -/
theorem probe_budget {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (probe : Fin 16 → V) (f : V → Fin 16) :
    2 * ∑ e ∈ G.edgeFinset, edgePenalty f e ≤ ∑ u, G.degree u * deficit G probe f u := by
  classical
  let r := deficit G probe f
  calc
    _ = ∑ e ∈ G.edgeFinset, 2 * edgePenalty f e := mul_sum _ _ _
    _ ≤ ∑ e ∈ G.edgeFinset, ∑ u, (if u ∈ e then r u else 0) := by
      refine sum_le_sum fun e he ↦ ?_
      induction e using Sym2.ind with
      | h x y =>
        have adj : G.Adj x y := (G.mem_edgeFinset ..).1 he
        have pair : univ.filter (fun u : V ↦ u ∈ s(x,y)) = {x,y} := by
          ext z
          simp [Sym2.mem_iff]
        rw [← sum_filter, pair]
        simp [adj.ne, edgePenalty]
        exact penalty_le_deficit G tf probe f adj
    _ = ∑ u, ∑ e ∈ G.edgeFinset, (if u ∈ e then r u else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← sum_filter, ← G.incidenceFinset_eq_filter]
      simp [r]

/-- No induced template or adjacency pattern among the sixteen probes is needed. -/
theorem good_of_probes {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (probe : Fin 16 → V) (f : V → Fin 16) (n : ℕ)
    (h : G.edgeFinset.card + ∑ u, G.degree u * deficit G probe f u ≤ 5*n^2) :
    LeafBridge.Good G n :=
  good_of_penalty G f n ((Nat.add_le_add_left (probe_budget G tf probe f) _).trans h)

#print axioms good_of_probes

end Erdos23.DefenderClebsch
