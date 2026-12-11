import TierA.BalancedCutArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! Finite sampling identities for the balanced-sign cut in FlagCertificate.md. -/
namespace BalancedCutSampling
open Finset
open scoped BigOperators Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The part labelled by `i` in a partition given by a labelling function. -/
def part (tag : V → I) (i : I) : Finset V := univ.filter (fun x => tag x = i)

omit [DecidableEq V] [Fintype I] in
@[simp] theorem mem_part (tag : V → I) (i : I) (x : V) : x ∈ part tag i ↔ tag x = i := by
  simp [part]

private theorem union_inter_parts (tag : V → I) (s : Finset V) :
    univ.biUnion (fun i => s ∩ part tag i) = s := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_part]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨tag x, h, rfl⟩⟩

/-- The sizes of the intersections add to the size of the subset. -/
theorem sum_part_cards (tag : V → I) (s : Finset V) :
    ∑ i, (s ∩ part tag i).card = s.card := by
  rw [← union_inter_parts tag s] at ⊢
  conv_lhs => simp only [union_inter_parts]
  symm
  apply card_biUnion
  intro i _ j _ different
  refine Finset.disjoint_left.mpr (fun x hi hj => different ?_)
  exact ((mem_part tag i x).mp (mem_inter.mp hi).2).symm.trans
    ((mem_part tag j x).mp (mem_inter.mp hj).2)

/-- Count subsets with specified occupancies in every part of a finite partition. -/
theorem profile_count (tag : V → I) (n : I → ℕ) :
    (univ.filter (fun s : Finset V => ∀ i, (s ∩ part tag i).card = n i)).card =
      ∏ i, (part tag i).card.choose (n i) := by
  classical
  let choices := Fintype.piFinset (fun i => (part tag i).powersetCard (n i))
  suffices (univ.filter (fun s : Finset V => ∀ i, (s ∩ part tag i).card = n i)).card =
      choices.card by simpa [choices, card_powersetCard] using this
  apply card_bij (fun s _ i => s ∩ part tag i)
  · intro s hs
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hs).2 i⟩
  · intro a _ b _ eqParts
    calc
      a = univ.biUnion (fun i => a ∩ part tag i) := (union_inter_parts tag a).symm
      _ = univ.biUnion (fun i => b ∩ part tag i) := congrArg (fun f => univ.biUnion f) eqParts
      _ = b := union_inter_parts tag b
  · intro f hf
    have piece (i : I) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)
    let s := univ.biUnion f
    have recovers (i : I) : s ∩ part tag i = f i := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU, hxI⟩ := mem_inter.mp hx
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hxU
        have eq : j = i := ((mem_part tag j x).mp ((piece j).1 hj)).symm.trans
          ((mem_part tag i x).mp hxI)
        simpa [eq] using hj
      · intro hx
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hx⟩, (piece i).1 hx⟩
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, fun i => (congrArg card (recovers i)).trans (piece i).2⟩,
      funext recovers⟩

/-- Restrict the same count to uniform subsets of size `k`. -/
theorem uniform_profile_count (tag : V → I) (n : I → ℕ) (k : ℕ) :
    (((univ : Finset V).powersetCard k).filter (fun s => ∀ i, (s ∩ part tag i).card = n i)).card =
      if ∑ i, n i = k then ∏ i, (part tag i).card.choose (n i) else 0 := by
  classical
  by_cases total : ∑ i, n i = k
  · rw [if_pos total, ← profile_count tag n]
    congr 1
    ext s
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_univ]
    exact ⟨And.right, fun h => ⟨by simpa only [← sum_part_cards tag s, h] using total, h⟩⟩
  · rw [if_neg total, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hsk, h⟩ := mem_filter.mp hs
    apply total
    rw [← (mem_powersetCard.mp hsk).2, ← sum_part_cards tag s]
    exact sum_congr rfl (fun i _ => (h i).symm)

private theorem uniform_profile_count_of_mem (tag : V → I) (n : I → ℕ) (k : ℕ)
    (a : Finset (Finset V))
    (ha : ∀ s, s ∈ a ↔ s.card = k ∧ ∀ i, (s ∩ part tag i).card = n i) :
    a.card = if ∑ i, n i = k then ∏ i, (part tag i).card.choose (n i) else 0 := by
  have eq : a = ((univ : Finset V).powersetCard k).filter
      (fun s => ∀ i, (s ∩ part tag i).card = n i) := by
    ext s
    simp [ha]
  rw [eq, uniform_profile_count tag n k]

abbrev Vertex := Fin 25
abbrev Graph := SimpleGraph Vertex

/-- Sign of the score at a vertex when the twelve initial positive signs are in `s`. -/
noncomputable def vertexSignWith (weights : ℕ → ℕ) (G : Graph) (s : Finset Vertex) (v : Vertex) : ℤ :=
  BalancedCutArithmetic.sign ((weights (G.degree v) : ℤ) *
    (if v ∈ s then 1 else -1) - (2 * ((s ∩ G.neighborFinset v).card : ℤ) - (G.degree v : ℤ)))

theorem vertexSignWith_values (weights : ℕ → ℕ) (G : Graph) (s : Finset Vertex) (v : Vertex) :
    vertexSignWith weights G s v = -1 ∨ vertexSignWith weights G s v = 0 ∨ vertexSignWith weights G s v = 1 := by
  unfold vertexSignWith BalancedCutArithmetic.sign
  split_ifs <;> simp

noncomputable abbrev vertexSign := vertexSignWith BalancedCutArithmetic.weight

theorem vertexSign_values (G : Graph) (s : Finset Vertex) (v : Vertex) :
    vertexSign G s v = -1 ∨ vertexSign G s v = 0 ∨ vertexSign G s v = 1 :=
  vertexSignWith_values BalancedCutArithmetic.weight G s v

/-- The two endpoints, their exclusive neighbours, and the remaining vertices. -/
noncomputable def edgeClass (G : Graph) (u v x : Vertex) : Fin 5 :=
  if x = u then 0 else if x = v then 1 else if G.Adj u x then 2 else if G.Adj v x then 3 else 4

private theorem edge_parts (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v) :
    part (edgeClass G u v) 0 = {u} ∧ part (edgeClass G u v) 1 = {v} ∧
    part (edgeClass G u v) 2 = (G.neighborFinset u).erase v ∧
    part (edgeClass G u v) 3 = (G.neighborFinset v).erase u := by
  have disj (x : Vertex) (hx : G.Adj u x) (hy : G.Adj v x) : False :=
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv, hx, hy⟩)
  have hne := uv.ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_part, edgeClass, mem_singleton, mem_erase, SimpleGraph.mem_neighborFinset] <;>
    split_ifs <;> simp_all

private theorem edge_sizes (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v) :
    (fun i => (part (edgeClass G u v) i).card) =
      ![1, 1, G.degree u - 1, G.degree v - 1, 25 - G.degree u - G.degree v] ∧
      0 < G.degree u ∧ 0 < G.degree v ∧ G.degree u + G.degree v ≤ 25 := by
  obtain ⟨p0, p1, p2, p3⟩ := edge_parts G ht uv
  have huv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr uv
  have hvu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr uv.symm
  have du : 0 < G.degree u := Finset.card_pos.mpr ⟨v, huv⟩
  have dv : 0 < G.degree v := Finset.card_pos.mpr ⟨u, hvu⟩
  have total := sum_part_cards (edgeClass G u v) univ
  simp [Fin.sum_univ_five, p0, p1, p2, p3, Finset.card_erase_of_mem, huv, hvu] at total
  refine ⟨?_, du, dv, by omega⟩
  funext i
  fin_cases i <;> simp [p0, p1, p2, p3, Finset.card_erase_of_mem, huv, hvu]
  omega

theorem edge_degree_bounds (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v) :
    0 < G.degree u ∧ 0 < G.degree v ∧ G.degree u + G.degree v ≤ 25 :=
  (edge_sizes G ht uv).2


/-- Counts of selected vertices in the five parts of a fixed edge. -/
noncomputable def occ (G : Graph) (u v : Vertex) (s : Finset Vertex) (i : Fin 5) : ℕ :=
  (s ∩ part (edgeClass G u v) i).card

private theorem occupied_singleton (s : Finset Vertex) (v : Vertex) :
    (s ∩ {v}).card = if v ∈ s then 1 else 0 := by
  by_cases hv : v ∈ s <;> simp [hv]

private theorem neighbor_count (N s : Finset Vertex) (v : Vertex) (hv : v ∈ N) :
    (s ∩ N).card = (if v ∈ s then 1 else 0) + (s ∩ N.erase v).card := by
  have eq : s ∩ N.erase v = (s ∩ N).erase v := by ext; simp; tauto
  by_cases hs : v ∈ s
  · have h : v ∈ s ∩ N := mem_inter.mpr ⟨hs, hv⟩
    rw [eq, card_erase_of_mem h, if_pos hs]
    have := card_pos.mpr ⟨v, h⟩
    omega
  · have h : v ∉ s ∩ N := fun hz => hs (mem_inter.mp hz).1
    simp [eq, hs, h]

private def signedScore (weights : ℕ → ℕ) (d i j h : ℕ) : ℤ :=
  BalancedCutArithmetic.sign ((weights d : ℤ) * (2 * (i:ℤ) - 1) -
    (2 * (j:ℤ) - 1) - 2 * (h:ℤ) + (d:ℤ) - 1)

private theorem edge_signs (weights : ℕ → ℕ) (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex}
    (uv : G.Adj u v) (s : Finset Vertex) :
    let n := occ G u v s
    vertexSignWith weights G s u = signedScore weights (G.degree u) (n 0) (n 1) (n 2) ∧
    vertexSignWith weights G s v = signedScore weights (G.degree v) (n 1) (n 0) (n 3) := by
  obtain ⟨p0, p1, p2, p3⟩ := edge_parts G ht uv
  have U := neighbor_count (G.neighborFinset u) s v ((G.mem_neighborFinset u v).mpr uv)
  have V := neighbor_count (G.neighborFinset v) s u ((G.mem_neighborFinset v u).mpr uv.symm)
  dsimp only
  simp only [vertexSignWith, signedScore, occ, p0, p1, p2, p3, occupied_singleton]
  constructor <;> congr 1
  · rw [U]
    split_ifs <;> push_cast <;> ring
  · rw [V]
    split_ifs <;> push_cast <;> ring

private theorem factorial_eq (n : ℕ) : BalancedCutArithmetic.factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BalancedCutArithmetic.factorial, Nat.factorial_succ, ih]

theorem choose_eq (n k : ℕ) : BalancedCutArithmetic.choose n k = n.choose k := by
  unfold BalancedCutArithmetic.choose
  split_ifs with hk
  · simpa only [factorial_eq] using (Nat.choose_eq_factorial_div_factorial hk).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private theorem count_four (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v)
    (i j : Fin 2) (h : Fin (G.degree u)) (k : Fin (G.degree v)) :
    (((univ : Finset Vertex).powersetCard 12).filter (fun s =>
      occ G u v s 0 = i ∧ occ G u v s 1 = j ∧ occ G u v s 2 = h ∧ occ G u v s 3 = k)).card =
    if i.val + j.val + h.val + k.val ≤ 12 then
      ((G.degree u - 1).choose h) * ((G.degree v - 1).choose k) *
        ((25 - G.degree u - G.degree v).choose (12 - (i.val + j.val + h.val + k.val))) else 0 := by
  let n : Fin 5 → ℕ := ![i.val, j.val, h.val, k.val, 12 - (i.val + j.val + h.val + k.val)]
  have eqf : ((univ : Finset Vertex).powersetCard 12).filter (fun s =>
      occ G u v s 0 = i ∧ occ G u v s 1 = j ∧ occ G u v s 2 = h ∧ occ G u v s 3 = k) =
      ((univ : Finset Vertex).powersetCard 12).filter (fun s => ∀ a, occ G u v s a = n a) := by
    ext s
    simp only [mem_filter, and_congr_right_iff]
    intro hs
    have tot := sum_part_cards (edgeClass G u v) s
    change ∑ a, occ G u v s a = s.card at tot
    rw [Fin.sum_univ_five, (mem_powersetCard.mp hs).2] at tot
    constructor
    · rintro ⟨e0,e1,e2,e3⟩ a
      fin_cases a <;> simp [n, *] <;> omega
    · intro ha
      exact ⟨ha 0, ha 1, ha 2, ha 3⟩
  rw [eqf]
  change (((univ : Finset Vertex).powersetCard 12).filter
    (fun s => ∀ a, (s ∩ part (edgeClass G u v) a).card = n a)).card = _
  refine (uniform_profile_count_of_mem (edgeClass G u v) n 12 _ (fun s => by
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and])).trans ?_
  rw [Fin.sum_univ_five, Fin.prod_univ_five]
  have sizes := (edge_sizes G ht uv).1
  have e0 := congrFun sizes 0
  have e1 := congrFun sizes 1
  have e2 := congrFun sizes 2
  have e3 := congrFun sizes 3
  have e4 := congrFun sizes 4
  dsimp at e0 e1 e2 e3 e4
  simp [n, e0, e1, e2, e3, e4]
  have c0 : Nat.choose 1 i = 1 := by fin_cases i <;> decide
  have c1 : Nat.choose 1 j = 1 := by fin_cases j <;> decide
  simp only [c0, c1, one_mul]
  split_ifs <;> omega

private abbrev Profile (d e : ℕ) := Fin 2 × Fin 2 × Fin d × Fin e

private noncomputable def encode (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex}
    (uv : G.Adj u v) (s : Finset Vertex) : Profile (G.degree u) (G.degree v) := by
  let n := occ G u v s
  have bound (a : Fin 5) : n a ≤ (part (edgeClass G u v) a).card :=
    card_le_card inter_subset_right
  have sizes := (edge_sizes G ht uv).1
  have du := (edge_sizes G ht uv).2.1
  have dv := (edge_sizes G ht uv).2.2.1
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  change n 0 ≤ (fun a => (part (edgeClass G u v) a).card) 0 at b0
  change n 1 ≤ (fun a => (part (edgeClass G u v) a).card) 1 at b1
  change n 2 ≤ (fun a => (part (edgeClass G u v) a).card) 2 at b2
  change n 3 ≤ (fun a => (part (edgeClass G u v) a).card) 3 at b3
  rw [sizes] at b0 b1 b2 b3
  dsimp at b0 b1 b2 b3
  exact (⟨n 0, by omega⟩, ⟨n 1, by omega⟩, ⟨n 2, by omega⟩, ⟨n 3, by omega⟩)

private def profileScore (weights : ℕ → ℕ) {d e : ℕ} (p : Profile d e) : ℤ :=
  signedScore weights d p.1 p.2.1 p.2.2.1 * signedScore weights e p.2.1 p.1 p.2.2.2

private theorem list_range_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Correlation of the two vertex signs on a uniformly sampled 12-subset, summed
before dividing by the sample count. -/
theorem edge_correlation_with (weights : ℕ → ℕ) (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v) :
    ∑ s ∈ (univ : Finset Vertex).powersetCard 12, vertexSignWith weights G s u * vertexSignWith weights G s v =
      BalancedCutArithmetic.collisionNumeratorWith weights (G.degree u) (G.degree v) - (Nat.choose 25 12 : ℤ) := by
  let samples := (univ : Finset Vertex).powersetCard 12
  let code := encode G ht uv
  have per (s : Finset Vertex) : vertexSignWith weights G s u * vertexSignWith weights G s v = profileScore weights (code s) := by
    obtain ⟨hu,hv⟩ := edge_signs weights G ht uv s
    rw [hu,hv]
    rfl
  have count (p : Profile (G.degree u) (G.degree v)) :
      ((samples.filter (fun s => code s = p)).card : ℤ) * profileScore weights p =
      BalancedCutArithmetic.termWith weights (G.degree u) (G.degree v) p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    obtain ⟨i,j,h,k⟩ := p
    have spec (s : Finset Vertex) : code s = (i,j,h,k) ↔
        occ G u v s 0 = i ∧ occ G u v s 1 = j ∧ occ G u v s 2 = h ∧ occ G u v s 3 = k := by
      simp [code, encode, Prod.ext_iff, Fin.ext_iff]
    simp only [spec, samples, count_four G ht uv, BalancedCutArithmetic.termWith, profileScore,
      signedScore, choose_eq]
    split_ifs <;> push_cast <;> ring
  calc
    _ = ∑ s ∈ samples, profileScore weights (code s) := sum_congr rfl (fun s _ => per s)
    _ = ∑ p, ∑ s ∈ samples with code s = p, profileScore weights p := (sum_fiberwise' samples code (profileScore weights)).symm
    _ = ∑ p : Profile (G.degree u) (G.degree v),
        BalancedCutArithmetic.termWith weights (G.degree u) (G.degree v) p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      apply sum_congr rfl
      intro p _
      simpa only [sum_const, nsmul_eq_mul] using count p
    _ = _ := by
      simp only [BalancedCutArithmetic.collisionNumeratorWith, choose_eq, add_sub_cancel_left,
        list_range_sum, Fintype.sum_prod_type]


theorem edge_correlation (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v) :
    ∑ s ∈ (univ : Finset Vertex).powersetCard 12, vertexSign G s u * vertexSign G s v =
      BalancedCutArithmetic.collisionNumerator (G.degree u) (G.degree v) - (Nat.choose 25 12 : ℤ) :=
  edge_correlation_with BalancedCutArithmetic.weight G ht uv

/-- Each actual edge meets the numerical collision bound. The table stores its
two degree arguments in increasing order. -/
theorem edge_collision_bound (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex} (uv : G.Adj u v) :
    let samples := (univ : Finset Vertex).powersetCard 12
    371450 * ((samples.card : ℤ) + ∑ s ∈ samples, vertexSign G s u * vertexSign G s v) ≤
      129097 * (2 * (samples.card : ℤ)) := by
  dsimp only
  have ordered {a b : Vertex} (ab : G.Adj a b) (hle : G.degree a ≤ G.degree b) :
      371450 * ((Nat.choose 25 12 : ℤ) +
        ∑ s ∈ (univ : Finset Vertex).powersetCard 12, vertexSign G s a * vertexSign G s b) ≤
        129097 * (2 * (Nat.choose 25 12 : ℤ)) := by
    rw [edge_correlation G ht ab]
    obtain ⟨da, _, deb⟩ := edge_degree_bounds G ht ab
    have h := BalancedCutArithmetic.collision_bound (G.degree a) (G.degree b) da hle deb
    simpa only [BalancedCutArithmetic.collisionDenominator, choose_eq, add_sub_cancel] using h
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  rcases le_total (G.degree u) (G.degree v) with hup | hvp
  · exact ordered uv hup
  · simpa only [mul_comm (vertexSign G _ v) (vertexSign G _ u)] using ordered uv.symm hvp

#print axioms edge_collision_bound
#print axioms uniform_profile_count
#print axioms edge_correlation
end BalancedCutSampling
