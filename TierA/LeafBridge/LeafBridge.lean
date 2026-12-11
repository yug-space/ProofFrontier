import Blowup

/-! A reduction on the maximal graph, with the density-tail input explicit. -/
open SimpleGraph Finset Erdos23.Interface
open scoped Classical
namespace Erdos23.LeafBridge

abbrev Good {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ S : Finset V, (G.edgeFinset.filter
    (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

def Band (n m : ℕ) : Prop := 1243 * n ^ 2 < 400 * m ∧ 800 * m < 3197 * n ^ 2

theorem band_window {n m : ℕ} (hn : 5 ≤ n) (h : Band n m) :
    3 * n ^ 2 + 2 < m ∧ m < 4 * n ^ 2 := by
  obtain ⟨h₁, h₂⟩ := h
  have : 25 ≤ n ^ 2 := by nlinarith [Nat.mul_self_le_mul_self hn]
  constructor <;> omega

abbrev Tails : Prop := ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
  Fintype.card V = 5 * n → G.CliqueFree 3 → ¬ Band n G.edgeFinset.card → Good G n

open OMA.R_Erdos23_erdos_23_R2
open OMA.R_Erdos23_erdos_23_R2_H1_R1
open OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1
open OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1

/-- The block inequality in ordered-loss units, valid for every finite graph. -/
theorem block_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) (disj : Disjoint A B) (a b : V → Bool)
    (ha : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → a x ≠ a y)
    (hb : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → b x ≠ b y) :
    Blowup.minimum G + (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)).card +
      (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ B)).card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨S,hS⟩ := extend_disjoint_bipartite G A B disj a b ha hb
  have h := Blowup.minimum_le G (fun v ↦ decide (v ∈ S))
  rw [Blowup.twice_edges] at h
  simp only [decide_eq_decide] at h
  omega

/-- For an optimal cut, flipping any set of vertices has nonnegative gain.
A crossing edge of the flipped set contributes minus one inside the old cut
and plus one across it. The sum counts both orientations. -/
theorem switch_nonnegative {V : Type} [Fintype V] (G : SimpleGraph V)
    (old flip : V → Bool) (optimal : Blowup.loss G old = Blowup.minimum G) :
    0 ≤ ∑ u, ∑ v, (if G.Adj u v ∧ flip u ≠ flip v then
        (if old u = old v then (-1 : ℤ) else 1) else 0) := by
  classical
  let newColour := fun v ↦ old v ^^ flip v
  have improve := Blowup.minimum_le G newColour
  rw [← optimal] at improve
  have h : (0 : ℤ) ≤ (Blowup.loss G newColour : ℤ) - (Blowup.loss G old : ℤ) := by
    exact sub_nonneg.mpr (by exact_mod_cast improve)
  convert h using 1
  simp only [Blowup.loss, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases adj : G.Adj u v <;> cases hu : old u <;> cases hv : old v <;>
    cases fu : flip u <;> cases fv : flip v <;> simp [newColour, adj, hu, hv, fu, fv]

/-- The structural data retained at a hypothetical bad maximal graph inside the band. -/
structure Residual {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop where
  independence : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 20 * I.card < 59 * n
  lowDegree : ∃ v : V, 8 * G.degree v ≤ 15 * n
  common : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
  neighborhood : ∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card
  adjacent : ∀ u v : V, G.Adj u v →
    5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
      ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card
  blocks : ∀ A B : Finset V, Disjoint A B → ∀ a b : V → Bool,
    (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → a x ≠ a y) →
    (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → b x ≠ b y) →
    2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)).card +
      (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ B)).card < G.edgeFinset.card
  pentagon : ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  noCycleMap : ¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x
  noClebschMap : ¬ ∃ f : V → Fin 16, ∀ x y, G.Adj x y →
    (f x).val ^^^ (f y).val = 1 ∨ (f x).val ^^^ (f y).val = 2 ∨
    (f x).val ^^^ (f y).val = 4 ∨ (f x).val ^^^ (f y).val = 8 ∨ (f x).val ^^^ (f y).val = 15

abbrev MiddleCase : Prop := ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
  5 ≤ n → Fintype.card V = 5 * n → G.CliqueFree 3 →
  (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
  Band n G.edgeFinset.card → Residual G n → Good G n

/-- Apply the third leaf on the maximal graph inside the density band. -/
theorem maximal_middle (leaf : MiddleCase) {n : ℕ} (hn : 5 ≤ n) {V : Type} [Fintype V]
    (hc : Fintype.card V = 5 * n) (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (maximal : ∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G)
    (band : Band n G.edgeFinset.card) : Good G n := by
  classical
  have hi := (band_window hn band).2
  by_contra bad
  have loses (S : Finset V) : n ^ 2 < (G.edgeFinset.filter
      (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card :=
    lt_of_not_ge (fun h ↦ bad ⟨S, h⟩)
  apply bad
  apply leaf n V G hn hc tf maximal band
  constructor
  · intro I ind
    exact lt_of_not_ge (fun h ↦ bad (Leaf3Subcases.indep_cut_295 hc G tf I ind h))
  · by_contra! large
    have h := Finset.sum_le_sum (s := (univ : Finset V))
      (fun v _ ↦ (large v).le)
    simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum, hc,
      G.sum_degrees_eq_twice_card_edges] at h
    nlinarith
  · exact fun _ _ ne na ↦ maximal_common_neighbor G tf maximal ne na
  · intro v
    have := neighbor_cut G tf v
    have := loses (G.neighborFinset v)
    omega
  · intro u v adj
    have ind (w : V) : ∀ x ∈ G.neighborFinset w, ∀ y ∈ G.neighborFinset w, ¬ G.Adj x y :=
      fun _ hx _ hy ↦ tri tf ((G.mem_neighborFinset _ _).1 hx) ((G.mem_neighborFinset _ _).1 hy)
    obtain ⟨S, hs⟩ := extend_cut HalfCut.sol_r2 G _ _ (ind u) (ind v)
    have := union_neighbor_cut_eq G tf adj
    have := loses S
    have := loses (G.neighborFinset u ∪ G.neighborFinset v)
    omega
  · intro A B disj a b ha hb
    obtain ⟨S, hs⟩ := extend_disjoint_bipartite G A B disj a b ha hb
    have := loses S
    omega
  · by_contra noCycle
    exact bad (no_c5_cut hc (by omega) G tf noCycle)
  · rintro ⟨f, hf⟩
    exact bad (pentagon_cut n hc G f hf)
  · rintro ⟨f,hf⟩
    exact bad (Leaf3Subcases.clebsch_cut G (by omega) f hf)

/-- The tail result and the third leaf suffice at every order at least 25. -/
theorem large_cut (tails : Tails) (leaf : MiddleCase) {n : ℕ} (hn : 5 ≤ n) {V : Type}
    [Fintype V] (hc : Fintype.card V = 5 * n) (G : SimpleGraph V) (tf : G.CliqueFree 3) :
    Good G n := by
  classical
  obtain ⟨K, hGK, hK⟩ := Finite.exists_le_maximal (p := fun L : SimpleGraph V ↦ L.CliqueFree 3) tf
  have good : Good K n := by
    by_cases band : Band n K.edgeFinset.card
    · exact maximal_middle leaf hn hc K hK.1 (fun L hL htf ↦ le_antisymm (hK.2 htf hL) hL) band
    · exact tails n V K hc hK.1 band
  obtain ⟨S, hS⟩ := good
  exact ⟨S, (Finset.card_le_card (Finset.filter_subset_filter _ (edgeFinset_mono hGK))).trans hS⟩

theorem good_iff {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    Good G n ↔ ∃ c : V → Bool, Blowup.loss G c ≤ 2 * n ^ 2 := by
  classical
  constructor
  · rintro ⟨S,h⟩
    refine ⟨fun v ↦ decide (v ∈ S), ?_⟩
    rw [Blowup.twice_edges]
    simpa using Nat.mul_le_mul_left 2 h
  · rintro ⟨c,h⟩
    rw [Blowup.twice_edges] at h
    refine ⟨univ.filter (fun v ↦ c v = true), ?_⟩
    have eqb (x y : V) : (c x = true ↔ c y = true) ↔ c x = c y := by
      cases c x <;> cases c y <;> decide
    simpa [eqb] using (show (G.edgeFinset.filter
      (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ n ^ 2 by omega)

/-- The two remaining mathematical inputs imply the exact all-orders proposition. -/
theorem general_of_tails_middle (tails : Tails) (leaf : MiddleCase) : Erdos23.Statements.general := by
  classical
  intro n V _ hc G tf
  suffices good : Good G n by
    obtain ⟨S,hS⟩ := good
    obtain ⟨H, hle, hbip, hd⟩ := cut_graph G S
    exact ⟨H, hle, hbip, hd.trans_le hS⟩
  by_cases zero : n = 0
  · subst n
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hc)
    have empty : G = ⊥ := by ext v; exact isEmptyElim v
    exact ⟨∅, by simp [empty]⟩
  let A := ZMod 5
  let K := G.comap (Prod.fst : V × A → V)
  have hK : K.CliqueFree 3 := by
    intro t ht
    obtain ⟨u,v,w,huv,huw,hvw,_⟩ := is3Clique_iff.mp ht
    exact tri tf (a := u.1) (b := v.1) (c := w.1) huv huw hvw
  have order : Fintype.card (V × A) = 5 * (5*n) := by simp [A, hc, Nat.mul_comm]
  obtain ⟨c, h⟩ := (good_iff K _).1 (large_cut tails leaf (by omega) order K hK)
  obtain ⟨s, hs⟩ := Blowup.choose_section G c
  apply (good_iff G n).2
  refine ⟨fun u ↦ c (u,s u), ?_⟩
  have bound := hs.trans h
  simp [A, mul_pow] at bound
  omega

/-- The original external leaf also discharges the restricted middle-case input. -/
theorem general_of_tails_leaf3 (tails : Tails) (leaf : Leaf3) : Erdos23.Statements.general := by
  apply general_of_tails_middle tails
  intro n V _ G hn hc tf maximal band residual
  obtain ⟨lo,hi⟩ := band_window hn band
  apply leaf n V hc G tf maximal lo hi _ residual.lowDegree residual.common
    residual.neighborhood residual.adjacent residual.blocks residual.pentagon residual.noCycleMap
  intro I ind
  have := residual.independence I ind
  omega

#print axioms general_of_tails_middle
#print axioms general_of_tails_leaf3
#print axioms block_bound
end Erdos23.LeafBridge
