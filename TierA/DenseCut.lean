import Mathlib

/-!
# Neighbourhood cuts for dense triangle-free graphs on 25 vertices

The neighbourhood cut bounds are adapted from ChironTheCentaur's
Erdos23BipartiteFC.lean at 28b4076a1c341b3b82cf0aa9ebdf0e66f736dd60
(Apache-2.0, see SmallPlanes/LICENSE). The 123-edge degree argument and
the integral improvement at 124 edges are added here.
-/

open SimpleGraph BigOperators Finset
open scoped Classical
namespace DenseCut
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cut graph of a colouring: the bichromatic edges of `G`. -/
def cutGraph (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- The monochromatic part of `G` under a colouring. -/
def monoGraph (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

omit [DecidableEq V] in
/-- Twice the number of edges, as a double sum of indicators. -/
lemma twice_card_edgeFinset (M : SimpleGraph V) [DecidableRel M.Adj] [Fintype M.edgeSet] :
    2 * #M.edgeFinset = ∑ x, ∑ y, if M.Adj x y then 1 else 0 := by
  classical
  have h := M.sum_degrees_eq_twice_card_edges
  rw [show #M.edgeFinset = #(@SimpleGraph.edgeFinset V M (M.fintypeEdgeSet)) from by
    congr 1; exact Finset.ext fun e => by simp, ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]

open scoped Classical in
/-- A colouring with at most `2k` monochromatic ordered adjacent pairs gives a bipartite
subgraph missing at most `k` edges. -/
theorem exists_bip_of_coloring (G : SimpleGraph V) (c : V → Fin 2) (k : ℕ)
    (hk : (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ 2 * k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ k := by
  refine ⟨cutGraph G c, fun x y h => h.1, ⟨Coloring.mk c fun h => h.2⟩, ?_⟩
  have hset : G.edgeFinset \ (cutGraph G c).edgeFinset = (monoGraph G c).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet]
      change G.Adj x y ∧ ¬ (G.Adj x y ∧ c x ≠ c y) ↔ G.Adj x y ∧ c x = c y
      tauto
  rw [hset]
  have := twice_card_edgeFinset (monoGraph G c)
  have heq : (∑ x, ∑ y, if (monoGraph G c).Adj x y then 1 else 0) =
      ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  omega
/-! ### Dense triangle-free graphs: the neighbourhood cut -/

open scoped Classical in
/-- Number of walks `v - x - y`. -/
noncomputable def walks2 (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ x, ∑ y, if G.Adj v x ∧ G.Adj x y then 1 else 0

open scoped Classical in
/-- Degree as a sum of indicators. -/
noncomputable def deg (G : SimpleGraph V) (x : V) : ℕ := ∑ y, if G.Adj x y then 1 else 0

omit [DecidableEq V] in
open scoped Classical in
lemma sum_walks2 (G : SimpleGraph V) : ∑ v, walks2 G v = ∑ x, deg G x ^ 2 := by
  unfold walks2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ v, (∑ y, if G.Adj v x ∧ G.Adj x y then 1 else 0) =
      (if G.Adj v x then 1 else 0) * deg G x := by
    intro v
    unfold deg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj v x <;> by_cases h' : G.Adj x y <;> simp [h, h']
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : (∑ v, if G.Adj v x then 1 else 0) = deg G x := by
    unfold deg
    exact Finset.sum_congr rfl fun v _ => by simp [G.adj_comm]
  rw [h2, sq]

open scoped Classical in
/-- In a triangle-free graph, the neighbourhood colouring of `v` has exactly
`2 e(G) - 2 walks2 v` monochromatic ordered adjacent pairs. -/
lemma mono_nbhd (G : SimpleGraph V) (hG : G.CliqueFree 3) (v : V) :
    (∑ x, ∑ y, if G.Adj x y ∧ (if G.Adj v x then (0 : Fin 2) else 1) =
        (if G.Adj v y then (0 : Fin 2) else 1) then 1 else 0) + 2 * walks2 G v =
      2 * #G.edgeFinset := by
  rw [twice_card_edgeFinset G]
  have hsym : walks2 G v = ∑ x, ∑ y, if G.Adj v y ∧ G.Adj x y then 1 else 0 := by
    unfold walks2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [G.adj_comm y x]
  have hpt : ∀ x y, (if G.Adj x y ∧ (if G.Adj v x then (0 : Fin 2) else 1) =
        (if G.Adj v y then (0 : Fin 2) else 1) then 1 else 0) +
      (if G.Adj v x ∧ G.Adj x y then 1 else 0) + (if G.Adj v y ∧ G.Adj x y then 1 else 0) =
      (if G.Adj x y then 1 else 0) := by
    intro x y
    have htri : ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) := by
      rintro ⟨h1, h2, h3⟩
      exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
    by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y <;> by_cases h3 : G.Adj x y <;>
      simp_all
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ univ) =>
    Finset.sum_congr rfl fun y (_ : y ∈ univ) => hpt x y
  simp only [Finset.sum_add_distrib] at hsum
  have hw1 : walks2 G v = ∑ x, ∑ y, if G.Adj v x ∧ G.Adj x y then 1 else 0 := rfl
  omega

omit [DecidableEq V] in
open scoped Classical in
/-- Erdős–Faudree–Pach–Spencer: some neighbourhood colouring has at most
`2e - 2 walks2 v` monochromatic pairs, where `n · walks2 v ≥ Σ deg² ≥ (2e)² / n`. -/
theorem exists_nbhd_good (G : SimpleGraph V) [Nonempty V] :
    ∃ v, Fintype.card V * Fintype.card V * walks2 G v ≥ (2 * #G.edgeFinset) ^ 2 := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image univ (walks2 G) univ_nonempty
  refine ⟨v, ?_⟩
  have hdeg : 2 * #G.edgeFinset = ∑ x, deg G x := twice_card_edgeFinset G
  have hcs : (∑ x, deg G x) ^ 2 ≤ Fintype.card V * ∑ x, deg G x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := deg G)
    simpa using this
  have hmax : ∑ x, deg G x ^ 2 ≤ Fintype.card V * walks2 G v := by
    rw [← sum_walks2]
    have := Finset.sum_le_card_nsmul univ (walks2 G) (walks2 G v) fun x _ => hv x (mem_univ x)
    simpa using this
  rw [hdeg]
  calc (∑ x, deg G x) ^ 2 ≤ Fintype.card V * ∑ x, deg G x ^ 2 := hcs
    _ ≤ Fintype.card V * (Fintype.card V * walks2 G v) := Nat.mul_le_mul_left _ hmax
    _ = _ := by ring

private lemma walks_le_of_max_degree (G : SimpleGraph (Fin 25))
    (h : ∀ x, deg G x ≤ 10) (v : Fin 25) : walks2 G v ≤ 10 * deg G v := by
  unfold walks2 deg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hv : G.Adj v x
  · simpa [hv, deg] using h x
  · simp [hv]

private lemma good_at_123 (G : SimpleGraph (Fin 25)) (hm : G.edgeFinset.card = 123) :
    ∃ v, 98 ≤ walks2 G v := by
  by_contra! bad
  have bad' (v : Fin 25) : walks2 G v ≤ 97 := by have := bad v; omega
  have sd : ∑ x, deg G x = 246 := by
    change (∑ x, ∑ y, if G.Adj x y then 1 else 0) = 246
    rw [← twice_card_edgeFinset, hm]
  have ss : ∑ x, deg G x ^ 2 ≤ 2425 := by
    rw [← sum_walks2]
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin 25))) (fun v _ => bad' v)
  let gap (x : Fin 25) := deg G x^2 + 90 - 19 * deg G x
  have base (d : ℕ) : 19*d ≤ d^2+90 := by
    rcases le_or_gt d 9 with hd | hd
    · have hi : (d : ℤ) ≤ 9 := by exact_mod_cast hd
      exact_mod_cast (show 19*(d:ℤ) ≤ (d:ℤ)^2+90 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 10-(d:ℤ) by omega)])
    · have hi : 10 ≤ (d : ℤ) := by omega
      exact_mod_cast (show 19*(d:ℤ) ≤ (d:ℤ)^2+90 by
        nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-9 by omega) (sub_nonneg.mpr hi)])
  have gap_eq (v : Fin 25) : gap v + 19*deg G v = deg G v^2+90 :=
    Nat.sub_add_cancel (base _)
  have hh : (∑ x, gap x) + 19*246 = (∑ x, deg G x ^ 2) + 2250 := by
    have t := Finset.sum_congr (s₁ := (univ : Finset (Fin 25))) rfl (fun v _ => gap_eq v)
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, sd] using t
  have small (x : Fin 25) : gap x ≤ 1 := by
    have := Finset.single_le_sum (f := gap) (fun i _ => Nat.zero_le (gap i)) (mem_univ x)
    omega
  have degrees (x : Fin 25) : deg G x = 9 ∨ deg G x = 10 := by
    have hv := gap_eq x
    have hs := small x
    by_contra! neither
    rcases le_or_gt (deg G x) 9 with h | h
    · have hd : (deg G x : ℤ) ≤ 8 := by omega
      have rel : (deg G x : ℤ)^2 + 90 ≤ 1 + 19*(deg G x : ℤ) := by
        exact_mod_cast (show deg G x^2 + 90 ≤ 1 + 19*deg G x by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 11-(deg G x : ℤ) by omega)]
    · have hd : 11 ≤ (deg G x : ℤ) := by omega
      have rel : (deg G x : ℤ)^2 + 90 ≤ 1 + 19*(deg G x : ℤ) := by
        exact_mod_cast (show deg G x^2 + 90 ≤ 1 + 19*deg G x by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (deg G x : ℤ)-8 by omega)]
  have hmax (x : Fin 25) : deg G x ≤ 10 := by rcases degrees x with h | h <;> omega
  have wbound (x : Fin 25) : walks2 G x ≤ 7 * deg G x + 27 := by
    have h := walks_le_of_max_degree G hmax x
    have hb := bad' x
    rcases degrees x with hx | hx <;> omega
  have htot := Finset.sum_le_sum (s := (univ : Finset (Fin 25))) (fun v _ => wbound v)
  rw [sum_walks2, Finset.sum_add_distrib, ← Finset.mul_sum, sd] at htot
  simp at htot
  omega

/-- The 25-edge target for every graph with at least 123 edges. -/
theorem at_least_123 (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3)
    (hm : 123 ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  have good : ∃ v, G.edgeFinset.card ≤ walks2 G v + 25 := by
    rcases eq_or_lt_of_le hm with he | hl
    · obtain ⟨v,hv⟩ := good_at_123 G he.symm
      exact ⟨v, by omega⟩
    · obtain ⟨v,hv⟩ := exists_nbhd_good G
      rw [Fintype.card_fin] at hv
      refine ⟨v, ?_⟩
      set m := G.edgeFinset.card
      set w := walks2 G v
      have bound : 4 * (m : ℤ)^2 ≤ 625 * (w : ℤ) := by
        exact_mod_cast (show 4 * m^2 ≤ 625*w by nlinarith [hv])
      have lower : 124 ≤ (m : ℤ) := by omega
      by_contra! h
      have upper : (w : ℤ) ≤ (m : ℤ) - 26 := by omega
      nlinarith [sq_nonneg ((m : ℤ) - 124)]
  obtain ⟨v, hv⟩ := good
  have hm' := mono_nbhd G hG v
  exact exists_bip_of_coloring G (fun x => if G.Adj v x then 0 else 1) 25 (by omega)

#print axioms at_least_123
end DenseCut
