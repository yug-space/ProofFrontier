import TierA.Erdos23Reduction

/-! Three cuts of a triangle-free graph that is three-colourable off a vertex.
They jointly leave each edge outside the vertex's star monochromatic once
and cut every edge of the star in all three cuts. -/
namespace Erdos23ThreeColour
open Finset SimpleGraph
open scoped Classical

private def paint {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 3) (x v : V) : Fin 3 → Bool :=
  if v = x then ![true, false, false]
  else if G.Adj x v then ![false, true, true]
  else if c v = 0 then ![false, false, false]
  else if c v = 1 then ![true, false, true]
  else ![true, true, false]

private theorem paint_edge {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (noTriangle : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False)
    (x : V) (c : V → Fin 3) (proper : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → c u ≠ c v)
    (u v : V) (adj : G.Adj u v) :
    (∑ i : Fin 3, if paint G c x u i = paint G c x v i then (1 : ℕ) else 0) =
      if u = x ∨ v = x then 0 else 1 := by
  by_cases hu : u = x
  · subst u
    simp [paint, adj, adj.ne.symm]
    intro i
    fin_cases i <;> decide
  by_cases hv : v = x
  · subst v
    simp [paint, adj.symm, adj.ne]
    intro i
    fin_cases i <;> decide
  have ne := proper u v hu hv adj
  by_cases hxu : G.Adj x u
  · have hxv : ¬ G.Adj x v := fun h => noTriangle x u v hxu h adj
    simp only [paint, hu, hv, hxu, hxv, if_true, if_false, or_self]
    generalize c v = b
    fin_cases b <;> decide
  by_cases hxv : G.Adj x v
  · simp only [paint, hu, hv, hxu, hxv, if_true, if_false, or_self]
    generalize c u = a
    fin_cases a <;> decide
  · simp only [paint, hu, hv, hxu, hxv, if_false, or_self]
    generalize c u = a at ne ⊢
    generalize c v = b at ne ⊢
    fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem cut_of_three_colour_off_vertex (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (x : Fin 25) (c : Fin 25 → Fin 3)
    (proper : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → c u ≠ c v)
    (bound : G.edgeFinset.card ≤ 77 + G.degree x) :
    Erdos23Maximal.Cut25 G := by
  let S (i : Fin 3) := univ.filter (fun v => paint G c x v i = true)
  let loss (i : Fin 3) := (G.edgeFinset.filter (Erdos23Maximal.sameSide (S i))).card
  have per (e : Sym2 (Fin 25)) (he : e ∈ G.edgeFinset) :
      (∑ i : Fin 3, if Erdos23Maximal.sameSide (S i) e then (1 : ℕ) else 0) =
        if e ∈ G.incidenceFinset x then 0 else 1 := by
    induction e using Sym2.ind with
    | h u v =>
      have adj : G.Adj u v := mem_edgeFinset.mp he
      have hi : s(u, v) ∈ G.incidenceFinset x ↔ u = x ∨ v = x := by
        rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
        simp [adj, eq_comm]
      simp only [hi]
      rw [← paint_edge G (fun a b d hab had hbd =>
        (G.isIndepSet_neighborSet_of_triangleFree ht a hab had) hbd.ne hbd) x c proper u v adj]
      apply sum_congr rfl
      intro i _
      rw [show Erdos23Maximal.sameSide (S i) s(u, v) ↔ (u ∈ S i ↔ v ∈ S i) from
        Erdos23Maximal.same_mk (S i) u v]
      cases hu : paint G c x u i <;> cases hv : paint G c x v i <;> simp [S, hu, hv]
  have total : (∑ i : Fin 3, loss i) + G.degree x = G.edgeFinset.card := by
    have htally : ∑ i : Fin 3, loss i = (G.edgeFinset \ G.incidenceFinset x).card := by
      have outside : G.edgeFinset \ G.incidenceFinset x =
          G.edgeFinset.filter (fun e => e ∉ G.incidenceFinset x) := by ext e; simp
      rw [outside]
      simp only [loss, card_filter]
      rw [sum_comm, sum_congr rfl per]
      exact sum_congr rfl (fun e _ => by by_cases he : e ∈ G.incidenceFinset x <;> simp [he])
    rw [htally, ← card_incidenceFinset_eq_degree]
    exact card_sdiff_add_card_eq_card (G.incidenceFinset_subset x)
  have small : ∃ i, loss i ≤ 25 := by
    by_contra! all
    have lower := sum_le_sum (s := univ) (fun i _ => show 26 ≤ loss i by have := all i; omega)
    simp at lower
    omega
  obtain ⟨i, hi⟩ := small
  obtain ⟨H, sub, bip, eq⟩ := Erdos23Maximal.cut_graph Erdos23Maximal.sameSide
    Erdos23Maximal.same_mk G (S i)
  exact ⟨H, sub, bip, eq.trans_le hi⟩

theorem cut_of_degree (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (colourable : G.Colorable 3) (x : Fin 25) (bound : G.edgeFinset.card ≤ 77 + G.degree x) :
    Erdos23Maximal.Cut25 G := by
  obtain ⟨colouring⟩ := colourable
  exact cut_of_three_colour_off_vertex G ht x colouring (fun _ _ _ _ h => colouring.valid h) bound

theorem cut_at_most_84 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (colourable : G.Colorable 3) (bound : G.edgeFinset.card ≤ 84) : Erdos23Maximal.Cut25 G := by
  obtain ⟨x, _, hx⟩ := exists_max_image (univ : Finset (Fin 25)) (fun v => G.degree v) ⟨0, mem_univ 0⟩
  apply cut_of_degree G ht colourable x
  have degreeSum := sum_le_sum (s := univ) (fun v hv => hx v hv)
  simp only [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at degreeSum
  omega

#print axioms cut_of_three_colour_off_vertex
#print axioms cut_of_degree
#print axioms cut_at_most_84
end Erdos23ThreeColour
