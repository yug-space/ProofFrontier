import Mathlib
import TierA.Erdos23Search.Extensions

/-! # Bipartite subgraphs of the certified two-vertex extensions

The graph6 indices are the labels of the induced 23-vertex graph under the
given equivalence. The two labels on the right denote the added vertices.
-/

namespace Erdos23Extensions
open SimpleGraph
open scoped Classical

private abbrev Labels := Fin 23 ⊕ Fin 2
private abbrev Labeling := Labels ≃ Fin 25

private def pack (f : Fin 23 → Bool) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

private theorem pack_bit (f : Fin 23 → Bool) (i : Fin 23) :
    (pack f).getLsbD i = f i := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.getD_some]

private noncomputable def neighborhood (G : SimpleGraph (Fin 25)) (e : Labeling)
    (r : Fin 2) : Mask := pack (fun i => decide (G.Adj (e (.inr r)) (e (.inl i))))

private theorem neighborhood_bit (G : SimpleGraph (Fin 25)) (e : Labeling)
    (r : Fin 2) (i : Fin 23) :
    (neighborhood G e r).getLsbD i = true ↔ G.Adj (e (.inr r)) (e (.inl i)) := by
  rw [neighborhood, pack_bit, decide_eq_true_eq]

private theorem legal_neighborhood (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3)
    (e : Labeling) (k : Fin 6)
    (core : ∀ i j : Fin 23, G.Adj (e (.inl i)) (e (.inl j)) ↔ adjacency k i j = true)
    (r : Fin 2) : independent k (neighborhood G e r) := by
  intro i j hi hj
  rcases h : adjacency k i j with _ | _
  · rfl
  · exact False.elim (hG {e (.inr r), e (.inl i), e (.inl j)}
      (is3Clique_triple_iff.mpr ⟨(neighborhood_bit G e r i).mp hi,
        (neighborhood_bit G e r j).mp hj, (core i j).mpr h⟩))

private def oldPairs : List (Nat × Nat) :=
  (List.range 23).flatMap fun j => (List.range j).map fun i => (i,j)

private def oldBad (k : Fin 6) (c : Mask) (e : Labeling) : List (Sym2 (Fin 25)) :=
  ((oldPairs.filter fun (i,j) =>
    (rowMask k i).getLsbD j && (c.getLsbD i == c.getLsbD j))).map fun (i,j) =>
      s(e (.inl (Fin.ofNat 23 i)), e (.inl (Fin.ofNat 23 j)))

private def spokeBad (e : Labeling) (r : Fin 2) (a c : Mask) (u : Bool) :
    List (Sym2 (Fin 25)) :=
  ((List.range 23).filter fun i => a.getLsbD i && (c.getLsbD i == u)).map fun i =>
    s(e (.inl (Fin.ofNat 23 i)), e (.inr r))

private def bad (e : Labeling) (k : Fin 6) (a b : Mask) (link : Bool)
    (c : Mask) (u v : Bool) : List (Sym2 (Fin 25)) :=
  oldBad k c e ++ spokeBad e 0 a c u ++ spokeBad e 1 b c v ++
    (if link && (u == v) then [s(e (.inr 0), e (.inr 1))] else [])

private theorem bad_length (e : Labeling) (k : Fin 6) (a b : Mask) (link : Bool)
    (c : Mask) (u v : Bool) :
    (bad e k a b link c u v).length = cutCost k a b link c u v := by
  simp only [bad, List.length_append, oldBad, spokeBad, List.length_map, cutCost,
    coreCost, incidentCost, oldPairs, List.countP_eq_length_filter]
  split <;> rfl

private theorem oldBad_mem (e : Labeling) (k : Fin 6) (c : Mask) (i j : Fin 23)
    (hlt : i < j) (ha : adjacency k i j = true) (hc : c.getLsbD i = c.getLsbD j) :
    s(e (.inl i), e (.inl j)) ∈ oldBad k c e := by
  apply List.mem_map.mpr
  refine ⟨(i.val,j.val), List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt,
      List.mem_map.mpr ⟨i.val,List.mem_range.mpr hlt,rfl⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨(rowMask_matches_graph6 k i j).trans ha, beq_iff_eq.mpr hc⟩
  · simp

private theorem spokeBad_mem (e : Labeling) (r : Fin 2) (a c : Mask) (u : Bool) (i : Fin 23)
    (ha : a.getLsbD i = true) (hc : c.getLsbD i = u) :
    s(e (.inl i), e (.inr r)) ∈ spokeBad e r a c u := by
  apply List.mem_map.mpr
  refine ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, ?_⟩, ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨ha, beq_iff_eq.mpr hc⟩
  · simp

private def colorsOnLabels (c : Mask) (u v : Bool) : Labels → Bool
  | .inl i => c.getLsbD i
  | .inr r => if r = 0 then u else v

private theorem covered (G : SimpleGraph (Fin 25)) (e : Labeling) (k : Fin 6)
    (core : ∀ i j : Fin 23, G.Adj (e (.inl i)) (e (.inl j)) ↔ adjacency k i j = true)
    (c : Mask) (u v : Bool) (x y : Labels)
    (h : G.Adj (e x) (e y)) (hc : colorsOnLabels c u v x = colorsOnLabels c u v y) :
    s(e x, e y) ∈ bad e k (neighborhood G e 0) (neighborhood G e 1)
      (decide (G.Adj (e (.inr 0)) (e (.inr 1)))) c u v := by
  simp only [bad, List.mem_append]
  have spoke (i : Fin 23) (r : Fin 2) (adj : G.Adj (e (.inl i)) (e (.inr r)))
      (same : c.getLsbD i = (if r = 0 then u else v)) :
      s(e (.inl i), e (.inr r)) ∈ spokeBad e 0 (neighborhood G e 0) c u ∨
      s(e (.inl i), e (.inr r)) ∈ spokeBad e 1 (neighborhood G e 1) c v := by
    fin_cases r
    · exact Or.inl (spokeBad_mem _ _ _ _ _ _ ((neighborhood_bit G e 0 i).mpr adj.symm)
        (by simpa using same))
    · exact Or.inr (spokeBad_mem _ _ _ _ _ _ ((neighborhood_bit G e 1 i).mpr adj.symm)
        (by simpa using same))
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      left; left; left
      rcases lt_trichotomy i j with hij | hij | hij
      · exact oldBad_mem e k c i j hij ((core i j).mp h) hc
      · subst j; exact False.elim (G.loopless.irrefl _ h)
      · rw [Sym2.eq_swap]
        exact oldBad_mem e k c j i hij ((core j i).mp h.symm) hc.symm
    | inr r =>
      rcases spoke i r h hc with ha | hb
      · exact Or.inl (Or.inl (Or.inr ha))
      · exact Or.inl (Or.inr hb)
  | inr r =>
    cases y with
    | inl i =>
      rw [Sym2.eq_swap]
      rcases spoke i r h.symm hc.symm with ha | hb
      · exact Or.inl (Or.inl (Or.inr ha))
      · exact Or.inl (Or.inr hb)
    | inr t =>
      right
      fin_cases r <;> fin_cases t
      · exact False.elim (G.loopless.irrefl _ h)
      · have eq : u = v := by simpa [colorsOnLabels] using hc
        simpa [eq] using h
      · have eq : v = u := by simpa [colorsOnLabels] using hc
        simpa [eq,Sym2.eq_swap] using h.symm
      · exact False.elim (G.loopless.irrefl _ h)

/-- Every triangle-free graph on 25 vertices containing an induced copy of one
of McKay's six 23-vertex extremal graphs can be made bipartite by deleting at
most 25 edges. -/
theorem exists_bipartite_of_induced_core (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3)
    (e : (Fin 23 ⊕ Fin 2) ≃ Fin 25) (k : Fin 6)
    (core : ∀ i j : Fin 23, G.Adj (e (.inl i)) (e (.inl j)) ↔ adjacency k i j = true) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  classical
  let a := neighborhood G e 0
  let b := neighborhood G e 1
  let link := decide (G.Adj (e (.inr 0)) (e (.inr 1)))
  obtain ⟨c, _, u, v, budget⟩ := two_vertex_extensions k a b link
    (legal_neighborhood G hG e k core 0) (legal_neighborhood G hG e k core 1)
  let col (x : Fin 25) := colorsOnLabels c u v (e.symm x)
  let H : SimpleGraph (Fin 25) := {
    Adj x y := G.Adj x y ∧ col x ≠ col y
    symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hadj (x y : Fin 25) : H.Adj x y ↔ G.Adj x y ∧ col x ≠ col y := Iff.rfl
  refine ⟨H, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk (fun x => finTwoEquiv.symm (col x))
    (fun h eq => ((hadj _ _).mp h).2 (finTwoEquiv.symm.injective eq))⟩, ?_⟩
  let deleted := bad e k a b link c u v
  have sub : G.edgeFinset \ H.edgeFinset ⊆ deleted.toFinset := by
    intro edge he
    induction edge using Sym2.ind with
    | _ x y =>
      obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp he
      have adj := SimpleGraph.mem_edgeFinset.mp hg
      have eq : col x = col y := by
        by_contra ne
        exact hn (SimpleGraph.mem_edgeFinset.mpr (show H.Adj x y from ⟨adj, ne⟩))
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      apply List.mem_toFinset.mpr
      exact covered G e k core c u v i j adj (by simpa [col] using eq)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans
    ((bad_length e k a b link c u v).le.trans budget))

#print axioms exists_bipartite_of_induced_core
end Erdos23Extensions
