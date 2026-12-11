import Mathlib
import TierA.BalancedCutMixture

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Steve Digital's two-vertex reduction in lefttosolve2/open-math-agents
at 1a38f0b12693b90ee0d2599366dcb44cde998810. See SmallPlanes/LICENSE.
The sparse hypothesis here takes account of the edges used to restore the deleted
vertices. The original reduction asks for a uniform 19-deletion cut.
-/

/-! # A two-vertex reduction for triangle-free graphs of order 25

Balogh, Clemen and Lidický's asymptotic high-density theorem applies to
balanced blow-ups with 25 equal fibers. Averaging a transversal pulls its
cut back to the original graph. Below 100 edges, discard a minimum-degree
vertex twice. Restoring the vertices in reverse costs at most six edges.
McKay's complete extremal catalogue on 23 vertices lists six graphs
requiring twenty deletions, with 100, 101, 102, 103, 104 and 105 edges.
The two inputs below are precisely the restrictions of these results needed here.
Sources: arXiv:2103.14179, Theorem 2(b); B. McKay, Extremal graphs for
bipartization of triangle-free graphs, minbip23_20x.g6. -/

namespace Erdos23Reduction
open Finset SimpleGraph Filter
open scoped Classical

-- The large-order theorem, restricted to balanced blow-ups. Both counts
-- use ordered pairs, so each undirected edge contributes twice.
def denseBlowupBound : Prop := ∀ᶠ r : ℕ in atTop, ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    3197*(25*r)*(25*r-1) ≤ 10000*r^2*(∑ i,∑ j,if G.Adj i j then 1 else 0) →
    ∃ c : Fin 25 → Fin r → Bool, 25*(∑ i,∑ j,∑ a,∑ b,
      if G.Adj i j ∧ c i a=c j b then (1:ℕ) else 0) ≤ 2*(25*r)^2

/-- The largest number of extra monochromatic edges that reinsertion can cost,
given the ordered edge count of the remaining 23-vertex graph. -/
def reinsertionBudget (orderedEdges : ℕ) : ℕ :=
  min 6 ((198 - orderedEdges) / 4)

/-- At m remaining edges, it suffices to cut the graph with at most
25 - min(6, floor((99-m)/2)) monochromatic edges. -/
def sparseCutBound : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    ∀ W : Finset (Fin 25), W.card = 23 →
    let m := ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j then (1 : ℕ) else 0
    m ≤ 198 → ∃ c : Fin 25 → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        2 * reinsertionBudget m ≤ 50

lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j = w j i) (diag : w x x=0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2*(∑ j ∈ W.erase x,w x j) := by
  let T := W.erase x
  have nx : x∉T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T,∑ j ∈ T,w i j)+2*∑ j ∈ T,w x j
  conv_lhs => rw [←eqW]
  simp only [sum_insert nx,diag,zero_add,sum_add_distrib]
  have swap : (∑ i ∈ T,w i x) = ∑ i ∈ T,w x i := sum_congr rfl (fun i _ => sym i x)
  omega

lemma choose_low {V : Type*} [DecidableEq V] (W : Finset V) (hW : W.Nonempty)
    (w : V → V → ℕ) (diag : ∀ x,w x x=0) :
    ∃ x ∈ W, W.card*(∑ j ∈ W.erase x,w x j) ≤ ∑ i ∈ W,∑ j ∈ W,w i j := by
  classical
  let d (i : V) := ∑ j ∈ W,w i j
  obtain ⟨x,hx,low⟩ := W.exists_min_image d hW
  refine ⟨x,hx,?_⟩
  have dr := sum_erase_add W (w x) hx
  rw [diag,add_zero] at dr
  rw [dr]
  change W.card*d x ≤ ∑ i ∈ W,d i
  simpa using sum_le_sum (s:=W) (f:=fun _ => d x) low

lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : V) := if f i=f j then w i j else 0
  have sy (i j : V) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : V) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega

lemma sum_two_fibers (r : ℕ) {x y : Fin 25} (xy : x≠y) (w : Fin r → Fin r → ℕ) :
    (∑ f : Fin 25 → Fin r, w (f x) (f y)) = r^23*(∑ a,∑ b,w a b) := by
  classical
  let A := {j : Fin 25 // j≠x}
  let v : A := ⟨y,Ne.symm xy⟩
  let B := {j : A // j≠v}
  let e : (Fin 25 → Fin r) ≃ Fin r × (Fin r × (B → Fin r)) :=
    (Equiv.funSplitAt x (Fin r)).trans ((Equiv.refl (Fin r)).prodCongr (Equiv.funSplitAt v (Fin r)))
  have ca : Fintype.card A = 24 := by simp [A]
  have cb : Fintype.card B = 23 := by simp [B,Fintype.card_subtype_compl,ca]
  calc
    _ = ∑ t : Fin r × (Fin r × (B → Fin r)), w t.1 t.2.1 := e.sum_comp (fun t => w t.1 t.2.1)
    _ = _ := by
      simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,cb,nsmul_eq_mul,mul_sum,Nat.cast_id]

lemma pull_back_cut {r : ℕ} (hr : 0<r) (G : SimpleGraph (Fin 25)) (c : Fin 25 → Fin r → Bool)
    (bound : (∑ i, ∑ j, ∑ a, ∑ b,
      if G.Adj i j ∧ c i a=c j b then 1 else 0) ≤ 50*r^2) :
    ∃ f : Fin 25 → Bool, (∑ i,∑ j, if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ) := by
  classical
  let a (f : Fin 25 → Fin r) i j : ℕ := if G.Adj i j ∧ c i (f i)=c j (f j) then 1 else 0
  have total : (∑ f, ∑ i, ∑ j, a f i j) ≤ ∑ _f : Fin 25 → Fin r, (50:ℕ) := by
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ j, ∑ f, a f i j := by apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = r^23*(∑ i,∑ j,∑ a,∑ b,if G.Adj i j ∧ c i a=c j b then (1:ℕ) else 0) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        rw [mul_sum]; apply sum_congr rfl; intro j _
        by_cases h : i=j
        · subst j; simp [a]
        · exact sum_two_fibers r h (fun u v => if G.Adj i j ∧ c i u=c j v then 1 else 0)
      _ ≤ r^23*(50*r^2) := Nat.mul_le_mul_left _ bound
      _ = _ := by simp; ring
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨f,_,h⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty) total
  exact ⟨fun i => c i (f i),h⟩

lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

lemma cut_subgraph (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool)
    (cut : (∑ i,∑ j, if G.Adj i j ∧ c i=c j then 1 else 0) ≤ (50:ℕ)) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  let H : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i≠c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun v h => h.2 rfl⟩ }
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  let e : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H,fun _ _ h => h.1,⟨SimpleGraph.Coloring.mk (fun i => e (c i))
    (fun h eq => h.2 (e.injective eq))⟩,?_⟩
  have diff : G.edgeFinset \ H.edgeFinset = M.edgeFinset := by
    apply Finset.ext
    intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      constructor
      · intro h
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp h
        have ge : G.Adj i j := SimpleGraph.mem_edgeFinset.mp hg
        have eq : c i=c j := by
          by_contra ne
          exact hn (SimpleGraph.mem_edgeFinset.mpr (show H.Adj i j from ⟨ge,ne⟩))
        exact SimpleGraph.mem_edgeFinset.mpr (show M.Adj i j from ⟨ge,eq⟩)
      · intro h
        have mh : M.Adj i j := SimpleGraph.mem_edgeFinset.mp h
        apply Finset.mem_sdiff.mpr
        exact ⟨SimpleGraph.mem_edgeFinset.mpr mh.1,fun hh =>
          (show H.Adj i j from SimpleGraph.mem_edgeFinset.mp hh).2 mh.2⟩
  have edges := edge_sum M
  have bound : 2*M.edgeFinset.card ≤ (50:ℕ) := by
    apply edges.symm.le.trans
    apply le_trans _ cut
    apply le_of_eq
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : G.Adj i j ∧ c i=c j
    · simp [h,show M.Adj i j from h]
    · simp [h,show ¬M.Adj i j from h]
  rw [diff]; omega

/-- The conclusion is the complete 25-vertex Erdős 23 target. -/
theorem from_dense_and_sparse : denseBlowupBound → sparseCutBound →
    ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → ∃ H : SimpleGraph (Fin 25),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  intro dense catalogue G triangleFree
  classical
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let cost (W : Finset (Fin 25)) := ∑ i ∈ W, ∑ j ∈ W,w i j
  let bad (W : Finset (Fin 25)) (c : Fin 25 → Bool) :=
    ∑ i ∈ W,∑ j ∈ W, if c i=c j then w i j else 0
  have sym (i j : Fin 25) : w i j = w j i := by simp only [w,G.adj_comm i j]
  have diag (i : Fin 25) : w i i=0 := by simp [w]
  have express (W : Finset (Fin 25)) (c : Fin 25 → Bool) :
      bad W c = ∑ i ∈ W,∑ j ∈ W,if G.Adj i j ∧ c i=c j then 1 else 0 := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : c i=c j <;> simp [h,w]
  by_cases many : 100 ≤ G.edgeFinset.card
  · obtain ⟨r,large,hr⟩ := (dense.and (eventually_ge_atTop 1)).exists
    have q : 200 ≤ ∑ i,∑ j,if G.Adj i j then 1 else (0:ℕ) := by rw [edge_sum]; omega
    have dens : 3197*(25*r)*(25*r-1) ≤ 10000*r^2*(∑ i,∑ j,if G.Adj i j then 1 else 0) := calc
      _ ≤ 3197*(25*r)*(25*r) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 10000*r^2*200 := by nlinarith [sq_nonneg (r:ℤ)]
      _ ≤ _ := Nat.mul_le_mul_left _ q
    obtain ⟨c,hc⟩ := large G triangleFree dens
    have size : 2*(25*r)^2=25*(50*r^2) := by ring
    rw [size] at hc
    obtain ⟨f,hf⟩ := pull_back_cut (by omega : 0<r) G c (Nat.le_of_mul_le_mul_left hc (by decide))
    exact cut_subgraph G f hf
  · let W : Finset (Fin 25) := univ
    have cw : W.card=25 := by simp [W]
    have sparse : cost W ≤ 198 := by change (∑ i,∑ j, if G.Adj i j then 1 else 0) ≤ 198; rw [edge_sum]; omega
    obtain ⟨x,hx,dx⟩ := choose_low W (card_pos.mp (by omega)) w diag
    let T := W.erase x
    let d := ∑ j ∈ T,w x j
    have ct : T.card=24 := by dsimp [T]; rw [card_erase_of_mem hx,cw]
    change W.card*d ≤ cost W at dx
    have ex : cost W=cost T+2*d := erase_total W hx w sym (diag x)
    obtain ⟨y,hy,dy⟩ := choose_low T (card_pos.mp (by omega)) w diag
    let U := T.erase y
    let e := ∑ j ∈ U,w y j
    have cu : U.card=23 := by dsimp [U]; rw [card_erase_of_mem hy,ct]
    change T.card*e ≤ cost T at dy
    have ey : cost T=cost U+2*e := erase_total T hy w sym (diag y)
    rw [cw] at dx
    rw [ct] at dy
    obtain ⟨c,base⟩ := catalogue G triangleFree U cu (show cost U ≤ 198 by omega)
    change (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ c i=c j then 1 else 0) +
      2 * reinsertionBudget (cost U) ≤ 50 at base
    rw [←express] at base
    obtain ⟨f,hf⟩ := extend_color T hy w sym diag c
    change bad T f ≤ bad U c + 2*(e/2) at hf
    obtain ⟨g,hg⟩ := extend_color W hx w sym diag f
    change bad W g ≤ bad T f + 2*(d/2) at hg
    have dg : d ≤ 7 := by omega
    have allowance : 2*(e/2) + 2*(d/2) ≤ 12 := by
      by_cases lo : d≤3 <;> omega
    apply cut_subgraph G g
    change (∑ i ∈ W,∑ j ∈ W,if G.Adj i j ∧ g i=g j then 1 else 0) ≤ 50
    rw [←express]
    unfold reinsertionBudget at base
    have edge_budget : 2*(e/2) + 2*(d/2) ≤ 2*((198-cost U)/4) := by omega
    rcases le_total 6 ((198-cost U)/4) with h | h
    · rw [min_eq_left h] at base
      omega
    · rw [min_eq_right h] at base
      omega

end Erdos23Reduction

#print axioms Erdos23Reduction.from_dense_and_sparse

/-! The following near-five-cycle case combines the attributed reduction
https://github.com/lefttosolve2/open-math-agents/blob/303f5e4e3e0c2fdf8dba9369ab85e80fbadbb9a6/reductions/Erdos23.erdos_23.variants.n5.R3.lean
and @STARDUSTLC666's finite box certificate
https://github.com/lefttosolve2/open-math-agents/pull/154243
(revision 9d93b8be70647a1d1659e9d5409da3bfadff65b2), both Apache-2.0.
The standalone theorem names the case with an explicit homomorphism. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23FiveCycle

def H1 : Prop := ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 24 → t ≤ a →
  ∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 25+t i*t (i+1)

lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j = w j i) (diag : w x x=0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2*(∑ j ∈ W.erase x,w x j) := by
  let T := W.erase x
  have nx : x∉T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T,∑ j ∈ T,w i j)+2*∑ j ∈ T,w x j
  conv_lhs => rw [←eqW]
  simp only [sum_insert nx,diag,zero_add,sum_add_distrib]
  have swap : (∑ i ∈ T,w i x) = ∑ i ∈ T,w x i := sum_congr rfl (fun i _ => sym i x)
  omega

lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

lemma cut_subgraph (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool)
    (cut : (∑ i,∑ j, if G.Adj i j ∧ c i=c j then 1 else 0) ≤ (50:ℕ)) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  let H : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i≠c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun v h => h.2 rfl⟩ }
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  let e : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H,fun _ _ h => h.1,⟨SimpleGraph.Coloring.mk (fun i => e (c i))
    (fun h eq => h.2 (e.injective eq))⟩,?_⟩
  have diff : G.edgeFinset \ H.edgeFinset = M.edgeFinset := by
    apply Finset.ext
    intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      constructor
      · intro h
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp h
        have ge : G.Adj i j := SimpleGraph.mem_edgeFinset.mp hg
        have eq : c i=c j := by
          by_contra ne
          exact hn (SimpleGraph.mem_edgeFinset.mpr (show H.Adj i j from ⟨ge,ne⟩))
        exact SimpleGraph.mem_edgeFinset.mpr (show M.Adj i j from ⟨ge,eq⟩)
      · intro h
        have mh : M.Adj i j := SimpleGraph.mem_edgeFinset.mp h
        apply Finset.mem_sdiff.mpr
        exact ⟨SimpleGraph.mem_edgeFinset.mpr mh.1,fun hh =>
          (show H.Adj i j from SimpleGraph.mem_edgeFinset.mp hh).2 mh.2⟩
  have edges := edge_sum M
  have bound : 2*M.edgeFinset.card ≤ (50:ℕ) := by
    apply edges.symm.le.trans
    apply le_trans _ cut
    apply le_of_eq
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : G.Adj i j ∧ c i=c j
    · simp [h,show M.Adj i j from h]
    · simp [h,show ¬M.Adj i j from h]
  rw [diff]; omega


lemma exceptional (cert : H1) (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x : Fin 25) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ) := by
  classical
  let W := univ.erase x
  let tag (i : Fin 5) (u : Fin 25) : ℕ := if g u=i then 1 else 0
  let nbr (i : Fin 5) (u : Fin 25) : ℕ := if G.Adj x u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (i : Fin 5) := ∑ u ∈ W, nbr i u
  have total : ∑ i, a i = 24 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W]
  have sub (i u) : nbr i u ≤ tag i u := by by_cases h : G.Adj x u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a t total (fun i => sum_le_sum fun u _ => sub i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 25) := paint i (g u)
  let cost (u v : Fin 25) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr i u*nbr (i+1) v + nbr (i+1) u*nbr i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj x u ∧ G.Adj x v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr j u*nbr k v = 0 := by
        by_cases e : G.Adj x u
        · simp [nbr,e, show ¬G.Adj x v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (mem_erase.mp hu).1 (mem_erase.mp hv).1 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 25 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound u hu v hv))
  simp only [sum_add_distrib,box] at core
  change _ + (t i*t (i+1)+t (i+1)*t i) ≤ a i*a (i+1)+a (i+1)*a i at core
  rw [Nat.mul_comm (t (i+1)), Nat.mul_comm (a (i+1))] at core
  let count (b : Bool) := ∑ u ∈ W, if G.Adj x u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct : count true = t i + t (i+1) + t (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf : count false = t (i+2)+t (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  obtain ⟨b,hb⟩ : ∃ b, count b = min (t i + t (i+1)+t (i+3)) (t (i+2)+t (i+4)) := by
    rw [←ct,←cf]
    rcases le_total (count true) (count false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  let f (u : Fin 25) := if u=x then b else col u
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have parts := erase_total univ (mem_univ x) w sy (by simp [w])
  have row : (∑ u ∈ W,w x u) = count b := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(mem_erase.mp hu).1]
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(mem_erase.mp hu).1,(mem_erase.mp hv).1]
  change (∑ u,∑ v,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w x u) at parts
  rw [keep,row,hb] at parts
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 50; omega⟩

end Erdos23FiveCycle

namespace FiveCycleBound

abbrev Row := Fin 5 → ℕ

def allThrough (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && allThrough p n

lemma get {p : ℕ → Bool} {n x : ℕ} (h : allThrough p n = true) (hx : x ≤ n) :
    p x = true := by
  induction n with
  | zero => simpa [allThrough, Nat.eq_zero_of_le_zero hx] using h
  | succ n ih =>
    obtain ⟨top, rest⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le hx with eq | lt
    · simpa [eq] using top
    · exact ih rest (by omega)

def edge (a lo hi : Row) (i j k m n : Fin 5) : Bool :=
  decide (a i * a j + min (hi i + hi j + hi m) (hi k + hi n) ≤ 25 + lo i * lo j)

def box (a lo hi : Row) : Bool :=
  edge a lo hi 0 1 2 3 4 || edge a lo hi 1 2 3 4 0 ||
  edge a lo hi 2 3 4 0 1 || edge a lo hi 3 4 0 1 2 || edge a lo hi 4 0 1 2 3

def Good (a t : Row) : Prop :=
  ∃ i, a i * a (i+1) + min (t i + t (i+1) + t (i+3)) (t (i+2) + t (i+4)) ≤
    25 + t i * t (i+1)

lemma edge_sound {a lo hi t : Row} {i j k m n : Fin 5}
    (h : edge a lo hi i j k m n = true) (lower : lo ≤ t) (upper : t ≤ hi) :
    a i * a j + min (t i + t j + t m) (t k + t n) ≤ 25 + t i * t j := by
  calc
    _ ≤ a i * a j + min (hi i + hi j + hi m) (hi k + hi n) := by gcongr <;> apply upper
    _ ≤ 25 + lo i * lo j := of_decide_eq_true h
    _ ≤ _ := by gcongr <;> apply lower

lemma box_sound {a lo hi t : Row} (h : box a lo hi = true) (lower : lo ≤ t)
    (upper : t ≤ hi) : Good a t := by
  simp only [box, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ⟨0, edge_sound h lower upper⟩
  · exact ⟨1, edge_sound h lower upper⟩
  · exact ⟨2, edge_sound h lower upper⟩
  · exact ⟨3, edge_sound h lower upper⟩
  · exact ⟨4, edge_sound h lower upper⟩

-- An edge passing on the whole box witnesses every point in it.
-- Otherwise fix the next coordinate and test each resulting smaller box.
def checkBox (a lo hi : Row) : List (Fin 5) → Bool
  | [] => box a lo hi
  | i :: rest => box a lo hi || allThrough (fun x =>
      checkBox a (Function.update lo i x) (Function.update hi i x) rest) (hi i)

lemma checkBox_sound {a t : Row} (indices : List (Fin 5)) {lo hi : Row}
    (h : checkBox a lo hi indices = true) (lower : lo ≤ t) (upper : t ≤ hi) :
    Good a t := by
  induction indices generalizing lo hi with
  | nil => exact box_sound h lower upper
  | cons i rest ih =>
    rcases Bool.or_eq_true_iff.mp h with hit | split
    · exact box_sound hit lower upper
    · apply ih (get split (upper i)) <;> intro j <;>
        by_cases e : j = i <;> simp [e, lower j, upper j]

-- Rotate a smallest class into position zero. Subtract its size from each
-- class, leaving four nonnegative entries whose sum is 24 - 5*m.
def slice (p : Row → Bool) (m : ℕ) : Bool :=
  let r := 24 - 5*m
  allThrough (fun b => allThrough (fun c => allThrough (fun d =>
    p ![m, m+b, m+c, m+d, m+(r-b-c-d)]) (r-b-c)) (r-b)) r

lemma slice_sound {p : Row → Bool} (a : Row) (total : ∑ i, a i = 24)
    (least : ∀ i, a 0 ≤ a i) (h : slice p (a 0) = true) : p a = true := by
  rw [Fin.sum_univ_five] at total
  have := least 1
  have := least 2
  have := least 3
  have := least 4
  let m := a 0
  let r := 24 - 5*m
  have hb := get h (show a 1 - m ≤ r by dsimp [r, m]; omega)
  have hc := get hb (show a 2 - m ≤ r - (a 1-m) by dsimp [r, m]; omega)
  have hd := get hc (show a 3 - m ≤ r - (a 1-m) - (a 2-m) by dsimp [r, m]; omega)
  change p ![m, m+(a 1-m), m+(a 2-m), m+(a 3-m),
    m+(r-(a 1-m)-(a 2-m)-(a 3-m))] = true at hd
  have last : m+(r-(a 1-m)-(a 2-m)-(a 3-m)) = a 4 := by dsimp [r, m]; omega
  rw [last, Nat.add_sub_of_le (least 1), Nat.add_sub_of_le (least 2),
    Nat.add_sub_of_le (least 3)] at hd
  convert hd using 2
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem certificate (m : ℕ) (positive : 1 ≤ m) (small : m ≤ 4) :
    slice (fun a => checkBox a (fun _ => 0) a [0, 1, 2, 3, 4]) m = true := by
  interval_cases m <;> decide +kernel

lemma least_good (a t : Row) (total : ∑ i, a i = 24) (upper : t ≤ a)
    (least : ∀ i, a 0 ≤ a i) : Good a t := by
  have sum := total
  rw [Fin.sum_univ_five] at sum
  by_cases zero : a 0 = 0
  · refine ⟨0, ?_⟩
    change a 0 * a 1 + min (t 0 + t 1 + t 3) (t 2 + t 4) ≤ 25 + t 0 * t 1
    rw [zero, zero_mul, zero_add]
    exact (min_le_right _ _).trans
      ((Nat.add_le_add (upper 2) (upper 4)).trans (by omega))
  · have small : a 0 ≤ 4 := by
      have := least 1; have := least 2; have := least 3; have := least 4; omega
    exact checkBox_sound _ (slice_sound a total least (certificate _ (by omega) small))
      (fun _ => Nat.zero_le _) upper

end FiveCycleBound

theorem Erdos23FiveCycle.interval_certificate : Erdos23FiveCycle.H1 := by
  intro a t total upper
  obtain ⟨r, _, least⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r+i)
  let u (i : Fin 5) := t (r+i)
  have rotated : ∑ i, b i = 24 :=
    (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans total
  have lb (i : Fin 5) : b 0 ≤ b i := by
    simpa [b] using least (r+i) (Finset.mem_univ _)
  obtain ⟨i, hi⟩ := FiveCycleBound.least_good b u rotated (fun j => upper (r+j)) lb
  exact ⟨r+i, by simpa [b, u, add_assoc] using hi⟩

namespace Erdos23FiveCycle

/-- The cut bound holds whenever deleting one vertex gives a homomorphism to C5. -/
theorem of_vertex_deletion_hom (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x : Fin 25) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → g u + 1 = g v ∨ g v + 1 = g u) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  obtain ⟨f, hf⟩ := exceptional interval_certificate G tri x g hom
  exact cut_subgraph G f hf

#print axioms of_vertex_deletion_hom
end Erdos23FiveCycle

/-! The degree-fourteen neighborhood cut is excerpted from @bmbernie's
submission at https://github.com/lefttosolve2/open-math-agents/pull/200016
(revision d8a810c13f933317c91b003f00f745829131e943, Apache-2.0).
Only the cut-extension lemma and this Mantel bound are used here. -/
namespace Erdos23Neighborhood
open Finset SimpleGraph
open scoped Classical

abbrev V := Fin 25
abbrev Col := V → Fin 2
noncomputable def w (G : SimpleGraph V) (i j : V) : ℕ := if G.Adj i j then 1 else 0
def total (a : V → V → ℕ) (U : Finset V) := ∑ i ∈ U, ∑ j ∈ U, a i j
noncomputable def mass (G : SimpleGraph V) := total (w G)
noncomputable def mono (G : SimpleGraph V) (c : Col) (i j : V) : ℕ :=
  if c i = c j then w G i j else 0
noncomputable def loss (G : SimpleGraph V) (c : Col) := total (mono G c)
theorem decompose (a : V → V → ℕ) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = 0) (U : Finset V) {x : V} (hx : x ∈ U) :
    total a U = total a (U.erase x) + 2 * (∑ j ∈ U.erase x, a x j) := by
  have h := Finset.insert_erase hx
  let B := U.erase x
  have hn : x ∉ B := Finset.notMem_erase x U
  change total a U = total a B + 2 * ∑ j ∈ B, a x j
  calc total a U = total a (insert x B) := congrArg (total a) h.symm
       _ = _ := by
         simp only [total, sum_insert hn, diag, zero_add, sum_add_distrib]
         conv_lhs => enter [2, 1, 2, i]; rw [sym i x]
         rw [two_mul]; ac_rfl

noncomputable def colorDegree (G : SimpleGraph V) (T : Finset V) (c : Col)
    (x : V) (b : Fin 2) : ℕ :=
  ∑ y ∈ T, if c y = b then w G x y else 0
theorem exists_loss_extend_independent (G : SimpleGraph V) (S T : Finset V)
    (disjoint : Disjoint S T) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (c : Col) :
    ∃ f : Col, (∀ y ∈ T, f y = c y) ∧
      loss G f (S ∪ T) =
        loss G c T + 2 * ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
  let chooseColor (x : V) : Fin 2 :=
    if colorDegree G T c x 0 ≤ colorDegree G T c x 1 then 0 else 1
  let f (x : V) : Fin 2 := if x ∈ S then chooseColor x else c x
  have agree (x : V) (hx : x ∈ T) : f x = c x := by
    have hnot : x ∉ S := fun hs => Finset.disjoint_left.1 disjoint hs hx
    simp [f, hnot]
  refine ⟨f, agree, ?_⟩
  have insideS : (∑ x ∈ S, ∑ y ∈ S, mono G f x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    simp [mono, w, independent x hx y hy]
  have insideT : (∑ x ∈ T, ∑ y ∈ T, mono G f x y) = loss G c T := by
    unfold loss total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [mono, mono, agree x hx, agree y hy]
  have cross : (∑ x ∈ S, ∑ y ∈ T, mono G f x y) =
      ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
    apply sum_congr rfl
    intro x hx
    have hcost : (∑ y ∈ T, mono G f x y) = colorDegree G T c x (chooseColor x) := by
      unfold colorDegree
      apply sum_congr rfl
      intro y hy
      rw [mono, agree y hy]
      have fx : f x = chooseColor x := if_pos hx
      simp only [fx, eq_comm (a := chooseColor x)]
    rw [hcost]
    by_cases h : colorDegree G T c x 0 ≤ colorDegree G T c x 1
    · simp [chooseColor, h]
    · simp [chooseColor, h, min_eq_right (le_of_not_ge h)]
  have crossSym : (∑ x ∈ T, ∑ y ∈ S, mono G f x y) =
      ∑ x ∈ S, ∑ y ∈ T, mono G f x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [mono, eq_comm (a := f x), w, G.adj_comm]
  simp only [loss, total]
  simp only [sum_union disjoint, sum_add_distrib, insideS, crossSym, insideT, zero_add]
  change _ = loss G c T + _
  rw [cross]
  omega


private theorem noTriangle (G : SimpleGraph V) (ht : G.CliqueFree 3) {v x y : V}
    (vx : G.Adj v x) (vy : G.Adj v y) : ¬ G.Adj x y := by
  intro xy
  exact ht {v, x, y} (is3Clique_triple_iff.mpr ⟨vx, vy, xy⟩)

/-- At degree at least 14, a neighborhood cut leaves at most ten nonisolated vertices
on its other side. Mantel's theorem bounds their edges by 25. -/
theorem cut_of_degree_ge_fourteen (G : SimpleGraph V) (ht : G.CliqueFree 3) (v : V)
    (hv : 14 ≤ G.degree v) : ∃ c, loss G c univ ≤ 50 := by
  classical
  let S := G.neighborFinset v
  let T : Finset V := univ \ S
  let W := T.erase v
  have vT : v ∈ T := by simp [T, S]
  have disjoint : Disjoint S T := Finset.disjoint_left.2 (fun _ hs ht => (mem_sdiff.1 ht).2 hs)
  have union : S ∪ T = univ := by
    ext x
    by_cases h : x ∈ S <;> simp [T, h]
  have hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
    fun x hx y hy => noTriangle G ht ((G.mem_neighborFinset v x).1 hx) ((G.mem_neighborFinset v y).1 hy)
  have hz : (∑ x ∈ W, w G v x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have ht : x ∈ T := mem_of_mem_erase hx
    have hn : ¬ G.Adj v x := fun ha => (mem_sdiff.1 ht).2 ((G.mem_neighborFinset v x).2 ha)
    simp [w, hn]
  have eqMass : mass G T = mass G W := by
    unfold mass
    rw [decompose (w G) (by intro i j; simp [w, G.adj_comm i j]) (by intro i; simp [w]) T vT]
    change total (w G) W + 2 * (∑ x ∈ W, w G v x) = _
    rw [hz]
    simp
  have cardW : W.card ≤ 10 := by
    change 14 ≤ S.card at hv
    rw [show W = T.erase v by rfl, card_erase_of_mem vT]
    change (univ \ S).card - 1 ≤ 10
    rw [card_sdiff_of_subset (subset_univ S)]
    simp only [card_univ, Fintype.card_fin, V]
    omega
  let J := G.induce (W : Set V)
  have hJ : J.CliqueFree 3 := by
    apply (G.cliqueFree_induce_iff (W : Set V) 3).2
    intro A _ hA
    exact ht A hA
  have hE := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hJ
  dsimp only at hE
  have hsize : Fintype.card ↥(↑W : Set V) = W.card := Fintype.card_coe W
  rw [hsize] at hE
  have hrem : (W.card % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  have hsq : W.card ^ 2 ≤ 100 := by
    simpa [pow_two] using Nat.mul_le_mul cardW cardW
  have hj : J.edgeFinset.card ≤ 25 := by
    dsimp at hE
    rw [hrem] at hE
    omega
  have massW : mass G W = 2 * J.edgeFinset.card := by
    rw [J.two_mul_card_edgeFinset, Finset.card_filter, Fintype.sum_prod_type]
    change (∑ x ∈ W, ∑ y ∈ W, w G x y) = ∑ x : W, ∑ y : W, w G x y
    have h (x : V) := sum_coe_sort W (w G x)
    simp_rw [h]
    exact (sum_coe_sort W (fun x : V => ∑ y ∈ W, w G x y)).symm
  obtain ⟨c, _, hc⟩ := exists_loss_extend_independent G S T disjoint hs (fun _ => 0)
  rw [union] at hc
  have hcut : loss G (fun _ => 0) T = mass G T := by
    have h : mono G (fun _ => 0) = w G := by
      funext x y
      simp [mono]
    simp only [loss, mass, h]
  rw [hcut, eqMass, massW] at hc
  simp [colorDegree] at hc
  exact ⟨c, by omega⟩



#print axioms cut_of_degree_ge_fourteen
end Erdos23Neighborhood

/-! The maximum-degree bound below is the constructive proof by @JLawTOAO in
https://github.com/lefttosolve2/open-math-agents/pull/201354 (commit
9fae6d957452e5a05e99421b05f4f979543b5911). The final declaration expands
the upstream H1 definition and places the proof in a local namespace. -/

/- Constructive high-degree case of the 25-vertex triangle-free cut problem.
   Credit: @JLawTOAO
   The degree-12 result is Split11.degreeTwelve25.
   The list and independent color extension are Split11.basic and Split11.paint.
   Earlier public work uses related cuts and weighted extensions at this order.
   See the accompanying comparison for attribution and scope. -/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Erdos23HighDegree.Split11

abbrev V := Fin 25

abbrev Graph := SimpleGraph V

abbrev Bag := Finset V

def S (G : Graph) (x : V) := G.neighborFinset x

def R (G : Graph) (x : V) := (univ.erase x) \ S G x

def row (G : Graph) (B : Bag) (s : V) := B.filter (G.Adj s)

def red (T : Bag) (v : V) : Bool := decide (v ∈ T)

def loss (J T : Bag) (b : Bool) : ℕ :=
  (if b = false then 1 else 0) + ∑ v ∈ J, if red T v = b then 1 else 0

def h (J T : Bag) := min (loss J T true) (loss J T false)

def choose (J T : Bag) := decide (loss J T true ≤ loss J T false)

def paint (G : Graph) (x : V) (T : Bag) (v : V) : Bool :=
  if v ∈ S G x then choose (row G (R G x) v) T else if v = x then false else red T v

def mono (G : Graph) (f : V → Bool) (u v : V) : ℕ :=
  if G.Adj u v ∧ f u = f v then 1 else 0

def inside (G : Graph) (B T : Bag) : ℕ :=
  ∑ u ∈ B, ∑ v ∈ B, if u < v then mono G (red T) u v else 0

def cost (G : Graph) (x : V) (T : Bag) :=
  inside G (R G x) T + ∑ s ∈ S G x, h (row G (R G x) s) T

def merit (G : Graph) (B J : Bag) := ∑ v ∈ B, h J (row G B v)

lemma inS (G : Graph) (x v : V) : v ∈ S G x ↔ G.Adj x v := by
  simp [S]

lemma inR (G : Graph) (x v : V) : v ∈ R G x ↔ v ≠ x ∧ v ∉ S G x := by
  simp [R]

lemma sep (G : Graph) (x : V) (f : V → ℕ) :
    ∑ v, f v = (∑ v ∈ R G x, f v) + (∑ v ∈ S G x, f v) + f x := by
  have hs : S G x ⊆ univ.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨((inS G x v).mp hv).ne.symm, mem_univ _⟩
  rw [R, sum_sdiff hs, sum_erase_add _ _ (mem_univ x)]

lemma noTriangle (G : Graph) (ht : G.CliqueFree 3) {s u v : V}
    (hu : G.Adj s u) (hv : G.Adj s v) : ¬ G.Adj u v := by
  intro he
  exact (SimpleGraph.isIndepSet_neighborSet_of_triangleFree G ht s) hu hv he.ne he

lemma isBest (J T : Bag) : loss J T (choose J T) = h J T := by
  by_cases H : loss J T true ≤ loss J T false
  · simp [choose, H, h]
  · simp [choose, H, h, min_eq_right (le_of_not_ge H)]

lemma monoSym (G : Graph) (f : V → Bool) (u v : V) :
    mono G f u v = mono G f v u := by
  unfold mono
  simp only [G.adj_comm u v, eq_comm (a := f u)]

lemma twice (B : Bag) (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    (hd : ∀ u, w u u = 0) :
    (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * ∑ u ∈ B, ∑ v ∈ B, if u < v then w u v else 0 := by
  let a := fun u v => if u < v then w u v else 0
  have H (u v : V) : w u v = a u v + a v u := by
    rcases lt_trichotomy u v with h | h | h
    · simp [a, h, not_lt_of_ge h.le]
    · subst v
      simp [a, hd]
    · simp [a, h, not_lt_of_ge h.le, hw u v]
  change _ = 2 * ∑ u ∈ B, ∑ v ∈ B, a u v
  have hh : (∑ u ∈ B, ∑ v ∈ B, a v u) = ∑ u ∈ B, ∑ v ∈ B, a u v :=
    Finset.sum_comm
  calc
    _ = ∑ u ∈ B, ∑ v ∈ B, (a u v + a v u) :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => H u v))
    _ = _ := by simp only [sum_add_distrib, hh, two_mul]

theorem exactCost (G : Graph) (x : V) (ht : G.CliqueFree 3) (T : Bag) :
    (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0)
      = 2 * cost G x T := by
  let A := S G x
  let B := R G x
  let f := paint G x T
  let w := mono G f
  have fx : f x = false := by simp [f, paint, inS]
  have fr (v : V) (hv : v ∈ B) : f v = red T v := by
    obtain ⟨h₁,h₂⟩ := (inR G x v).mp hv
    simp [f, paint, h₁, h₂]
  have fs (s : V) (hs : s ∈ A) : f s = choose (row G B s) T := by
    change s ∈ S G x at hs
    simp [f, paint, hs, B]
  have wx (v : V) (hv : v ∈ B) : w x v = 0 := by
    have hh : ¬ G.Adj x v := fun h => ((inR G x v).mp hv).2 ((inS G x v).mpr h)
    simp [w, mono, hh]
  have wa (s t : V) (hs : s ∈ A) (ht' : t ∈ A) : w s t = 0 := by
    have hn := noTriangle G ht ((inS G x s).mp hs) ((inS G x t).mp ht')
    simp [w, mono, hn]
  have wr : (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * inside G B T := by
    have hr : (∑ u ∈ B, ∑ v ∈ B, w u v) = ∑ u ∈ B, ∑ v ∈ B, mono G (red T) u v := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      simp only [w, mono, fr u hu, fr v hv]
    rw [hr]
    exact twice B _ (monoSym G _) (by intro u; simp [mono])
  have ws (s : V) (hs : s ∈ A) :
      w s x + (∑ v ∈ B, w s v) = h (row G B s) T := by
    rw [← isBest, ← fs s hs]
    have adj := ((inS G x s).mp hs).symm
    simp only [w, mono, fx, adj, true_and, loss, row, sum_filter]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [fr v hv]
    by_cases e : G.Adj s v <;> simp [e, eq_comm]
  have sym (u v : V) : w u v = w v u := monoSym G f u v
  have hm : (∑ u ∈ B, ∑ s ∈ A, w u s) = ∑ s ∈ A, ∑ u ∈ B, w s u := by
    rw [sum_comm]
    exact sum_congr rfl (fun s _ => sum_congr rfl (fun u _ => sym u s))
  have w1 : (∑ v ∈ B, w x v) = 0 := sum_eq_zero wx
  have w2 : (∑ v ∈ B, w v x) = 0 := sum_eq_zero (fun v hv => (sym v x).trans (wx v hv))
  have w3 : (∑ s ∈ A, ∑ t ∈ A, w s t) = 0 :=
    sum_eq_zero (fun s hs => sum_eq_zero (fun t ht' => wa s t hs ht'))
  have w4 : (∑ s ∈ A, w x s) = ∑ s ∈ A, w s x :=
    sum_congr rfl (fun s _ => sym x s)
  have w5 : w x x = 0 := by simp [w, mono]
  have w6 : (∑ s ∈ A, w s x) + (∑ s ∈ A, ∑ v ∈ B, w s v) =
      ∑ s ∈ A, h (row G B s) T := by
    rw [← sum_add_distrib]
    exact sum_congr rfl ws
  change (∑ u, ∑ v, w u v) = 2 * (inside G B T + ∑ s ∈ A, h (row G B s) T)
  have spl (q : V → ℕ) : (∑ u, q u) = (∑ u ∈ B, q u) + (∑ u ∈ A, q u) + q x :=
    sep G x q
  rw [spl]
  have inn (u : V) := spl (w u)
  simp only [inn, sum_add_distrib, w1, w2, w3, w4, w5, hm, wr]
  omega

def ind (G : Graph) (J : Bag) : Prop := ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v

def d (G : Graph) (B : Bag) (v : V) := (row G B v).card

def a (G : Graph) (u v : V) : ℕ := if G.Adj u v then 1 else 0

def vol (G : Graph) (B J : Bag) := ∑ v ∈ J, d G B v

def edges (G : Graph) (B : Bag) := inside G B ∅

lemma indRow (G : Graph) (ht : G.CliqueFree 3) (B : Bag) (s : V) : ind G (row G B s) :=
  fun _ hu _ hv => noTriangle G ht (mem_filter.mp hu).2 (mem_filter.mp hv).2

lemma rowSub (G : Graph) (B : Bag) (v : V) : row G B v ⊆ B := filter_subset _ _

lemma adeg (G : Graph) (B : Bag) (u : V) : (∑ v ∈ B, a G u v) = d G B u := by
  simp [a, d, row, ← sum_filter]

lemma aSym (G : Graph) (u v : V) : a G u v = a G v u := by
  simp only [a, G.adj_comm u v]

lemma sumdeg (G : Graph) (B : Bag) : vol G B B = 2 * edges G B := by
  have m (u v : V) : mono G (red ∅) u v = a G u v := by simp [mono, a, red]
  unfold vol edges inside
  simp only [← adeg, m]
  exact twice B _ (aSym G) (by intro v; simp [a])

lemma totaldeg (G : Graph) (x v : V) :
    G.degree v = d G (R G x) v + d G (S G x) v + a G v x := by
  have hh : row G univ v = G.neighborFinset v := by ext; simp [row]
  have H := sep G x (a G v)
  simp only [adeg] at H
  simpa only [d, hh, SimpleGraph.degree] using H

lemma independentCut (G : Graph) (B J : Bag) (sub : J ⊆ B) (hi : ind G J) :
    inside G B J + vol G B J = edges G B := by
  let t := fun u v => if u ∈ J then a G u v else 0
  have hh (u v : V) : a G u v = mono G (red J) u v + t u v + t v u := by
    by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
    · have hn := hi u hu v hv
      simp [mono, a, t, hn, G.adj_comm v u]
    all_goals simp [mono, a, red, hu, hv, t, G.adj_comm v u]
  have hv : (∑ u ∈ B, ∑ v ∈ B, t u v) = vol G B J := by
    have hu (u : V) : (∑ v ∈ B, t u v) = if u ∈ J then d G B u else 0 := by
      by_cases he : u ∈ J <;> simp [t, he, adeg]
    have hset : B.filter (fun u => u ∈ J) = J := by
      ext v
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    simp only [hu, ← sum_filter, hset, vol]
  have hw : (∑ u ∈ B, ∑ v ∈ B, t v u) = vol G B J := by rw [sum_comm, hv]
  have hr : (∑ u ∈ B, ∑ v ∈ B, mono G (red J) u v) = 2 * inside G B J :=
    twice B _ (monoSym G _) (by intro v; simp [mono])
  have H : (∑ u ∈ B, ∑ v ∈ B, a G u v) =
      ∑ u ∈ B, ∑ v ∈ B, (mono G (red J) u v + t u v + t v u) :=
    sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => hh u v))
  simp only [adeg, sum_add_distrib, hr, hv, hw] at H
  change vol G B B = _ at H
  rw [sumdeg] at H
  omega

lemma lossTrue (J T : Bag) : loss J T true = (J ∩ T).card := by
  simp [loss, red]

lemma lossFalse (J T : Bag) : loss J T false = 1 + (J \ T).card := by
  have he : J.filter (fun v => v ∉ T) = J \ T := by ext; simp
  have hh : (∑ v ∈ J, if v ∉ T then 1 else 0) = (J \ T).card := by
    rw [← sum_filter, he]
    simp
  simpa [loss, red] using hh

lemma hEq (J T : Bag) : h J T = min (J ∩ T).card (1 + (J \ T).card) := by
  rw [h, lossTrue, lossFalse]

lemma hle (J T : Bag) : h J T ≤ (J.card + 1) / 2 := by
  rw [hEq]
  have he := card_sdiff_add_card_inter J T
  omega

lemma hit (G : Graph) (B J : Bag) (sub : J ⊆ B) (v : V) :
    J ∩ row G B v = row G J v := by
  ext w
  simp only [mem_inter, row, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,sub h.1,h.2⟩⟩

lemma zeroHit (G : Graph) (B J : Bag) (hi : ind G J) (v : V) (hv : v ∈ J) :
    h J (row G B v) = 0 := by
  have hz : J ∩ row G B v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hi v hv u (mem_inter.mp hu).1 (mem_filter.mp (mem_inter.mp hu).2).2
  simp [hEq, hz]

lemma meritBound (G : Graph) (B J : Bag) (sub : J ⊆ B) (hi : ind G J) :
    merit G B J ≤ (B.card - J.card) * ((J.card + 1) / 2) := by
  have hs : (∑ v ∈ J, h J (row G B v)) = 0 := sum_eq_zero (zeroHit G B J hi)
  unfold merit
  rw [← sum_sdiff sub, hs, add_zero, ← card_sdiff_of_subset sub]
  calc
    _ ≤ ∑ _v ∈ B \ J, ((J.card + 1) / 2) := sum_le_sum (fun v _ => hle J _)
    _ = _ := by simp

lemma volSym (G : Graph) (B J : Bag) : vol G B J = vol G J B := by
  simp only [vol, ← adeg]
  rw [sum_comm]
  exact sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => aSym G v u))

lemma squareSum (G : Graph) (B : Bag) :
    (∑ v ∈ B, vol G B (row G B v)) = ∑ v ∈ B, d G B v * d G B v := by
  simp only [vol, row, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [G.adj_comm _ v, ← sum_filter]
  simp [d, row]

structure TinyBad (G : Graph) (x : V) (I : Bag) : Prop where
  zero : 26 ≤ cost G x ∅
  one : ∀ v ∈ R G x, 26 ≤ cost G x {v}
  near : ∀ v ∈ R G x, 26 ≤ cost G x (row G (R G x) v)
  atI : edges G (R G x) = 26 → 26 ≤ cost G x I

def pen (n : ℕ) := n*n+20-9*n

def variance (G : Graph) (B : Bag) := ∑ v ∈ B, pen (d G B v)

lemma penId (n : ℕ) : pen n + 9*n = n*n+20 := by
  have h : 9*n ≤ n*n+20 := by
    rcases (show n ≤ 4 ∨ 5 ≤ n by omega) with h | h <;> nlinarith
  unfold pen
  omega

lemma penLow (n : ℕ) : 8 ≤ pen n + 2*n := by
  have := penId n
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h <;> nlinarith

lemma scale {α : Type} [DecidableEq α] (b : Finset α) (c : ℕ) (f : α → ℕ) :
    (∑ v ∈ b, c * f v) = c * ∑ v ∈ b, f v := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert v b hv ih => rw [sum_insert hv, sum_insert hv, ih, Nat.mul_add]

lemma lowV (G : Graph) (B J : Bag) (sub : J ⊆ B) :
    8*J.card ≤ variance G B + 2*vol G B J := by
  have H : (∑ _v ∈ J, 8) ≤ ∑ v ∈ J, (pen (d G B v) + 2 * d G B v) :=
    sum_le_sum (fun v _ => penLow _)
  have hh : (∑ v ∈ J, pen (d G B v)) ≤ variance G B := sum_le_sum_of_subset sub
  simp only [sum_add_distrib, scale, sum_const, nsmul_eq_mul, Nat.cast_id] at H
  unfold vol
  omega

lemma atEmpty (G : Graph) (x : V) : cost G x ∅ = edges G (R G x) := by
  simp [cost, hEq, edges]

lemma atSingle (G : Graph) (x v : V) (hv : v ∈ R G x) :
    cost G x {v} + d G (R G x) v = edges G (R G x) + d G (S G x) v := by
  have he := independentCut G (R G x) {v} (by simpa) (by simp [ind])
  simp only [vol, sum_singleton] at he
  have hj (s : V) : h (row G (R G x) s) {v} = a G v s := by
    rw [hEq]
    by_cases hvs : G.Adj v s
    · have hin : v ∈ row G (R G x) s := mem_filter.mpr ⟨hv,hvs.symm⟩
      have hi : row G (R G x) s ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr hin)
      simp [hi,a,hvs]
    · have hout : v ∉ row G (R G x) s := fun h => hvs (mem_filter.mp h).2.symm
      have hi : row G (R G x) s ∩ {v} = ∅ := by ext u; simp; rintro h rfl; exact hout h
      simp [hi,a,hvs]
  simp only [cost,hj,adeg]
  omega

lemma failN (G : Graph) (x : V) (I : Bag) (ht : G.CliqueFree 3)
    (fail : TinyBad G x I) (v : V) (hv : v ∈ R G x) :
    26 + vol G (R G x) (row G (R G x) v) ≤
      edges G (R G x) + ∑ s ∈ S G x, h (row G (R G x) s) (row G (R G x) v) := by
  have hh := independentCut G (R G x) (row G (R G x) v) (rowSub ..) (indRow G ht _ _)
  have hc := fail.near v hv
  unfold cost at hc
  omega

def small (G : Graph) (B I : Bag) := (B \ I).filter (fun v => 2 * d G I v ≤ I.card)

def big (G : Graph) (B I : Bag) := (B \ I) \ small G B I

lemma smallSub (G : Graph) (B I : Bag) : small G B I ⊆ B \ I := filter_subset _ _

lemma pieces (G : Graph) (B I : Bag) (sub : I ⊆ B) (f : V → ℕ) :
    (∑ v ∈ big G B I, f v) + (∑ v ∈ small G B I, f v) + (∑ v ∈ I, f v) =
      ∑ v ∈ B, f v := by
  rw [big, sum_sdiff (smallSub G B I), sum_sdiff sub]

lemma inBig (G : Graph) (B I : Bag) (v : V) (hv : v ∈ big G B I) :
    v ∈ B \ I ∧ I.card < 2*d G I v := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
  exact ⟨h₁, by by_contra hh; exact h₂ (mem_filter.mpr ⟨h₁,by omega⟩)⟩

lemma across (G : Graph) (ht : G.CliqueFree 3) (J : Bag) {v w : V}
    (hadj : G.Adj v w) : d G J v + d G J w ≤ J.card := by
  have H : Disjoint (row G J v) (row G J w) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact noTriangle G ht (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hadj
  unfold d
  rw [← card_union_of_disjoint H]
  exact card_le_card (union_subset (rowSub ..) (rowSub ..))

lemma bigInd (G : Graph) (ht : G.CliqueFree 3) (B I : Bag) : ind G (big G B I) := by
  intro u hu v hv he
  have := across G ht I he
  have := (inBig G B I u hu).2
  have := (inBig G B I v hv).2
  omega

lemma selfZero (G : Graph) (J : Bag) (hi : ind G J) (v : V) (hv : v ∈ J) :
    d G J v = 0 := by
  rw [← adeg]
  exact sum_eq_zero (fun u hu => by simp [a, hi v hv u hu])

lemma volZero (G : Graph) (J : Bag) (hi : ind G J) : vol G J J = 0 :=
  sum_eq_zero (selfZero G J hi)

lemma scoreHit (G : Graph) (B I : Bag) (sub : I ⊆ B) (v : V) :
    h I (row G B v) = min (d G I v) (1 + I.card - d G I v) := by
  rw [hEq,hit G B I sub]
  have hh := card_sdiff_add_card_inter I (row G B v)
  rw [hit G B I sub] at hh
  unfold d
  omega

lemma vols (G : Graph) (B I X : Bag) (sub : I ⊆ B) :
    vol G X (big G B I) + vol G X (small G B I) + vol G X I = vol G X B :=
  pieces G B I sub (d G X)

lemma crossing (G : Graph) (B I : Bag) (ht : G.CliqueFree 3) (sub : I ⊆ B)
    (hi : ind G I) :
    edges G B ≤ vol G B (small G B I) + vol G I (big G B I) := by
  let L := small G B I
  let Y := big G B I
  have H (X : Bag) : vol G X Y + vol G X L + vol G X I = vol G B X :=
    (vols G B I X sub).trans (volSym ..)
  have a := H B
  have b := H I
  have c := H Y
  have d := H L
  rw [sumdeg] at a
  rw [volZero _ _ hi] at b
  rw [volZero _ _ (bigInd G ht B I), volSym G Y I, volSym G Y L] at c
  rw [volSym G L I] at d
  change edges G B ≤ vol G B L + vol G I Y
  omega

lemma levelSums (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    let L := small G B I
    let Y := big G B I
    merit G B I + vol G I Y = vol G I L + Y.card * (I.card + 1) ∧
      vol G I L ≤ L.card * (I.card / 2) ∧
      Y.card * (I.card / 2 + 1) ≤ vol G I Y := by
  let L := small G B I
  let Y := big G B I
  let f := fun v => h I (row G B v)
  have hi₀ : (∑ v ∈ I, f v) = 0 := sum_eq_zero (zeroHit G B I hi)
  have hl (v : V) (hv : v ∈ L) : 2 * d G I v ≤ I.card := (mem_filter.mp hv).2
  have hy (v : V) (hv : v ∈ Y) : I.card < 2*d G I v := (inBig G B I v hv).2
  have hf (v : V) : f v = min (d G I v) (1 + I.card - d G I v) := scoreHit G B I sub v
  have ha : (∑ v ∈ L, f v) = vol G I L := by
    apply sum_congr rfl
    intro v hv
    have := hl v hv
    rw [hf]
    omega
  have hb : (∑ v ∈ Y, f v) + vol G I Y = Y.card * (I.card+1) := by
    have hh : (∑ v ∈ Y, (f v + d G I v)) = ∑ _v ∈ Y, (I.card+1) := by
      apply sum_congr rfl
      intro v hv
      have := hy v hv
      have hd : d G I v ≤ I.card := card_le_card (rowSub ..)
      rw [hf]
      omega
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,vol, Nat.mul_add] using hh
  have htot : (∑ v ∈ Y, f v) + (∑ v ∈ L, f v) + (∑ v ∈ I, f v) = merit G B I :=
    pieces G B I sub f
  dsimp only
  constructor
  · change _ + vol G I Y = vol G I L + Y.card * _
    omega
  constructor
  · calc
      _ ≤ ∑ _v ∈ L, I.card / 2 := sum_le_sum (fun v hv => by have := hl v hv; omega)
      _ = _ := by simp [L]
  · have H : (∑ _v ∈ Y, (I.card / 2 + 1)) ≤ vol G I Y :=
      sum_le_sum (fun v hv => by have := hy v hv; omega)
    simpa [Y] using H

lemma onlyOutside (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    (∑ v ∈ B \ I, h I (row G B v)) = merit G B I := by
  have hm := sum_eq_zero (zeroHit G B I hi)
  unfold merit
  rw [← sum_sdiff sub,hm,add_zero]

lemma diffVol (G : Graph) (B I J : Bag) (sub : I ⊆ B) :
    vol G (B \ I) J + vol G I J = vol G B J := by
  rw [volSym G (B \ I) J, volSym G I J, volSym G B J]
  exact sum_sdiff sub

lemma outsideCap (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    merit G B I + vol G B I ≤ (B.card-I.card)*(1+I.card) := by
  have hs : vol G I (B \ I) = vol G B I := by
    have h := diffVol G B I I sub
    rw [volZero G I hi,volSym G (B \ I) I] at h
    exact h
  rw [← onlyOutside G B I sub hi,← hs,vol,← sum_add_distrib]
  calc
    _ ≤ ∑ _v ∈ B \ I, (1+I.card) := by
      apply sum_le_sum
      intro v _
      have cap : d G I v ≤ I.card := card_le_card (rowSub ..)
      rw [scoreHit G B I sub]
      omega
    _ = _ := by simp [card_sdiff_of_subset sub]

def basic (G : Graph) (B : Bag) : List Bag :=
  [∅] ++ B.toList.map (fun v => {v}) ++ B.toList.map (row G B)

lemma largeNumerals (n k : ℕ) (hn : n ≤ 11) (hk : k ≤ n) :
    (24-n)*((n-k)*((k+1)/2))+20*n < 468 := by
  have h : ∀ u v : Fin 12, v.val ≤ u.val →
      (24-u.val)*((u.val-v.val)*((v.val+1)/2))+20*u.val < 468 := by decide +kernel
  exact h ⟨n,by omega⟩ ⟨k,by omega⟩ hk

lemma twelveOptions (k f : ℕ) (hk : k ≤ 12) (lo : 19 ≤ f)
    (hi : f ≤ (12-k)*((k+1)/2)) : k=5 ∨ (k=7 ∧ f ≤ 20) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨
    k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 by omega) with
    h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> omega

lemma twelveBound (G : Graph) (B I : Bag) (hc : B.card=12) (ht : G.CliqueFree 3)
    (sub : I ⊆ B) (hi : ind G I) (he : 26 ≤ edges G B)
    (hd : ∀ v ∈ B, 2*d G B v+14 ≤ edges G B)
    (hm : 72+6*edges G B+variance G B ≤ 12*merit G B I) : False := by
  have hb := meritBound G B I sub hi
  rw [hc] at hb
  have hk := card_le_card sub
  rcases twelveOptions I.card (merit G B I) (by omega) (by omega) hb with k|⟨k,lim⟩
  swap
  · have hl := lowV G B I sub
    have hu := outsideCap G B I sub hi
    rw [hc,k] at hu
    omega
  let L := small G B I
  let Y := big G B I
  have sz : Y.card+L.card+I.card=12 := by simpa [Y,L,hc] using pieces G B I sub (fun _ => 1)
  have ht' : edges G B ≤ vol G B L + vol G I Y := crossing G B I ht sub hi
  have hcap : 2*vol G B L + L.card*14 ≤ L.card*edges G B := by
    have H := sum_le_sum (s := L) (fun v hv => hd v (sdiff_subset (smallSub G B I hv)))
    simpa only [vol,sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] using H
  have hs := levelSums G B I sub hi
  rw [k] at hs
  change merit G B I + vol G I Y = vol G I L + Y.card*6 ∧
    vol G I L ≤ L.card*2 ∧ Y.card*3 ≤ vol G I Y at hs
  have big : L.card=2 := by
    by_contra hn
    rcases (show L.card=0 ∨ L.card=1 by omega) with h|h <;> rw [h] at hcap <;> omega
  have hvol : vol G I Y + vol G I L = vol G B I := by
    have H := vols G B I I sub
    rw [volZero G I hi,volSym G I B, add_zero] at H
    exact H
  have lv := lowV G B I sub
  omega

lemma largeImpossible (G : Graph) (x : V) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x)
    (bad : ∀ T ∈ basic G (R G x), 26 ≤ cost G x T) : False := by
  let B := R G x
  let A := S G x
  have ha : A.card = G.degree x := rfl
  have hc : B.card + A.card = 24 := by
    have h := sep G x (fun _ => 1)
    simp at h
    unfold B A
    omega
  obtain ⟨i,hi,hp⟩ := exists_max_image A (fun s => merit G B (row G B s)) (card_pos.mp (by omega))
  let I := row G B i
  have sub : I ⊆ B := rowSub ..
  have indI : ind G I := indRow G ht B i
  have fail : TinyBad G x ∅ := by
    refine ⟨bad ∅ (by simp [basic]),?_,?_,fun _ => bad ∅ (by simp [basic])⟩
    · intro v hv; apply bad
      simp only [basic,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inr ⟨v,hv,rfl⟩)
    · intro v hv; apply bad
      simp only [basic,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inr ⟨v,hv,rfl⟩
  have he : 26 ≤ edges G B := by simpa only [atEmpty] using fail.zero
  let sq := ∑ v ∈ B, d G B v * d G B v
  have eq : variance G B + 18*edges G B = sq+20*B.card := by
    have h := sum_congr (s₁ := B) rfl (fun v _ => penId (d G B v))
    simp only [sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change variance G B + 9*vol G B B = sq+B.card*20 at h
    rw [sumdeg] at h
    omega
  have lower : B.card*26+sq ≤ B.card*edges G B + ∑ s ∈ A, merit G B (row G B s) := by
    have hh := sum_le_sum (failN G x ∅ ht fail)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,squareSum] at hh
    unfold merit
    rw [sum_comm]
    exact hh
  have upper : (∑ s ∈ A, merit G B (row G B s)) ≤ A.card*merit G B I := by
    simpa [I] using sum_le_sum hp
  by_cases h₁ : B.card=12
  · have h₂ : A.card=12 := by omega
    rw [h₁] at lower eq
    rw [h₂] at upper
    apply twelveBound G B I h₁ ht sub indI he _ (by omega)
    intro v hv
    have hh := fail.one v hv
    have h₃ : cost G x {v} + d G B v = edges G B + d G A v := atSingle G x v hv
    have h₄ : G.degree v = d G B v + d G A v + a G v x := totaldeg G x v
    have := mx v
    omega
  have num := largeNumerals B.card I.card (by omega) (card_le_card sub)
  have prod := Nat.mul_le_mul_left A.card (meritBound G B I sub indI)
  have hh : 24 - B.card = A.card := by omega
  rw [hh] at num
  have e₁ : 468+B.card*edges G B ≤ 18*edges G B + B.card*26 := by
    have h₂ : B.card ≤ 18 := by omega
    nlinarith only [h₂,he]
  omega

theorem highDegree25 (G : SimpleGraph (Fin 25)) (x : Fin 25) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x) :
    (basic G (R G x)).length ≤ 25 ∧ ∃ T ∈ basic G (R G x),
      (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0) ≤ (50:ℕ) := by
  constructor
  · have h := sep G x (fun _ => 1)
    have ha : (S G x).card = G.degree x := rfl
    simp [ha] at h
    simp [basic]
    omega
  by_contra hn
  apply largeImpossible G x ht hx mx
  intro T hT
  by_contra low
  apply hn
  refine ⟨T,hT,?_⟩
  rw [exactCost G x ht]
  omega

/-- For any maximum-degree root of degree exactly 12, one of the 25 basic
trials leaves at most 25 undirected monochromatic edges. Each such edge
contributes twice to the sum in the conclusion. -/
theorem degreeTwelve25 (G : SimpleGraph (Fin 25)) (x : Fin 25) (ht : G.CliqueFree 3)
    (hx : G.degree x = 12) (mx : ∀ v, G.degree v ≤ G.degree x) :
    (basic G (R G x)).length ≤ 25 ∧ ∃ T ∈ basic G (R G x),
      (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0) ≤ (50:ℕ) :=
  highDegree25 G x ht (by omega) mx

end Erdos23HighDegree.Split11

end

theorem Erdos23HighDegree.cut_of_max_degree_ge_twelve :
  ∀ (G : SimpleGraph (Fin 25)) (x : Fin 25), G.CliqueFree 3 →
    12 ≤ G.degree x → (∀ v, G.degree v ≤ G.degree x) →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
  intro G x triangleFree rootDegree maximal
  obtain ⟨_, T, _, good⟩ := Erdos23HighDegree.Split11.highDegree25 G x triangleFree rootDegree maximal
  exact ⟨Erdos23HighDegree.Split11.paint G x T, good⟩

#print axioms Erdos23HighDegree.cut_of_max_degree_ge_twelve

/-! Two more cases of the 25-vertex cut bound were contributed by @shimakaze-maker
in https://github.com/lefttosolve2/open-math-agents/pull/212847 at
082276d6b3fdd3f02aa51c608031dbf88add2c03. The excerpt retains the degree
and cut estimates used by the dense case and the independent-set case. -/
namespace Erdos23LowDegree
open Finset BigOperators
namespace E23Sparse
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
lemma degree_as_sum (u : V) :
    (∑ v, if G.Adj u v then (1 : ℕ) else 0) = G.degree u := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext v
  simp
end E23Sparse

open Finset BigOperators
namespace E23DenseGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma row (u : V) : (∑ v, (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) u v) = G.degree u := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext v
  simp

lemma rowswap (u v : V) : (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) u v = (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) v u := by
  simp only [G.adj_comm u v]

theorem totals :
    (∑ x, ∑ u, (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) x u * G.degree u) = ∑ u, G.degree u * G.degree u := by
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [←sum_mul, ←row G u]
  congr 1
  exact sum_congr rfl (fun x _ => rowswap G x u)


theorem chord_le (d : ℕ) : 19*d ≤ d*d + 90 := by
  by_cases h : d ≤ 9
  · have he : (d:ℤ) ≤ 9 := by omega
    have hp := Int.mul_nonneg (show 0 ≤ 9-(d:ℤ) by omega) (show 0 ≤ 10-(d:ℤ) by omega)
    exact_mod_cast (show 19*(d:ℤ) ≤ (d:ℤ)*(d:ℤ)+90 by nlinarith)
  · have hp := Int.mul_nonneg (show 0 ≤ (d:ℤ)-9 by omega) (show 0 ≤ (d:ℤ)-10 by omega)
    exact_mod_cast (show 19*(d:ℤ) ≤ (d:ℤ)*(d:ℤ)+90 by nlinarith)

end E23DenseGraph

open Finset BigOperators
namespace E23Extension
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]



lemma add_bad (s : Finset V) (f : V → Bool) (x : V) (b : Bool) (hx : x ∉ s) :
    (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (insert x s) (Function.update f x b) = (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) s f + 2 * (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x b := by
  let g := Function.update f x b
  have hf (u : V) (hu : u ∈ s) : g u = f u := Function.update_of_ne (by rintro rfl; exact hx hu) _ _
  have hgx : g x = b := Function.update_self _ _ _
  change (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (insert x s) g = _
  dsimp only
  rw [sum_insert hx]
  have hline (u : V) (hu : u ∈ s) :
      (∑ v ∈ insert x s, if G.Adj u v ∧ g u = g v then 1 else 0) =
      (if G.Adj x u ∧ f u = b then (1:ℕ) else 0) +
      (∑ v ∈ s, if G.Adj u v ∧ f u = f v then 1 else 0) := by
    rw [sum_insert hx, hf u hu, hgx]
    simp only [G.adj_comm u x]
    congr 1
    exact sum_congr rfl (fun v hv => by rw [hf v hv])
  rw [sum_congr rfl hline, sum_add_distrib, sum_insert hx, hgx]
  simp only [show ¬ G.Adj x x from fun hh => hh.ne rfl, false_and, if_false, zero_add]
  have hcol : (∑ v ∈ s, if G.Adj x v ∧ b = g v then (1:ℕ) else 0) =
      ∑ v ∈ s, if G.Adj x v ∧ f v = b then 1 else 0 :=
    sum_congr rfl fun v hv => by simp only [hf v hv, eq_comm (a:=b)]
  rw [hcol]
  omega

lemma around_pair (s : Finset V) (f : V → Bool) (x : V) :
    (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x false + (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x true ≤ G.degree x := by
  rw [← sum_add_distrib]
  have step (v : V) : (if G.Adj x v ∧ f v = false then 1 else 0) +
      (if G.Adj x v ∧ f v = true then 1 else 0) = (if G.Adj x v then (1:ℕ) else 0) := by
    cases e : f v <;> by_cases h : G.Adj x v <;> simp [e,h]
  simp_rw [step]
  calc
    _ ≤ ∑ v : V, if G.Adj x v then (1:ℕ) else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = G.degree x := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ←G.card_neighborFinset_eq_degree]
      apply congrArg Finset.card
      ext v
      simp

theorem extend (s t : Finset V) (f : V → Bool) (dis : Disjoint s t)
    (k : ℕ) (hd : ∀ v ∈ t, G.degree v ≤ 2*k+1) :
    ∃ g : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (s ∪ t) g ≤ (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) s f + 2*k*t.card := by
  induction t using Finset.induction_on generalizing s f with
  | empty => exact ⟨f, by simp⟩
  | @insert x t hx ih =>
    have xs : x ∉ s := fun h => Finset.disjoint_left.mp dis h (mem_insert_self _ _)
    have xt : Disjoint (insert x s) t := by
      apply Finset.disjoint_left.mpr
      intro y hy ht
      rcases mem_insert.mp hy with rfl|hy
      · exact hx ht
      · exact Finset.disjoint_left.mp dis hy (mem_insert_of_mem ht)
    have hpair := around_pair G s f x
    have hbound := hd x (mem_insert_self _ _)
    obtain ⟨b, hb⟩ : ∃ b:Bool, (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x b ≤ k := by
      by_cases h : (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x false ≤ k
      · exact ⟨false,h⟩
      · exact ⟨true,by omega⟩
    obtain ⟨g,hg⟩ := ih (insert x s) (Function.update f x b) xt (fun v hv => hd v (mem_insert_of_mem hv))
    refine ⟨g,?_⟩
    rw [add_bad G s f x b xs] at hg
    rw [card_insert_of_notMem hx, Nat.mul_add, Nat.mul_one, union_insert, ←insert_union]
    omega
end E23Extension

namespace E23Extension
open Finset BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem goodCore (A B : Finset V) (dis : Disjoint A B)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (A∪B) (fun x => decide (x∈A)) = 0 := by
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  apply if_neg
  intro ⟨he,hh⟩
  by_cases ax : x ∈ A <;> by_cases ay : y ∈ A
  · exact ai x ax y ay he
  · simp [ax,ay] at hh
  · simp [ax,ay] at hh
  · exact bi x ((mem_union.mp hx).resolve_left ax) y ((mem_union.mp hy).resolve_left ay) he

theorem bipCore (A B : Finset V) (dis : Disjoint A B)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (k : ℕ) (bound : ∀ z ∉ A ∪ B, G.degree z ≤ 2*k+1) :
    ∃ g : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) univ g ≤ 2*k*(Fintype.card V - (A.card + B.card)) := by
  obtain ⟨g,h⟩ := extend G (A∪B) (A∪B)ᶜ (fun x => decide (x∈A)) disjoint_compl_right k
    (fun v hv => bound v (mem_compl.mp hv))
  rw [goodCore G A B dis ai bi,zero_add,Finset.card_compl,card_union_of_disjoint dis] at h
  have hall : (A∪B) ∪ (A∪B)ᶜ = univ := by ext x; simp only [mem_union, mem_compl, mem_univ, iff_true]; tauto
  rw [hall] at h
  exact ⟨g,h⟩

theorem adjacent_core (hV : Fintype.card V = 25)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False)
    (hd : ∀ v, G.degree v ≤ 11) (x y : V) (hxy : G.Adj x y) (hs : 20 ≤ G.degree x + G.degree y) :
    ∃ g : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) univ g ≤ 50 := by
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact ht z x y ((G.mem_neighborFinset _ _).mp ha).symm ((G.mem_neighborFinset _ _).mp hb).symm hxy
  have ind (z : V) : ∀ u ∈ G.neighborFinset z, ∀ v ∈ G.neighborFinset z, ¬G.Adj u v :=
    fun u hu v hv => ht z u v ((G.mem_neighborFinset _ _).mp hu) ((G.mem_neighborFinset _ _).mp hv)
  obtain ⟨g,hg⟩ := bipCore G A B dis (ind x) (ind y) 5 (fun z _ => hd z)
  simp only [A,B,G.card_neighborFinset_eq_degree,hV] at hg
  dsimp only at hg ⊢
  exact ⟨g,by omega⟩
end E23Extension
open Finset BigOperators E23DenseGraph E23Extension
namespace E23Sharp
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem high_core (hV : Fintype.card V = 25) (x : V) (hx : 10 ≤ G.degree x)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False)
    (small : ∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19)
    (hc : 19 ≤ (univ.filter (fun z => 10 ≤ G.degree z)).card + G.degree x) :
    ∃ f : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) univ f ≤ 50 := by
  let H := univ.filter (fun z => 10 ≤ G.degree z)
  have memH (z : V) : z ∈ H ↔ 10 ≤ G.degree z := by simp [H]
  have ih : ∀ a ∈ H, ∀ b ∈ H, ¬G.Adj a b := by
    intro a ha b hb he
    have := small a b he
    have := (memH a).mp ha
    have := (memH b).mp hb
    omega
  have dis : Disjoint H (G.neighborFinset x) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact ih x ((memH x).mpr hx) z hz ((G.mem_neighborFinset x z).mp hz')
  have ind : ∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬G.Adj u v :=
    fun u hu v hv => ht x u v ((G.mem_neighborFinset _ _).mp hu) ((G.mem_neighborFinset _ _).mp hv)
  have hd (z : V) (hz : z ∉ H ∪ G.neighborFinset x) : G.degree z ≤ 2*4+1 := by
    have hn : z ∉ H := fun h => hz (mem_union_left _ h)
    rw [memH] at hn
    omega
  obtain ⟨g,hg⟩ := bipCore G H (G.neighborFinset x) dis ih ind 4 hd
  change 19 ≤ H.card + G.degree x at hc
  rw [hV,G.card_neighborFinset_eq_degree] at hg
  exact ⟨g,by omega⟩

theorem large_H (hV : Fintype.card V = 25) (he : 117 ≤ G.edgeFinset.card)
    (hd : ∀ v, G.degree v ≤ 11)
    (small : ∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19) :
    ∃ x, 10 ≤ G.degree x ∧ 19 ≤ (univ.filter (fun z => 10 ≤ G.degree z)).card + G.degree x := by
  let H := univ.filter (fun z => 10 ≤ G.degree z)
  have cnt (p : V → Prop) [DecidablePred p] :
      (∑ v : V, if p v then (1:ℕ) else 0) = (univ.filter p).card := by
    rw [←sum_filter, sum_const,nsmul_eq_mul,mul_one]
    rfl
  by_cases high : ∃ x, G.degree x = 11
  · obtain ⟨x,hx⟩ := high
    refine ⟨x,by omega,?_⟩
    have hh (v : V) : G.degree v + (if G.Adj x v then 1 else 0) ≤
        9 + 2*(if 10 ≤ G.degree v then (1:ℕ) else 0) := by
      have hv := hd v
      by_cases e : G.Adj x v <;> by_cases h : 10 ≤ G.degree v <;> simp only [e,h,if_true,if_false] <;>
        first | (have := small x v e; omega) | omega
    have hs := sum_le_sum (s:=(univ : Finset V)) (fun v _ => hh v)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hV,nsmul_eq_mul,
      G.sum_degrees_eq_twice_card_edges] at hs
    change 2*G.edgeFinset.card + (∑ v, (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) x v) ≤ _ at hs
    rw [row G x, cnt] at hs
    omega
  · push_neg at high
    have hh (v : V) : G.degree v ≤ 9 + (if 10 ≤ G.degree v then (1:ℕ) else 0) := by
      have hv := hd v
      have hn := high v
      split <;> omega
    have hs := sum_le_sum (s:=(univ : Finset V)) (fun v _ => hh v)
    simp only [sum_add_distrib,sum_const,card_univ,hV,nsmul_eq_mul,
      G.sum_degrees_eq_twice_card_edges, cnt] at hs
    have hc : 9 ≤ H.card := by change 9 ≤ (univ.filter _).card; omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
    have hx' : 10 ≤ G.degree x := (mem_filter.mp hx).2
    refine ⟨x,hx',?_⟩
    change 19 ≤ H.card + _
    omega

theorem dense117 (hV : Fintype.card V = 25) (he : 117 ≤ G.edgeFinset.card)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False) (hd : ∀ v, G.degree v ≤ 11) :
    ∃ f : V → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then (1:ℕ) else 0) ≤ 50 := by
  by_cases sm : ∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19
  · obtain ⟨x,hx,hc⟩ := large_H G hV he hd sm
    exact high_core G hV x hx ht sm hc
  · push_neg at sm
    obtain ⟨x,y,hxy,hh⟩ := sm
    exact adjacent_core G hV ht hd x y hxy hh

end E23Sharp

open Finset BigOperators
open scoped Classical

namespace E23Indep
theorem sum_restrict {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) (g : V → ℕ) :
    (∑ u, if u ∈ T then g u else 0) = ∑ u : {u // u ∈ T}, g u := by
  calc
    _ = ∑ u ∈ (univ : Finset V).filter (fun u => u ∈ T), g u :=
      (Finset.sum_filter (fun u => u ∈ T) g).symm
    _ = ∑ u ∈ (univ : Finset V).subtype (fun u => u ∈ T), g u.1 :=
      (Finset.sum_subtype_eq_sum_filter (s := (univ : Finset V)) (p := fun u => u ∈ T) g).symm
    _ = _ := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp
theorem cut_of_independent15 (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25))
    (hS : 15 ≤ S.card) (hi : G.IsIndepSet (S : Set (Fin 25)))
    (ht : G.CliqueFree 3) :
    ∃ f : Fin 25 → Bool, (fun f : Fin 25 → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f ≤ 50 := by
  classical
  let T := Sᶜ
  let W := {x : Fin 25 // x ∈ T}
  let J : SimpleGraph W := G.induce (T : Set (Fin 25))
  have htJ : J.CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff (T : Set (Fin 25)) 3).mpr
      (fun s _ h => ht s h)
  have htcard : Fintype.card W ≤ 10 := by
    change Fintype.card {x : Fin 25 // x ∈ T} ≤ 10
    rw [Fintype.card_coe]
    change Sᶜ.card ≤ 10
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  have hJ := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) htJ
  dsimp only at hJ
  have hnum : (Fintype.card W ^ 2 - (Fintype.card W % 2) ^ 2) * (2-1) / (2*2) +
      (Fintype.card W % 2).choose 2 ≤ 25 := by
    generalize Fintype.card W = k at *
    interval_cases k <;> decide
  have hJsmall : J.edgeFinset.card ≤ 25 := hJ.trans hnum
  let f : Fin 25 → Bool := fun u => decide (u ∈ S)
  refine ⟨f, ?_⟩
  have hpair (u v : Fin 25) :
      (if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
        (if u ∈ T then if v ∈ T then if G.Adj u v then 1 else 0 else 0 else 0) := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · by_cases huv : G.Adj u v
      · exact (hi hu hv huv.ne huv).elim
      · simp [f, T, hu, hv, huv]
    · simp [f,T,hu,hv]
    · simp [f,T,hu,hv]
    · simp [f,T,hu,hv]
  have hsum : (fun f : Fin 25 → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f =
      ∑ u : W, ∑ v : W, if J.Adj u v then (1 : ℕ) else 0 := by
    have hrow (u : Fin 25) :
        (∑ v : Fin 25, if u ∈ T then if v ∈ T then if G.Adj u v then (1 : ℕ) else 0 else 0 else 0) =
          (if u ∈ T then ∑ v : W, if G.Adj u v then (1 : ℕ) else 0 else 0) := by
      by_cases hu : u ∈ T
      · simp only [hu,if_true]
        exact sum_restrict T (fun v => if G.Adj u v then 1 else 0)
      · simp [hu]
    dsimp only
    simp_rw [hpair,hrow]
    rw [sum_restrict]
    rfl
  rw [hsum]
  have hsJ : (∑ u : W, ∑ v : W, if J.Adj u v then (1 : ℕ) else 0) = 2 * J.edgeFinset.card := by
    simp_rw [E23Sparse.degree_as_sum J]
    exact J.sum_degrees_eq_twice_card_edges
  rw [hsJ]
  omega
end E23Indep


/-- For 25-vertex triangle-free graphs with maximum degree at most eleven,
117 edges suffice for the 25-edge cut. -/
theorem cut_of_at_least_117_edges (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hdeg : ∀ v, G.degree v ≤ 11) (he : 117 ≤ G.edgeFinset.card) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
  refine E23Sharp.dense117 G (by simp) he ?_ hdeg
  intro x u v hxu hxv huv
  exact (G.isIndepSet_neighborSet_of_triangleFree ht x hxu hxv) huv.ne huv

#print axioms cut_of_at_least_117_edges
#print axioms E23Indep.cut_of_independent15
end Erdos23LowDegree


/-! The two-vertex reduction by @remuonageru and the arithmetic certificate by
@tsalderton-source are adapted from the following Apache-2.0 submissions.
https://github.com/lefttosolve2/open-math-agents/pull/165212
(59f22f9942c63dd068564cface18cc03ee4d38c8) and
https://github.com/lefttosolve2/open-math-agents/pull/213591
(c8aac8932124308fd35f2336fc4836596bdd57b3). -/

/-! Two-vertex deletions and five-cycle colorings for Erdős 23 on 25 vertices.

Two nonadjacent deleted vertices are reinserted independently. For each
pentagon interface subtract the larger of the two guaranteed sets of missing
edges, then choose the cheaper side for each deleted vertex. The adjacent
case uses the unconditional adjacent-pair lemma by YOHSUKE-TAKAHASHI
in n5.R2.H1.R1.H1.R2, with the summation lemmas by Steve Digital
from n5.R2 and n5.R2.H1.R1. -/

namespace Erdos23TwoVertex
open Finset SimpleGraph
open scoped Classical
open Erdos23FiveCycle (erase_total edge_sum)

/-- Rotating the exceptional interface of a pentagon coloring with 23 remaining
vertices can pay for the two independent insertions. -/
def arithmeticCondition : Prop := ∀ a t u : Fin 5 → ℕ, (∑ j, a j) = 23 → t ≤ a → u ≤ a → ∃ i,
  a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
    min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
    ≤ 25 + max (t i*t (i+1)) (u i*u (i+1))

/-- The remaining graphs need at least three vertex deletions before they
admit a homomorphism to the pentagon. -/
def resistantCase : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ x y : Fin 25, x ≠ y → ¬ ∃ g : Fin 25 → Fin 5,
    ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      g u+1=g v ∨ g v+1=g u) →
  ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ)

theorem cut_of_independent_pair (cert : ∀ a t u : Fin 5 → ℕ, (∑ j, a j)=23 → t≤a → u≤a → ∃ i,
      a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
        ≤ 25 + max (t i*t (i+1)) (u i*u (i+1)))
    (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x y : Fin 25) (different : x ≠ y) (noEdge : ¬G.Adj x y) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ) := by
  classical
  let U := univ.erase x
  let W := U.erase y
  have yU : y ∈ U := mem_erase.mpr ⟨different.symm, mem_univ y⟩
  have outside {u} (hu : u ∈ W) : u ≠ x ∧ u ≠ y :=
    ⟨(mem_erase.mp (mem_erase.mp hu).2).1, (mem_erase.mp hu).1⟩
  let tag (i : Fin 5) (u : Fin 25) : ℕ := if g u=i then 1 else 0
  let nbr (z : Fin 25) (i : Fin 5) (u : Fin 25) : ℕ := if G.Adj z u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (z : Fin 25) (i : Fin 5) := ∑ u ∈ W, nbr z i u
  have total : ∑ i, a i = 23 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W,U,Finset.card_erase_of_mem,yU]
  have sub (z i u) : nbr z i u ≤ tag i u := by by_cases h : G.Adj z u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a (t x) (t y) total (fun i => sum_le_sum fun u _ => sub x i u) (fun i => sum_le_sum fun u _ => sub y i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 25) := paint i (g u)
  let cost (u v : Fin 25) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (z u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr z i u*nbr z (i+1) v + nbr z (i+1) u*nbr z i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj z u ∧ G.Adj z v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr z j u*nbr z k v = 0 := by
        by_cases e : G.Adj z u
        · simp [nbr,e, show ¬G.Adj z v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (outside hu).1 (outside hu).2 (outside hv).1 (outside hv).2 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 25 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core (z : Fin 25) : (∑ u ∈ W,∑ v ∈ W,cost u v)+2*(t z i*t z (i+1)) ≤ 2*(a i*a (i+1)) := by
    have h := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound z u hu v hv))
    simp only [sum_add_distrib,box] at h
    change _ + (t z i*t z (i+1)+t z (i+1)*t z i) ≤ a i*a (i+1)+a (i+1)*a i at h
    rw [Nat.mul_comm (t z (i+1)),Nat.mul_comm (a (i+1))] at h
    omega
  let count (z : Fin 25) (b : Bool) := ∑ u ∈ W, if G.Adj z u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct (z : Fin 25) : count z true = t z i + t z (i+1) + t z (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj z u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf (z : Fin 25) : count z false = t z (i+2)+t z (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj z u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  have chooseSide (z : Fin 25) : ∃ b, count z b = min (t z i + t z (i+1)+t z (i+3)) (t z (i+2)+t z (i+4)) := by
    rw [←ct z,←cf z]
    rcases le_total (count z true) (count z false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  obtain ⟨bx,hbx⟩ := chooseSide x
  obtain ⟨byc,hby⟩ := chooseSide y
  let f (u : Fin 25) := if u=x then bx else if u=y then byc else col u
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have partsX := erase_total univ (mem_univ x) w sy (by simp [w])
  have partsY := erase_total U yU w sy (by simp [w])
  have rowX : (∑ u ∈ W,w x u) = count x bx := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(outside hu).1,(outside hu).2]
  have rowY : (∑ u ∈ W,w y u) = count y byc := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,different.symm,(outside hu).1,(outside hu).2]
  have extendRow := sum_erase_add U (w x) yU
  change (∑ j ∈ W,w x j)+w x y=(∑ j ∈ U,w x j) at extendRow
  have zeroPair : w x y=0 := by simp [w,noEdge]
  rw [zeroPair,add_zero,rowX] at extendRow
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(outside hu).1,(outside hu).2,(outside hv).1,(outside hv).2]
  change (∑ u,∑ v,w u v) = (∑ u ∈ U,∑ v ∈ U,w u v)+2*(∑ u ∈ U,w x u) at partsX
  change (∑ u ∈ U,∑ v ∈ U,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w y u) at partsY
  rw [←extendRow,partsY,keep,rowY,hbx,hby] at partsX
  have cx := core x
  have cy := core y
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 50; omega⟩

lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : V) := if f i=f j then w i j else 0
  have sy (i j : V) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : V) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega

lemma extendHalf {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i=0)
    (W : Finset V) (b : V → Bool) :
    ∃ f : V → Bool,
      2*(∑ i,∑ j,if f i=f j then w i j else 0) + (∑ i ∈ W,∑ j ∈ W,w i j) ≤
      (∑ i,∑ j,w i j) + 2*(∑ i ∈ W,∑ j ∈ W,if b i=b j then w i j else 0) := by
  let edges (T : Finset V) := ∑ i ∈ T,∑ j ∈ T,w i j
  let cost (T : Finset V) (f : V → Bool) := ∑ i ∈ T,∑ j ∈ T,if f i=f j then w i j else 0
  have more (U : Finset V) : ∃ f, 2*cost (W∪U) f + edges W ≤ edges (W∪U)+2*cost W b := by
    induction U using Finset.induction_on with
    | empty => exact ⟨b,by simp [add_comm]⟩
    | @insert x U _ ih =>
      obtain ⟨f,bound⟩ := ih
      by_cases old : x ∈ W∪U
      · have eq : W∪insert x U = W∪U := by rw [union_insert,insert_eq_of_mem old]
        exact ⟨f,by rwa [eq]⟩
      · let T := W∪insert x U
        have tx : x ∈ T := mem_union_right _ (mem_insert_self ..)
        have er : T.erase x = W∪U := by change (W∪insert x U).erase x = _; rw [union_insert,erase_insert old]
        obtain ⟨g,extra⟩ := extend_color T tx w sym diag f
        have inc := erase_total T tx w sym (diag x)
        rw [er] at extra inc
        change cost T g ≤ cost (W∪U) f + 2*((∑ j ∈ W∪U,w x j)/2) at extra
        change edges T = edges (W∪U) + 2*(∑ j ∈ W∪U,w x j) at inc
        refine ⟨g,?_⟩
        change 2*cost T g + edges W ≤ edges T+2*cost W b
        omega
  obtain ⟨f,hf⟩ := more univ
  have allVerts : W ∪ univ = univ := eq_univ_of_forall (fun x => mem_union_right _ (mem_univ x))
  rw [allVerts] at hf
  exact ⟨f,hf⟩

lemma rootedSums (w : Fin 25 → Fin 25 → ℕ) (sym : ∀ i j, w i j = w j i) (v : Fin 25) :
    (∑ i, ∑ j, w v i*w i j) + (∑ i, ∑ j, w v j*w i j) = 2*(∑ i, w v i * ∑ j,w i j) := by
  have left : (∑ i, ∑ j, w v i*w i j) = ∑ i, w v i * ∑ j,w i j :=
    sum_congr rfl (fun i _ => (mul_sum ..).symm)
  have right : (∑ i, ∑ j, w v j*w i j) = ∑ i, ∑ j, w v i*w i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl (fun j _ => by rw [sym j i])
  omega

lemma restrictedSum (W : Finset (Fin 25)) (w : Fin 25 → Fin 25 → ℕ) :
    (∑ i, ∑ j, if i∈W ∧ j∈W then w i j else 0) = ∑ i ∈ W,∑ j ∈ W,w i j := by
  calc
    _ = ∑ i, if i∈W then (∑ j,if j∈W then w i j else 0) else 0 := by
      apply sum_congr rfl; intro i _
      by_cases hi : i∈W <;> simp [hi]
    _ = _ := by simp_rw [← sum_filter,filter_mem_eq_inter]; simp

lemma even_cost (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) :
    2 ∣ ∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0 := by
  classical
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ f i = f j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  exact ⟨M.edgeFinset.card, edge_sum M⟩

lemma root_identity (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (v : Fin 25) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let f (i : Fin 25) := decide (G.Adj v i)
    (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) +
      2*(∑ i,w v i * ∑ j,w i j) = ∑ i,∑ j,w i j := by
  classical
  intro w f
  have sym (i j : Fin 25) : w i j = w j i := by simp only [w,G.adj_comm i j]
  have eq (i j : Fin 25) :
      (if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) +
        w v i*w i j + w v j*w i j = w i j := by
    by_cases h : G.Adj i j <;> by_cases a : G.Adj v i <;> by_cases b : G.Adj v j <;>
      simp [w,f,h,a,b]
    exact (tri _ (is3Clique_triple_iff.mpr ⟨a,b,h⟩)).elim
  have allEq := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl (fun j _ => eq i j))
  simp only [sum_add_distrib] at allEq
  have both := rootedSums w sym v
  rw [← both]
  simpa only [add_assoc] using allEq

/-- Degree moments in the rooted-neighborhood inequalities. -/
lemma moments (D : Fin 25 → ℤ) (W : Fin 25 → Fin 25 → ℤ) (M : ℤ)
    (sym : ∀ i j, W i j=W j i) (row : ∀ i, ∑ j,W i j=D i)
    (total : (∑ i,D i)=2*M) (bits : ∀ i j, W i j=1 ∨ W i j=0)
    (cap : ∀ v, (∑ i,W v i*D i)+26 ≤ M) :
    M ≤ 121 ∧ (120 ≤ M → ∀ v,D v ≤ 17) := by
  let P (v : Fin 25) := ∑ i,W v i*D i
  change ∀ v,P v+26 ≤ M at cap
  have squares : (∑ i,D i^2) ≤ 25*M-650 := by
    have eq : (∑ v,P v) = ∑ i,D i^2 := by
      dsimp only [P]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul]
      have col : (∑ v,W v i)=D i := (sum_congr rfl (fun v _ => sym v i)).trans (row i)
      rw [col,pow_two]
    have h := sum_le_sum (s := univ) (fun v _ => (show P v ≤ M-26 by linarith [cap v]))
    rw [eq] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    linarith
  let z (i : Fin 25) := 10-D i
  have zsum : (∑ i,z i) = 250-2*M := by simp [z,sum_sub_distrib,total]
  have zsq : (∑ i,z i^2) ≤ 1850-15*M := by
    have eq (i : Fin 25) : z i^2 = 100-20*D i+D i^2 := by dsimp only [z]; ring
    simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,total,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  have sum_nonneg : 0 ≤ ∑ i,z i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have one (i : Fin 25) : z i^2 ≤ ∑ j,z j^2 :=
    single_le_sum (fun j _ => sq_nonneg (z j)) (mem_univ i)
  have high (lo : 122 ≤ M) : False := by
    have maxD (v : Fin 25) : D v ≤ 10 := by
      have point (i : Fin 25) : 2*(W v i*z i) ≤ z i^2 + z i := by
        have gap (t : ℤ) : 0 ≤ t*(t-1) := by
          by_cases ht : 1 ≤ t
          · exact mul_nonneg (by omega) (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        rcases bits v i with h|h
        · simp only [h,one_mul]
          nlinarith [gap (z i)]
        · simp only [h,zero_mul,mul_zero]
          nlinarith [gap (-(z i))]
      have h := sum_le_sum (s:=univ) (fun i _ => point i)
      simp only [← mul_sum,sum_add_distrib,zsum] at h
      have calcP : (∑ i,W v i*z i) = 10*D v - P v := by
        dsimp only [z,P]
        simp only [mul_sub,sum_sub_distrib,← sum_mul,row]
        ring
      rw [calcP] at h
      have c := cap v
      omega
    have zn (v : Fin 25) : 0 ≤ z v := by dsimp only [z]; linarith [maxD v]
    let L (v : Fin 25) := ∑ i,W v i*z i
    have Ln (v : Fin 25) : 0 ≤ L v :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (by rcases bits v i with h|h <;> omega) (zn i))
    have Ltotal : (∑ v,L v) ≤ 10*(250-2*M) := by
      dsimp only [L]
      rw [sum_comm,← zsum,mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_mul]
      have col : (∑ v,W v i)=D i := (sum_congr rfl (fun j _ => sym j i)).trans (row i)
      rw [col]
      exact mul_le_mul_of_nonneg_right (maxD i) (zn i)
    have upper : M ≤ 123 := by omega
    have each (v : Fin 25) : 126-M ≤ L v + (126-M)*z v := by
      by_cases hz : z v=0
      · have dv : D v=10 := by dsimp only [z] at hz; omega
        have eq : L v = 10*D v - P v := by
          dsimp only [L,z,P]
          simp only [mul_sub,sum_sub_distrib,← sum_mul,row]
          ring
        rw [hz,mul_zero,add_zero,eq,dv]
        linarith [cap v]
      · have hz' : 1 ≤ z v := by have := zn v; omega
        nlinarith [mul_nonneg (show 0 ≤ 126-M by omega) (show 0 ≤ z v-1 by omega),Ln v]
    have allV := sum_le_sum (s:=univ) (fun v _ => each v)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sum_add_distrib,← mul_sum,zsum] at allV
    have choices : M=122 ∨ M=123 := by omega
    rcases choices with h|h <;> rw [h] at allV Ltotal <;> omega
  refine ⟨by by_contra! lo; exact high (by omega),?_⟩
  intro lo v
  have sq := one v
  by_contra! h
  have hv : 8 ≤ -z v := by dsimp only [z]; omega
  nlinarith [mul_nonneg (show 0 ≤ -z v-8 by omega) (show 0 ≤ -z v+8 by omega)]

set_option maxHeartbeats 1600000 in
/-- If every neighborhood cut loses at least 26 edges, there are at most
121 edges. In the 120- and 121-edge range every degree is at most 17. -/
lemma degree_bounds (G : SimpleGraph (Fin 25)) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let m := G.edgeFinset.card
    (∀ v, (∑ i,w v i*d i) + 26 ≤ m) →
    m ≤ 121 ∧ (120 ≤ m → ∀ v, d v ≤ 17) := by
  classical
  intro w d m rooted
  let D (i : Fin 25) : ℤ := d i
  let W (i j : Fin 25) : ℤ := w i j
  let P (v : Fin 25) := ∑ i,W v i*D i
  let M : ℤ := m
  have sym (i j : Fin 25) : W i j = W j i := by simp only [W,w,G.adj_comm i j]
  have row (i : Fin 25) : ∑ j,W i j = D i := (Nat.cast_sum univ (w i)).symm
  have total : (∑ i,D i) = 2*M := by
    have h : (∑ i,d i) = 2*m := edge_sum G
    dsimp only [D,M]
    exact_mod_cast h
  have cap (v : Fin 25) : P v + 26 ≤ M := by
    dsimp only [P,W,D,M]
    exact_mod_cast rooted v
  have bits (i j) : W i j=1 ∨ W i j=0 := by
    by_cases h : G.Adj i j <;> simp [W,w,h]
  obtain ⟨upper,deg⟩ := moments D W M sym row total bits cap
  change (m:ℤ) ≤ 121 at upper
  refine ⟨by exact_mod_cast upper,?_⟩
  intro lo v
  have lm : (120:ℤ) ≤ (m:ℤ) := by exact_mod_cast lo
  have b := deg lm v
  change (d v:ℤ) ≤ 17 at b
  exact_mod_cast b

/-- The two endpoints are constant opposite words. A neighbor of the first
endpoint uses the shadow word of its core color. -/
lemma pair_masks :
    let bit (s : Fin 4) (a k : Fin 5) : Bool :=
      if s=2 then false else if s=3 then true else if s=1 then decide (k≠a+1)
      else decide (k=a ∨ k=a+2)
    ∀ (s t : Fin 4) (a b : Fin 5),
      ((s<2 ∧ t<2 ∧ (s=0 ∨ t=0) ∧ (b=a+1 ∨ a=b+1)) ∨
       (s=2 ∧ t=1) ∨ (s=1 ∧ t=2) ∨ (s=3 ∧ t=0) ∨ (s=0 ∧ t=3) ∨
       (s=2 ∧ t=3) ∨ (s=3 ∧ t=2)) →
      (∑ k, if bit s a k=bit t b k then (1:ℕ) else 0) +
        (if s=2 ∧ t=3 then 2 else 0) + (if s=3 ∧ t=2 then 2 else 0) =
      1+(if s=3 then 1 else 0)+(if t=3 then 1 else 0) := by decide +kernel

set_option maxHeartbeats 800000 in
/-- Five cuts around the oriented edge pq. For unordered edges their total
loss is exactly m + deg(q) - 2. -/
lemma opposed_pair (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (p q : Fin 25)
    (pq : G.Adj p q) (g : Fin 25 → Fin 5)
    (maps : ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j →
      g j=g i+1 ∨ g i=g j+1) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    ∃ f : Fin 25 → Bool,
      5*(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)+4 ≤
      (∑ i,∑ j,w i j)+2*(∑ i,w q i) := by
  classical
  intro w
  let kind (i : Fin 25) : Fin 4 :=
    if i=p then 2 else if i=q then 3 else if G.Adj p i then 1 else 0
  let bit (s : Fin 4) (a k : Fin 5) : Bool :=
    if s=2 then false else if s=3 then true else if s=1 then decide (k≠a+1)
    else decide (k=a ∨ k=a+2)
  let color (k : Fin 5) (i : Fin 25) := bit (kind i) (g i) k
  have ne := pq.ne
  have kp : kind p=2 := by simp [kind]
  have kq : kind q=3 := by simp [kind,ne.symm]
  have two (i) : kind i=2 ↔ i=p := by
    by_cases hp : i=p <;> by_cases hq : i=q <;> by_cases h : G.Adj p i <;> simp [kind,hp,hq,h]
  have three (i) : kind i=3 ↔ i=q := by
    by_cases hp : i=p
    · subst i; simp [kp,ne]
    · by_cases hq : i=q <;> by_cases h : G.Adj p i <;> simp [kind,hp,hq,h,ne.symm]
  have shadow {i} (h : G.Adj p i) (hq : i≠q) : kind i=1 := by simp [kind,h.ne.symm,hq,h]
  have ordinary {i} (h : G.Adj q i) (hp : i≠p) : kind i=0 := by
    have no : ¬G.Adj p i := fun pi => tri _ (is3Clique_triple_iff.mpr ⟨pq,pi,h⟩)
    simp [kind,h.ne.symm,hp,no]
  have core {i} (hp : i≠p) (hq : i≠q) : kind i<2 := by
    by_cases h : G.Adj p i <;> simp [kind,hp,hq,h]
  have edge (i j : Fin 25) :
      (∑ k, if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0) +
      (if i=p then if j=q then 2 else 0 else 0) +
      (if i=q then if j=p then 2 else 0 else 0) =
      w i j + (if i=q then w i j else 0) + (if j=q then w i j else 0) := by
    by_cases h : G.Adj i j
    · have typed :
          ((kind i<2 ∧ kind j<2 ∧ (kind i=0 ∨ kind j=0) ∧ (g j=g i+1 ∨ g i=g j+1)) ∨
          (kind i=2 ∧ kind j=1) ∨ (kind i=1 ∧ kind j=2) ∨ (kind i=3 ∧ kind j=0) ∨
          (kind i=0 ∧ kind j=3) ∨ (kind i=2 ∧ kind j=3) ∨ (kind i=3 ∧ kind j=2)) := by
        by_cases ip : i=p
        · subst i
          by_cases jq : j=q
          · subst j; simp [kp,kq]
          · simp [kp,shadow h jq]
        by_cases iq : i=q
        · subst i
          by_cases jp : j=p
          · subst j; simp [kp,kq]
          · simp [kq,ordinary h jp]
        by_cases jp : j=p
        · subst j; simp [kp,shadow h.symm iq]
        by_cases jq : j=q
        · subst j; simp [kq,ordinary h.symm ip]
        apply Or.inl
        refine ⟨core ip iq,core jp jq,?_,maps i ip iq j jp jq h⟩
        by_cases pi : G.Adj p i
        · have pj : ¬G.Adj p j := fun z => tri _ (is3Clique_triple_iff.mpr ⟨pi,z,h⟩)
          exact Or.inr (by simp [kind,jp,jq,pj])
        · exact Or.inl (by simp [kind,ip,iq,pi])
      have eq := pair_masks (kind i) (kind j) (g i) (g j) typed
      change (∑ k, if color k i=color k j then (1:ℕ) else 0) +
        (if kind i=2 ∧ kind j=3 then 2 else 0) +
        (if kind i=3 ∧ kind j=2 then 2 else 0) =
        1+(if kind i=3 then 1 else 0)+(if kind j=3 then 1 else 0) at eq
      simpa only [h,true_and,w,if_true,two,three,ite_and] using eq
    · have npq : ¬(i=p ∧ j=q) := fun ⟨a,b⟩ => h (a ▸ b ▸ pq)
      have nqp : ¬(i=q ∧ j=p) := fun ⟨a,b⟩ => h (a ▸ b ▸ pq.symm)
      simp [h,w,← ite_and,npq,nqp]
  let cost (k : Fin 5) := ∑ i,∑ j, if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl (fun j _ => edge i j))
  simp only [sum_add_distrib] at eq
  have point (a b : Fin 25) :
      (∑ i : Fin 25, ∑ j : Fin 25, if i=a then if j=b then (2:ℕ) else 0 else 0) = 2 := by
    simp_rw [← Finset.ite_sum_zero]
    simp
  have row : (∑ i : Fin 25,∑ j : Fin 25, if i=q then w i j else 0)=∑ j,w q j := by
    simp_rw [← Finset.ite_sum_zero]
    simp
  have col : (∑ i : Fin 25,∑ j : Fin 25, if j=q then w i j else 0)=∑ j,w q j := by
    simp only [sum_ite_eq',mem_univ,if_true]
    exact sum_congr rfl (fun i _ => by simp only [w,G.adj_comm i q])
  have swap : (∑ k,cost k) = ∑ i,∑ j,∑ k,if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0 := by
    dsimp only [cost]
    rw [sum_comm]
    simp_rw [sum_comm (s:= (univ : Finset (Fin 5))) (t:= (univ : Finset (Fin 25)))]
  rw [← swap,point,point,col,row] at eq
  obtain ⟨k,_,hk⟩ := univ.exists_min_image cost univ_nonempty
  have small := sum_le_sum (s:=univ) (f:=fun _ => cost k) hk
  have bound : 5 * cost k ≤ ∑ k,cost k := by simpa using small
  exact ⟨color k,by change 5*cost k+4 ≤ _; omega⟩

/-- Color two independent neighborhoods oppositely. Extending over their
complement spends at most half its degree sum, rounded down. -/
lemma small_exterior (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (p q : Fin 25)
    (_pq : G.Adj p q) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let R := univ.filter (fun i => ¬G.Adj p i ∧ ¬G.Adj q i)
    (∑ i ∈ R,d i) ≤ 51 →
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  classical
  intro w d R bound
  let T := Rᶜ
  let b (i : Fin 25) := decide (G.Adj p i)
  have notR (i) : i ∈ T ↔ i ∉ R := mem_compl
  have inside (i) (hi : i ∈ T) : G.Adj p i ∨ G.Adj q i := by
    by_contra! h
    exact (notR i).mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have mono : (∑ i ∈ T,∑ j ∈ T,if b i=b j then w i j else 0)=0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    by_cases ij : G.Adj i j
    · by_cases pi : G.Adj p i <;> by_cases pj : G.Adj p j
      · exact (tri _ (is3Clique_triple_iff.mpr ⟨pi,pj,ij⟩)).elim
      · simp [b,pi,pj]
      · simp [b,pi,pj]
      · exact (tri _ (is3Clique_triple_iff.mpr
          ⟨(inside i hi).resolve_left pi,(inside j hj).resolve_left pj,ij⟩)).elim
    · simp [w,ij]
  have sym (i j) : w i j = w j i := by simp only [w,G.adj_comm i j]
  have diag (i) : w i i=0 := by simp [w]
  obtain ⟨f,hf⟩ := extendHalf w sym diag T b
  rw [mono] at hf
  have localLe (i j : Fin 25) : w i j ≤
      (if i∈T ∧ j∈T then w i j else 0)+(if i∈R then w i j else 0)+
      (if j∈R then w i j else 0) := by
    by_cases hi : i∈R <;> by_cases hj : j∈R <;> simp [notR,hi,hj]
  have sums := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => localLe i j))
  have rows : (∑ i,∑ j,if i∈R then w i j else 0)=∑ i ∈ R,d i := by
    have e (i : Fin 25) : (∑ j,if i∈R then w i j else 0) = if i∈R then d i else 0 := by
      by_cases hi : i∈R <;> simp [hi,d]
    simp_rw [e,← sum_filter]
    simp
  have cols : (∑ i,∑ j,if j∈R then w i j else 0)=∑ i ∈ R,d i := by
    rw [sum_comm,← rows]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym j i]
  simp only [sum_add_distrib,restrictedSum,rows,cols] at sums
  have eq (i j : Fin 25) : (if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) =
      (if f i=f j then w i j else 0) := by
    by_cases h : f i=f j <;> simp [w,h]
  have he := even_cost G f
  refine ⟨f,?_⟩
  simp only [eq] at he ⊢
  omega

lemma exterior_card (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (p q : Fin 25) (pq : G.Adj p q) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let R := univ.filter (fun i => ¬G.Adj p i ∧ ¬G.Adj q i)
    R.card + d p + d q = 25 := by
  classical
  intro w d R
  have localEq (i : Fin 25) : (if i ∈ R then 1 else 0) + w p i + w q i = 1 := by
    by_cases hp : G.Adj p i <;> by_cases hq : G.Adj q i <;> simp [R,w,hp,hq]
    exact (tri _ (is3Clique_triple_iff.mpr ⟨pq,hp,hq⟩)).elim
  have sums := sum_congr (s₁:=univ) rfl (fun i _ => localEq i)
  simpa [sum_add_distrib,d] using sums

lemma obstruction_bounds (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (bad : ∀ f : Fin 25 → Bool, 50 < ∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let m := G.edgeFinset.card
    m ≤ 121 ∧ (120 ≤ m → ∀ v, d v ≤ 17) := by
  classical
  apply degree_bounds
  intro v
  let f (i : Fin 25) := decide (G.Adj v i)
  have id := root_identity G tri v
  have even := even_cost G f
  have fail := bad f
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  change (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) +
    2*(∑ i,w v i * ∑ j,w i j) = ∑ i,∑ j,w i j at id
  have count : (∑ i,∑ j,w i j) = 2*G.edgeFinset.card := edge_sum G
  change (∑ i,w v i * ∑ j,w i j) + 26 ≤ G.edgeFinset.card
  omega

lemma cut_of_pair_deletion (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (p q : Fin 25)
    (pq : G.Adj p q) (g : Fin 25 → Fin 5)
    (maps : ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) :
    ∃ f : Fin 25 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0) ≤ 50 := by
  classical
  by_contra! bad
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let d (i : Fin 25) := ∑ j,w i j
  let m := G.edgeFinset.card
  let R := univ.filter (fun i => ¬G.Adj p i ∧ ¬G.Adj q i)
  have size : R.card+d p+d q=25 := exterior_card G tri p q pq
  have count : (∑ i,∑ j,w i j) = 2*m := edge_sum G
  obtain ⟨upper,cap⟩ := obstruction_bounds G tri bad
  change m ≤ 121 at upper
  change 120 ≤ m → ∀ v,d v ≤ 17 at cap
  have lower {p q : Fin 25} (pq : G.Adj p q)
      (hg : ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) :
      132 ≤ m+d q := by
    obtain ⟨f,hf⟩ := opposed_pair G tri p q pq g hg
    change 5*_+4 ≤ (∑ i,∑ j,w i j)+2*d q at hf
    have he := even_cost G f
    have hb := bad f
    omega
  have lq := lower pq maps
  have lp := lower pq.symm (fun i a b j c d => maps i b a j d c)
  have den : 120 ≤ m := by omega
  have few : R.card ≤ 3 := by omega
  have bound : (∑ i ∈ R,d i) ≤ 51 := calc
    _ ≤ R.card * 17 := by simpa using R.sum_le_card_nsmul d 17 (fun i _ => cap den i)
    _ ≤ 3 * 17 := Nat.mul_le_mul_right 17 few
    _ = 51 := rfl
  obtain ⟨f,hf⟩ := small_exterior G tri p q pq bound
  exact (not_lt_of_ge hf) (bad f)

end Erdos23TwoVertex

/-!
# Erdos23.erdos_23.variants.n5.R3.H2.R3.H1: a certified finite check

The step asks, for class sizes `a` summing to 23 and two neighbour-count vectors `t, u ≤ a`,
for a pentagon interface `i` at which the stated cost inequality holds.

Proof. By rotating the indices we may assume `a 0` is the smallest class size. For each of the
4675 remaining size vectors a stored certificate (a binary splitting tree over the 10-dimensional
box `0 ≤ t ≤ a`, `0 ≤ u ≤ a`, packed base 11) is checked by the kernel: at every leaf box one of
the five inequalities holds with `t, u` replaced by the box's upper corner on the left and its
lower corner on the right, which by monotonicity settles every point of the box.
The prefix-scan enumeration of size vectors follows the one-vector companion step
Erdos23.erdos_23.variants.n5.R2.H2.R2.H2.R3.H1 (PR #212108 by @manolosake).
-/

namespace Erdos23TwoVertex.Certificate

def T (x : Fin 10 → ℕ) (i : Fin 5) : ℕ := x (Fin.castAdd 5 i)
def U (x : Fin 10 → ℕ) (i : Fin 5) : ℕ := x (Fin.natAdd 5 i)

def Good (a t u : Fin 5 → ℕ) (i : Fin 5) : Prop :=
  a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
    min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
    ≤ 25 + max (t i*t (i+1)) (u i*u (i+1))

def certAt (a : Fin 5 → ℕ) (lo hi : Fin 10 → ℕ) (i : Fin 5) : Bool :=
  decide (a i*a (i+1) + min (T hi i+T hi (i+1)+T hi (i+3)) (T hi (i+2)+T hi (i+4)) +
    min (U hi i+U hi (i+1)+U hi (i+3)) (U hi (i+2)+U hi (i+4))
    ≤ 25 + max (T lo i*T lo (i+1)) (U lo i*U lo (i+1)))

def cert (a : Fin 5 → ℕ) (lo hi : Fin 10 → ℕ) : Bool :=
  certAt a lo hi 0 || certAt a lo hi 1 || certAt a lo hi 2 || certAt a lo hi 3 || certAt a lo hi 4

theorem certAt_sound {a : Fin 5 → ℕ} {lo hi x : Fin 10 → ℕ} {i : Fin 5}
    (h : certAt a lo hi i = true) (box : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) :
    Good a (T x) (U x) i := by
  have hT : ∀ j, T lo j ≤ T x j ∧ T x j ≤ T hi j := fun j => box _
  have hU : ∀ j, U lo j ≤ U x j ∧ U x j ≤ U hi j := fun j => box _
  unfold certAt at h
  have h := of_decide_eq_true h
  unfold Good
  have hL : a i*a (i+1) + min (T x i+T x (i+1)+T x (i+3)) (T x (i+2)+T x (i+4)) +
      min (U x i+U x (i+1)+U x (i+3)) (U x (i+2)+U x (i+4)) ≤
      a i*a (i+1) + min (T hi i+T hi (i+1)+T hi (i+3)) (T hi (i+2)+T hi (i+4)) +
      min (U hi i+U hi (i+1)+U hi (i+3)) (U hi (i+2)+U hi (i+4)) := by
    gcongr <;> first | exact (hT _).2 | exact (hU _).2
  have hR : max (T lo i*T lo (i+1)) (U lo i*U lo (i+1)) ≤
      max (T x i*T x (i+1)) (U x i*U x (i+1)) := by
    gcongr <;> first | exact (hT _).1 | exact (hU _).1
  omega

theorem cert_sound {a : Fin 5 → ℕ} {lo hi x : Fin 10 → ℕ}
    (h : cert a lo hi = true) (box : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) :
    ∃ i, Good a (T x) (U x) i := by
  unfold cert at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ⟨_, certAt_sound h box⟩
  · exact ⟨_, certAt_sound h box⟩
  · exact ⟨_, certAt_sound h box⟩
  · exact ⟨_, certAt_sound h box⟩
  · exact ⟨_, certAt_sound h box⟩

def upd (f : Fin 10 → ℕ) (k : Fin 10) (v : ℕ) : Fin 10 → ℕ := fun j => if j = k then v else f j

def chk (a : Fin 5 → ℕ) : ℕ → ℕ → (Fin 10 → ℕ) → (Fin 10 → ℕ) → Option ℕ
  | 0, _, _, _ => none
  | f+1, n, lo, hi =>
    if h : n % 11 < 10 then
      match chk a f (n / 11) lo (upd hi ⟨n % 11, h⟩ ((lo ⟨n % 11, h⟩ + hi ⟨n % 11, h⟩) / 2)) with
      | none => none
      | some r => chk a f r (upd lo ⟨n % 11, h⟩ ((lo ⟨n % 11, h⟩ + hi ⟨n % 11, h⟩) / 2 + 1)) hi
    else if cert a lo hi then some (n / 11) else none

theorem chk_sound (a : Fin 5 → ℕ) : ∀ (f n : ℕ) (lo hi : Fin 10 → ℕ) (r : ℕ),
    chk a f n lo hi = some r → ∀ x : Fin 10 → ℕ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) →
    ∃ i, Good a (T x) (U x) i := by
  intro f
  induction f with
  | zero => intro n lo hi r h; simp [chk] at h
  | succ f ih =>
    intro n lo hi r h x box
    unfold chk at h
    split_ifs at h with hc hcert
    · generalize hk : (⟨n % 11, hc⟩ : Fin 10) = k at h
      split at h
      · simp at h
      · rename_i r1 h1
        by_cases hx : x k ≤ (lo k + hi k) / 2
        · refine ih _ _ _ _ h1 x ?_
          intro j
          refine ⟨(box j).1, ?_⟩
          unfold upd
          split_ifs with hj
          · subst hj; exact hx
          · exact (box j).2
        · refine ih _ _ _ _ h x ?_
          intro j
          refine ⟨?_, (box j).2⟩
          unfold upd
          split_ifs with hj
          · subst hj; omega
          · exact (box j).1
    · exact cert_sound hcert box

def through (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n+1 => p (n+1) && through p n

theorem through_sound {p : ℕ → Bool} {n i : ℕ} (h : through p n = true) (hi : i ≤ n) :
    p i = true := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; exact h
  | succ n ih =>
    simp only [through, Bool.and_eq_true] at h
    by_cases he : i = n+1
    · subst he; exact h.1
    · exact ih h.2 (by omega)

def scan (l r : ℕ) (p : ℕ → Bool) : Bool :=
  decide (r < l) || through (fun j => p (j+l)) (r-l)

theorem scan_sound {l r : ℕ} {p : ℕ → Bool} (i : ℕ) (h : scan l r p = true)
    (hl : l ≤ i) (hr : i ≤ r) : p i = true := by
  simp only [scan, Bool.or_eq_true, decide_eq_true_eq] at h
  have hh := through_sound (i := i-l) (h.resolve_left (by omega)) (by omega)
  simpa only [Nat.sub_add_cancel hl] using hh

def mk5 (a0 a1 a2 a3 a4 : ℕ) (i : Fin 5) : ℕ :=
  if i.val = 0 then a0 else if i.val = 1 then a1 else if i.val = 2 then a2 else
    if i.val = 3 then a3 else a4

def hiOf (a : Fin 5 → ℕ) (j : Fin 10) : ℕ :=
  if h : j.val < 5 then a ⟨j.val, h⟩ else a ⟨j.val - 5, by omega⟩

def table : List (List (List (List ℕ))) :=
  [[[[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10],
    [10]],
   [[10]]],
  [[[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 160073, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 160073, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 19368945, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 19368945, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 2356647415, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 2350849352, 160073, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 2350849352, 160073, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 2350849352, 4177091030493624, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 19368944, 4177169491158753, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 19398470, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 160314, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 2341991544, 34366894492130, 2343763104, 10, 10, 10, 10, 10, 10],
    [10, 10, 159951, 2350853380, 34515546167587, 2347307567, 10, 10, 10, 10, 10],
    [10, 10, 159951, 34513266041035, 61156811690882414277, 19368945, 10, 10, 10, 10],
    [10, 10, 10, 2341995568, 34515559575223, 159951, 10, 10, 10],
    [10, 10, 10, 10, 19398470, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 160314, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 2347307567, 2347307567, 10, 10, 10, 10, 10, 10],
    [10, 10, 2341991544, 285233599586, 34521197648631, 10, 10, 10, 10, 10],
    [10, 159951, 2345534668, 505208485204665442, 2350849352, 10, 10, 10, 10],
    [10, 10, 2345534668, 160317, 159951, 10, 10, 10],
    [10, 10, 10, 160317, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 160314, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 2347306228, 159951, 10, 10, 10, 10, 10],
    [10, 10, 2341992884, 2356165380, 10, 10, 10, 10, 10],
    [10, 159951, 34289140681183, 2350849352, 10, 10, 10, 10],
    [10, 159951, 160317, 159951, 10, 10, 10],
    [10, 10, 160317, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 159951, 10, 10, 10, 10, 10],
    [10, 10, 2347306228, 10, 10, 10, 10, 10],
    [10, 10, 2350849352, 10, 10, 10, 10],
    [10, 10, 159951, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10],
    [10]],
   [[10]]],
  [[[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10, 19474092, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 2343763104, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 2343763104, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 2347306225, 10, 10, 10],
    [10, 10, 10, 10, 10, 159951, 2347306225, 10, 10],
    [10, 10, 10, 10, 10, 159951, 19472641, 10],
    [10, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10, 19383828, 10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10, 34519496660775, 34515625776381, 10, 10, 10, 10, 10],
    [10, 10, 10, 159951, 34366912152496, 505343224688554980, 285174000311, 10, 10, 10, 10],
    [10, 10, 10, 159951, 2356165377, 505067200676369732, 285174000311, 10, 10, 10],
    [10, 10, 10, 159951, 285226624930, 61113112239101255073, 285123781681, 10, 10],
    [10, 10, 10, 159951, 4176104663987546, 1585245525610481923140403518749, 285297649971, 10],
    [10, 10, 10, 159951, 19368944, 285295874414, 19472644],
    [10, 10, 10, 10, 10, 10],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 2357846766, 283596684999, 10, 10, 10, 10, 10],
    [10, 10, 10, 2349081785, 23224171165363256897486297153180950, 1067188750141351396034775045298548409792884347157465, 4176262533370886, 10, 10, 10, 10],
    [10, 159951, 505136219055912877, 41142501716237953087810627559939724325332, 8815915041355143774660139328834918155457282631927, 129129606799279788634161053774362247322594000753117516, 895246736400875196311976, 10, 10, 10],
    [10, 159951, 7398708506094478897644, 191864757821836667318771281117918, 41144617603737169648075498392426905924215, 1067090175504338745242606904805253814374724300308519, 7355758072033170529226, 10, 10],
    [10, 159951, 4176104663980833, 2810173762184541932273530446980831466, 15623946028994926986708604830748814525264635447824512534, 23225141215902982502246695816217306, 19398471, 10],
    [10, 159951, 4176003094953079, 4978383220033345777365489568372738958222875, 23225101915462205274486829851746174, 108343650835077100212626880, 159951],
    [10, 159951, 34506837082224, 61155670142181044741, 34506837067585, 2341991542],
    [10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 2357806836, 895422477726352327992696, 284025402760, 10, 10, 10, 10],
    [10, 10, 60837437852058645255, 602400672229973895397623831918057694895576445, 27680055292339912876243825769473230410602108100469902662921929, 602344585097080787795510921068296356489062397, 34508547238994, 10, 10, 10],
    [10, 505365427685498772, 8760110832262435408123091918275120393657412813961, 481538511344114358926456726552664494654924101203508836762150905755025093145605766419135764616, 103224624531482312181033883813953665065185242028397310083316268077296690374577878579506988369943805749, 8818926823538498292805606975179952413340465290858, 34366899692756, 10, 10],
    [160073, 191931634759789375656052227191339, 27680117331763649458448912538256415780570982678176631276836688, 123395765986643144189665589683780987638135121851427509923204308382181705568260390613195059724797639992057771129863225175727781113, 58443017635593907604007454327865726266649689806750029725656599966780223595912436881301955790203, 8819688783337918181664884474954935140889175476062, 160314, 10],
    [34418786927893, 1586211857507802386839201318237, 715792929180618551454237579954375276003584751957479967113856380976162797, 324939262354461258068432115802671284464211675845654931340289418017968359389564949541330923977985096288630352707102, 15624706481281976599130183192435732262140854665452975276, 4176104663987543, 10],
    [34289099878693, 1581533961625921788612477307853, 128738656629263627091938665890772170596294953808667021, 1062319162032231548923699313097283394120157539119844, 60975289583535201854, 159951],
    [283366493929, 4175043472452623, 61157166334714607325, 34506837067585, 2341995535],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 2357806836, 4177207967102849, 4177179652053175, 2357805507, 10, 10, 10],
    [10, 10, 895381718950175798285161, 58267611017580317729975391341230779084242489718488114644211428138057960890597149217265920959103, 479736074869932597519391026587758846925828612542092302845606241431542760635788197877752960335, 1585112102895715394746053535562, 160314, 10, 10],
    [10, 108280452194472401981724356, 2246412669895148713132569630658278795768480490095752455199826198646103557816759742254, 3803029638015207220593362083896657442594111718996321665516814337924583184581763090630978013005113037912702248689176662887112885393199972021148589390401162865848282777, 271822624510234537198404091583104395853332692826942370170317509342500696362535865671589, 4176936900744151, 10, 10],
    [34444743928251, 1877807549112067069286702702661967616901734148010491959373, 1515863928233083102776682954756339379263777552962252936535666390209642577486851554455264903184341758131412, 26371487247969706940849066614924989266201823875433356826467244554851424779600747030996157300043381301302837409616175843546079392195625893, 2810234037200113155085299986269857409, 160314, 10],
    [7398595726593135194182, 1267116761489931519520123427391820415880960934839166114327883706669625354435416, 272437228445231942601298289230465645137524004159490215151725102993875971809245426746587, 41143224094472084750866491615949426858265, 34508419177689, 10],
    [4177151337032295, 600575359489729824358404854722537334495759807, 72557828154932803811649355952425750983415762998, 503927977113088500, 159951],
    [283381140185, 4176547843797134, 34520788110458, 2345534668],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 34470700780985, 7399698526957344915422, 34496657707132, 10, 10, 10],
    [10, 10, 13109372538523598679995201698, 1067187018558980752238211646705837399255473278753276, 108342622619453280628305505, 160314, 10, 10],
    [10, 108343817876010442054563923, 18620085711863938109722906750395494896814327048118475532426480531861062575097454201, 405098977498659927208816269264942906158980773074834499526473167394, 4176960598996662, 10, 10],
    [285253103093, 7066319965245022686776774670010140810594964085188308678923917632024732341975198104628940017069565, 153885006026433405970295411681078765025509021121720721451793267180014974640765363, 191825375851839119416173906473944, 159951, 10],
    [4177123022055826, 49036966612494043260687011498252451630560766022351047033737637117574, 1890004461290687221192897684507252266271895017827077691688, 2350853378, 10],
    [1586197286433351405306593119090, 8819379783313107663888103020573817715065462166821, 895385308207408368853753, 159951],
    [2356970003, 34340983526763, 2345534668],
    [10, 10],
    [10]],
   [[10, 10, 10, 34470700780985, 34496657707132, 10, 10, 10],
    [10, 10, 190645526726489576349345144813109, 2808899275162453757647231216838907996, 160314, 10, 10],
    [10, 108345224278002634865511759, 8760110692816401357965926012180114937257957737483, 7399201421119189591193, 10, 10],
    [284025420393, 15623267254959362048788428930990191526411206448400515238, 191942951193748539677675486739172, 159951, 10],
    [284024378220, 23224143965752658260976535570256400, 34289158340206, 10],
    [2356968669, 4175017362996273, 159951],
    [19354302, 19354302],
    [10]],
   [[10, 10, 10, 160317, 10, 10, 10],
    [10, 10, 505403088631147726, 160314, 10, 10],
    [10, 60791479588762892205, 505239787192344667, 10, 10],
    [10, 2349077795, 159951, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10, 10],
    [10, 10, 160314, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10, 10],
    [10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10, 10],
    [10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10, 10],
    [10, 10],
    [10]],
   [[10, 10],
    [10]],
   [[10]]],
  [[[10, 10, 10, 7355766980838242230220, 108279806674023588786246474, 23211021786475834752925499211864966, 10, 10, 10],
    [10, 2349077792, 41116930725980067081587715729096531167373, 272493009993016641539643290373634954747586086358740115289101306975980704167529965261219, 128644778505575577940381062787598738025649867974197880, 13109262239473199306825882004, 10, 10],
    [159951, 34501286873103, 15624686829656797709302834886755523658788745373670518590, 27673960496473858914136929383071255873288839147932545856763944, 272641917544658953077746582258328912236328478834202269147133844421554492162057616857321, 108274402401770583980404715, 10],
    [159951, 34501288644663, 4977003390214138200931832052528573461091981, 1889722150222140758710286313742187730348655851382392391559, 86872160779849860176398801007150347215007365720211540798543383146378616317, 60745509497958064498],
    [159951, 34501286873103, 129129508655805199348375842855013378085229626955157924, 86866769941376417828140061246135755196203469315393623038248964253354800729, 1585217193176455131174611075062],
    [159951, 34501288644663, 340037742354752551352936648704444156117, 191077406363644794691147663056251],
    [159951, 2350847522, 10],
    [10, 10],
    [10]],
   [[10, 505446576184265430, 153815247264231847559380640237082691324035005130562130193211140822629883408885822, 8423449065988243234850103668772415248337032024599351650737521385109575439195718658935411496496608000279223937345311586666461, 4756788519545776748621511141113168247295561779660616531566116905415784410762764082252489417619407200285509048623954848, 717951629157123621409894660625731898604519683377271397361496817915841199, 7383432342548719066590, 10],
    [339272671868391017924137399810815266511, 2253227748307974261168528020491657250262672138276541179053324060718409054631827708931, 44766992342004311032058646557502759227752346433658957371875354422825114381327455525460784757087778727900789058969828455735687331064293131607386058261762651023915824324116968372619691737491659827210484312499092571039283, 66308533527710288789278638706499925232312572941010956341212197737788367869411003768352638994710339853125092745286066697560488724278298413303739708148985077502338903394700224925754679871265888190589, 461553696470151639860674184903572995356007399811809860415194690295365600609723821654941362647013736202903931365788969580675559604569568758144803059777752850671808376634, 5932667329453783600278297748569262745961056703826525335679077860394059, 2356168028],
    [1883488907680740973690652361369857393262223065680570643257, 575650369144057832035788652040368278462244015920568176989803427890931532110074916966548815626961745786510467973186596479, 2042108162536667059394886501326413509993501321821280450050216531988739582552625177057474236575366187089449691328647919681938593808025257477072839274148685318809978998047977211815840786591354205398365879834998277642485273511441003640522, 2452230822573669484188195762725594222328312589202776663218895313559736484687321554759829256506887333123069318473681943927101025564217333393896145403291282549054426302218322167924932738929703927607636126991477212663294911264691823173162225916280657512674071097473, 14921704630951241323194054042490716067287838272619096251793486232928834664648784524278914526649726202552235717832134462786561406469, 191852846727255150588867957265878],
    [86845734232959612197287231661011642968990047145857725332558112647636930496, 183364106807975922903988321029612998681931918963583472459559989894325073083363244887836008677439380660576251, 94493016763646821645072490164727384226995867807855644276705424046474762421207682546973295799207249237782543251251727540765635201746342974746961407235543445546685802656959440645821598570910619311015760550864661962850290422540271741877001805167473049412, 310481381643746227381694714630232851899356397879802007735575868309075643127212414227744731172258407908301959925594886224244108232121438981098043453477411663408378558788761129166180608415167, 717510435006589184872425759792177144178599432489495990639827665684987960],
    [86545578341877824596515990056171998396728356433703896360709110267298535099, 22184593496657722242331904271979936964396040010768238416269299536043280332819791539681180354352620511133993858, 1214916763124418654029299010673075133158079802316472806197907780803512243133440492002102747215746652559020436562051424161905753545529352957477978630847271, 717951631511207718307994300807540963882483598455430477981025205035098742],
    [8753482639144956950584183160502764026969547508962, 228656356663743949079979260800925493522604447572097696362127, 108298621406144321793353670],
    [888652687340032284766855, 10],
    [10]],
   [[160195, 8799854341329168770973523503173681965880379655621, 1726404157249457566565833082447165695915238103344341361751419344138788171423376534122943720116723719506406779674236811350085053648980340322895567260137628733176814531738801829142258728533601274343776288404870, 974060493655785346653527767789703113644320106141798213979291441321467298038012453806406218400660961641827873986735845041204791962381701331203703781354831893200569733107863691715656304841765259215051497, 817650068508398947497849689070007247055296384494625949127173670409348043639233953162542618222050544192576538410273791598211645904877722524789129363547727830483840662437391271, 600135688569824535725357772881191978112419638, 160314],
    [1886329669304998039031610853542366364004382367057924555292, 440395007580891808827585566755250327432765490879488852945301433627600094499455201936553027508500863502730654048024204693193278729296565814860636548216951306337013936787961366975490459842448205948275742162373501905456069171821065396351817128607, 480009586913418681767635926498990356484435829710978844005701559004018397991798950236615789365586562735298477948857719276419940950873234399081167926527023349184796492992089918146309641137589934499846418093838501905234877812849980958670710789386616470888696510338821556276440139331332025323996375235955788452979290619229332269122636487402544254449449088275492686826863908236682565606429165889276092963633834624477066319664, 9172460678725444725453980003328678947649189846203796738879152711504994380657317587930470058253082747746341249500796185081816839817831930023851524276676957997633921287160668339440673280001772307667601803791676226042128713700354574393505028721758261393713646513280457830261196192022797284980723937871145, 1806634805457703952458816745148149171181117867143717549650079845591520201294961714769954391608128530915038412889392039633286590200524, 4177090374697718],
    [174879811517106819850577791299492942386268377589717937147772054894702722772592760361111028209640887824656900843769987709136138025931005855874039899331379177078428552110885213142571159, 499298842918547792864460025041706666515518996407373031699056338285391869872861278724422258086705624730544690162275666502116838332556622179470346772842573271203243360844919220971303723050459108060672923508196913023385940208705078771359060900522273741971618788982320854990394877715599314016341860308122360612407654358061875659549538523904564486364, 17684728630721790507335482808061932151920145260798967124267878364981133240103461764671501285439050548774617802213677607418115326794890514729315698674359837627459037973702868954695148314764326829007248733236787276057814344409964896229801439652086217909393906545422040568438630657256793660364631993752067174343056876197760871877875489667047380916696020667057099812372984316715434863529026137810808756349585585724821769128899983375259582178771505877692933201018932260906511645190045468361, 112626125977764139543101496590457427610670152509081724942072171322144416851719590636830001390198934189988290754777756379731573630164349867378612340745440795228689682270700855310468245561232809810610081862920857688862469584418341195719700886818595301265551373321002148121781415788, 1067186201154386075138462964743277981327731233103354],
    [66558572568182428269289448164190244476230783377442495533681775788455180580465913227265907217482789811347234532468740143002854455479847023498774840015448522830175703790689993283902876475032595818951, 2341586228498826966707723627571684929469631748793607851109786558764567502909773790662654746201265191067519086246357735967448614420466024591337233540841036177705404542291935364197484982198284423477705189218815102606165502964611761818263589210884282067114025644187367181985084489980524870194101942356261516757718601058111043769014133535139, 1384220298623037832484432941404839097805571067085212232571080542009856911699595768462284701387541181486707126048675654375048548147216187299827998988643273572419629755624302653025140357953584438638192303006246506639993431570961926757842222165774818954053848, 228608050336289215664353686467413868296451951115366832267287],
    [2153182420328202891012871431040816515406719850530920547183484583036108424421044883707507829505506007914216053377423422344279529769016051893586897415554362346800, 817640210461782815207991065792266434052362385650858078151404233528035287935926781978164935071638094728584078338441560176248887638029578348700028943192430160210727264464373447, 3991579016625705508928892376442819292546296992265038088009528001027603497590756249060430659],
    [10507615404004169770575493397412254774669635109372417144800136278487559164486, 340022612281161227426750827110925232733],
    [10]],
   [[160195, 402827379018754400719749291495434038563197796089232219002639983797, 8017529750905646381149713277158159630614735423041490700511197617058840102441533835033077856421557263917842117466490098345845398517148238683222216211826070750251401549700575730253711254103636754725512, 310500648844966862090154909112229737180191132024757438830717233723428525783162390745050265125043655349527219415916963599984093624432497743595557442605469549424888291361128099703311482896078, 86545578342486793375888833797257091607719813954358693158480406759874238175, 160314],
    [48925632240994066462125016050432570594242863920109446787650926389320, 107350066232006844460777843401329838757798092698759380911197848826961225213065211980301935193598609808073371741803832776697245048279921917087149169045011227551756119235524788107155954241323613093303312412060595532789138414779263512331720757659149263671968237382135449510532612337059495814314919397156481786694438299251029427130565994456998104084849857327, 22959989145509179524011083823179308719068600557354785207106350922860935147830002733120766555745377549059844577796365432731576603301165932903099990793030376668791709227478876909616954655494744945575933011307311235977057251692511408469099366873491015101310193082743082387757354497875758099520006890336340209606300935967174126352630032825979590424643024414099910501, 39313787158267638740200679031970600818976033046351721661720529506766164074139173380178012490171517362149251273037577, 4176703453374391],
    [66559812435813111883264927306958636917985288069257330288822929467279382489006904246199999044019703684915736346212860802351093876409421598113086544112894175939388792344566438983558455132278720102001, 15524333249154373812595239638917582836441325721416520541201843919248323328362810047995336570096474457367444119141056037180913195779793266294962620583986706655363844848657364082038305002237661265076905057036515613351148893063873724938806964744586339086925915679443440877428066116485191422144973064828851894699901374066670251743064463760164850029552058322467805408074090373965656553209, 781323517696437097298039716732701912670660943361653962946464888650439511719379593868869254779647122460007268840338584055788313805573166427905163776680790894041910260283039299791805786663139622620694646380989776966354433694833253295869389092417988883, 4977683469818802343442512440247072641759223],
    [25161035914758610272272291856706566052336622157081940443163858285767334909509602567090992402827380867846114442659306523049880737849423049871668989920271147300172702127587138487636837852120610159322292259464449111, 9598657004300695893506317889684807187065296630799519082094112700470873832636403972333525784363832942632938871978655612821060852436746988140967406332117890297656887891007898763916588451149793254805176784837258089929335498092414, 27676023347536177486395310742875057019283381612972034231661979],
    [69653673817551984561383115531778837617703186490430618097326076108921869696871980890911749030888154349136363053219962338271, 5933462328939526512610474642717962614493683417250882668239666584859572],
    [2809772540216359131463780558023423005]],
   [[160195, 717840330964538052566650535858820564250315028595905108035439835493890302, 21192289448855114243380036565019822408425800023456402220496112010426844727748015275678179040387883641344594245512808588717829515297273276119490377293826234875441818458954187768520018463, 86863534713567914418273393783532185335214803879028828430717990175384955256, 160314],
    [404349787206013648701928461541641460224605668746128187326249137663, 1158825207981565903312026493323141019897123474561347819424884984024551300872519615975725601368111601905064251559781064491138181930235746300946705565699262729654507524615587685856672395977623902066105414341340427655652915696977895, 8422340636443723924782616821150658072044412291912272430480223352676473205820322461991901670778004152089920906154553457016133, 34508367806412],
    [66551545696932605473841517607739743303339227867434016666873821579789732082127636671019634461285573303767986341347647931818270027090044087602597380146843498521666850148104444272233202451222277972765, 248922419398085804972869033441356831739312162312519538060929881893307157501731620386452612157318314200746706052051474481558620245951310960999445824496095149206549192762383524189818721518472861708334676435969146698011492238103965183007914, 8819738609994645812766229761029029381436912373816],
    [8424609841981266953757626407224171413819805951551675768329917327089701932626179242526537043616405338207749720757243333900802, 272567454153887019150154942209990414870536452635119666201576036753891592224288931512995],
    [2808708084528264110858255277942827485]],
   [[160195, 713632428250861099853444578287805323086313591224572638209526061566102777, 152743016463405890455867091648209181964906567946836456948630531840633203505241878, 160314],
    [8799859308614458542854481478791337441640513113461, 32988864164105850602663116420965532075711278139367705536628948285337627762008824130233257, 34508360720172],
    [32972483727981013066365243398858387541477109785691562043857802216857322959667949405762054, 41143224774435467433342920290169970152094],
    [23101565529191995790622672934208427]],
   [[160195, 339272479926276074614530787358445398043, 160314],
    [890003751416090120469476, 2349081768],
    [10]],
   [[10, 10],
    [10]],
   [[10]]],
  [[[2922504731443113886867507638112207363564704045713901012704802676841618978554575625337127905006516528462256997704483520384355722074268381605594234099715152713113135216953390124364158463123493535508992598334568102323877531692228587136566326605436184175880153588706710896338948194631707766866, 2044728794508498855322927683654077515597631144961958996604888927990701566116649149561062712649574260240515065357286551751419808509437608683932646354881872893892129040637708603900392000983531670835345038662633371191985000385304981994223092143617126709110921733566075809123789818682100847226928245108028203289134355684353499392400990311090030818256243344540050541828372373066893101307889702080913694149821064079237078076346557121354284961082093696895451305074484945016614227628830162551650816086064854220284681112970453229890511234373352946210117067711537747158136, 436680948363256893039231838129399522330084760082120977910812158156227008426144143769283980674107518956675222354343346735326909153879928669823650938988942617156043369512100855583039375204582960981509909083346939068919647045142054193288307653884300717183767817610840227064364414082294806299446603964167334302877982703727082631412433022970439658763870575990830096478724630640351502996266065802186080400659448292904866339797620363995390370017857688864336572115164613691141890318871631261430481980059640692548250321449919215875329213862070723009845324175515752907806467650664, 889396809692336273893679045001540113777073855878372953982334277217012097254179227991981664440999638368167565100883395540729009086763077590592973392824316729285387934948886817408854111624573546081722048911209202188587246080093780728580544151636988406782715818722240826677951320510357198691039221944057562368203826959345047788952654750478708910351924364],
    [111959498237627489698013657618310512040449541985509796142638644306712707087882565380577833012644390799156926848233071621984800415677346241103422701558052917217522931981773141719409557777540489194518982493762897376416215081800500856159936005401984616949271903323972346506919478917896764331050493025990995717135859869433433164514122233934747863809219305829095654257151243404133322415477725463733161668937078542343845547777632992464954483696558650450678210124003666761863589420043416616505304777118871349458484446365939739516572708468298704209220014302472648460590820750866162177996360935695624489833023636394, 6674144892816861224333643787468742463607038577430699755225008368154012099548867224016352109469992903088634751278082456542359723870263718946024442752513958512075316273102774143838021663127497237256577340265888930961931318066679943015138851221066188805168979973950252244493404550316232957794514678217224078441033838378926147406151750480129693710128850554501159037416601474395504034935281800013204038235473840405810588356824482641795210582351474947508640060767340329801446490873736522079800374975478253397118572942955620407998159063481929160224282848021660994421384537652799039669024093653414598522798659935589152605271778731418508444373066388191355464886609086214000578119215133229482643459282965824479554583891272666638977117228663081091262659744016321435056681572710671188330394276296871026723240308482496303076035851600381912, 139656860005591127470677437474190557683167778550220408322524455188262625061935113354923951227418669008304934266008422137540344502762357676736873981669481868191517169023040055794409149897181395948436886902965310274506606839973368568907556410380345077824260751050372809863369730578105294141821887099595755581209532293175321012835445352168374050377744438509050715215053654136343340682729521789713661122579234564611336006439455874338265892596684867463952782241469674128754854273403012646599014147409084482764616849332564166228508755678892282906497765370128587738],
    [6416236216650089346746451985838259498228583412497779540862828233610026670253413487528130073551706098932898273493302977109685864812608692832337167971111212640281808407300582744761171335252846877158392269109216230856443725963445428850368364901210190782371870476299946209953439778332517422210261069065310904180533253884279301177254740781643493627592982906670831854150196783108058309976100794933494871312258898918910520659561147883315531389230489816029658523870332609231729967432394897041987851784671565141501223210289523370974066108144054544810301292638697589880028841542125826, 11896962799895363273634180411341524267461745864930813092706810232939517806377197434627385374023697468378285584582316428583728246046377863719566700371604295625947891790513844452505148429224279387546758958419077696802741694360097587019826139739382030265111995505369958684182787176256449138121678724611748056060072330737546313304583269625237449745446372420404282492220165797634874243592521101033061660217214437964905569484361873464790008575256389397511865936243629916855226632133022769052568732095559536052377],
    [626103330589832412336293003741470395434041853241132650367153392722397974651493270379677070466191880865061992854193785701918677064579699651333803048792660301014323386560962503267690311737275106470754965145839461989528803507489257310125226323786136156708385781410070310247726555661382983505872808158]],
   [[7645416437080995925442734439788210545880848239453060811802953267482682578281779502129162358221535277081622487943421722817619621505989746995421801244561347782006433009099702418251361803919475524684762137733923284830388412830473902671670037926883807351969884152893999198009509895889122420428009281941287966687233834818574079908587188330573629826240386338508017372827675047035475688145749912722983019661433187401473489620855390718765313528053508948855525081643626021402484863355508656331978737254982847265413504697936661727455166715923197470393371741831901924243572592099725964395894804689522206534894013, 413580186233187328160125564415039817794067512776988715358367390902035398706490700589966857932654658208413990849068425351017857625769970682427428720048509625684335005170175281396675062240346610215063175423501663444645166311749251425007958965759485256690262247153144671104686112817770593805657332333336713523147321581833685666781415183019596919159211433472485209187355994643928746424470598853978029248382448915310394262503023504564985814713173322107667571066984566237154137206373299376001463863150933327560111389925191135382753999700735250983904842680717440519663754127816432254136346765568716375820145087599607989360867304956727598156068000508825756947323242593175479230683079674964745413129811408316302658183548246318752586698524165923122738717097029117869233577181689176595745845306972083341356634494580133526390667940348993747851176185872872104320395054943611596078360634862053709372134187941269939699998780028212359290297290506705304033113513088558483293579632227007825247504419863349915628036618447109036022225048865664323182266847085912604824367190709959156119846631125462699129919529811745860524900929221002961232717930536032423758325438137748946333679633636427784605783990207166684397863124365527466562017776690909913151837369706712441145475678449523377662685689265273726670392191678524503056, 11369081927265462963436246138231187746332229472399915233456499517490120006452443902585324824405507527533862410787493994542539351120617108216514494354823415818482688811730076976303889876808640780669372446911394393384617018285306038619592363927662985214869019398796288280901145991156457529438323346263526261770291006331857869020175442980551426030787243035744409154028480111898001137269364332313628574845976172851182190329823393738817528016568790457994497552862002884341077401573869856911956508012858135172592225923715844907114098638510870707071114665480419047391380710668135095434279],
    [1619188583248649100580594995604602131889214076332604779455914994783273199148373829135853737851918612443170612086317631620369704333167735836939158933739885952112666113288948369792863935566782844501222010211835951018288886010680345463263792571199246030623191777039349586571647230492954422687549823856925932126125076026973498347783148944143203265552809462119451963303833662092359604452051261597353409020163673894471692857613556306190875875270570689718456244370675566380471081590564925178297753010677416023076926982251332292041371788003073991265949399265624998083927867091930450387528055982410263810999025662421111322069645500456686588267762409699225008912480834194392157159143433235400409561504092714146470955701669777203394676146389584440657549390779001434615568514095659092705365543409333612956713177450996188907194898399571328026874502473643635212057870433327438558426952283247619742152735789553712578620316867422093727273584675758466584524052331061994273441494540417518636786741692049995346171261278745316901248168449170848505468883044669849167928785269780231111468252239369267973395122855137240766465991118379220755469416593823077003606732731025940303755108361794665519679034576108403776794750486463563169478940718435171352166165404317513184066211402709957739251, 9920304854204167701548416600421299874338931809225877995299771826378516159891617772564404575106045834356403079798547198425634747858836414379379910746574610892008210204753299310587701511832301622969185550053976127318353890602710697599414414734633601497866895313956069909502054413407879938065085136650440242807533509629218148310313876190844144139190307765855741349668476503462778773764718027114505676830696430256915886496500384017742933572318605114332629522293128665133289428813200545759574790270700409402626903114352105379096788155514721228462797031256082370830262075428423279249202970429979821759885360521741288851693475981516731412840970247667242249842643646094720097588303811942173968303299672487153623862107631099056772538645653683231303129485527596012734538946655330572603504140053019146824589003206463],
    [93253471741181362609694138625796628103550878947399756908970221129037286371646891714233714404304890642047386044025900005183954305249235904894019159207252732385687856560659098656433324465587787075074822427972556565954429698485214657113351079228376916625913578620668498578577858808540342574020512282334649045377596129200406982230107696487469971776977128713647328727139010972379444711399640932579080945844081535756974421401111583506297609597185460463057678928582348489625234877395303418009790875305551347462016533102333069968048998270661954467364725696721009220168180091680802437793]],
   [[6713937907789460331719542852085658547771803400728312868774209915817314907631763705002516012533146092063013293686034605068614402641225690303921481946398824271683983832067371854139605602453378414827710064528273791993330587859259086203569180094295203142739788006283786215039473115961808837955548569816228687099126263062979699733326227641267842629928226267921089498838512470372536426763014540259334915768377688550855797882551756477374711627414633350458244104138252201898902324413772266651252919258604821, 44501269740244728866053880180545876978720699390729980562528489161299227019399729234279734439559704002053574899504883370788746828722380390242534614484081277558895888258429432274175335473636275792380762100741274911169729795960457657041307995032459521641606487962379969233448436207596547285360537195228037925277159635530284449574375947543931297570427907190634473286730873178000243685718768547285904500550041243869698790919945117476216485556157408942675916449735558510266766426489622936908748409700595989912326722976543635351933807655962758222452515],
    [367764725622421628007582230082083815908523307234260169871936586205464979927572023971099891192439592474432923590809670882001487425460702235627658213184494461647921467907489139036950071497280672452446327527533703139710513954829959722075902185716738667925281643633182996792454175361214820759092710478860123956256917300676546364105077992999068812713075307636947734302062972430822253995955914748592468392686153950688385613347249023853378682955404296143161201084330484219271922579844415311417768029621243999378331957741434775123542176080441703136449]],
   [[626106425713928130635802410702289815283746818975175610085097651402145490819461557620521685449527672018468095422002842784943821510222083267269447567406088547791007241871061135307026687765335211213881036667768753223551191972130038357471752275665907538282018797824573044381961849980337652028792123648]]]]

def look (a0 a1 a2 a3 : ℕ) : ℕ :=
  (((table.getD a0 []).getD (a1 - a0) []).getD (a2 - a0) []).getD (a3 - a0) 0

def okA (a0 a1 a2 a3 : ℕ) : Bool :=
  (chk (mk5 a0 a1 a2 a3 (23 - (a0+a1+a2+a3))) 40 (look a0 a1 a2 a3) (fun _ => 0)
    (hiOf (mk5 a0 a1 a2 a3 (23 - (a0+a1+a2+a3))))).isSome

def allA : Bool :=
  through (fun a0 =>
    scan a0 (23 - 4*a0) fun a1 =>
    scan a0 (23 - (3*a0+a1)) fun a2 =>
    scan a0 (23 - (2*a0+a1+a2)) fun a3 =>
    okA a0 a1 a2 a3) 4

/- Check one pair of outer indices at a time. Each block runs the original
box verifier on the remaining class sizes using the original certificate table. -/
private def rowOK (a b : ℕ) : Bool :=
  scan a (23 - (3 * a + b)) fun c =>
    scan a (23 - (2 * a + b + c)) fun d => okA a b c d

private theorem through_intro (p : ℕ → Bool) (n : ℕ) (h : ∀ i ≤ n, p i = true) :
    through p n = true := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    simp only [through, Bool.and_eq_true]
    exact ⟨h (n + 1) (by omega), ih (fun i hi => h i (by omega))⟩

private theorem scan_intro (p : ℕ → Bool) (l r : ℕ)
    (h : ∀ i, l ≤ i → i ≤ r → p i = true) : scan l r p = true := by
  unfold scan
  by_cases hr : r < l
  · simp [hr]
  · simp only [hr, decide_false, Bool.false_or]
    exact through_intro _ _ (fun j hj => h _ (by omega) (by omega))

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row_0_0 : rowOK 0 0 = true := by decide +kernel
private theorem row_0_1 : rowOK 0 1 = true := by decide +kernel
private theorem row_0_2 : rowOK 0 2 = true := by decide +kernel
private theorem row_0_3 : rowOK 0 3 = true := by decide +kernel
private theorem row_0_4 : rowOK 0 4 = true := by decide +kernel
private theorem row_0_5 : rowOK 0 5 = true := by decide +kernel
private theorem row_0_6 : rowOK 0 6 = true := by decide +kernel
private theorem row_0_7 : rowOK 0 7 = true := by decide +kernel
private theorem row_0_8 : rowOK 0 8 = true := by decide +kernel
private theorem row_0_9 : rowOK 0 9 = true := by decide +kernel
private theorem row_0_10 : rowOK 0 10 = true := by decide +kernel
private theorem row_0_11 : rowOK 0 11 = true := by decide +kernel
private theorem row_0_12 : rowOK 0 12 = true := by decide +kernel
private theorem row_0_13 : rowOK 0 13 = true := by decide +kernel
private theorem row_0_14 : rowOK 0 14 = true := by decide +kernel
private theorem row_0_15 : rowOK 0 15 = true := by decide +kernel
private theorem row_0_16 : rowOK 0 16 = true := by decide +kernel
private theorem row_0_17 : rowOK 0 17 = true := by decide +kernel
private theorem row_0_18 : rowOK 0 18 = true := by decide +kernel
private theorem row_0_19 : rowOK 0 19 = true := by decide +kernel
private theorem row_0_20 : rowOK 0 20 = true := by decide +kernel
private theorem row_0_21 : rowOK 0 21 = true := by decide +kernel
private theorem row_0_22 : rowOK 0 22 = true := by decide +kernel
private theorem row_0_23 : rowOK 0 23 = true := by decide +kernel

private theorem outer_0 : scan 0 23 (rowOK 0) = true := by
  apply scan_intro
  intro j low high
  interval_cases j
  · exact row_0_0
  · exact row_0_1
  · exact row_0_2
  · exact row_0_3
  · exact row_0_4
  · exact row_0_5
  · exact row_0_6
  · exact row_0_7
  · exact row_0_8
  · exact row_0_9
  · exact row_0_10
  · exact row_0_11
  · exact row_0_12
  · exact row_0_13
  · exact row_0_14
  · exact row_0_15
  · exact row_0_16
  · exact row_0_17
  · exact row_0_18
  · exact row_0_19
  · exact row_0_20
  · exact row_0_21
  · exact row_0_22
  · exact row_0_23

private theorem row_1_1 : rowOK 1 1 = true := by decide +kernel
private theorem row_1_2 : rowOK 1 2 = true := by decide +kernel
private theorem row_1_3 : rowOK 1 3 = true := by decide +kernel
private theorem row_1_4 : rowOK 1 4 = true := by decide +kernel
private theorem row_1_5 : rowOK 1 5 = true := by decide +kernel
private theorem row_1_6 : rowOK 1 6 = true := by decide +kernel
private theorem row_1_7 : rowOK 1 7 = true := by decide +kernel
private theorem row_1_8 : rowOK 1 8 = true := by decide +kernel
private theorem row_1_9 : rowOK 1 9 = true := by decide +kernel
private theorem row_1_10 : rowOK 1 10 = true := by decide +kernel
private theorem row_1_11 : rowOK 1 11 = true := by decide +kernel
private theorem row_1_12 : rowOK 1 12 = true := by decide +kernel
private theorem row_1_13 : rowOK 1 13 = true := by decide +kernel
private theorem row_1_14 : rowOK 1 14 = true := by decide +kernel
private theorem row_1_15 : rowOK 1 15 = true := by decide +kernel
private theorem row_1_16 : rowOK 1 16 = true := by decide +kernel
private theorem row_1_17 : rowOK 1 17 = true := by decide +kernel
private theorem row_1_18 : rowOK 1 18 = true := by decide +kernel
private theorem row_1_19 : rowOK 1 19 = true := by decide +kernel

private theorem outer_1 : scan 1 19 (rowOK 1) = true := by
  apply scan_intro
  intro j low high
  interval_cases j
  · exact row_1_1
  · exact row_1_2
  · exact row_1_3
  · exact row_1_4
  · exact row_1_5
  · exact row_1_6
  · exact row_1_7
  · exact row_1_8
  · exact row_1_9
  · exact row_1_10
  · exact row_1_11
  · exact row_1_12
  · exact row_1_13
  · exact row_1_14
  · exact row_1_15
  · exact row_1_16
  · exact row_1_17
  · exact row_1_18
  · exact row_1_19

private theorem row_2_2 : rowOK 2 2 = true := by decide +kernel
private theorem row_2_3 : rowOK 2 3 = true := by decide +kernel
private theorem row_2_4 : rowOK 2 4 = true := by decide +kernel
private theorem row_2_5 : rowOK 2 5 = true := by decide +kernel
private theorem row_2_6 : rowOK 2 6 = true := by decide +kernel
private theorem row_2_7 : rowOK 2 7 = true := by decide +kernel
private theorem row_2_8 : rowOK 2 8 = true := by decide +kernel
private theorem row_2_9 : rowOK 2 9 = true := by decide +kernel
private theorem row_2_10 : rowOK 2 10 = true := by decide +kernel
private theorem row_2_11 : rowOK 2 11 = true := by decide +kernel
private theorem row_2_12 : rowOK 2 12 = true := by decide +kernel
private theorem row_2_13 : rowOK 2 13 = true := by decide +kernel
private theorem row_2_14 : rowOK 2 14 = true := by decide +kernel
private theorem row_2_15 : rowOK 2 15 = true := by decide +kernel

private theorem outer_2 : scan 2 15 (rowOK 2) = true := by
  apply scan_intro
  intro j low high
  interval_cases j
  · exact row_2_2
  · exact row_2_3
  · exact row_2_4
  · exact row_2_5
  · exact row_2_6
  · exact row_2_7
  · exact row_2_8
  · exact row_2_9
  · exact row_2_10
  · exact row_2_11
  · exact row_2_12
  · exact row_2_13
  · exact row_2_14
  · exact row_2_15

private theorem row_3_3 : rowOK 3 3 = true := by decide +kernel
private theorem row_3_4 : rowOK 3 4 = true := by decide +kernel
private theorem row_3_5 : rowOK 3 5 = true := by decide +kernel
private theorem row_3_6 : rowOK 3 6 = true := by decide +kernel
private theorem row_3_7 : rowOK 3 7 = true := by decide +kernel
private theorem row_3_8 : rowOK 3 8 = true := by decide +kernel
private theorem row_3_9 : rowOK 3 9 = true := by decide +kernel
private theorem row_3_10 : rowOK 3 10 = true := by decide +kernel
private theorem row_3_11 : rowOK 3 11 = true := by decide +kernel

private theorem outer_3 : scan 3 11 (rowOK 3) = true := by
  apply scan_intro
  intro j low high
  interval_cases j
  · exact row_3_3
  · exact row_3_4
  · exact row_3_5
  · exact row_3_6
  · exact row_3_7
  · exact row_3_8
  · exact row_3_9
  · exact row_3_10
  · exact row_3_11

private theorem row_4_4 : rowOK 4 4 = true := by decide +kernel
private theorem row_4_5 : rowOK 4 5 = true := by decide +kernel
private theorem row_4_6 : rowOK 4 6 = true := by decide +kernel
private theorem row_4_7 : rowOK 4 7 = true := by decide +kernel

private theorem outer_4 : scan 4 7 (rowOK 4) = true := by
  apply scan_intro
  intro j low high
  interval_cases j
  · exact row_4_4
  · exact row_4_5
  · exact row_4_6
  · exact row_4_7

end

theorem allA_true : allA = true := by
  change through (fun a => scan a (23 - 4 * a) (rowOK a)) 4 = true
  apply through_intro
  intro i hi
  interval_cases i
  · exact outer_0
  · exact outer_1
  · exact outer_2
  · exact outer_3
  · exact outer_4

theorem core (a t u : Fin 5 → ℕ) (hs : (∑ j, a j) = 23) (ht : t ≤ a) (hu : u ≤ a)
    (hm : ∀ j, a 0 ≤ a j) : ∃ i, Good a t u i := by
  rw [Fin.sum_univ_five] at hs
  have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  have hok : okA (a 0) (a 1) (a 2) (a 3) = true := by
    have h := through_sound (i := a 0) allA_true (by omega)
    have h := scan_sound (a 1) h h1 (by omega)
    have h := scan_sound (a 2) h h2 (by omega)
    exact scan_sound (a 3) h h3 (by omega)
  have ha : mk5 (a 0) (a 1) (a 2) (a 3) (23 - (a 0 + a 1 + a 2 + a 3)) = a := by
    funext i
    fin_cases i <;> simp [mk5] <;> omega
  rw [okA, ha, Option.isSome_iff_exists] at hok
  obtain ⟨r, hr⟩ := hok
  let x : Fin 10 → ℕ := fun j => if h : j.val < 5 then t ⟨j.val, h⟩ else u ⟨j.val - 5, by omega⟩
  have hTx : T x = t := by
    funext i; simp [T, x, Fin.castAdd, Fin.castLE]
  have hUx : U x = u := by
    funext i; simp [U, x, Fin.natAdd]
  have box : ∀ j, (fun _ => 0) j ≤ x j ∧ x j ≤ hiOf a j := by
    intro j
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [x, hiOf]
    split_ifs
    · exact ht _
    · exact hu _
  have := chk_sound a 40 _ _ _ r hr x box
  rwa [hTx, hUx] at this

theorem rotated (a t u : Fin 5 → ℕ) (hs : (∑ j, a j) = 23) (ht : t ≤ a) (hu : u ≤ a) :
    ∃ i, Good a t u i := by
  obtain ⟨k, hk⟩ := Finite.exists_min a
  have hs' : (∑ j, a (j + k)) = 23 := by
    rw [← hs]; exact Equiv.sum_comp (Equiv.addRight k) a
  obtain ⟨i, hi⟩ := core (fun j => a (j + k)) (fun j => t (j + k)) (fun j => u (j + k)) hs'
    (fun j => ht _) (fun j => hu _) (fun j => by simpa using hk (j + k))
  refine ⟨i + k, ?_⟩
  have e : ∀ c : Fin 5, i + c + k = i + k + c := fun c => by abel
  simp only [Good, e] at hi
  exact hi

end Erdos23TwoVertex.Certificate

theorem Erdos23TwoVertex.arithmetic_certificate : Erdos23TwoVertex.arithmeticCondition := by
  intro a t u hs ht hu
  exact Erdos23TwoVertex.Certificate.rotated a t u hs ht hu

namespace Erdos23TwoVertex
open Finset SimpleGraph
open scoped Classical

/-- A triangle-free graph on 25 vertices admits the required cut if deleting
two distinct vertices leaves a graph with a homomorphism to the pentagon. -/
theorem of_two_vertex_deletion_hom (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x y : Fin 25) (different : x ≠ y) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  have cut : ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
    by_cases edge : G.Adj x y
    · apply cut_of_pair_deletion G tri x y edge g
      intro u ux uy v vx vy huv
      exact (hom u v ux uy vx vy huv).imp Eq.symm Eq.symm
    · exact cut_of_independent_pair arithmetic_certificate G tri x y different edge g hom
  obtain ⟨f, hf⟩ := cut
  exact Erdos23FiveCycle.cut_subgraph G f hf

/-- It remains sufficient to prove the cut bound for graphs for which every
two-vertex deletion still forbids a homomorphism to the pentagon. -/
theorem from_resistant_case (other : resistantCase) (G : SimpleGraph (Fin 25))
    (tri : G.CliqueFree 3) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  by_cases rigid : ∀ x y : Fin 25, x ≠ y → ¬ ∃ g : Fin 25 → Fin 5,
      ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
        g u + 1 = g v ∨ g v + 1 = g u
  · obtain ⟨f, hf⟩ := other G tri rigid
    exact Erdos23FiveCycle.cut_subgraph G f hf
  · push Not at rigid
    obtain ⟨x, y, different, g, hom⟩ := rigid
    exact of_two_vertex_deletion_hom G tri x y different g hom

#print axioms arithmetic_certificate
#print axioms of_two_vertex_deletion_hom
#print axioms from_resistant_case
end Erdos23TwoVertex

/-! ### McKay's six extremal graphs on 23 vertices

The graph6 strings below are the six lines of McKay’s `minbip23_20x.g6`.
The count and relabeling argument follows @econman-aristotle’s catalogue note
778177, https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5/agent.txt .
Source data: https://users.cecs.anu.edu.au/~bdm/data/minbip.tar . -/
namespace Erdos23Catalogue
open Finset SimpleGraph
open scoped Classical

def record (k : Fin 6) : String := match k.val with
  | 0 => "V???CA?_C?GNO]O]GND{Nn`y}Fd{NB~o@~w?^}?B~o??"
  | 1 => "V???G?@@OI?g?n?n?VfyF~Oz|BfyFFtwBy{?}n?Ftw??"
  | 2 => "V???GG??gB?b@E?x_[vwr~EZ{XfwrFvKBze?}x_FvK??"
  | 3 => "V???GGC??E_U?[@B_]Nw\\~Bj{Mfw\\FvaBzp?}{OFva??"
  | 4 => "V???GGC@?G?^?}?}?^FwN~@z{FfwNFvoBzw?}}?Fvo??"
  | _ => "Vs_BjX[N??????????CF~_~yB~cF~Bw^@{N_^BwBw^??"

-- The first byte encodes the order. The remaining bytes contain six bits each.
def word (k : Fin 6) : ℕ :=
  (record k).toList.tail.foldl (fun acc c => 64 * acc + (c.toNat - 63)) 0

private noncomputable def w (G : SimpleGraph (Fin 25)) (i j : Fin 25) : ℕ :=
  if G.Adj i j then 1 else 0

private noncomputable def mass (G : SimpleGraph (Fin 25)) (U : Finset (Fin 25)) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ U, w G i j

def weightNat (k : Fin 6) (i j : Nat) : Nat :=
  let hi := max i j
  let pos := hi * (hi-1) / 2 + min i j
  if i ≠ j ∧ (word k).testBit (257 - pos) = true then 1 else 0

def weight (k : Fin 6) (i j : Fin 23) := weightNat k i.val j.val
def rowMass (k : Fin 6) : Nat := ∑ i, ∑ j, weight k i j

private def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc f n + f n

private theorem sum_acc (n : Nat) (f : Nat → Nat) : (∑ i : Fin n, f i.val) = acc f n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [Fin.sum_univ_castSucc]; exact congrArg (fun t => t + f n) ih

private theorem row_acc (k : Fin 6) : rowMass k = acc (fun i => acc (weightNat k i) 23) 23 := by
  unfold rowMass weight
  simp_rw [sum_acc]
  exact sum_acc 23 (fun i => acc (weightNat k i) 23)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem catalogue_edge_counts : ∀ k : Fin 6, rowMass k = 2 * (match k.val with
    | 0 => 104 | 1 => 103 | 2 => 102 | 3 => 101 | 4 => 105 | _ => 100) := by
  intro k
  rw [row_acc]
  fin_cases k <;> rfl

/-- Transfer the count through any relabeling of a listed induced graph. -/
theorem catalogue_mass (G : SimpleGraph (Fin 25)) (U : Finset (Fin 25)) (k : Fin 6)
    (e : Fin 23 ≃ ↥U) (iso : ∀ i j, w G (e i) (e j) = weight k i j) :
    mass G U = rowMass k := by
  classical
  have inner (i : Fin 23) : (∑ j, weight k i j) = ∑ v ∈ U, w G (e i) v := by
    simp_rw [← iso]
    exact (e.sum_comp (fun v => w G (e i) v)).trans (sum_coe_sort U _)
  symm
  unfold rowMass
  simp_rw [inner]
  exact (e.sum_comp (fun v => ∑ j ∈ U, w G v j)).trans
    (sum_coe_sort U (fun i : Fin 25 => ∑ j ∈ U, w G i j))


/-- McKay's catalogue completeness, stated for induced graphs on 23 vertices.
Edge counts here use both orientations of every edge. -/
def censusCoverage : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    ∀ U : Finset (Fin 25), U.card = 23 →
      (∃ c : Fin 25 → Bool, (∑ i ∈ U, ∑ j ∈ U,
        if G.Adj i j ∧ c i = c j then 1 else 0) ≤ (38 : ℕ)) ∨
      ∃ k : Fin 6, ∃ e : Fin 23 ≃ ↥U, ∀ i j, w G (e i) (e j) = weight k i j

theorem sparseCutBound_of_census (coverage : censusCoverage) : Erdos23Reduction.sparseCutBound := by
  intro G ht U hU m hM
  rcases coverage G ht U hU with ⟨c, cheap⟩ | ⟨k, e, iso⟩
  · refine ⟨c, ?_⟩
    have bound (n : ℕ) : Erdos23Reduction.reinsertionBudget n ≤ 6 := min_le_left _ _
    exact (Nat.add_le_add cheap (Nat.mul_le_mul_left 2 (bound _))).trans (by decide)
  · change mass G U ≤ 198 at hM
    rw [catalogue_mass G U k e iso, catalogue_edge_counts] at hM
    fin_cases k <;> norm_num at hM

/-- The exact n5 conclusion from the high-density theorem and the completeness
of McKay's six-record catalogue. -/
theorem from_dense_and_census (dense : Erdos23Reduction.denseBlowupBound)
    (coverage : censusCoverage) :
    ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → ∃ H : SimpleGraph (Fin 25),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 :=
  Erdos23Reduction.from_dense_and_sparse dense (sparseCutBound_of_census coverage)

#print axioms catalogue_edge_counts
#print axioms from_dense_and_census
end Erdos23Catalogue


/-! The maximal triangle-free and sparse-cut arguments below are adapted from
@mucoucah's R1 reduction at https://github.com/lefttosolve2/open-math-agents/pull/1917
(revision 5483c043c6bf6a4c358273f9b2d92eaefe5e5a41). The final case split uses the
degree, density, independent-set and two-vertex pentagon cut theorems above. -/
namespace Erdos23Maximal
open SimpleGraph Finset
section
variable {V : Type} [Fintype V] [DecidableEq V]

-- Throughout, `P S e` stands for: both ends of the edge `e` lie on the same side of `S`.

omit [Fintype V] in
lemma same_mk (S : Finset V) (u v : V) :
    (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S ↔ y ∈ S)) ↔ (u ∈ S ↔ v ∈ S) := by
  simp only [Sym2.mem_iff]
  constructor
  · intro h; exact h u (Or.inl rfl) v (Or.inr rfl)
  · rintro h x (rfl | rfl) y (rfl | rfl) <;> tauto

open scoped Classical in
lemma cut_graph (P : Finset V → Sym2 V → Prop) (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card = (G.edgeFinset.filter (P S)).card := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)
      symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
      loopless := ⟨fun u h => h.2 Iff.rfl⟩ }
  have hH : ∀ u v, H.Adj u v ↔ (G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)) := fun _ _ => Iff.rfl
  refine ⟨H, fun u v h => ((hH u v).1 h).1, ?_, ?_⟩
  · refine ⟨Coloring.mk (fun v => if v ∈ S then (0 : Fin 2) else 1) ?_⟩
    intro u v h
    have h2 := ((hH u v).1 h).2
    clear h hH
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all
  · congr 1
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_filter, hP, hH]
      tauto

lemma count_same_pair (u v : V) (huv : u ≠ v) :
    2 * ((univ : Finset (Finset V)).filter (fun S => (u ∈ S ↔ v ∈ S))).card
      = 2 ^ Fintype.card V := by
  have hAB : ((univ : Finset (Finset V)).filter (fun S => (u ∈ S ↔ v ∈ S))).card
      = ((univ : Finset (Finset V)).filter (fun S => ¬ (u ∈ S ↔ v ∈ S))).card := by
    apply Finset.card_nbij' (fun S => symmDiff S {u}) (fun S => symmDiff S {u})
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, huv.symm, not_true_eq_false,
        and_false, or_false, false_and]
      tauto
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, huv.symm, not_true_eq_false,
        and_false, or_false, false_and]
      tauto
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Finset V))) (fun S => (u ∈ S ↔ v ∈ S))
  rw [Finset.card_univ, Fintype.card_finset] at hsum
  omega

open scoped Classical in
lemma exists_half_cut (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S)) (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card ≤ G.edgeFinset.card := by
  have key : ∑ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card
      = ∑ S : Finset V, G.edgeFinset.card := by
    have h1 : ∀ e ∈ G.edgeFinset,
        2 * ((univ : Finset (Finset V)).filter (fun S => P S e)).card
          = 2 ^ Fintype.card V := by
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        have hxy : x ≠ y := by
          rw [mem_edgeFinset, mem_edgeSet] at he
          exact he.ne
        simp only [hP]
        exact count_same_pair x y hxy
    calc ∑ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card
        = ∑ S : Finset V, ∑ e ∈ G.edgeFinset, 2 * (if P S e then 1 else 0) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.card_filter, Finset.mul_sum]
      _ = ∑ e ∈ G.edgeFinset, ∑ S : Finset V, 2 * (if P S e then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, 2 ^ Fintype.card V := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [← Finset.mul_sum, ← Finset.card_filter]
          exact h1 e he
      _ = ∑ S : Finset V, G.edgeFinset.card := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
            smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨S, -, hS⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty key.le
  exact ⟨S, hS⟩

lemma sum_nbhd_deg (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, G.degree u ^ 2 := by
  simp_rw [neighborFinset_eq_filter (G := G), Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  congr 1
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext w
  simp [adj_comm]

end
section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_eside (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (T : Finset V) (x : V) :
    x ∈ (T ∪ G.neighborFinset u) \ G.neighborFinset v
      ↔ ((x ∈ T ∨ x ∈ G.neighborFinset u) ∧ x ∉ G.neighborFinset v) := by
  simp only [Finset.mem_sdiff, Finset.mem_union]

lemma toggle_count (P : Finset V → Prop) [DecidablePred P] (x : V)
    (hP : ∀ T, P (symmDiff T {x}) ↔ ¬ P T) :
    2 * ((univ : Finset (Finset V)).filter P).card = 2 ^ Fintype.card V := by
  have hAB : ((univ : Finset (Finset V)).filter P).card
      = ((univ : Finset (Finset V)).filter (fun T => ¬ P T)).card := by
    apply Finset.card_nbij' (fun S => symmDiff S {x}) (fun S => symmDiff S {x})
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact not_not.mpr hS
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact hS
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Finset V))) P
  rw [Finset.card_univ, Fintype.card_finset] at hsum
  omega

lemma nbhd_disj (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) (x : V) (hxu : x ∈ G.neighborFinset u) : x ∉ G.neighborFinset v := by
  intro hxv
  rw [mem_neighborFinset] at hxu hxv
  exact hG {u, v, x} (is3Clique_triple_iff.2 ⟨huv, hxu, hxv⟩)

open scoped Classical in
lemma edge_count (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V) (hxy : x ≠ y)
    (hx : x ∉ G.neighborFinset u) (hx' : x ∉ G.neighborFinset v) :
    2 * ((univ : Finset (Finset V)).filter
      (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) s(x, y))).card
      = 2 ^ Fintype.card V := by
  apply toggle_count _ x
  intro T
  have hyx : y ≠ x := hxy.symm
  simp only [hP, mem_eside, Finset.mem_symmDiff, Finset.mem_singleton, hyx, hx, hx',
    not_false_eq_true, and_true, or_false, true_and, false_and, and_false, false_or,
    not_true_eq_false]
  tauto

open scoped Classical in
lemma exists_edge_cut (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) :
    ∃ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card + G.degree u + G.degree v
      ≤ G.edgeFinset.card + 1 := by
  set N := G.neighborFinset u ∪ G.neighborFinset v with hN
  set E0 := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ N) with hE0
  set ER := G.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, x ∈ N) with hER
  have hsplit : E0.card + ER.card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hu : u ∈ N := by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inr huv.symm
  have hv : v ∈ N := by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inl huv
  have hNu : ∀ z, G.Adj u z → z ∈ N := by
    intro z hz
    rw [hN, Finset.mem_union, mem_neighborFinset]
    exact Or.inl hz
  have hNv : ∀ z, G.Adj v z → z ∈ N := by
    intro z hz
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inr hz
  have hinc : G.incidenceFinset u ∪ G.incidenceFinset v ⊆ E0 := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Finset.mem_union, mem_incidenceFinset, mem_incidenceFinset,
        mk'_mem_incidenceSet_iff, mk'_mem_incidenceSet_iff] at he
      rw [hE0, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      rcases he with ⟨hxy, hux | huy⟩ | ⟨hxy, hvx | hvy⟩
      · subst hux
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hNu _ hxy
      · subst huy
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hNu _ hxy.symm
        · exact hu
      · subst hvx
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hv
        · exact hNv _ hxy
      · subst hvy
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hNv _ hxy.symm
        · exact hv
  have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext e
    rw [Finset.mem_inter, mem_incidenceFinset, mem_incidenceFinset, Finset.mem_singleton]
    have hset := G.incidenceSet_inter_incidenceSet_of_adj huv
    constructor
    · intro h
      have h' : e ∈ G.incidenceSet u ∩ G.incidenceSet v := h
      rw [hset] at h'
      exact h'
    · intro h
      have h' : e ∈ ({s(u, v)} : Set (Sym2 V)) := h
      rw [← hset] at h'
      exact h'
  have hcard : (G.incidenceFinset u ∪ G.incidenceFinset v).card + 1
      = G.degree u + G.degree v := by
    have := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [hinter, Finset.card_singleton, card_incidenceFinset_eq_degree,
      card_incidenceFinset_eq_degree] at this
    exact this
  have hzero : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ N) →
      ∀ T : Finset V, ¬ P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e := by
    intro e he hall T hs
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [hP, mem_eside, mem_eside] at hs
      have hx := hall x (Sym2.mem_mk_left x y)
      have hy := hall y (Sym2.mem_mk_right x y)
      rw [hN, Finset.mem_union] at hx hy
      rcases hx with hxu | hxv
      · have hxv := nbhd_disj G hG huv x hxu
        rcases hy with hyu | hyv
        · rw [mem_neighborFinset] at hxu hyu
          exact hG {u, x, y} (is3Clique_triple_iff.2 ⟨hxu, hyu, he⟩)
        · have : ¬ ((y ∈ T ∨ y ∈ G.neighborFinset u) ∧ y ∉ G.neighborFinset v) :=
            fun h => h.2 hyv
          exact this (hs.1 ⟨Or.inr hxu, hxv⟩)
      · rcases hy with hyu | hyv
        · have hyv := nbhd_disj G hG huv y hyu
          have : ¬ ((x ∈ T ∨ x ∈ G.neighborFinset u) ∧ x ∉ G.neighborFinset v) :=
            fun h => h.2 hxv
          exact this (hs.2 ⟨Or.inr hyu, hyv⟩)
        · rw [mem_neighborFinset] at hxv hyv
          exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨hxv, hyv, he⟩)
  have hcount : ∀ e ∈ G.edgeFinset,
      2 * ((univ : Finset (Finset V)).filter
        (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e)).card
        = if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V := by
    intro e he
    split_ifs with hall
    · rw [Finset.filter_false_of_mem (fun T _ => hzero e he hall T)]
      simp
    · push Not at hall
      obtain ⟨x, hxe, hxN⟩ := hall
      have hspec := Sym2.other_spec hxe
      rw [← hspec] at he ⊢
      have hne : x ≠ Sym2.Mem.other hxe := by
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact he.ne
      rw [hN, Finset.mem_union, not_or] at hxN
      exact edge_count P hP G u v x _ hne hxN.1 hxN.2
  have key : ∑ T : Finset V, 2 * (G.edgeFinset.filter
      (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
      = ∑ T : Finset V, ER.card := by
    calc ∑ T : Finset V, 2 * (G.edgeFinset.filter
          (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
        = ∑ T : Finset V, ∑ e ∈ G.edgeFinset,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [Finset.card_filter, Finset.mul_sum]
      _ = ∑ e ∈ G.edgeFinset, ∑ T : Finset V,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, (if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [← Finset.mul_sum, ← Finset.card_filter]
          exact hcount e he
      _ = ∑ T : Finset V, ER.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_finset, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨T, -, hT⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty key.le
  refine ⟨(T ∪ G.neighborFinset u) \ G.neighborFinset v, ?_⟩
  have := Finset.card_le_card hinc
  omega

open scoped Classical in
lemma exists_edge_cut_full (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    ∃ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card
      + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card
      ≤ G.edgeFinset.card := by
  set N := G.neighborFinset u ∪ G.neighborFinset v with hN
  set E0 := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ N) with hE0
  set ER := G.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, x ∈ N) with hER
  have hsplit : E0.card + ER.card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hzero : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ N) →
      ∀ T : Finset V, ¬ P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e := by
    intro e he hall T hs
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [hP, mem_eside, mem_eside] at hs
      have hx := hall x (Sym2.mem_mk_left x y)
      have hy := hall y (Sym2.mem_mk_right x y)
      rw [hN, Finset.mem_union] at hx hy
      rcases hx with hxu | hxv
      · have hxv := nbhd_disj G hG huv x hxu
        rcases hy with hyu | hyv
        · rw [mem_neighborFinset] at hxu hyu
          exact hG {u, x, y} (is3Clique_triple_iff.2 ⟨hxu, hyu, he⟩)
        · have : ¬ ((y ∈ T ∨ y ∈ G.neighborFinset u) ∧ y ∉ G.neighborFinset v) :=
            fun h => h.2 hyv
          exact this (hs.1 ⟨Or.inr hxu, hxv⟩)
      · rcases hy with hyu | hyv
        · have hyv := nbhd_disj G hG huv y hyu
          have : ¬ ((x ∈ T ∨ x ∈ G.neighborFinset u) ∧ x ∉ G.neighborFinset v) :=
            fun h => h.2 hxv
          exact this (hs.2 ⟨Or.inr hyu, hyv⟩)
        · rw [mem_neighborFinset] at hxv hyv
          exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨hxv, hyv, he⟩)
  have hcount : ∀ e ∈ G.edgeFinset,
      2 * ((univ : Finset (Finset V)).filter
        (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e)).card
        = if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V := by
    intro e he
    split_ifs with hall
    · rw [Finset.filter_false_of_mem (fun T _ => hzero e he hall T)]
      simp
    · push Not at hall
      obtain ⟨x, hxe, hxN⟩ := hall
      have hspec := Sym2.other_spec hxe
      rw [← hspec] at he ⊢
      have hne : x ≠ Sym2.Mem.other hxe := by
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact he.ne
      rw [hN, Finset.mem_union, not_or] at hxN
      exact edge_count P hP G u v x _ hne hxN.1 hxN.2
  have key : ∑ T : Finset V, 2 * (G.edgeFinset.filter
      (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
      = ∑ T : Finset V, ER.card := by
    calc ∑ T : Finset V, 2 * (G.edgeFinset.filter
          (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
        = ∑ T : Finset V, ∑ e ∈ G.edgeFinset,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [Finset.card_filter, Finset.mul_sum]
      _ = ∑ e ∈ G.edgeFinset, ∑ T : Finset V,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, (if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [← Finset.mul_sum, ← Finset.card_filter]
          exact hcount e he
      _ = ∑ T : Finset V, ER.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_finset, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨T, -, hT⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty key.le
  exact ⟨(T ∪ G.neighborFinset u) \ G.neighborFinset v, by omega⟩

end

lemma exists_good_edge (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hm : 1 ≤ G.edgeFinset.card) :
    ∃ u v, G.Adj u v ∧ 4 * G.edgeFinset.card ≤ 25 * (G.degree u + G.degree v) := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image univ
    (fun u => ∑ w ∈ G.neighborFinset u, G.degree w) univ_nonempty
  have hS : ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
      ≤ 25 * ∑ w ∈ G.neighborFinset u, G.degree w := by
    calc ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
        ≤ ∑ v : Fin 25, ∑ w ∈ G.neighborFinset u, G.degree w :=
          Finset.sum_le_sum (fun v _ => hu v (mem_univ v))
      _ = 25 * ∑ w ∈ G.neighborFinset u, G.degree w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_nbhd_deg] at hS
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 25)))
    (f := fun v => G.degree v)
  rw [sum_degrees_eq_twice_card_edges] at hcs
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_id] at hcs
  generalize hD : ∑ u, G.degree u ^ 2 = D at hS hcs
  generalize hM : G.edgeFinset.card = M at hm hcs ⊢
  by_cases hne : (G.neighborFinset u).Nonempty
  · obtain ⟨v, hv, hvmax⟩ :=
      Finset.exists_max_image (G.neighborFinset u) (fun w => G.degree w) hne
    have hSle : ∑ w ∈ G.neighborFinset u, G.degree w ≤ G.degree u * G.degree v := by
      calc ∑ w ∈ G.neighborFinset u, G.degree w
          ≤ ∑ w ∈ G.neighborFinset u, G.degree v := Finset.sum_le_sum (fun w hw => hvmax w hw)
        _ = G.degree u * G.degree v := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    refine ⟨u, v, (mem_neighborFinset _ _ _).1 hv, ?_⟩
    generalize hSu : ∑ w ∈ G.neighborFinset u, G.degree w = Su at hS hSle
    generalize G.degree u = a at hSle ⊢
    generalize G.degree v = b at hSle ⊢
    have key : (4 * M) * (4 * M) ≤ (25 * (a + b)) * (25 * (a + b)) := by
      have h1 : (2 * (M : ℤ)) ^ 2 ≤ 25 * (D : ℤ) := by exact_mod_cast hcs
      have h2 : (D : ℤ) ≤ 25 * (Su : ℤ) := by exact_mod_cast hS
      have h3 : (Su : ℤ) ≤ (a : ℤ) * b := by exact_mod_cast hSle
      have : (4 * (M : ℤ)) * (4 * M) ≤ (25 * ((a : ℤ) + b)) * (25 * ((a : ℤ) + b)) := by
        nlinarith [sq_nonneg ((a : ℤ) - b)]
      exact_mod_cast this
    exact Nat.mul_self_le_mul_self_iff.1 key
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hS
    have hD0 : D = 0 := by omega
    rw [hD0] at hcs
    simp at hcs
    omega

open scoped Classical in
lemma sparse_ext (P : Finset (Fin 25) → Sym2 (Fin 25) → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (h1 : 52 ≤ G.edgeFinset.card) (h2 : G.edgeFinset.card ≤ 60) :
    ∃ S : Finset (Fin 25), (G.edgeFinset.filter (P S)).card ≤ 25 := by
  obtain ⟨u, v, huv, hdeg⟩ := exists_good_edge G (by omega)
  obtain ⟨S, hS⟩ := exists_edge_cut P hP G hG huv
  exact ⟨S, by omega⟩

lemma exists_maximal_tf (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3) :
    ∃ G' : SimpleGraph (Fin 25), G ≤ G' ∧ G'.CliqueFree 3 ∧
      ∀ H : SimpleGraph (Fin 25), G' ≤ H → H.CliqueFree 3 → H = G' := by
  obtain ⟨G', hle, hmax⟩ :=
    Finite.exists_le_maximal (p := fun H : SimpleGraph (Fin 25) => H.CliqueFree 3) hG
  exact ⟨G', hle, hmax.1, fun H hH hHcf => le_antisymm (hmax.2 hHcf hH) hH⟩

lemma common_nbr_of_max (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3)
    (hmax : ∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G)
    (x y : Fin 25) (hxy : x ≠ y) (hn : ¬ G.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
  by_contra hno
  push Not at hno
  have hno' : ∀ z, G.Adj z x → G.Adj z y → False := fun z h1 h2 => hno z h1.symm h2.symm
  have hcf : (G ⊔ edge x y).CliqueFree 3 := by
    intro t ht
    rw [is3Clique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht
    simp only [sup_adj, edge_adj] at hab hac hbc
    rcases hab with hab | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hab'⟩ <;>
    rcases hac with hac | ⟨⟨h3, h4⟩ | ⟨h3, h4⟩, hac'⟩ <;>
    rcases hbc with hbc | ⟨⟨h5, h6⟩ | ⟨h5, h6⟩, hbc'⟩ <;>
    subst_vars <;>
    first
      | exact hG {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
      | exact absurd rfl hxy
      | exact absurd rfl hab'
      | exact absurd rfl hac'
      | exact absurd rfl hbc'
      | exact G.irrefl hab
      | exact G.irrefl hac
      | exact G.irrefl hbc
      | exact hno _ hab hac
      | exact hno _ hac hab
      | exact hno _ hab hac.symm
      | exact hno _ hac.symm hab
      | exact hno _ hab.symm hac
      | exact hno _ hac hab.symm
      | exact hno _ hab.symm hac.symm
      | exact hno _ hac.symm hab.symm
      | exact hno _ hab hbc
      | exact hno _ hbc hab
      | exact hno _ hab hbc.symm
      | exact hno _ hbc.symm hab
      | exact hno _ hab.symm hbc
      | exact hno _ hbc hab.symm
      | exact hno _ hab.symm hbc.symm
      | exact hno _ hbc.symm hab.symm
      | exact hno _ hac hbc
      | exact hno _ hbc hac
  have hle : G ≤ G ⊔ edge x y := le_sup_left
  have heq := hmax _ hle hcf
  apply hn
  have hadj : (G ⊔ edge x y).Adj x y := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
  rw [heq] at hadj
  exact hadj

open scoped Classical

abbrev V := Fin 25

/-- Both endpoints of the edge belong to the same side of the cut. -/
def sameSide (S : Finset V) (e : Sym2 V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)

/-- A bipartite subgraph whose construction deletes at most 25 edges. -/
def Cut25 (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25

/-- The remaining class of maximal triangle-free graphs in the combined reduction. -/
def ResidualFrom (minimumEdges : ℕ) : Prop := ∀ G : SimpleGraph V, G.CliqueFree 3 →
  (∀ J : SimpleGraph V, G ≤ J → J.CliqueFree 3 → J = G) →
  (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
  minimumEdges ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 116 → (∀ v, G.degree v ≤ 11) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 14) →
  (∀ x y : V, x ≠ y → ¬ ∃ g : V → Fin 5,
    ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
  (∀ v, 25 < (G.edgeFinset.filter (sameSide (G.neighborFinset v))).card) →
  (∀ u v, G.Adj u v → (G.edgeFinset.filter
    (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
      < G.edgeFinset.card) → Cut25 G

abbrev Residual : Prop := ResidualFrom 61

private theorem cut_of_set (G : SimpleGraph V) (S : Finset V)
    (hS : (G.edgeFinset.filter (sameSide S)).card ≤ 25) : Cut25 G := by
  obtain ⟨H, sub, bip, bound⟩ := cut_graph sameSide same_mk G S
  exact ⟨H, sub, bip, bound.trans_le hS⟩

private theorem cut_of_maximal (res : Residual) (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (maximal : ∀ J : SimpleGraph V, G ≤ J → J.CliqueFree 3 → J = G) : Cut25 G := by
  classical
  by_cases sparse : G.edgeFinset.card ≤ 51
  · obtain ⟨S, hs⟩ := exists_half_cut sameSide same_mk G
    exact cut_of_set G S (by omega)
  by_cases sparse' : G.edgeFinset.card ≤ 60
  · obtain ⟨S, hs⟩ := sparse_ext sameSide same_mk G tri (by omega) sparse'
    exact cut_of_set G S hs
  obtain ⟨x, _, maximalDegree⟩ := Finset.exists_max_image (univ : Finset V) (fun v => G.degree v)
    ⟨0, mem_univ 0⟩
  have leDegree (v : V) := maximalDegree v (mem_univ v)
  by_cases high : 12 ≤ G.degree x
  · obtain ⟨f, hf⟩ := Erdos23HighDegree.cut_of_max_degree_ge_twelve G x tri high leDegree
    exact Erdos23FiveCycle.cut_subgraph G f hf
  have degree (v : V) : G.degree v ≤ 11 := by have := leDegree v; omega
  by_cases dense : 117 ≤ G.edgeFinset.card
  · obtain ⟨f, hf⟩ := Erdos23LowDegree.cut_of_at_least_117_edges G tri degree dense
    exact Erdos23FiveCycle.cut_subgraph G f hf
  by_cases large : ∃ S : Finset V, 15 ≤ S.card ∧ G.IsIndepSet (S : Set V)
  · obtain ⟨S, size, indep⟩ := large
    obtain ⟨f, hf⟩ := Erdos23LowDegree.E23Indep.cut_of_independent15 G S size indep tri
    exact Erdos23FiveCycle.cut_subgraph G f hf
  have small (S : Finset V) (indep : G.IsIndepSet (S : Set V)) : S.card ≤ 14 := by
    by_contra! h
    exact large ⟨S, h, indep⟩
  by_cases rigid : ∀ x y : V, x ≠ y → ¬ ∃ g : V → Fin 5,
      ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
        g u + 1 = g v ∨ g v + 1 = g u
  · by_cases nbhd : ∃ v, (G.edgeFinset.filter (sameSide (G.neighborFinset v))).card ≤ 25
    · obtain ⟨v, hv⟩ := nbhd
      exact cut_of_set G (G.neighborFinset v) hv
    push Not at nbhd
    by_cases edge : ∃ u v, G.Adj u v ∧ G.edgeFinset.card ≤ (G.edgeFinset.filter
        (fun e => ∀ z ∈ e, z ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
    · obtain ⟨u, v, huv, edge⟩ := edge
      obtain ⟨S, hs⟩ := exists_edge_cut_full sameSide same_mk G tri huv
      have hbound : 2 * (G.edgeFinset.filter (sameSide S)).card +
          (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ G.neighborFinset u ∪ G.neighborFinset v)).card
          ≤ G.edgeFinset.card := by convert hs
      exact cut_of_set G S (by omega)
    push Not at edge
    exact res G tri maximal (common_nbr_of_max G tri maximal) (by omega) (by omega) degree small
      rigid nbhd edge
  · push Not at rigid
    obtain ⟨u, v, diff, g, hom⟩ := rigid
    exact Erdos23TwoVertex.of_two_vertex_deletion_hom G tri u v diff g hom

/-- The full 25-vertex statement follows from the single maximal residual class. -/
theorem n5_of_residual (res : Residual) (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  classical
  obtain ⟨J, sub, hJ, maximal⟩ := exists_maximal_tf G tri
  obtain ⟨H, _, bip, card⟩ := cut_of_maximal res J hJ maximal
  refine ⟨G ⊓ H, inf_le_left, SimpleGraph.Colorable.mono_left inf_le_right bip, ?_⟩
  apply le_trans (Finset.card_le_card ?_) card
  intro e he
  obtain ⟨eG, missing⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_sdiff.mpr ⟨edgeFinset_mono sub eG, fun eH => missing ?_⟩
  simp only [mem_edgeFinset, edgeSet_inf, Set.mem_inter_iff] at eG eH ⊢
  exact ⟨eG, eH⟩

/-- The balanced random cut handles the sparse end of the maximal reduction. -/
theorem n5_of_residual_from_75 (res : ResidualFrom 75) (G : SimpleGraph V) (ht : G.CliqueFree 3) :
    Cut25 G := by
  apply n5_of_residual _ G ht
  intro J hJ maximal common _ upper degree small rigid nbhd edge
  by_cases sparse : J.edgeFinset.card ≤ 74
  · exact BalancedCutGraph.at_most_74_edges J hJ sparse
  · exact res J hJ maximal common (by omega) upper degree small rigid nbhd edge

/-- The two weighted rounding rules and the degree-twelve cut together handle
every triangle-free graph with at most 76 edges. -/
theorem cut_at_most_76 (G : SimpleGraph V) (ht : G.CliqueFree 3) (hm : G.edgeFinset.card ≤ 76) :
    Cut25 G := by
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (univ : Finset V) (fun v => G.degree v)
    ⟨0, mem_univ 0⟩
  have leDegree (v : V) := hmax v (mem_univ v)
  by_cases high : 12 ≤ G.degree x
  · obtain ⟨f,hf⟩ := Erdos23HighDegree.cut_of_max_degree_ge_twelve G x ht high leDegree
    exact Erdos23FiveCycle.cut_subgraph G f hf
  · apply BalancedCutMixture.at_most_76_of_degree_le_eleven G ht hm
    intro v
    have := leDegree v
    omega

theorem n5_of_residual_from_77 (res : ResidualFrom 77) (G : SimpleGraph V) (ht : G.CliqueFree 3) :
    Cut25 G := by
  apply n5_of_residual_from_75 _ G ht
  intro J hJ maximal common _ upper degree small rigid nbhd edge
  by_cases sparse : J.edgeFinset.card ≤ 76
  · exact cut_at_most_76 J hJ sparse
  · exact res J hJ maximal common (by omega) upper degree small rigid nbhd edge

#print axioms cut_at_most_76
#print axioms n5_of_residual_from_77
#print axioms n5_of_residual
#print axioms n5_of_residual_from_75
end Erdos23Maximal
