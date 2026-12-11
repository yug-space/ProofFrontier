import RealTwins
import WeightedTransfer
import StationaryCuts
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! Perfect matchings in a finite counterexample obtained from a stationary
edge coupling. Each edge atom contributes the same mass to both endpoints. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.MatchedReduction
open IndependentFace WeightedExtremum StationaryCuts WeightedTransfer
variable {V : Type} [Fintype V]

private noncomputable def arcs (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun e ↦ G.Adj e.1 e.2)

private def endpoint (G : SimpleGraph V) (z : arcs G × Bool) : V :=
  if z.2 then z.1.val.2 else z.1.val.1

private theorem edge (G : SimpleGraph V) (e : arcs G) :
    G.Adj (endpoint G (e,false)) (endpoint G (e,true)) := (mem_filter.mp e.property).2

/-- Edge weights with equal endpoint marginals reproduce the original vertex
weights exactly after splitting each edge atom into two equal copies. -/
private theorem load_edges {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}
    (F : Flow G b w) (hb : 0<b) :
    let p := fun e : arcs G ↦ F.mass e.val.1 e.val.2/(2*b)
    HomDefect.load (endpoint G) (fun z ↦ p z.1) = w := by
  intro p
  funext i
  have off (u v : V) (h : ¬G.Adj u v) : F.mass u v=0 := by
    have := F.cap u v
    simp [h] at this
    exact le_antisymm this (F.nonneg u v)
  let L (e : V×V) := (if e.1=i then F.mass e.1 e.2 else 0) +
    (if e.2=i then F.mass e.1 e.2 else 0)
  have all : (∑ e : arcs G, L e.val) = ∑ e : V×V, L e := by
    rw [←sum_subtype (arcs G) (fun _ ↦ Iff.rfl) L]
    apply sum_subset (subset_univ _)
    intro e _ h
    have ne : ¬G.Adj e.1 e.2 := by simpa [arcs] using h
    simp [L,off _ _ ne]
  have rows : (∑ e : V×V, L e) = 2*(b*w i) := by
    simp only [Fintype.sum_prod_type,L,sum_add_distrib]
    have col : (∑ j, F.mass j i) = b*w i := by simpa only [F.symm _ i] using F.row i
    simp [Finset.sum_ite_irrel,F.row,col,two_mul]
  have repr : HomDefect.load (endpoint G) (fun z ↦ p z.1) i = (∑ e : arcs G, L e.val)/(2*b) := by
    unfold HomDefect.load
    rw [Fintype.sum_prod_type,Finset.sum_div]
    apply sum_congr rfl
    intro e _
    simp [endpoint,p,L,add_div,ite_div,add_comm]
  rw [repr,all,rows]
  field_simp

omit [Fintype V] in
private theorem tri_comap {U : Type} (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : U → V) :
    (G.comap f).CliqueFree 3 := by
  intro s hs
  obtain ⟨u,v,x,uv,ux,vx,_⟩ := is3Clique_iff.mp hs
  exact OMA.R_Erdos23_erdos_23_R2.tri tf (a := f u) (b := f v) (c := f x) uv ux vx

/-- The conjecture restricted to graphs consisting of pairs of equal-weight
vertices, with a graph edge joining each pair. Interactions between pairs are
arbitrary subject to triangle-freeness. -/
def PairedBound : Prop :=
  ∀ (I : Type) [Fintype I] (G : SimpleGraph (I×Bool)), G.CliqueFree 3 →
    (∀ i, G.Adj (i,false) (i,true)) → ∀ p : I → ℝ, (∀ i, 0≤p i) →
      Bounded G (fun z ↦ p z.1)

theorem general_iff_paired : Erdos23.Statements.general ↔ PairedBound := by
  refine ⟨fun gen _ _ G tf _ p nn ↦ of_general gen G tf _ (fun i ↦ nn i.1),?_⟩
  intro test n U inst order G tf
  suffices good : LeafBridge.Good G n by
    obtain ⟨S,hs⟩ := good
    obtain ⟨K,sub,bip,del⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G S
    exact ⟨K,sub,bip,del.trans_le hs⟩
  by_cases zero : n=0
  · subst n
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by simpa using order)
    have empty : G = ⊥ := by ext v; exact isEmptyElim v
    exact ⟨∅,by simp [empty]⟩
  by_contra bad
  obtain ⟨H⟩ := SaturatedPeak.from_bad G n (Nat.pos_of_ne_zero zero) order tf bad
  let := H.fintype
  obtain ⟨F⟩ := flow H.peak H.positive
  let p := fun e : arcs H.graph ↦ F.mass e.val.1 e.val.2/(2*H.b)
  have hb : 0<H.b := by linarith [H.above]
  have nn (e : arcs H.graph) : 0 ≤ p e := div_nonneg (F.nonneg _ _) (by positivity)
  have load := load_edges F hb
  let f := endpoint H.graph
  have bound := test _ (H.graph.comap f) (tri_comap _ H.triangleFree _) (edge _) p nn
  have mass : (∑ i : arcs H.graph × Bool, p i.1) = 1 := by
    have h := HomDefect.sum_load f (fun z ↦ p z.1) (fun _ ↦ 1)
    rw [show HomDefect.load f (fun z ↦ p z.1) = H.w from load] at h
    simpa [H.peak.1.1.2] using h.symm
  unfold Bounded at bound
  rw [RealTwins.value_comap H.graph f (fun z ↦ p z.1) (fun z ↦ nn z.1),load,H.peak.2.1,mass] at bound
  linarith [H.above]

/-- A finite hypothesis with an actual perfect matching at orders 10k. -/
def PerfectCases : Prop := ∀ k : ℕ, ∀ (U : Type) [Fintype U], Fintype.card U=10*k →
  ∀ G : SimpleGraph U, G.CliqueFree 3 → (∃ M : G.Subgraph, M.IsPerfectMatching) →
    ∃ K : SimpleGraph U, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ (2*k)^2

private theorem from_involution {U : Type} (G : SimpleGraph U) (f : U → U)
    (inv : Function.Involutive f) (adj : ∀ x, G.Adj x (f x)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  let M : G.Subgraph := {
    verts := Set.univ
    Adj := fun x y ↦ f x=y
    adj_sub := fun {x y} eq ↦ eq ▸ adj x
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun x y eq ↦ eq ▸ inv x⟩ }
  exact ⟨M,Subgraph.isPerfectMatching_iff.mpr (fun x ↦ ⟨f x,rfl,fun y h ↦ (show f x=y from h).symm⟩)⟩

theorem general_iff_perfect : Erdos23.Statements.general ↔ PerfectCases := by
  refine ⟨fun gen k U inst eq G tf _ ↦ gen (2*k) U (by omega) G tf,?_⟩
  intro test
  apply general_iff_paired.mpr
  intro I inst G tf edges p nn
  let P := {z : I → ℝ | Bounded G (fun y ↦ z y.1)}
  have closed : IsClosed P := by
    unfold P Bounded
    apply isClosed_le <;> fun_prop
  apply WeightApproximation.of_integral P closed _ _ p nn
  · intro z hz s _
    change Bounded G (fun i ↦ s*z i.1)
    unfold Bounded at *
    change 25*value G (fun i ↦ z i.1) ≤ 2*(∑ i : I×Bool, z i.1)^2 at hz
    rw [WeightApproximation.value_scale,←mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg s)]
  · intro k
    let m (z : I×Bool) := 5*k z.1
    let U := IntegralBlowup.Clone m
    let L := IntegralBlowup.graph G m
    let flip (x : U) : U := ⟨(x.1.1,!x.1.2),x.2⟩
    have perf := from_involution L flip (fun ⟨⟨i,c⟩,j⟩ ↦ by cases c <;> rfl) (by
      rintro ⟨⟨i,c⟩,j⟩
      cases c <;> first | exact edges i | exact (edges i).symm)
    let N := ∑ i, k i
    have num : Fintype.card U = 10*N := by
      simp [U,IntegralBlowup.Clone,m,N,Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    obtain ⟨K,_,bip,del⟩ := test N U num L (tri_comap G tf _) perf
    have low := WeightApproximation.of_subgraph L K bip (2*N) del
    have realLow : (Blowup.minimum L : ℝ) ≤ 2*(2*(N:ℝ))^2 := by exact_mod_cast low
    rw [IntegralBlowup.minimum] at realLow
    have mass : (∑ i : I×Bool, (5:ℝ)*(k i.1:ℝ)) = 10*N := by
      simp [N,Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    change 25*value G (fun i ↦ 5*(k i.1:ℝ)) ≤ 2*(∑ i : I×Bool, 5*(k i.1:ℝ))^2
    rw [mass]
    simp only [m,Nat.cast_mul,Nat.cast_ofNat] at realLow
    nlinarith only [realLow]

#print axioms general_iff_paired
#print axioms general_iff_perfect
end Erdos23.MatchedReduction
