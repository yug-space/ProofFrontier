import PentagonPackingDensity
import PentagonPairCoupling
import ApproxRamsey

/-! Five cuts can be transported across a forest of pentagons. Local frames can
permute the five cuts and reverse each cut separately. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PentagonForest
open IndependentFace WeightedExtremum WeightedNeighborhood
abbrev I := Fin 5

/-- Across the five cuts an edge can be monochromatic at most once. -/
def Once (a b : I → Bool) : Prop :=
  ∀ k l, a k = b k → a l = b l → k = l

theorem Once.symm {a b : I → Bool} (h : Once a b) : Once b a :=
  fun k l hk hl ↦ h k l hk.symm hl.symm

structure Frame where
  perm : Equiv.Perm I
  flip : I → Bool

def Frame.eval (s : Frame) (a : I → Bool) (k : I) := (a (s.perm k)).xor (s.flip k)

def Frame.ident : Frame := ⟨Equiv.refl _,fun _ ↦ false⟩

def Frame.append (p q : Frame) : Frame :=
  ⟨p.perm.trans q.perm, fun k ↦ (q.flip (p.perm k)).xor (p.flip k)⟩

theorem Frame.eval_append (p q : Frame) (a : I → Bool) (k : I) :
    (p.append q).eval a k = p.eval (q.eval a) k := by
  simp only [Frame.eval,Frame.append,Equiv.trans_apply,Bool.xor_assoc]

theorem Frame.preserves (p : Frame) {a b : I → Bool} (h : Once a b) : Once (p.eval a) (p.eval b) := by
  intro k l hk hl
  apply p.perm.injective
  apply h
  · simpa [Frame.eval] using hk
  · simpa [Frame.eval] using hl

private def frames {m : ℕ} (parent : Fin m → Fin m) (step : Fin m → Frame) (i : Fin m) : Frame :=
  if _h : parent i < i then (frames parent step (parent i)).append (step i) else .ident
termination_by i.val

/-- Edges between distinct tiles must join a child to its earlier parent.
The input for each such pair is a locally valid signed permutation. -/
theorem glue {m : ℕ} (G : SimpleGraph (Fin m × I)) (base : I → I → Bool)
    (parent : Fin m → Fin m) (step : Fin m → Frame)
    (inside : ∀ t i j, G.Adj (t,i) (t,j) → Once (base i) (base j))
    (localCut : ∀ t i j, parent t < t → G.Adj (parent t,i) (t,j) →
      Once (base i) ((step t).eval (base j)))
    (forest : ∀ t s i j, G.Adj (t,i) (s,j) → t=s ∨
      (parent s=t ∧ t<s) ∨ (parent t=s ∧ s<t)) :
    ∃ c : I → (Fin m × I) → Bool, ∀ u v, G.Adj u v → Once (fun k ↦ c k u) (fun k ↦ c k v) := by
  let f := frames parent step
  refine ⟨fun k v ↦ (f v.1).eval (base v.2) k,?_⟩
  have down (t : Fin m) (i j : I) (lt : parent t < t) (e : G.Adj (parent t,i) (t,j)) :
      Once ((f (parent t)).eval (base i)) ((f t).eval (base j)) := by
    have recEq : f t = (f (parent t)).append (step t) := by
      change frames parent step t = _
      rw [frames, dif_pos lt]
    rw [recEq]
    have compose := funext (Frame.eval_append (f (parent t)) (step t) (base j))
    rw [compose]
    exact (f (parent t)).preserves (localCut t i j lt e)
  rintro ⟨t,i⟩ ⟨s,j⟩ e
  rcases forest t s i j e with rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact (f t).preserves (inside t i j e)
  · exact down s i j h e
  · exact (down t j i h e.symm).symm

private theorem loss {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (c : I → V → Bool) (once : ∀ u v, G.Adj u v → Once (fun k ↦ c k u) (fun k ↦ c k v)) :
    5*value G w ≤ density G w := by
  have cell (i j : V) : (∑ k : I, kernel G (c k) i j) ≤ adj G i j := by
    by_cases e : G.Adj i j
    · let S := univ.filter (fun k : I ↦ c k i = c k j)
      have small : S.card ≤ 1 := card_le_one.mpr (fun a ha b hb ↦ once i j e a b
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)
      have count : (∑ k : I, kernel G (c k) i j) = (S.card : ℝ) := by
        simp only [kernel,e,true_and,S,card_filter]
        push_cast
        rfl
      simpa [count,adj,e] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast small)
    · simp [kernel,adj,e]
  have avg := sum_le_sum (s := (univ : Finset I)) (fun k _ ↦ value_le G w (c k))
  have total : (∑ k, form G (c k) w w) ≤ density G w := by
    simp only [form,density,deg,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← sum_mul, ← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cell i j) (nn i)) (nn j)]
  simpa [I] using avg.trans total

/-- This applies at every density and uses no external density theorem. -/
theorem weighted {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (c : I → V → Bool) (once : ∀ u v, G.Adj u v → Once (fun k ↦ c k u) (fun k ↦ c k v))
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w ≤ 2/25 :=
  one_fifth G tf w hw (loss G w hw.1 c once)

theorem finite {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (c : I → V → Bool) (once : ∀ u v, G.Adj u v → Once (fun k ↦ c k u) (fun k ↦ c k v))
    {n : ℕ} (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  by_cases zero : n = 0
  · subst n
    let : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨G,le_rfl,⟨fun i ↦ isEmptyElim i, fun {i} ↦ isEmptyElim i⟩, by simp⟩
  by_contra! bad
  have ng : ¬ LeafBridge.Good G n := by
    rintro ⟨T,ht⟩
    obtain ⟨K,sub,bip,h⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
    exact (Nat.not_lt_of_ge (h.trans_le ht)) (bad K sub bip)
  obtain ⟨b,w,above,peak⟩ := from_bad G n (by omega) order ng
  linarith only [weighted G tf c once w peak.1.1,peak.2.1,above]

/-- Once all cycles are labelled cyclically, only the parent relation is needed.
The signed permutations for different links are supplied by the two-pentagon theorem. -/
theorem forest_cuts {m : ℕ} (F : SimpleGraph (Fin m × I)) (tf : F.CliqueFree 3)
    (cycles : ∀ t i, F.Adj (t,i) (t,i+1)) (parent : Fin m → Fin m)
    (forest : ∀ t s i j, F.Adj (t,i) (s,j) → t=s ∨
      (parent s=t ∧ t<s) ∨ (parent t=s ∧ s<t)) :
    ∃ c : I → (Fin m × I) → Bool, ∀ u v, F.Adj u v → Once (fun k ↦ c k u) (fun k ↦ c k v) := by
  let base (i k : I) := PentagonPairCoupling.state k i
  choose perm flip pair using fun s ↦ PentagonPairCoupling.graph_pair F tf
    (fun i ↦ (parent s,i)) (fun j ↦ (s,j)) (cycles (parent s)) (cycles s)
  apply glue F base parent (fun s ↦ ⟨perm s,flip s⟩) _ _ forest
  · intro t i j e
    have around := (PentagonPackingDensity.induced tf (fun i ↦ (t,i)) (cycles t) i j).mp e
    have edge (a : I) : Once (base a) (base (a+1)) := by
      intro k l hk hl
      exact ((PentagonPairCoupling.internal k a).mp hk).symm.trans
        ((PentagonPairCoupling.internal l a).mp hl)
    rcases around with h|h
    · rw [←h]
      exact edge i
    · rw [←h]
      exact (edge j).symm
  · intro t i j _ e
    exact pair t i j e

/-- All subgraphs of arbitrary blowups of a forest of pentagons satisfy the
original finite deletion bound. The weights of vertices in a tile can differ. -/
theorem finite_hom {m n : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (order : Fintype.card V = 5*n) (F : SimpleGraph (Fin m × I)) (tf : F.CliqueFree 3)
    (f : G →g F) (cycles : ∀ t i, F.Adj (t,i) (t,i+1)) (parent : Fin m → Fin m)
    (forest : ∀ t s i j, F.Adj (t,i) (s,j) → t=s ∨
      (parent s=t ∧ t<s) ∨ (parent t=s ∧ s<t)) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  obtain ⟨c,h⟩ := forest_cuts F tf cycles parent forest
  exact finite G tri (fun k v ↦ c k (f v)) (fun u v e ↦ h (f u) (f v) (f.map_rel e)) order

/-- Arbitrary extra edges have a quantitative cost. In ordered units a violation
at density d requires deleting more than (2/5-d)/4 mass to obtain the five cuts. -/
theorem repair {V : Type} [Fintype V] {G J : SimpleGraph V} (sub : J ≤ G) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (c : I → V → Bool)
    (once : ∀ u v, J.Adj u v → Once (fun k ↦ c k u) (fun k ↦ c k v)) :
    5*value G w ≤ density G w + 4*ApproxRamsey.omitted G J w := by
  have h := ApproxRamsey.subgraph_loss sub w nn
  have j := loss J w nn c once
  unfold ApproxRamsey.omitted at *
  linarith

#print axioms forest_cuts
#print axioms finite_hom
#print axioms repair
#print axioms glue
#print axioms weighted
#print axioms finite
end Erdos23.PentagonForest
