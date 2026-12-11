import PrismSeparation
import IntegralBlowup

/-! The best cut pinning one class in any proper three-coloring misses the
Erdős bound on an explicit positive weighting of a triangle-free graph. -/
namespace Erdos23.ThreeColorBarrier
open PrismSeparation

def weight (v : V) : ℕ := (#[4,8,1,1,8,5,1,1,5,7,1] : Array ℕ)[v.val]!

def edges : List (V × V) := [(0,4),(0,6),(0,9),(0,10),(1,5),(1,6),(1,8),(1,10),
  (2,6),(2,8),(2,9),(2,10),(3,7),(3,8),(3,9),(3,10),(4,7),(4,8),(5,7),(5,9),(6,7)]

theorem edges_spec : edges.Nodup ∧ ∀ i j, (i,j) ∈ edges ↔ i<j ∧ G.Adj i j := by decide +kernel

def weightedLoss (k : V → ℕ) (cut : V → Bool) : ℕ :=
  (edges.map (fun (i,j) ↦ if cut i = cut j then k i * k j else 0)).sum

abbrev loss := weightedLoss weight

theorem counts : (Finset.univ.sum weight = 42) ∧ loss (fun _ ↦ false) = 281 := by decide +kernel

private def shore (m : Fin 2048) (i : V) : Bool := m.val.testBit i.val
private theorem encode (cut : V → Bool) : ∃ m, shore m = cut := by
  let b := BitVec.ofBoolListLE (List.ofFn cut)
  refine ⟨⟨b.toNat, by simpa [b] using b.isLt⟩, ?_⟩
  funext i
  change (BitVec.ofBoolListLE (List.ofFn cut)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem bound : ∀ m : Fin 2048, 28 ≤ loss (shore m) ∧
    ((shore m 0 = shore m 1 ∨ shore m 4 = shore m 5 ∨ shore m 8 = shore m 9) →
      71 ≤ loss (shore m)) := by decide +kernel

theorem unrestricted_min : (∀ cut, 28 ≤ loss cut) ∧ ∃ cut, loss cut = 28 := by
  refine ⟨?_, shore 530, by decide +kernel⟩
  intro cut
  obtain ⟨m,rfl⟩ := encode cut
  exact (bound m).1

private theorem forced_pair (color : V → Fin 3) (proper : ∀ i j, G.Adj i j → color i ≠ color j)
    (cut : V → Bool) (h : Fin 3) (pinned : ∀ i j, color i = h → color j = h → cut i = cut j) :
    cut 0 = cut 1 ∨ cut 4 = cut 5 ∨ cut 8 = cut 9 := by
  obtain ⟨p,q,r⟩ := antipodes color proper
  have all_colors : ∀ a b c h : Fin 3, a ≠ b → b ≠ c → c ≠ a → a = h ∨ b = h ∨ c = h := by
    decide +kernel
  have s : color 8 ≠ color 0 := by rw [p]; exact proper 8 1 (by decide)
  rcases all_colors _ _ _ h (proper 0 4 (by decide)) (proper 4 8 (by decide)) s with ha|hb|hc
  · exact Or.inl (pinned 0 1 ha (p.symm.trans ha))
  · exact Or.inr (Or.inl (pinned 4 5 hb (q.symm.trans hb)))
  · exact Or.inr (Or.inr (pinned 8 9 hc (r.symm.trans hc)))

/-- Fixing any one color class to one shore forces at least 71 deleted edges. -/
theorem pinned_lower (color : V → Fin 3) (proper : ∀ i j, G.Adj i j → color i ≠ color j)
    (cut : V → Bool) (h : Fin 3) (pinned : ∀ i j, color i = h → color j = h → cut i = cut j) :
    71 ≤ loss cut := by
  obtain ⟨m,rfl⟩ := encode cut
  apply (bound m).2
  exact forced_pair color proper (shore m) h pinned

private def col (v : V) : Fin 3 := (#[0,0,0,0,1,1,1,2,2,2,1] : Array (Fin 3))[v.val]!

theorem pinned_attained : ∃ (color : V → Fin 3) (cut : V → Bool) (h : Fin 3),
    (∀ i j, G.Adj i j → color i ≠ color j) ∧ (∀ i, color i = h → cut i = true) ∧ loss cut = 71 := by
  exact ⟨col,shore 899,2,by decide +kernel⟩

open Finset IndependentFace IntegralBlowup

private theorem ordered (k : V → ℕ) (cut : V → Bool) :
    form G cut (fun i ↦ (k i : ℝ)) (fun i ↦ (k i : ℝ)) = 2 * (weightedLoss k cut : ℝ) := by
  let f : V × V → ℕ := fun (i,j) ↦ if cut i = cut j then k i * k j else 0
  have cell (i j : V) : kernel G cut i j * (k i : ℝ) * (k j : ℝ) =
      ((if G.Adj i j then f (i,j) else 0 : ℕ) : ℝ) := by
    by_cases e : G.Adj i j <;> by_cases c : cut i = cut j <;> simp [kernel,f,e,c]
  let es := edges ++ edges.map Prod.swap
  have table : univ.filter (fun p : V × V ↦ G.Adj p.1 p.2) = es.toFinset := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and,List.mem_toFinset]
    exact (by decide +kernel : ∀ a b : V, G.Adj a b ↔ (a,b) ∈ edges ++ edges.map Prod.swap) i j
  have nd : es.Nodup := by decide +kernel
  have sym : f ∘ Prod.swap = f := by
    funext ⟨i,j⟩
    simp [f,eq_comm,mul_comm]
  have nat_eq : (∑ i, ∑ j, if G.Adj i j then f (i,j) else 0) = 2 * (edges.map f).sum := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ if G.Adj p.1 p.2 then f p else 0),
      ← sum_filter,table,List.sum_toFinset _ nd]
    simp [es,List.map_map,sym,two_mul]
  calc
    _ = ((∑ i, ∑ j, if G.Adj i j then f (i,j) else 0 : ℕ) : ℝ) := by
      simp only [form,Nat.cast_sum]
      exact sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ cell i j))
    _ = _ := by exact_mod_cast nat_eq

def Pinned {X : Type} (K : SimpleGraph X) (cut : X → Bool) : Prop :=
  ∃ (color : X → Fin 3) (h : Fin 3), (∀ i j, K.Adj i j → color i ≠ color j) ∧
    ∀ i j, color i = h → color j = h → cut i = cut j

/-- Unordered edge deletions on the ordinary clone graph. -/
noncomputable def deleted (k : V → ℕ) (cut : Clone k → Bool) : ℕ :=
  Blowup.loss (graph G k) cut / 2

open scoped Classical in
theorem deleted_eq (k : V → ℕ) (cut : Clone k → Bool) :
    deleted k cut = ((graph G k).edgeFinset.filter
      (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, cut x = cut y)).card := by
  rw [deleted,Blowup.twice_edges, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  apply congrArg Finset.card
  ext e
  simp

structure CloneResult (k : V → ℕ) (n m best pin : ℕ) : Prop where
  card : Fintype.card (Clone k) = n
  triangle_free : (graph G k).CliqueFree 3
  edges : deleted k (fun _ ↦ false) = m
  lower : ∀ cut, best ≤ deleted k cut
  attained : ∃ cut, deleted k cut = best
  pinned_lower : ∀ cut, Pinned (graph G k) cut → pin ≤ deleted k cut
  pinned_attained : ∃ cut, Pinned (graph G k) cut ∧ deleted k cut = pin

private theorem clone_result (k : V → ℕ) (n m best pin : ℕ) (positive : ∀ i, 0 < k i)
    (size : ∑ i, k i = n) (mass : weightedLoss k (fun _ ↦ false) = m)
    (low : ∀ c, best ≤ weightedLoss k c) (hit : ∃ c, weightedLoss k c = best)
    (forced : ∀ c, Pinned G c → pin ≤ weightedLoss k c)
    (exact_pin : ∃ c, Pinned G c ∧ weightedLoss k c = pin) : CloneResult k n m best pin := by
  have lift (c : V → Bool) : deleted k (c ∘ Sigma.fst) = weightedLoss k c := by
    have eq := (constant_loss G k c).trans (ordered k c)
    have nat : Blowup.loss (graph G k) (c ∘ Sigma.fst) = 2 * weightedLoss k c := by exact_mod_cast eq
    simp [deleted,nat]
  have round_cut (c : Clone k → Bool) : ∃ rep : ∀ i, Fin (k i),
      weightedLoss k (fun i ↦ c ⟨i,rep i⟩) ≤ deleted k c := by
    obtain ⟨rep,cheap⟩ := round_representatives G k positive c
    rw [ordered] at cheap
    have nat : 2 * weightedLoss k (fun i ↦ c ⟨i,rep i⟩) ≤ Blowup.loss (graph G k) c := by
      exact_mod_cast cheap
    exact ⟨rep,by unfold deleted; omega⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Clone,Fintype.card_sigma] using size
  · intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    have tf : ∀ i j l : V, G.Adj i j → G.Adj i l → ¬G.Adj j l := by decide +kernel
    exact tf x.1 y.1 z.1 xy xz yz
  · exact (lift (fun _ ↦ false)).trans mass
  · intro c
    obtain ⟨rep,le⟩ := round_cut c
    exact (low _).trans le
  · obtain ⟨c,h⟩ := hit
    exact ⟨c ∘ Sigma.fst, (lift c).trans h⟩
  · rintro c ⟨color,h,proper,pinned⟩
    obtain ⟨rep,le⟩ := round_cut c
    let r := fun i ↦ (⟨i,rep i⟩ : Clone k)
    exact (forced _ ⟨color ∘ r,h,fun i j ↦ proper (r i) (r j),fun i j ↦ pinned (r i) (r j)⟩).trans le
  · obtain ⟨c,⟨color,h,proper,pinned⟩,eq⟩ := exact_pin
    exact ⟨c ∘ Sigma.fst,⟨color ∘ Sigma.fst,h,fun i j ↦ proper i.1 j.1,
      fun i j ↦ pinned i.1 j.1⟩,(lift c).trans eq⟩

theorem clone_42 : CloneResult weight 42 281 28 71 := by
  apply clone_result weight 42 281 28 71 (by decide +kernel) counts.1 counts.2
    unrestricted_min.1 unrestricted_min.2
  · rintro c ⟨color,h,proper,pinned⟩
    exact pinned_lower color proper c h pinned
  · obtain ⟨color,c,h,proper,pinned,hit⟩ := pinned_attained
    exact ⟨c,⟨color,h,proper,fun i j hi hj ↦ (pinned i hi).trans (pinned j hj).symm⟩,hit⟩

def weight50 (v : V) : ℕ := (#[5,10,1,1,10,5,1,1,5,10,1] : Array ℕ)[v.val]!

private theorem bound50 : ∀ m : Fin 2048, 30 ≤ weightedLoss weight50 (shore m) ∧
    ((shore m 0 = shore m 1 ∨ shore m 4 = shore m 5 ∨ shore m 8 = shore m 9) →
      101 ≤ weightedLoss weight50 (shore m)) := by decide +kernel

theorem clone_50 : CloneResult weight50 50 380 30 101 := by
  apply clone_result weight50 50 380 30 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro c
    obtain ⟨m,rfl⟩ := encode c
    exact (bound50 m).1
  · exact ⟨shore 530,by decide +kernel⟩
  · rintro c ⟨color,h,proper,pinned⟩
    obtain ⟨m,rfl⟩ := encode c
    exact (bound50 m).2 (forced_pair color proper _ h pinned)
  · refine ⟨shore 63,⟨col,0,?_,?_⟩,?_⟩ <;> decide +kernel

#print axioms clone_42
#print axioms clone_50
#print axioms pinned_lower
#print axioms unrestricted_min
#print axioms pinned_attained
end Erdos23.ThreeColorBarrier
