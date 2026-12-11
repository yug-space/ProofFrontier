import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! An exhaustive certificate for the two-independent-set test on a weighted
triangle-free graph. Edge counts are unordered. Masks enumerate vertex subsets. -/
namespace Erdos23.PairSurplusBarrier
open SimpleGraph
abbrev V := Fin 12
abbrev Mask := Fin 4096

private def rows : Array ℕ := #[1158,337,585,420,674,1112,2086,2073,522,3348,545,704]
def edge (i j : V) : Bool := rows[i.val]!.testBit j.val
private theorem sym : ∀ i j, edge i j = edge j i := by decide +kernel
private theorem irr : ∀ i, edge i i = false := by decide +kernel

def graph : SimpleGraph V where
  Adj i j := edge i j = true
  symm := ⟨fun i j h ↦ (sym _ _).trans h⟩
  loopless := ⟨fun i h ↦ by change edge i i = true at h; rw [irr] at h; contradiction⟩

private def coloring (i : V) : Fin 3 := (#[0,1,2,0,0,1,0,1,2,1,2,2] : Array (Fin 3))[i.val]!
theorem triangle_free_and_colorable : graph.CliqueFree 3 ∧
    ∃ c : V → Fin 3, ∀ i j, graph.Adj i j → c i ≠ c j := by
  constructor
  · intro s h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact (by decide +kernel : ∀ i j k : V, edge i j = true → edge i k = true →
      edge j k = true → False) i j k ij ik jk
  · exact ⟨coloring, by change ∀ i j, edge i j = true → _; decide +kernel⟩

def weight (i : V) : ℕ := (#[38,36,4,36,4,38,35,35,38,33,40,38] : Array ℕ)[i.val]!
def contains (a : Mask) (i : V) : Bool := a.val.testBit i.val
private def vertices := List.finRange 12
def independent (a : Mask) : Bool :=
  vertices.all fun i ↦ !(contains a i) || vertices.all fun j ↦ !(edge i j && contains a j)
private def masks := (List.finRange 4096).filter independent

private def massIn (i : V) (t : Mask) : ℕ :=
  (vertices.map fun j ↦ if edge i j && contains t j then weight j else 0).sum
/-- Taking the positive part permits omitting unfavorable vertices from the source. -/
private def contributions (t : Mask) : List (V × ℕ) :=
  vertices.map fun i ↦ (i, weight i * (2 * massIn i t - massIn i 4095))
private def score (g : List (V × ℕ)) (s : Mask) : ℕ :=
  (g.map fun (i,v) ↦ if contains s i then v else 0).sum
def gain (s t : Mask) := score (contributions t) s

def loss (c : Mask) : ℕ :=
  (vertices.map fun i ↦ (vertices.map fun j ↦
    if i < j && edge i j && contains c i == contains c j then weight i * weight j else 0).sum).sum

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem includes (s : Mask) (h : independent s = true) : s ∈ masks := by
  simp [masks,h]

private theorem score_le_sum (g : List (V × ℕ)) (s : Mask) : score g s ≤ (g.map Prod.snd).sum := by
  induction g with
  | nil => simp [score]
  | cons a g ih =>
    obtain ⟨i,v⟩ := a
    change (if contains s i then v else 0) + score g s ≤ v + (g.map Prod.snd).sum
    split <;> omega

private theorem table : (masks.all fun t ↦
    let g := contributions t
    decide ((g.map Prod.snd).sum ≤ 4438) || masks.all (fun s ↦ decide (score g s ≤ 4438))) = true := by decide +kernel

theorem maximum_gain : (∀ s t, independent s = true → independent t = true →
    gain s t ≤ 4438) ∧ ∃ s t, independent s = true ∧ independent t = true ∧ gain s t = 4438 := by
  constructor
  · intro s t hs ht
    have row := List.all_eq_true.mp table t (includes t ht)
    rcases Bool.or_eq_true_iff.mp row with easy|restricted
    · exact (score_le_sum _ s).trans (of_decide_eq_true easy)
    · exact of_decide_eq_true (List.all_eq_true.mp restricted s (includes s hs))
  · exact ⟨166,89,by decide +kernel⟩

theorem counts : (Finset.univ.sum weight = 375) ∧ loss 0 = 21316 ∧ loss 1738 = 4144 := by
  decide +kernel

/-- Even after integer rounding, the strongest pair bound misses the target by one. -/
theorem pair_gap : ∀ s t, independent s = true → independent t = true →
    75^2 < (loss 0 - gain s t) / 3 := by
  intro s t hs ht
  have h := maximum_gain.1 s t hs ht
  rw [counts.2.1]
  omega

#print axioms triangle_free_and_colorable
#print axioms maximum_gain
#print axioms counts
#print axioms pair_gap

end Erdos23.PairSurplusBarrier
