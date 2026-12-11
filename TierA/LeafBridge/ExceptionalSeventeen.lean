import ComparisonCover

/-! Certificates for House of Graphs MTF order 17, line 81087, graph6 P@YXCCdaf?A@P`SO?Ei`_APC. -/
open Finset
open scoped Classical
namespace Erdos23.ExceptionalSeventeen
open ComparisonCover WeightedExtremum WeightedNeighborhood CounterRamseyCover

private def rows : Array Nat := #[1696, 46096, 1368, 43044, 66086, 4377, 4740, 74049, 49316, 49233, 2055, 87048, 2146, 16522, 11008, 66314, 34960]
def edge (i j : Fin 17) : Bool := (rows[i.val]!).testBit j.val

private def cuts0 : Certificate := [
  (4090, 9), (7071, 4), (10587, 9), (18779, 10), (18907, 8),
  (35494, 22), (43125, 2), (43345, 17), (43684, 13), (44272, 2),
  (44400, 8), (44528, 2), (47000, 1), (47381, 9), (48021, 6),
  (48820, 9), (49040, 15), (49048, 8), (50424, 10), (51367, 1),
  (51431, 13), (51447, 8), (51878, 17), (52464, 3), (53405, 5),
  (53407, 5), (54424, 18), (54425, 1), (54452, 13), (54489, 2),
  (55453, 5), (62553, 11)]
private def moves0 : List (Move 17) := [
  ⟨3, 14, 13, 40, 20⟩, ⟨9, 16, 15, 52, 26⟩]
private theorem cover0 : ∀ i j : Fin 17,
    (if edge i j then (4:ℤ)*score i j cuts0 else 0) ≤
    (if edge i j then (mass cuts0:ℤ) else 0) + 4*price moves0 i j := by decide +kernel

private def cuts1 : Certificate := [
  (2726, 21), (2982, 42), (4090, 12), (7071, 12), (14232, 13),
  (16280, 27), (18779, 34), (18907, 24), (35494, 38), (43125, 6),
  (43345, 26), (43684, 30), (43686, 3), (44369, 30), (44400, 22),
  (44528, 14), (47381, 22), (47441, 30), (47509, 14), (48804, 29),
  (49040, 6), (50416, 9), (50424, 31), (51303, 15), (51431, 24),
  (51447, 44), (51878, 21), (52472, 5), (53397, 9), (53405, 31),
  (54424, 50), (54452, 42), (55453, 5)]
private def moves1 : List (Move 17) := [
  ⟨3, 14, 13, 120, 60⟩, ⟨16, 9, 4, 38, 76⟩]
private theorem cover1 : ∀ i j : Fin 17,
    (if edge i j then (4:ℤ)*score i j cuts1 else 0) ≤
    (if edge i j then (mass cuts1:ℤ) else 0) + 4*price moves1 i j := by decide +kernel

private def cuts2 : Certificate := [
  (6040, 12), (35494, 234), (43345, 117), (43347, 59), (44400, 3),
  (44528, 117), (46425, 3), (46772, 70), (47381, 3), (47509, 117),
  (48465, 61), (48804, 129), (48820, 47), (50424, 43), (50426, 65),
  (51366, 120), (51419, 58), (51431, 117), (52464, 3), (52472, 12),
  (53405, 55), (53407, 53), (54424, 55), (54425, 62), (54488, 62),
  (55445, 3), (55455, 12), (59495, 114), (59509, 120)]
private def moves2 : List (Move 17) := [
  ⟨14, 3, 11, 164, 328⟩, ⟨4, 15, 16, 234, 195⟩, ⟨1, 16, 15, 364, 273⟩]
private theorem cover2 : ∀ i j : Fin 17,
    (if edge i j then (4:ℤ)*score i j cuts2 else 0) ≤
    (if edge i j then (mass cuts2:ℤ) else 0) + 4*price moves2 i j := by decide +kernel

private def cuts3 : Certificate := [
  (2982, 15), (4090, 30), (6040, 15), (7071, 30), (10918, 38),
  (11174, 31), (18907, 12), (35494, 66), (43345, 74), (44272, 1),
  (44400, 42), (44528, 3), (46772, 43), (46992, 1), (47381, 34),
  (47509, 11), (48465, 38), (48804, 81), (50424, 39), (51366, 15),
  (51431, 107), (51878, 38), (53405, 39), (54424, 73), (54460, 6),
  (59509, 45), (60656, 7), (62644, 25), (63509, 8)]
private def moves3 : List (Move 17) := [
  ⟨14, 3, 11, 50, 100⟩, ⟨4, 15, 16, 84, 70⟩, ⟨16, 1, 4, 66, 88⟩]
private theorem cover3 : ∀ i j : Fin 17,
    (if edge i j then (4:ℤ)*score i j cuts3 else 0) ≤
    (if edge i j then (mass cuts3:ℤ) else 0) + 4*price moves3 i j := by decide +kernel

private def cuts4 : Certificate := [
  (2982, 6), (4090, 5), (6040, 4), (7071, 2), (8088, 2),
  (10918, 6), (16280, 8), (18779, 5), (18907, 12), (35494, 13),
  (43345, 16), (43686, 5), (44400, 8), (47381, 8), (47441, 3),
  (47780, 3), (48021, 3), (48465, 4), (48820, 6), (49040, 2),
  (50424, 8), (51431, 6), (51447, 5), (51878, 11), (53405, 6),
  (53407, 5), (54424, 17), (54489, 2), (55447, 1), (59509, 6),
  (60656, 4), (62644, 8)]
private def moves4 : List (Move 17) := [
  ⟨14, 3, 11, 4, 8⟩, ⟨15, 4, 1, 10, 12⟩, ⟨15, 4, 9, 10, 12⟩]
private theorem cover4 : ∀ i j : Fin 17,
    (if edge i j then (4:ℤ)*score i j cuts4 else 0) ≤
    (if edge i j then (mass cuts4:ℤ) else 0) + 4*price moves4 i j := by decide +kernel

/-- All vertex weights admit a cut losing at most a quarter of weighted edge mass
on this template even though every fixed distribution on cuts fails that fraction. -/
theorem quarter (G : SimpleGraph (Fin 17)) (given : ∀ i j, edge i j = true ↔ G.Adj i j)
    (w : Fin 17 → ℝ) (nn : ∀ i, 0 ≤ w i) : 4*value G w ≤ density G w := by
  rcases le_total (2*w 3) (1*w 14) with h0 | h0
  · rcases le_total (2*w 9) (1*w 16) with h1 | h1
    · apply checked G edge given w nn cuts0 moves0 (by decide +kernel) _ cover0
      intro m hm
      simp only [moves0,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl <;> norm_num <;> linarith
    · apply checked G edge given w nn cuts1 moves1 (by decide +kernel) _ cover1
      intro m hm
      simp only [moves1,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl <;> norm_num <;> linarith
  · rcases le_total (6*w 4) (5*w 15) with h1 | h1
    · rcases le_total (4*w 1) (3*w 16) with h2 | h2
      · apply checked G edge given w nn cuts2 moves2 (by decide +kernel) _ cover2
        intro m hm
        simp only [moves2,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl <;> norm_num <;> linarith
      · apply checked G edge given w nn cuts3 moves3 (by decide +kernel) _ cover3
        intro m hm
        simp only [moves3,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl <;> norm_num <;> linarith
    · apply checked G edge given w nn cuts4 moves4 (by decide +kernel) _ cover4
      intro m hm
      simp only [moves4,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num <;> linarith

theorem bound (paper : Erdos23.LeafBridge.PublishedTails) (G : SimpleGraph (Fin 17))
    (tf : G.CliqueFree 3) (given : ∀ i j, edge i j = true ↔ G.Adj i j)
    (w : Fin 17 → ℝ) (nn : ∀ i, 0 ≤ w i) : WeightedTransfer.Bounded G w := by
  apply WeightedCover.stable_quarter paper (G := G) (J := G) le_rfl tf w nn (quarter G given w nn)
  simp [ApproxRamsey.omitted,sq_nonneg]

#print axioms bound
#print axioms quarter
end Erdos23.ExceptionalSeventeen
