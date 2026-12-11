import WeightedCover
import CyclePeakMass
import RealTwins

/-! A uniform cut cover on the five-chromatic second Mycielskian of the pentagon. -/
open Finset
namespace Erdos23.MycielskiFive
open CounterRamseyCover

/-- Number the originals first, then their shadows, then the apex. -/
private def liftEdges (n : ℕ) (edge : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if i < n && j < n then edge i j
  else if i < n && n ≤ j && j < 2*n then edge i (j-n)
  else if j < n && n ≤ i && i < 2*n then edge (i-n) j
  else (i == 2*n && n ≤ j && j < 2*n) || (j == 2*n && n ≤ i && i < 2*n)

private def cycleEdge (i j : ℕ) : Bool := (i+1)%5 == j || (j+1)%5 == i
def edge (i j : Fin 23) : Bool := liftEdges 11 (liftEdges 5 cycleEdge) i j

def graph : SimpleGraph (Fin 23) where
  Adj i j := edge i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private def cuts : Certificate := [
  (1001961,10), (1014249,8), (1549044,10), (1555188,8), (1790826,10),
  (1825642,8), (1911717,10), (1960869,8), (2003922,10), (2028498,8),
  (2096096,30), (2190381,6), (2227213,10), (2282586,6), (2292762,10),
  (2403477,6), (2423829,10), (2645259,6), (2685963,10), (2841867,12),
  (2976813,12), (3111401,2), (3112233,2), (3144713,10), (3192342,6),
  (3210262,10), (3517589,12), (3585558,12), (3652340,2), (3653268,2),
  (3669012,10), (3855450,12), (3922794,2), (3923274,2), (3931146,10),
  (4058021,2), (4058277,2), (4062213,10), (4125650,2), (4126290,2),
  (4127762,10), (4139941,6), (4147689,6), (4150122,6), (4159785,24),
  (4166610,6), (4170484,6), (4176532,24), (4184394,24), (4188325,24),
  (4190802,24)]

set_option maxRecDepth 65536 in
private theorem cover : ∀ i j : Fin 23, edge i j = true → score i.val j.val cuts ≤ 120 := by
  decide +kernel

private theorem total : mass cuts = 480 := by decide +kernel

theorem triangle_free : graph.CliqueFree 3 := by
  intro S clique
  obtain ⟨i,j,k,ij,ik,jk,_⟩ := SimpleGraph.is3Clique_iff.mp clique
  have test : ∀ x y z : Fin 23, edge x y = true → edge x z = true → edge y z = false := by
    decide +kernel
  have yes : edge j k = true := jk
  rw [test _ _ _ ij ik] at yes
  contradiction

/-- On every graph mapping to this five-chromatic template, the same family of
480 cuts gives at most one-quarter loss per edge, including with missing edges. -/
theorem quarter {V : Type} [Fintype V] (G : SimpleGraph V) (f : G →g graph)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    4*WeightedExtremum.value G w ≤ WeightedNeighborhood.density G w := by
  have h := ApproxRamsey.cover G (fun i ↦ (f i).val) w nn cuts 120
    (fun i j ij ↦ cover _ _ (f.map_rel ij))
  rw [total] at h
  norm_num at h
  linarith

theorem bound {V : Type} [Fintype V] (paper : LeafBridge.PublishedTails) (G : SimpleGraph V)
    (f : G →g graph) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : WeightedTransfer.Bounded G w := by
  classical
  have tf : G.CliqueFree 3 := by
    intro S clique
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := SimpleGraph.is3Clique_iff.mp clique
    exact OMA.R_Erdos23_erdos_23_R2.tri triangle_free (f.map_rel ij) (f.map_rel ik) (f.map_rel jk)
  apply WeightedCover.stable_quarter paper (G := G) (J := G) le_rfl tf w nn (quarter G f w nn)
  simp [ApproxRamsey.omitted,sq_nonneg]

/-- Uniform mass on the original pentagon attains the conjectured threshold. -/
theorem attained : ∃ w ∈ stdSimplex ℝ (Fin 23), WeightedExtremum.value graph w = 2/25 := by
  classical
  let f : Fin 5 → Fin 23 := fun i ↦ ⟨i.val, by omega⟩
  let u : Fin 5 → ℝ := fun _ ↦ 1/5
  refine ⟨HomDefect.load f u, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact sum_nonneg (fun j _ ↦ by split <;> norm_num [u])
  · simpa [u] using HomDefect.sum_load f u (fun _ ↦ 1)
  · have iso : graph.comap f = CyclePeakMass.C5 := by
      ext i j
      change edge (f i) (f j) = true ↔ CyclePeakMass.C5.Adj i j
      revert i j
      decide +kernel
    rw [← RealTwins.value_comap graph f u (by intro i; norm_num [u]), iso,
      CyclePeakMass.pentagon_value u (by intro i; norm_num [u])]
    norm_num [u]

#print axioms attained
#print axioms quarter
#print axioms bound
end Erdos23.MycielskiFive
