import PentagonTransport

/-! Local edge mass forced inside second neighborhoods at a weighted violation. -/
open Finset
open scoped Classical
namespace Erdos23.PentagonConflict
open WeightedNeighborhood WeightedExtremum PentagonTransversal
variable {V : Type} [Fintype V]

noncomputable def mass (G : SimpleGraph V) (w : V → ℝ) :=
  ∑ r, w r * conflict G w r

/-- Variance in weighted degrees strengthens the constraint on the second
neighborhoods. Both the degree moment and edge mass are in ordered units. -/
theorem necessary {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (bad : 2/25 < b) :
    16 - 77*density G w + 202*∑ i, w i*(deg G w i)^2 < 225*mass G w := by
  let v := ∑ i, w i*(deg G w i)^2
  let d := density G w
  have mom := PentagonTransport.moment_with_error tf peak (show 0<b by linarith)
    (fun i ↦ 9*conflict G w i) (fun i j e ↦ by
      simpa only [PentagonTransport.gain] using
        PentagonBias.root_neighbor_with_conflict tf peak (by linarith) i j e)
  have sumEq : (∑ i, w i*(9*conflict G w i)) = 9*mass G w := by
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [sumEq] at mom
  change 8*b+24*b*(d-v) ≤ 5*(d-2*v)+9*mass G w at mom
  have row (i : V) : 0 ≤ deg G w i ∧ deg G w i ≤ 1 := by
    constructor
    · exact sum_nonneg fun j _ ↦ by by_cases e : G.Adj i j <;> simp [adj,e,peak.1.1.1]
    · apply (sum_le_sum (s := univ) (f := fun j ↦ adj G i j*w j) (g := w) ?_).trans_eq peak.1.1.2
      intro j _
      by_cases e : G.Adj i j <;> simp [adj,e,peak.1.1.1]
  have gap : v ≤ d := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg (row i).1 (sub_nonneg.mpr (row i).2)]) (peak.1.1.1 i)
  change 16-77*d+202*v < 225*mass G w
  nlinarith only [mom,bad,mul_nonneg (sub_nonneg.mpr bad.le) (sub_nonneg.mpr gap)]

theorem middle {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (bad : 2/25 < b) (lo : 1243/5000 ≤ density G w) :
    116772449/2812500000 < mass G w := by
  let d := density G w
  let v := ∑ i, w i*(deg G w i)^2
  have var := sum_nonneg (s := (univ : Finset V)) (fun i _ ↦
    mul_nonneg (peak.1.1.1 i) (sq_nonneg (deg G w i-d)))
  have expand (i) : w i*(deg G w i-d)^2 = w i*(deg G w i)^2 - w i*deg G w i*(2*d)+w i*d^2 := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←sum_mul,peak.1.1.2,one_mul] at var
  change 0 ≤ v-d*(2*d)+d^2 at var
  change 1243/5000 ≤ d at lo
  have increasing := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ 202*(d+1243/5000)-77 by linarith)
  have bound := necessary tf peak bad
  change 16-77*d+202*v < 225*mass G w at bound
  nlinarith only [var,increasing,bound]

/-- Every edge set meeting all pentagons in a weighted violation has normalized
ordered mass greater than 29/1000. -/
theorem hitting {G J : SimpleGraph V} (sub : J ≤ G) (tf : J.CliqueFree 3)
    (free : NoPentagon J) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) (bad : 2/25 ≤ value G w) :
    29/1000 < ApproxRamsey.omitted G J w := by
  linarith only [bad,PentagonTransport.uniform_bound J tf free w hw,ApproxRamsey.subgraph_loss sub w hw.1]

#print axioms necessary
#print axioms middle
#print axioms hitting
end Erdos23.PentagonConflict
