import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! Restricting independent-pair mass transfer to endpoint-optimal cuts can exceed
the Erdős allowance, even at a positive split in the strict middle density band. -/

namespace Erdos23.EndpointMinimizerBarrier

abbrev V := Fin 8
abbrev Cut := V → Bool

def edges : List (V × V) := [
  (0,2), (1,3), (2,3), (0,5), (1,5), (0,6), (1,6), (4,6), (3,7), (4,7), (5,7)]

def graph : SimpleGraph V where
  Adj u v := (u,v) ∈ edges ∨ (v,u) ∈ edges
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide +kernel⟩

theorem fixture : edges.Nodup ∧ (∀ e ∈ edges, e.swap ∉ edges) ∧
    ¬graph.Adj 4 2 ∧ graph.CliqueFree 3 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · change ¬((4,2) ∈ edges ∨ (2,4) ∈ edges)
    decide +kernel
  · intro s h
    obtain ⟨u,v,z,uv,uz,vz,_⟩ := SimpleGraph.is3Clique_iff.mp h
    have check : ∀ u v z : V, ((u,v) ∈ edges ∨ (v,u) ∈ edges) →
        ((u,z) ∈ edges ∨ (z,u) ∈ edges) → ¬((v,z) ∈ edges ∨ (z,v) ∈ edges) := by
      decide +kernel
    exact check u v z uv uz vz

/-- Mass on vertices 4 and 2, respectively, with all other weights fixed. -/
def weights (a b : ℕ) : V → ℕ := ![4,5,b,4,a,3,4,4]

def left := weights 12 0
def right := weights 0 12
def mid := weights 6 6

def loss (w : V → ℕ) (c : Cut) : ℕ :=
  (edges.map fun (u,v) ↦ if c u = c v then w u * w v else 0).sum

def mask (n : ℕ) (i : V) : Bool := n.testBit i.val

/-- All endpoint-optimal cuts, including ties, have exactly the same midpoint cost. -/
theorem profiles : ∀ c : Cut, 28 ≤ loss left c ∧ 28 ≤ loss right c ∧ 32 ≤ loss mid c ∧
    (loss left c = 28 → loss right c = 76) ∧ (loss right c = 28 → loss left c = 76) ∧
    2 * loss mid c = loss left c + loss right c := by
  decide +kernel

theorem witnesses :
    (loss left (mask 19), loss right (mask 19)) = (28,76) ∧
    (loss left (mask 105), loss right (mask 105)) = (76,28) ∧
    (loss left (mask 27), loss right (mask 27), loss mid (mask 27)) = (32,32,32) := by
  decide +kernel

def minimizer (w : V → ℕ) (c : Cut) : Prop := ∀ d : Cut, loss w c ≤ loss w d

theorem restricted_fails (c : Cut) (h : minimizer left c ∨ minimizer right c) :
    loss mid c = 52 ∧ (∑ i, mid i)^2 < 25 * loss mid c := by
  obtain ⟨a,b,_,atA,atB,midEq⟩ := profiles c
  obtain ⟨hc,hd,_⟩ := witnesses
  have mass : (∑ i, mid i) = 36 := by decide +kernel
  rw [mass]
  rcases h with h | h
  · have ub := (h (mask 19)).trans_eq (congrArg Prod.fst hc)
    have other := atA (le_antisymm ub a)
    omega
  · have ub := (h (mask 105)).trans_eq (congrArg Prod.snd hd)
    have other := atB (le_antisymm ub b)
    omega

/-- Any probability mixture of two endpoint-optimal cuts still costs 52 at the midpoint. -/
theorem restricted_mix (c d : Cut) (hc : minimizer left c ∨ minimizer right c)
    (hd : minimizer left d ∨ minimizer right d) (p : ℝ) :
    p * loss mid c + (1-p) * loss mid d = 52 ∧ minimizer mid (mask 27) := by
  constructor
  · rw [(restricted_fails c hc).1, (restricted_fails d hd).1]
    push_cast
    ring
  · intro e
    exact (show loss mid (mask 27) = 32 by decide +kernel).trans_le (profiles e).2.2.1

/-- Both endpoints and the positive midpoint have ordered density 23/72.
The unrestricted midpoint optimum of 32 lies strictly below the allowance. -/
theorem middle_band :
    (∀ i, 0 < mid i) ∧
    (∀ w ∈ [left,right,mid], (∑ i, w i) = 36 ∧ (edges.map (fun (i,j) ↦ w i * w j)).sum = 207) ∧
    2486 * 36^2 < 10000 * (2*207) ∧ 10000 * (2*207) < 3197 * 36^2 ∧
    25 * loss mid (mask 27) < (∑ i, mid i)^2 := by decide +kernel

#print axioms fixture
#print axioms profiles
#print axioms witnesses
#print axioms restricted_fails
#print axioms restricted_mix
#print axioms middle_band
end Erdos23.EndpointMinimizerBarrier
