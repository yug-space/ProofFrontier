import Mathlib.Tactic

/-! A triangle-free 13-vertex circulant defeats independent deletion with a fixed increment. -/
namespace Erdos23.CounterDeletion

abbrev Mask := BitVec 13

/-- Each edge of the circulant is counted once, by its forward jump, 4 or 6.
The mask I deletes its endpoints from the count. -/
def jumpLoss (I c : Mask) (j : Nat) : Nat :=
  ((~~~(I ||| I.rotateLeft j ||| (c ^^^ c.rotateLeft j))).cpop).toNat

def loss (I c : Mask) : Nat := jumpLoss I c 4 + jumpLoss I c 6

def independent (I : Mask) : Bool :=
  I &&& (I.rotateLeft 4 ||| I.rotateLeft 6) == 0

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem full_lower : ∀ c : Mask, 6 ≤ loss 0 c := by decide +kernel

theorem full_attained : loss 0 63 = 6 := by decide +kernel

/-- Finite list of candidate exterior cuts. Only two seed cuts and their
thirteen translations are needed. -/
def candidates : List Mask :=
  (List.range 13).flatMap fun j ↦ [(63 : Mask).rotateLeft j, (1325 : Mask).rotateLeft j]

def exteriorCut (I : Mask) : Nat :=
  candidates.foldl (fun a c ↦ min a (loss I c)) (loss I 63)

/-- All independent deletions have an exhibited exterior cut cheap enough
to obstruct reinsertion by the fixed increment. -/
theorem exterior_certificate : ∀ I : Mask, I ≠ 0 → independent I = true →
    25 * exteriorCut I + I.cpop.toNat * (26 - I.cpop.toNat) ≤ 138 := by decide +kernel

private theorem le_fold {I c : Mask} (optimal : ∀ d, loss I c ≤ loss I d)
    (cs : List Mask) (a : Nat) (initial : loss I c ≤ a) :
    loss I c ≤ cs.foldl (fun b d ↦ min b (loss I d)) a := by
  induction cs generalizing a with
  | nil => exact initial
  | cons d cs ih => exact ih _ (le_min initial (optimal d))

/-- Every completion of a cut optimal on the retained vertices exceeds the
proposed increment, for every nonempty independent deletion in the circulant. -/
theorem strict_obstruction {I c : Mask} (nonempty : I ≠ 0) (indep : independent I = true)
    (optimal : ∀ d, loss I c ≤ loss I d) :
    I.cpop.toNat*(26-I.cpop.toNat) < 25*(loss 0 c - loss I c) := by
  have h := exterior_certificate I nonempty indep
  have he : loss I c ≤ exteriorCut I := le_fold optimal candidates _ (optimal 63)
  have hfull := full_lower c
  omega

theorem cost_increment_fails {k q p W L O lo hi : ℝ}
    (whole : 6*lo^2 ≤ L) (exterior : O ≤ q*hi^2)
    (mass : p*(2*W-p) ≤ k*(26-k)*hi^2)
    (count : 25*q + k*(26-k) ≤ 138) (near : 23*hi^2 < 25*lo^2) :
    p*(2*W-p) < 25*(L-O) := by
  have scaled := mul_le_mul_of_nonneg_right count (sq_nonneg hi)
  nlinarith only [whole, exterior, mass, near, scaled]

/-- An optimal exterior cut with average added coefficient one suffices for a
whole neighborhood of arbitrary weights on this graph. -/
theorem neighborhood_slack (t Y : ℝ) :
    25*(2*t^2 + t*Y) ≤ (9*t+Y)^2 := by
  nlinarith only [sq_nonneg (2*Y-7*t), sq_nonneg t]

#print axioms strict_obstruction
#print axioms full_lower
#print axioms exterior_certificate
#print axioms cost_increment_fails
#print axioms neighborhood_slack
end Erdos23.CounterDeletion
