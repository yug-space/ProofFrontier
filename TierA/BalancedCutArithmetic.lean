import Std

/-! Binomial coefficient certificate for the balanced random-sign cut on 25 vertices.
The graph interpretation is given in FlagCertificate.md. -/
namespace BalancedCutArithmetic

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n-k)) else 0

def weight (d : Nat) : Nat := if 5 ≤ d ∧ d % 2 = 1 then 2 else 1

def sign (x : Int) : Int := if x > 0 then 1 else if x < 0 then -1 else 0

def termWith (weights : Nat → Nat) (d e i j h k : Nat) : Int :=
  if i+j+h+k ≤ 12 then
    let a : Int := 2 * (i : Int) - 1
    let b : Int := 2 * (j : Int) - 1
    let x := (weights d : Int) * a - b - 2 * (h : Int) + (d : Int) - 1
    let y := (weights e : Int) * b - a - 2 * (k : Int) + (e : Int) - 1
    let ways := choose (d-1) h * choose (e-1) k * choose (25-d-e) (12-(i+j+h+k))
    (ways : Int) * sign x * sign y
  else 0

abbrev term := termWith weight

/-- The monochromatic-edge probability has denominator twice 25 choose 12. -/
def collisionNumeratorWith (weights : Nat → Nat) (d e : Nat) : Int :=
  (choose 25 12 : Int) +
    ((List.range 2).map fun i => ((List.range 2).map fun j =>
      ((List.range d).map fun h => ((List.range e).map (termWith weights d e i j h)).sum).sum).sum).sum

abbrev collisionNumerator := collisionNumeratorWith weight

def collisionDenominator : Int := 2 * (choose 25 12 : Int)

private def row (d : Nat) : Bool :=
  (List.range 25).all fun e =>
    if 0 < d ∧ d ≤ e ∧ d+e ≤ 25 then
      decide (371450 * collisionNumerator d e ≤ 129097 * collisionDenominator)
    else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem table : (List.range 25).all row = true := by decide

/-- Degrees are listed in nondecreasing order. -/
theorem collision_bound (d e : Nat) (hd : 0 < d) (he : d ≤ e) (h : d+e ≤ 25) :
    371450 * collisionNumerator d e ≤ 129097 * collisionDenominator := by
  have h₁ := List.all_eq_true.mp table d (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ e (List.mem_range.mpr (by omega))
  simpa [hd, he, h] using h₂

theorem sparse_threshold (m : Int) (h : m ≤ 74) : 129097 * m < 26 * 371450 := by omega

#print axioms collision_bound
#print axioms sparse_threshold
end BalancedCutArithmetic
