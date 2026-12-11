import Std

/-! Exact arithmetic for a randomized cut in triangle-free graphs on 25 vertices.
The probabilistic argument relating this table to graphs is in FlagCertificate.md. -/
namespace FlagCutArithmetic

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private def binomial (n j : Nat) : Nat :=
  factorial n / (factorial j * factorial (n-j))

/-- The integer part of the square root on the degree range 1 through 24. -/
def weight (d : Nat) : Nat :=
  if d < 4 then 1 else if d < 9 then 2 else if d < 16 then 3 else 4

/-- Unnormalized mean sign of a threshold applied to d−1 independent signs. -/
def response (d w : Nat) : Int :=
  ((List.range d).map fun j =>
    let x : Int := (w : Int) + 2 * (j : Int) - ((d-1 : Nat) : Int)
    let sign : Int := if 0 < x then 1 else if x < 0 then -1 else 0
    (binomial (d-1) j : Int) * sign).sum

def denominator (d e : Nat) : Int := 4 * 2^(d-1) * 2^(e-1)

def numerator (d e : Nat) : Int :=
  2 * 2^(d-1) * 2^(e-1) +
    response d (weight d - 1) * response e (weight e - 1) -
    response d (weight d + 1) * response e (weight e + 1)

private def validEntry (d e : Nat) : Bool :=
  if 0 < d ∧ 0 < e ∧ d+e ≤ 25 then
    decide (1048576 * numerator d e ≤ 425189 * denominator d e ∧
      8192 * numerator d e ≤ (27 * ((d+e : Nat) : Int) + 2782) * denominator d e)
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem table : (List.range 25).all (fun d => (List.range 25).all (validEntry d)) = true := by
  decide

theorem collision_bounds (d e : Nat) (hd : 0 < d) (he : 0 < e) (h : d+e ≤ 25) :
    1048576 * numerator d e ≤ 425189 * denominator d e ∧
    8192 * numerator d e ≤ (27 * ((d+e : Nat) : Int) + 2782) * denominator d e := by
  have h₁ := List.all_eq_true.mp table d (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ e (List.mem_range.mpr (by omega))
  simpa [validEntry, hd, he, h] using h₂

theorem sparse_threshold (m : Int) (h : m ≤ 66) :
    27 * 25 * (m - 26) + 2782 * m < 26 * 8192 := by omega

#print axioms collision_bounds
#print axioms sparse_threshold
end FlagCutArithmetic
