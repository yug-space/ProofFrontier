import Mathlib

/-! # A weight-enumerator implication for a plane of order ten

The MacWilliams equations for the binary incidence code (length 111,
dimension 56, dual equal to the even subcode) pair each weight with its
complement. This file proves the arithmetic consequence of those equations.
The code-theoretic hypotheses and subsequent searches are separate inputs.
See Lam, Thiel and Swiercz, *The non-existence of finite projective planes
of order 10*, Canadian Journal of Mathematics 41 (1989), 1117–1123. -/

namespace SmallPlanes.WeightEnumerator

/-- Representatives 0, 3, 4, 7, ..., 52, 55 of complementary weight pairs. -/
def weight (i : Fin 28) : Nat := 4 * (i.val / 2) + 3 * (i.val % 2)

/-- Consecutive binary Krawtchouk coefficients at length 111. The recurrence
is obtained by logarithmically differentiating (1-z)^w (1+z)^(111-w). -/
def krawtchoukPair (w : Nat) : Nat → ℤ × ℤ
  | 0 => (1, 111 - 2 * (w : ℤ))
  | j + 1 =>
    let (a, b) := krawtchoukPair w j
    (b, ((111 - 2 * (w : ℤ)) * b - (111 - (j : ℤ)) * a) / (j + 2 : ℤ))

/-- Coefficient after pairing complementary weights. At the even indices in
use, both Krawtchouk coefficients are equal. The subtracted term is the
weight count of the dual multiplied by the cardinality of the code. -/
def momentEntry (j : Fin 19) (i : Fin 28) : ℤ :=
  2 * (krawtchoukPair (weight i) (2 * j.val)).1 -
  (if 2 * j.val = weight i ∧ weight i % 4 = 0 then 2^56 else 0)

def satisfiesMoments (A : Fin 28 → ℤ) : Prop :=
  ∀ j, ∑ i, momentEntry j i * A i = 0

private def denominator : ℤ := 75345444531595432486677705935290368

private def multiplier : Fin 19 → ℤ :=
  ![330812225317640159985639, 51020266361067512729352, 23682632007559021907597, 9775285978309732155264, 3473486008664520673220, 1141597100267619641184, 348470241301502161468, 94052027402526479616, 20926319684616182463, 3501037311832792776, 365829113725104381, 7965247460165952, -2698956420419378, 81178463172816, 76377077956610, -7323124291584, -2719411489507, 273803235288, 75740823631]

private def discrepancy (i : Fin 28) : ℤ :=
  (-63525 : ℤ) * (if i = 0 then 1 else 0) +
  (19635 : ℤ) * (if i = 1 then 1 else 0) +
  (-10990 : ℤ) * (if i = 2 then 1 else 0) +
  (3010 : ℤ) * (if i = 3 then 1 else 0) +
  (-1490 : ℤ) * (if i = 4 then 1 else 0) +
  (350 : ℤ) * (if i = 5 then 1 else 0) +
  (-141 : ℤ) * (if i = 6 then 1 else 0) +
  (27 : ℤ) * (if i = 7 then 1 else 0) +
  (-7 : ℤ) * (if i = 8 then 1 else 0) +
  (1 : ℤ) * (if i = 9 then 1 else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certificate : ∀ i : Fin 28,
    (∑ j, multiplier j * momentEntry j i) = denominator * discrepancy i := by
  decide

/-- Here A i is the number of words of weight 'weight i'. The assumptions
set A₀=1, the four forbidden small weights to zero, and A₁₁=111. -/
theorem weight_nineteen (A : Fin 28 → ℤ) (h : satisfiesMoments A)
    (h0 : A 0 = 1) (h3 : A 1 = 0) (h4 : A 2 = 0) (h7 : A 3 = 0)
    (h8 : A 4 = 0) (h11 : A 5 = 111) :
    A 9 = 24675 + 141 * A 6 - 27 * A 7 + 7 * A 8 := by
  have total : ∑ i, (denominator * discrepancy i) * A i = 0 := by
    calc
      _ = ∑ i, (∑ j, multiplier j * momentEntry j i) * A i := by
        simp only [certificate]
      _ = ∑ j, multiplier j * (∑ i, momentEntry j i * A i) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = ∑ j : Fin 19, multiplier j * 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [h j]
      _ = 0 := by simp
  have hz : ∑ i, discrepancy i * A i = 0 := by
    have h' : denominator * (∑ i, discrepancy i * A i) = 0 := by
      simpa only [Finset.mul_sum, mul_assoc] using total
    exact (mul_eq_zero.mp h').resolve_left (by decide)
  simp [discrepancy, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, ite_mul, h0, h3, h4, h7, h8, h11] at hz
  linarith

#print axioms weight_nineteen
end SmallPlanes.WeightEnumerator
