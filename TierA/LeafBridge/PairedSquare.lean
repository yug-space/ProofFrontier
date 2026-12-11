import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace Erdos23.PairedSquare

/-- An independent pair of cuts gives a nonnegative square, even after localization
by a nonnegative weight on the sampled graph and root tuple. -/
theorem nonnegative {R C : Type} [Fintype R] [Fintype C] (mass : R → ℚ)
    (hm : ∀ r, 0 ≤ mass r) (weight : R → C → ℚ) (pattern : R → C → ℚ) :
    0 ≤ ∑ r, mass r * ∑ a, ∑ b,
      (weight r a * pattern r a) * (weight r b * pattern r b) := by
  simp_rw [← mul_sum, ← sum_mul]
  exact sum_nonneg fun r _ ↦ mul_nonneg (hm r) (mul_self_nonneg _)

private def bit (n i : Nat) := n / 2^i % 2
private def adj (mask u v : Nat) : Bool :=
  (u != v) && (bit mask (max u v * (max u v - 1) / 2 + min u v) == 1)

private def value (mask u v w x : Nat) : Int :=
  let center := bit mask u
  let pattern := (if bit mask v = center then 0 else 1) +
    (if bit mask w = center then 0 else 2) + (if bit mask x = center then 0 else 4)
  if pattern = 0 then -1 else if pattern = 7 then 5 else -2

/-- Sum over ordered induced four-stars in one labelled six-vertex column. -/
def starScore (graph a b : Nat) : Int := Id.run do
  let mut total : Int := 0
  for u in List.range 6 do
    let neighbors := (List.range 6).filter (adj graph u)
    for v in neighbors do
      for w in neighbors do
        for x in neighbors do
          if v != w && v != x && w != x &&
              !(adj graph v w || adj graph v x || adj graph w x) then
            total := total + value a u v w x * value b u v w x
  return total

/-- Unordered edge and monochromatic-edge counts in one six-slot column. -/
def edges (graph : Nat) (colour : Option Nat) : Nat := Id.run do
  let mut count := 0
  for u in List.range 6 do
    for v in List.range u do
      if adj graph u v && colour.all (fun c ↦ bit c u == bit c v) then count := count + 1
  return count

/-- The root-induced graph is empty. Its colours relative to the first root
are 0,1,1,0. The mask selects which of 32 endpoint profiles change sides. -/
def fourRootGain (graph colour mask : Nat) : Int := Id.run do
  let vs := List.range 6
  let mut total : Int := 0
  for u in vs do
    for v in vs do
      if adj graph u v then
        let rest := (vs.erase u).erase v
        for a in rest do
          for b in rest.erase a do
            if !(adj graph a b) && bit colour a != bit colour b then
              for c in (rest.erase a).erase b do
                let d := 15 - (u+v+a+b+c)
                if bit colour a != bit colour c && bit colour a == bit colour d &&
                    !(adj graph a c || adj graph a d || adj graph b c ||
                      adj graph b d || adj graph c d) then
                  let cell (x : Nat) := (if bit colour x = bit colour a then 0 else 1) +
                    (if adj graph a x then 2 else 0) + (if adj graph b x then 4 else 0) +
                    (if adj graph c x then 8 else 0) + (if adj graph d x then 16 else 0)
                  if bit mask (cell u) != bit mask (cell v) then
                    total := total + (if bit colour u = bit colour v then -1 else 1)
  return total

#print axioms nonnegative
end Erdos23.PairedSquare

namespace Erdos23.PairedCertificate
open Finset

/-- A finite certificate may couple coloured and uncoloured sample columns.
The graph interpretation supplies nonnegative expected row values. Equality rows
can be signed by negating a row before it enters the certificate. -/
theorem upper_bound {Z Y R : Type} [Fintype Z] [Fintype Y] [Fintype R]
    (z : Z → ℚ) (y : Y → ℚ) (weight : R → ℚ) (gainZ : R → Z → ℚ) (gainY : R → Y → ℚ)
    (score : Z → ℚ) (a b : ℚ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ j, 0 ≤ y j) (hw : ∀ r, 0 ≤ weight r)
    (normZ : ∑ i, z i = 1) (normY : ∑ j, y j = 1)
    (rows : ∀ r, 0 ≤ (∑ i, z i * gainZ r i) + ∑ j, y j * gainY r j)
    (zcol : ∀ i, score i + ∑ r, weight r * gainZ r i ≤ a)
    (ycol : ∀ j, ∑ r, weight r * gainY r j ≤ b) :
    ∑ i, z i * score i ≤ a + b := by
  have reorder {I : Type} [Fintype I] (p : I → ℚ) (f : R → I → ℚ) :
      (∑ i, p i * ∑ r, weight r * f r i) = ∑ r, weight r * ∑ i, p i * f r i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have pos := sum_nonneg (s := univ) (fun r _ ↦ mul_nonneg (hw r) (rows r))
  simp_rw [mul_add, sum_add_distrib] at pos
  have h1 := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (zcol i) (hz i))
  have h2 := sum_le_sum (s := univ) (fun j _ ↦ mul_le_mul_of_nonneg_left (ycol j) (hy j))
  simp_rw [mul_add, sum_add_distrib, reorder, ← sum_mul, normZ, one_mul] at h1
  rw [reorder, ← sum_mul, normY, one_mul] at h2
  linarith

#print axioms upper_bound
end Erdos23.PairedCertificate
