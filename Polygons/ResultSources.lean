import Polygons.Chords

/-! Source definitions for Eddie Lin Rui's conjectures, copied from the archived
formal statements S_oeis_a399145 (@rleshner) and S_oeis_a399147 (@olenzma).
Adapted by placing the source definitions together and moving the theorems
into their respective Preprints modules. See NOTICE for credits and licenses.
Source: https://oeis.org/A399145 and https://oeis.org/A399147 -/

namespace OMA.S_oeis_a399145
open Finset

/-- On the unit circle, parameter 1 aligns vertices at 1. Parameter 2 places the
two endpoints of a side at angles ±π/r, so its midpoint lies on the positive real axis. -/
noncomputable def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)

def marker (h i : ℕ) := if h=2 then 2*i+1 else i

def nextV (r i : ℕ) := if i+1 < r then i+1 else 0

noncomputable def vertex (h r j : ℕ) : ℂ := (root (h*r))^(marker h j)

noncomputable def side (h r j : ℕ) (p : ℂ) : Prop :=
  p∈openSegment ℝ (vertex h r j) (vertex h r (nextV r j))

def orderPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun t => 3 ≤ t.1 ∧ t.1 < t.2)

def crossingSet (h N : ℕ) : Set ℂ := {p | ∃ m k i j, 3 ≤ m ∧ m < k ∧ k ≤ N ∧
    i < m ∧ j < k ∧ side h m i p ∧ side h k j p}

def noTriple (h : ℕ) : Prop := ∀ m k l i j t, 3 ≤ m → m < k → k < l → i < m → j < k → t < l →
  ∀ p : ℂ, side h m i p → side h k j p → side h l t p → False

/-- Eddie Lin Rui's distinct proper side-crossing and counting conjectures. -/
def Statement : Prop := noTriple 1 ∧ ∀ N : ℕ, 3≤N →
  (crossingSet 1 N).ncard = 2*∑ mk ∈ orderPairs N, (mk.1-mk.1.gcd mk.2)

end OMA.S_oeis_a399145

/-!
# Proper crossings of aligned regular polygons (OEIS A399147)

Eddie Lin Rui's conjectures concern regular polygons on a common circle. We take
the unit circle and put the midpoint of each polygon's closing side on the
positive horizontal axis. Only the relative interiors of sides count.

Source: https://oeis.org/A399147
Credit: @olenzma
-/

namespace OMA.S_oeis_a399147

/-- Vertex j of the m-gon, extended periodically so side m-1 joins back to vertex 0. -/
noncomputable def vertex (m j : ℕ) : ℝ × ℝ :=
  let θ := (2 * (j : ℝ) + 1) * Real.pi / m
  (Real.cos θ, Real.sin θ)

/-- Orders of the polygons between 3 and n that contain p in an open side. -/
def incidentOrders (n : ℕ) (p : ℝ × ℝ) : Set ℕ :=
  {m | 3 ≤ m ∧ m ≤ n ∧ ∃ i : Fin m,
    p ∈ openSegment ℝ (vertex m i.val) (vertex m (i.val + 1))}

/-- The set counts each crossing point once, regardless of how many polygons meet there. -/
def crossingPoints (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 2 ≤ (incidentOrders n p).encard}

def conjecturedCount (n : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.Icc 3 n, ∑ m ∈ Finset.Ico 3 k,
    (m - if m.factorization 2 = k.factorization 2 then m.gcd k else 0)

end OMA.S_oeis_a399147
