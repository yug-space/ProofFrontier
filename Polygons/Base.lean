import Mathlib

/-! Circle coordinates are measured in turns. The shift 0 aligns vertices, 1/2 aligns midpoints. -/
noncomputable section
namespace Polygons

/-- Point on the unit circle at parameter t. -/
def pt (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Relative interior of the chord with initial argument x and angular width w. -/
def edge (x w : ℝ) : Set ℂ := openSegment ℝ (pt x) (pt (x+w))

/-- The open arc with initial argument x and angular width w, modulo one turn. -/
def inside (x w t : ℝ) : Prop := ∃ z : ℤ, x < t + z ∧ t + z < x+w

/-- Start of side i for order m and shift s. -/
def start (s : ℝ) (m i : ℕ) : ℝ := (i+s) / m

/-- Points of the boundary that are not vertices. -/
def boundary (s : ℝ) (m : ℕ) : Set ℂ :=
  {p | ∃ i : Fin m, p ∈ edge (start s m i) (1/(m:ℝ))}

/-- No proper triple intersection for polygons of distinct orders. -/
def Clear (s : ℝ) : Prop := ∀ m k l : ℕ, 3 ≤ m → m < k → k < l →
  ∀ p : ℂ, p ∈ boundary s m → p ∈ boundary s k → p ∈ boundary s l → False

/-- The common vertices predicted by the two respective problems. -/
def shared (s : ℝ) (m k : ℕ) : ℕ :=
  if s = 0 ∨ m.factorization 2 = k.factorization 2 then Nat.gcd m k else 0

end Polygons
