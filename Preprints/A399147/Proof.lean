import Polygons

open Polygons

namespace OMA.S_oeis_a399147

/-- Eddie Lin Rui's two assertions for side-midpoint alignment. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ p : ℝ × ℝ, (incidentOrders n p).encard ≤ 2) ∧
    (crossingPoints n).encard = (conjecturedCount n : ℕ∞) :=
  main_of_clear clear_midpoints two_polygons

end OMA.S_oeis_a399147

#print axioms OMA.S_oeis_a399147.main
