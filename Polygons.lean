import Polygons.ArcRoot
import Polygons.Restrictions
import Polygons.Counting
import Polygons.Midpoint
import Polygons.Results

/-! # Proper crossings of aligned regular polygons

Both conjectures posed by Eddie Lin Rui in A399145 and A399147,
with the original open-math-agents definitions. -/

namespace Polygons

/-- Aligned vertices never produce a proper triple crossing. -/
theorem clear_vertices : Clear 0 := by
  intro m k l hm hmk hkl p pm pk pl
  obtain ⟨small,large⟩ := triple_restrictions hm hmk hkl pm pk pl
  exact exclude_short_triple hm hmk hkl pm pk pl small large

/-- Aligned side midpoints never produce a proper triple crossing. -/
theorem clear_midpoints : Clear (1/2) := clear_midpoint clear_vertices

theorem two_polygons : PairFormula := by
  intro s hs m k hm hk
  exact pair_count hs hm hk

end Polygons

#print axioms Polygons.clear_vertices
#print axioms Polygons.clear_midpoints
