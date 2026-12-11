import TierA.FlagCertificates.Edge77.Cut0
import TierA.FlagCertificates.Edge77.Cut1
import TierA.FlagCertificates.Edge77.Cut2
import TierA.FlagCertificates.Edge77.Cut3
import TierA.FlagCertificates.Edge77.Cut4
import TierA.FlagCertificates.Edge77.Cut5
import TierA.FlagCertificates.Edge77.Cut6
import TierA.FlagCertificates.Edge77.Cut7
import TierA.FlagEdgeRows

/-! All eight partial-colouring row identities used in the 77-edge certificate. -/
namespace Flag77Cut
open Flag77Data

theorem all_rows (k : Fin 8) (j : Fin 107) [DecidableRel (FiniteFlagAtlas.representative j).Adj] :
    (row k).coefficients.value j =
      FlagEdgeRows.cut (FiniteFlagAtlas.representative j) (spec k).r (spec k).mask (spec k).signs := by
  rw [← eval_eq k j]
  fin_cases k
  · exact Check0.all_cells j
  · exact Check1.all_cells j
  · exact Check2.all_cells j
  · exact Check3.all_cells j
  · exact Check4.all_cells j
  · exact Check5.all_cells j
  · exact Check6.all_cells j
  · exact Check7.all_cells j

#print axioms all_rows
end Flag77Cut
