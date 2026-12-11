import TierA.FlagRowRealization
import TierA.FlagCertificates.Replay.Verified

/-! Apply the saved range of exact certificates to triangle-free graphs. -/
namespace FlagRange
open Finset
open scoped Classical

/-- A kernel proof of the local coefficient identities for a covered edge
count suffices for the unrestricted graph theorem at that count. -/
theorem cut_of_row_identities (G : FlagHistogram.Graph) (ht : G.CliqueFree 3)
    (hc : FlagDual.covered G.edgeFinset.card)
    (identities : ∀ t ∈ (FlagDual.certificateFor G.edgeFinset.card).terms,
      ∃ formula, Realizes G ht t.row formula) : FlagHistogram.Cut25 G :=
  cut_of_certificate G ht _ (FlagDual.certificateFor_valid hc) identities

#print axioms cut_of_row_identities
end FlagRange
