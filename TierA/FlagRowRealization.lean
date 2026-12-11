import TierA.FlagHistogram
import TierA.FlagRootRows

/-! Interpret exact certificates as rooted counts on actual induced samples. -/
namespace FlagRange
open Finset
open scoped Classical

/-- A concrete row must agree on each induced sample with a valid rooted
count. Equality entries in the certificate must be represented by equalities. -/
def Realizes (G : FlagHistogram.Graph) (ht : G.CliqueFree 3)
    (row : FlagDual.Row) (formula : FlagRootRows.Recipe) : Prop :=
  row.descriptor.isEquality = formula.isEquality ∧
    ∀ W ∈ FlagHistogram.samples, (row.coefficients.value (FlagHistogram.index G ht W) : ℚ) =
      formula.score G W

/-- A valid certificate with local row identities excludes every counterexample
to the 25-edge bound on which those identities hold. -/
theorem cut_of_certificate (G : FlagHistogram.Graph) (ht : G.CliqueFree 3)
    (c : FlagDual.Certificate) (valid : c.valid = true)
    (identities : ∀ t ∈ c.terms,
      ∃ formula, Realizes G ht t.row formula) : FlagHistogram.Cut25 G := by
  classical
  let formula (t : FlagDual.Term) : FlagRootRows.Recipe :=
    if h : t ∈ c.terms then Classical.choose (identities t h) else
      .fixed 0 (by decide) ∅ 1
  have realizes (t : FlagDual.Term) (htm : t ∈ c.terms) : Realizes G ht t.row (formula t) := by
    simpa only [formula, dif_pos htm] using Classical.choose_spec (identities t htm)
  apply FlagHistogram.cut_of_local_rows G ht c valid
    (fun t W => (formula t).score G W)
  · exact fun t mem => (realizes t mem).2
  · intro hard t mem
    rw [(realizes t mem).1]
    exact FlagRootRows.Recipe.valid G ht hard (formula t)

end FlagRange
