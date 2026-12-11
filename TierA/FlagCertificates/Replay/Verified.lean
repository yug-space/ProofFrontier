import TierA.FlagCertificates.Replay.Checks0
import TierA.FlagCertificates.Replay.Checks1
import TierA.FlagCertificates.Replay.Checks2
import TierA.FlagCertificates.Replay.Checks3
import TierA.FlagCertificates.Replay.Checks4
import TierA.FlagCertificates.Replay.Checks5
import TierA.FlagCertificates.Replay.Checks6
import TierA.FlagCertificates.Replay.Soundness

/-! The 25 exact dual contradictions for the seven-vertex atlas. -/
namespace FlagDual

def covered (m : ℕ) : Prop := (74 ≤ m ∧ m ≤ 86) ∨ (105 ≤ m ∧ m ≤ 116)

/-- The value outside the listed interval is unused. -/
def certificateFor : ℕ → Certificate
  | 74 => cert74
  | 75 => cert75
  | 76 => cert76
  | 77 => cert77
  | 78 => cert78
  | 79 => cert79
  | 80 => cert80
  | 81 => cert81
  | 82 => cert82
  | 83 => cert83
  | 84 => cert84
  | 85 => cert85
  | 86 => cert86
  | 105 => cert105
  | 106 => cert106
  | 107 => cert107
  | 108 => cert108
  | 109 => cert109
  | 110 => cert110
  | 111 => cert111
  | 112 => cert112
  | 113 => cert113
  | 114 => cert114
  | 115 => cert115
  | 116 => cert116
  | _ => cert74

theorem certificateFor_valid {m : ℕ} (hm : covered m) : (certificateFor m).valid = true := by
  rcases hm with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · interval_cases m
    · exact valid74
    · exact valid75
    · exact valid76
    · exact valid77
    · exact valid78
    · exact valid79
    · exact valid80
    · exact valid81
    · exact valid82
    · exact valid83
    · exact valid84
    · exact valid85
    · exact valid86
  · interval_cases m
    · exact valid105
    · exact valid106
    · exact valid107
    · exact valid108
    · exact valid109
    · exact valid110
    · exact valid111
    · exact valid112
    · exact valid113
    · exact valid114
    · exact valid115
    · exact valid116

theorem certificateFor_edgeCount {m : ℕ} (hm : covered m) : (certificateFor m).edgeCount = m := by
  rcases hm with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> interval_cases m <;> rfl

/-- A nonempty histogram cannot satisfy the raw equality/inequality rows of its
corresponding exported certificate. The identification of each raw coefficient
with its actual graph-sampling formula is a separate input. -/
theorem excludes_histogram {m : ℕ} (hm : covered m) (hist : Histogram)
    (nonempty : ∃ j, 0 < hist j)
    (rows : ∀ t ∈ (certificateFor m).terms, t.row.satisfied hist) : False :=
  certificate_excludes_histogram _ (certificateFor_valid hm) hist nonempty rows

#print axioms certificateFor_valid
#print axioms certificateFor_edgeCount
#print axioms excludes_histogram
end FlagDual
