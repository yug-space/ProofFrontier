import TierA.FiniteFlagAtlas
import TierA.FlagCertificates.Replay.Rows0
/-! Atlas coefficients of the cut row with three ordered independent roots.
The exported policy gives color zero to all roots and the outside vertices
with no root neighbours. The other outside vertices receive color one. -/
namespace FlagCutThree
open FlagDual FiniteFlagAtlas

private abbrev V := Fin 7
private abbrev G7 := SimpleGraph V

private instance repDec (j : Fin 107) : DecidableRel (representative j).Adj := fun a b =>
  inferInstanceAs (Decidable (edgeBit (code j) a.val b.val = true))

/-- Unordered monochromatic edges for the policy of an independent root triple. -/
def loss (G : G7) [DecidableRel G.Adj] (a b c : V) : ℤ :=
  let sign (v : V) := decide (G.Adj v a ∨ G.Adj v b ∨ G.Adj v c)
  ((List.finRange 7).map fun u => ((List.finRange 7).map fun v =>
    if u < v ∧ G.Adj u v ∧ sign u = sign v then (1:ℤ) else 0).sum).sum

/-- The exact integer row with the original scale. All monochromatic edges
have both endpoints outside the independent triple, so their inverse-sampling
weight is 60 × (22 × 21)/(4 × 3) = 2310. -/
def value (G : G7) [DecidableRel G.Adj] : ℤ :=
  2 * 371450 * ((List.finRange 7).map fun a => ((List.finRange 7).map fun b =>
    ((List.finRange 7).map fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c then
        60 * 26 - 2310 * loss G a b c else 0).sum).sum).sum


private def check (j : ℕ) : Bool :=
  if h : j < 107 then
    decide (value (representative ⟨j,h⟩) = row0.coefficients.value j)
  else true

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
private theorem chunk0 : ((List.range 8).all (fun j => check (0 + j))) = true := by decide +kernel
private theorem chunk8 : ((List.range 8).all (fun j => check (8 + j))) = true := by decide +kernel
private theorem chunk16 : ((List.range 8).all (fun j => check (16 + j))) = true := by decide +kernel
private theorem chunk24 : ((List.range 8).all (fun j => check (24 + j))) = true := by decide +kernel
private theorem chunk32 : ((List.range 8).all (fun j => check (32 + j))) = true := by decide +kernel
private theorem chunk40 : ((List.range 8).all (fun j => check (40 + j))) = true := by decide +kernel
private theorem chunk48 : ((List.range 8).all (fun j => check (48 + j))) = true := by decide +kernel
private theorem chunk56 : ((List.range 8).all (fun j => check (56 + j))) = true := by decide +kernel
private theorem chunk64 : ((List.range 8).all (fun j => check (64 + j))) = true := by decide +kernel
private theorem chunk72 : ((List.range 8).all (fun j => check (72 + j))) = true := by decide +kernel
private theorem chunk80 : ((List.range 8).all (fun j => check (80 + j))) = true := by decide +kernel
private theorem chunk88 : ((List.range 8).all (fun j => check (88 + j))) = true := by decide +kernel
private theorem chunk96 : ((List.range 8).all (fun j => check (96 + j))) = true := by decide +kernel
private theorem chunk104 : ((List.range 3).all (fun j => check (104 + j))) = true := by decide +kernel

/-- Every column of the actual JSON cut row 0 equals the graph's sum over
ordered independent root triples. -/
theorem coefficient_eq (j : Fin 107) :
    row0.coefficients.value j = value (representative j) := by
  suffices check j = true by simpa [check, j.isLt, eq_comm] using this
  by_cases h0 : j.val < 8
  · have p := List.all_eq_true.mp chunk0 (j.val - 0) (List.mem_range.mpr (by omega))
    rwa [show 0 + (j.val - 0) = j.val by omega] at p
  by_cases h8 : j.val < 16
  · have p := List.all_eq_true.mp chunk8 (j.val - 8) (List.mem_range.mpr (by omega))
    rwa [show 8 + (j.val - 8) = j.val by omega] at p
  by_cases h16 : j.val < 24
  · have p := List.all_eq_true.mp chunk16 (j.val - 16) (List.mem_range.mpr (by omega))
    rwa [show 16 + (j.val - 16) = j.val by omega] at p
  by_cases h24 : j.val < 32
  · have p := List.all_eq_true.mp chunk24 (j.val - 24) (List.mem_range.mpr (by omega))
    rwa [show 24 + (j.val - 24) = j.val by omega] at p
  by_cases h32 : j.val < 40
  · have p := List.all_eq_true.mp chunk32 (j.val - 32) (List.mem_range.mpr (by omega))
    rwa [show 32 + (j.val - 32) = j.val by omega] at p
  by_cases h40 : j.val < 48
  · have p := List.all_eq_true.mp chunk40 (j.val - 40) (List.mem_range.mpr (by omega))
    rwa [show 40 + (j.val - 40) = j.val by omega] at p
  by_cases h48 : j.val < 56
  · have p := List.all_eq_true.mp chunk48 (j.val - 48) (List.mem_range.mpr (by omega))
    rwa [show 48 + (j.val - 48) = j.val by omega] at p
  by_cases h56 : j.val < 64
  · have p := List.all_eq_true.mp chunk56 (j.val - 56) (List.mem_range.mpr (by omega))
    rwa [show 56 + (j.val - 56) = j.val by omega] at p
  by_cases h64 : j.val < 72
  · have p := List.all_eq_true.mp chunk64 (j.val - 64) (List.mem_range.mpr (by omega))
    rwa [show 64 + (j.val - 64) = j.val by omega] at p
  by_cases h72 : j.val < 80
  · have p := List.all_eq_true.mp chunk72 (j.val - 72) (List.mem_range.mpr (by omega))
    rwa [show 72 + (j.val - 72) = j.val by omega] at p
  by_cases h80 : j.val < 88
  · have p := List.all_eq_true.mp chunk80 (j.val - 80) (List.mem_range.mpr (by omega))
    rwa [show 80 + (j.val - 80) = j.val by omega] at p
  by_cases h88 : j.val < 96
  · have p := List.all_eq_true.mp chunk88 (j.val - 88) (List.mem_range.mpr (by omega))
    rwa [show 88 + (j.val - 88) = j.val by omega] at p
  by_cases h96 : j.val < 104
  · have p := List.all_eq_true.mp chunk96 (j.val - 96) (List.mem_range.mpr (by omega))
    rwa [show 96 + (j.val - 96) = j.val by omega] at p
  have p := List.all_eq_true.mp chunk104 (j.val - 104) (List.mem_range.mpr (by omega))
  rwa [show 104 + (j.val - 104) = j.val by omega] at p

#print axioms coefficient_eq
end FlagCutThree
