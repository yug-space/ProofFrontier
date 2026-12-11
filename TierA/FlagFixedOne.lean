import TierA.FiniteFlagAtlas
import TierA.FlagCertificates.Replay.Rows1
import TierA.FlagCertificates.Replay.Rows5
import TierA.FlagCertificates.Replay.Rows6
import TierA.FlagCertificates.Replay.Rows7
import TierA.FlagCertificates.Replay.Rows8
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! The one-root fixed-edge coefficients of the actual 107 representative graphs.
The scale for a sampled edge is 240 when incident to the root and 1104 otherwise. -/
namespace FlagFixedOne
open FlagDual Finset SimpleGraph
open scoped Classical
abbrev Vertex := Fin 7

def rootedSum (G : SimpleGraph Vertex) [DecidableRel G.Adj] (m : ℕ) : ℤ :=
  ∑ v : Vertex, ((∑ e ∈ G.edgeFinset, if v ∈ e.toFinset then (240 : ℤ) else 1104) - 60 * (m : ℤ))

/-- Each edge has two endpoints and misses the other five possible singleton roots. -/
theorem rootedSum_eq (G : SimpleGraph Vertex) [DecidableRel G.Adj] (m : ℕ) :
    rootedSum G m = 6000 * (G.edgeFinset.card : ℤ) - 420 * m := by
  have edge (e : Sym2 Vertex) (he : e ∈ G.edgeFinset) :
      (∑ v : Vertex, if v ∈ e.toFinset then (240 : ℤ) else 1104) = 6000 := by
    have two : e.toFinset.card = 2 := by
      rw [Sym2.card_toFinset, if_neg (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))]
    have term (v : Vertex) : (if v ∈ e.toFinset then (240 : ℤ) else 1104) =
        1104 - 864 * (if v ∈ e.toFinset then 1 else 0) := by split_ifs <;> decide
    simp only [term, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    have ef : (univ.filter (fun v : Vertex => v ∈ e.toFinset)) = e.toFinset := by ext; simp
    rw [ef, two]
    decide
  rw [rootedSum, sum_sub_distrib, sum_comm, sum_congr rfl edge]
  simp
  ring

/-- Twice the number of edges in the bit-coded representative, computed using
ordered pairs to avoid quotient representatives for edges. -/
def orderedEdgeCount (c : Nat) : Nat :=
  (List.range 7).foldl (fun count i => count +
    ((List.range 7).filter (fun j => FiniteFlagAtlas.edgeBit c i j)).length) 0

private theorem list_count (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ∑ i : Fin n, if p i then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if p i then (1 : ℕ) else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append, sum_range_succ, ih]
    cases hp : p n <;> simp [hp]

private theorem counts_eq (j : Fin 107) :
    orderedEdgeCount (FiniteFlagAtlas.code j) = 2 * (FiniteFlagAtlas.representative j).edgeFinset.card := by
  let G := FiniteFlagAtlas.representative j
  let f (i : ℕ) := ((List.range 7).filter (fun j' => FiniteFlagAtlas.edgeBit (FiniteFlagAtlas.code j) i j')).length
  have add (n a : ℕ) : (List.range n).foldl (fun k i => k + f i) a = a + ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.foldl_append, ih, sum_range_succ, Nat.add_assoc]
  have sumF : orderedEdgeCount (FiniteFlagAtlas.code j) = ∑ i : Fin 7, f i := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (add 7 0).trans (Nat.zero_add _)
  rw [sumF, G.two_mul_card_edgeFinset]
  simp only [f, list_count]
  have hh : (∑ pair : Fin 7 × Fin 7, if G.Adj pair.1 pair.2 then (1 : ℕ) else 0) =
      (univ.filter (fun pair : Fin 7 × Fin 7 => G.Adj pair.1 pair.2)).card :=
    Finset.sum_boole _ _
  rw [← hh, Fintype.sum_prod_type]
  simp [G, FiniteFlagAtlas.representative_adj]

def fixedRows : List (Nat × Row) := [
  (78,row170), (106,row597), (107,row656), (108,row710), (110,row761),
  (111,row792), (112,row807), (113,row834), (114,row850)]

private def check (i : Fin 107) : Bool :=
  let c := (orderedEdgeCount (FiniteFlagAtlas.code i) : ℤ)
  fixedRows.all fun x => x.2.coefficients.value i == 3000 * c - 420 * (x.1 : ℤ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem checked : ∀ i : Fin 107, check i = true := by decide +kernel

/-- All nine actual one-root fixed rows appearing in the 25 JSON duals have
the correct graph coefficient on every representative in the complete atlas. -/
theorem coefficient_eq (x : ℕ × Row) (hx : x ∈ fixedRows) (i : Fin 107) :
    x.2.coefficients.value i = rootedSum (FiniteFlagAtlas.representative i) x.1 := by
  have h := List.all_eq_true.mp (checked i) x hx
  simp only [beq_iff_eq, counts_eq, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [rootedSum_eq]
  linarith

#print axioms rootedSum_eq
#print axioms coefficient_eq
end FlagFixedOne
