import TierA.FlagFourFold
import TierA.FlagFourRoot
import TierA.Flag77Data

/-! The five fixed-edge rows of the 77-edge dual on the 107 certified representatives. -/
namespace Reduced77Fixed
open Finset FlagDual FlagRoots FiniteFlagAtlas FlagTupleEnum FlagEdgeEval Flag77Data

def atRoot {r : ℕ} (edges : List (V × V)) (f : Fin r → V) : ℤ :=
  (edges.map (fun p => (FlagEdgeRows.edgeScale r (outsideCount f p.1 p.2) : ℤ))).sum - 4620

theorem atRoot_eq (j : Fin 107) [DecidableRel (representative j).Adj] {r : ℕ} (f : Fin r → V) :
    atRoot (data j).edges f = fixedAt (representative j) f 77 := by
  unfold atRoot fixedAt
  rw [edges_eq]
  have h := FlagFastEdge.edgeList_eq (representative j) (adj (data j).matrix) (adj_eq j)
    (fun a b => (FlagEdgeRows.edgeScale r (outsideCount f a b) : ℤ))
  exact congrArg (fun z : ℤ => z - 4620) h

def small (j : Fin 107) (r mask : ℕ) (sig : (Fin r → V) → ℕ) : ℤ :=
  enumerateDistinct r (fun f => if sig f = mask then atRoot (data j).edges f else 0)

theorem small_eq (j : Fin 107) [DecidableRel (representative j).Adj] (r mask : ℕ)
    (sig : (Fin r → V) → ℕ) (h : ∀ f, sig f = rootFn (representative j) f) :
    small j r mask sig = FlagEdgeRows.fixed (representative j) r mask 77 := by
  unfold small FlagEdgeRows.fixed
  rw [← sum_validRoots (representative j) r mask _ (fun ρ => h ρ)]
  exact sum_congr rfl (fun ρ _ => (atRoot_eq j ρ).trans (fixedAt_eq (representative j) ρ 77))

def four (j : Fin 107) (mask : ℕ) : ℤ :=
  FlagFourFold.raw (adj (data j).matrix) mask (atRoot (data j).edges)

theorem four_eq (j : Fin 107) [DecidableRel (representative j).Adj] (z : Fin 64) :
    four j z = FlagEdgeRows.fixed (representative j) 4 z 77 := by
  unfold four
  rw [FlagFourFold.raw_eq (representative j) _ (adj_eq j) z _]
  exact small_eq j 4 z _ (fun _ => rfl)

def sig2 (j : Fin 107) (f : Fin 2 → V) : ℕ := (adj (data j).matrix (f 0) (f 1)).toNat

private theorem sig2_eq (j : Fin 107) [DecidableRel (representative j).Adj] (f : Fin 2 → V) :
    sig2 j f = rootFn (representative j) f := by
  simp [sig2, adj_eq, rootFn, Fin.sum_univ_succ, FlagRoots.lexBit]
  cases edgeBit (code j) (f 0) (f 1) <;> rfl

def c8 (j : Fin 107) := small j 1 0 (fun _ => 0)
def c9 (j : Fin 107) := small j 2 0 (sig2 j)
def c10 (j : Fin 107) := small j 3 3 (FlagFourRoot.sig3 (adj (data j).matrix))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem check8 : ∀ j : Fin 107, Reduced77.row8.coefficients.value j = c8 j := by decide +kernel
private theorem check9 : ∀ j : Fin 107, Reduced77.row9.coefficients.value j = c9 j := by decide +kernel
private theorem check10 : ∀ j : Fin 107, Reduced77.row10.coefficients.value j = c10 j := by decide +kernel
private theorem check11 : ∀ j : Fin 107, Reduced77.row11.coefficients.value j = four j 0 := by decide +kernel
private theorem check12 : ∀ j : Fin 107, Reduced77.row12.coefficients.value j = four j 7 := by decide +kernel

theorem row8 (j : Fin 107) [DecidableRel (representative j).Adj] :
    Reduced77.row8.coefficients.value j = FlagEdgeRows.fixed (representative j) 1 0 77 :=
  (check8 j).trans (small_eq j 1 0 _ (by intro f; simp [rootFn]))

theorem row9 (j : Fin 107) [DecidableRel (representative j).Adj] :
    Reduced77.row9.coefficients.value j = FlagEdgeRows.fixed (representative j) 2 0 77 :=
  (check9 j).trans (small_eq j 2 0 _ (sig2_eq j))

theorem row10 (j : Fin 107) [DecidableRel (representative j).Adj] :
    Reduced77.row10.coefficients.value j = FlagEdgeRows.fixed (representative j) 3 3 77 :=
  (check10 j).trans (small_eq j 3 3 _ (FlagFourRoot.sig3_eq _ _ (adj_eq j)))

theorem row11 (j : Fin 107) [DecidableRel (representative j).Adj] :
    Reduced77.row11.coefficients.value j = FlagEdgeRows.fixed (representative j) 4 0 77 :=
  (check11 j).trans (four_eq j 0)

theorem row12 (j : Fin 107) [DecidableRel (representative j).Adj] :
    Reduced77.row12.coefficients.value j = FlagEdgeRows.fixed (representative j) 4 7 77 :=
  (check12 j).trans (four_eq j 7)

#print axioms row8
#print axioms row9
#print axioms row10
#print axioms row11
#print axioms row12
end Reduced77Fixed
