import TierA.FlagEdgeRows
import TierA.FlagTupleEnum
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-! Executable formulas for the sums over actual unordered edges in a seven-set.
Lookup of a root label uses the position in the list of distinct root vertices. -/
namespace FlagEdgeEval
open Finset SimpleGraph FlagRoots
abbrev V := Fin 7
abbrev Graph := SimpleGraph V

def maskFn {r : ℕ} (G : Graph) [DecidableRel G.Adj] (f : Fin r → V) (v : V) : ℕ :=
  ∑ i : Fin r, if G.Adj v (f i) then 2 ^ i.val else 0

def rootFn {r : ℕ} (G : Graph) [DecidableRel G.Adj] (f : Fin r → V) : ℕ :=
  ∑ i : Fin r, ∑ j : Fin r, if i < j ∧ G.Adj (f i) (f j) then 2 ^ lexBit r i j else 0

def label {r : ℕ} (G : Graph) [DecidableRel G.Adj] (f : Fin r → V) (v : V) : ℕ :=
  let j := (List.ofFn f).idxOf v
  if j < r then j else r + maskFn G f v

theorem label_eq {r} (G : Graph) [DecidableRel G.Adj] (ρ : Tuple r V) (v : V) :
    label G ρ v = category G ρ v := by
  classical
  by_cases h : v ∈ rootSet ρ
  · obtain ⟨i,_,rfl⟩ := mem_map.mp h
    have dedup := List.nodup_ofFn_ofInjective ρ.injective
    have eq : (List.ofFn ρ).idxOf (ρ i) = i := by
      simpa using dedup.idxOf_getElem i.val (by simp)
    simp [label, eq, i.isLt]
  · have hh : v ∉ List.ofFn ρ := by
      intro hv
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
      exact h (mem_map.mpr ⟨i,mem_univ _,hi⟩)
    simp [label, List.idxOf_eq_length hh, category_outside G ρ h, maskFn, neighborMask]

/-- Compute a symmetric edge statistic from increasing ordered pairs. -/
def edgeSum (G : Graph) [DecidableRel G.Adj] (F : V → V → ℤ) : ℤ :=
  ((List.finRange 7).map fun u => ((List.finRange 7).map fun v =>
    if u < v ∧ G.Adj u v then F u v else 0).sum).sum

private theorem sum_finRange (f : V → ℤ) : ((List.finRange 7).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem edgeSum_eq (G : Graph) [DecidableRel G.Adj] (F : V → V → ℤ)
    (E : Sym2 V → ℤ) (value : ∀ u v, G.Adj u v → F u v = E s(u,v)) :
    edgeSum G F = ∑ e ∈ G.edgeFinset, E e := by
  classical
  let pairs := (univ : Finset (V × V)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have eq : edgeSum G F = ∑ p ∈ pairs, F p.1 p.2 := by
    simp only [edgeSum, sum_finRange, pairs, sum_filter, Fintype.sum_prod_type]
  rw [eq]
  apply sum_bij (fun p _ => s(p.1,p.2))
  · intro p hp
    exact mem_edgeFinset.mpr ((mem_filter.mp hp).2.2)
  · intro p hp q hq same
    rcases Sym2.mk_eq_mk_iff.mp same with h | h
    · exact h
    · have a := (mem_filter.mp hp).2.1
      have b := (mem_filter.mp hq).2.1
      rw [h] at a
      exact False.elim ((not_lt_of_ge b.le) a)
  · intro e he
    have ep : s(e.out.1, e.out.2) = e := e.out_eq
    have a : G.Adj e.out.1 e.out.2 := by
      change s(e.out.1,e.out.2) ∈ G.edgeSet
      simpa only [ep] using (mem_edgeFinset.mp he)
    rcases lt_or_gt_of_ne a.ne with h|h
    · exact ⟨_, mem_filter.mpr ⟨mem_univ _, h, a⟩, ep⟩
    · exact ⟨(e.out.2,e.out.1), mem_filter.mpr ⟨mem_univ _, h, a.symm⟩, Sym2.eq_swap.trans ep⟩
  · intro p hp
    exact value p.1 p.2 (mem_filter.mp hp).2.2

def outsideCount {r} (f : Fin r → V) (a b : V) : ℕ :=
  (if a ∈ List.ofFn f then 0 else 1) + (if b ∈ List.ofFn f then 0 else 1)

private theorem outsideCount_eq {r} (ρ : Tuple r V) {a b : V} (ne : a ≠ b) :
    outsideCount ρ a b = (s(a,b).toFinset \ rootSet ρ).card := by
  have same (v : V) : v ∈ List.ofFn ρ ↔ v ∈ rootSet ρ := by simp [rootSet, eq_comm]
  have eq : s(a,b).toFinset = {a,b} := by ext x; simp [eq_comm]
  have one : ({b} : Finset V) \ rootSet ρ = if b ∈ rootSet ρ then ∅ else {b} := by
    ext x
    by_cases hb : b ∈ rootSet ρ <;> simp [hb] <;> aesop
  rw [eq]
  by_cases ha : a ∈ rootSet ρ <;> by_cases hb : b ∈ rootSet ρ <;>
    simp [outsideCount, same, ha, hb, Finset.insert_sdiff_of_mem, Finset.insert_sdiff_of_notMem, one, ne]

/-- Root-conditioned cost, in integers, on a single representative. -/
def fixedAt {r} (G : Graph) [DecidableRel G.Adj] (f : Fin r → V) (m : ℕ) : ℤ :=
  edgeSum G (fun a b => FlagEdgeRows.edgeScale r (outsideCount f a b)) - 60 * (m : ℤ)

def cutAt {r} (G : Graph) [DecidableRel G.Adj] (f : Fin r → V) (rootMask : ℕ) (signs : List ℤ) : ℤ :=
  let c (v : V) := FlagEdgeRows.expandedColor r rootMask signs (label G f v)
  120 * 371450 * 26 - 2 * edgeSum G (fun a b =>
    (FlagEdgeRows.edgeScale r (outsideCount f a b) : ℤ) * FlagCutPolicy.weight (c a) (c b))

theorem fixedAt_eq {r} (G : Graph) [DecidableRel G.Adj] (ρ : Tuple r V) (m : ℕ) :
    fixedAt G ρ m = (∑ e ∈ G.edgeFinset,
      (FlagEdgeRows.edgeScale r (e.toFinset \ rootSet ρ).card : ℤ)) - 60 * (m : ℤ) := by
  unfold fixedAt
  congr 1
  apply edgeSum_eq
  intro a b adj
  rw [outsideCount_eq _ adj.ne]

private theorem weight_comm (a b : Option Bool) : FlagCutPolicy.weight a b = FlagCutPolicy.weight b a := by
  cases a <;> cases b <;> simp [FlagCutPolicy.weight, eq_comm]

private theorem edge_weight (c : V → Option Bool) (a b : V) :
    FlagCutPolicy.weight (c a) (c b) = FlagCutPolicy.weight (c s(a,b).out.1) (c s(a,b).out.2) := by
  have ep : s(s(a,b).out.1, s(a,b).out.2) = s(a,b) := s(a,b).out_eq
  rcases Sym2.eq_iff.mp ep with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
  exact weight_comm _ _

theorem cutAt_eq {r} (G : Graph) [DecidableRel G.Adj] (ρ : Tuple r V) (rootMask : ℕ) (signs : List ℤ) :
    cutAt G ρ rootMask signs = 120 * (371450 : ℤ) * 26 -
      2 * ∑ e ∈ G.edgeFinset, (FlagEdgeRows.edgeScale r (e.toFinset \ rootSet ρ).card : ℤ) *
      FlagCutPolicy.weight (FlagEdgeRows.policy G ρ rootMask signs e.out.1)
        (FlagEdgeRows.policy G ρ rootMask signs e.out.2) := by
  simp only [cutAt]
  congr 2
  apply edgeSum_eq
  intro a b adj
  rw [outsideCount_eq _ adj.ne, label_eq, label_eq]
  exact congrArg (fun t => (FlagEdgeRows.edgeScale r _ : ℤ) * t)
    (edge_weight (FlagEdgeRows.policy G ρ rootMask signs) a b)

/-- Executable representative coefficient for an equality row. -/
def fixedValue (G : Graph) [DecidableRel G.Adj] (r mask m : ℕ) : ℤ :=
  FlagTupleEnum.enumerateDistinct r fun f => if rootFn G f = mask then fixedAt G f m else 0

/-- Executable representative coefficient for a partial-colouring row. -/
def cutValue (G : Graph) [DecidableRel G.Adj] (r mask : ℕ) (signs : List ℤ) : ℤ :=
  FlagTupleEnum.enumerateDistinct r fun f => if rootFn G f = mask then cutAt G f mask signs else 0

theorem fixedValue_eq (G : Graph) [DecidableRel G.Adj] (r mask m : ℕ) :
    fixedValue G r mask m = FlagEdgeRows.fixed G r mask m := by
  rw [fixedValue, ← FlagTupleEnum.sum_validRoots G r mask (rootFn G) (fun _ => rfl)]
  exact sum_congr rfl (fun ρ _ => fixedAt_eq G ρ m)

theorem cutValue_eq (G : Graph) [DecidableRel G.Adj] (r mask : ℕ) (signs : List ℤ) :
    cutValue G r mask signs = FlagEdgeRows.cut G r mask signs := by
  rw [cutValue, ← FlagTupleEnum.sum_validRoots G r mask (rootFn G) (fun _ => rfl)]
  exact sum_congr rfl (fun ρ _ => cutAt_eq G ρ mask signs)

#print axioms fixedValue_eq
#print axioms cutValue_eq

#print axioms fixedAt_eq
#print axioms cutAt_eq
end FlagEdgeEval
