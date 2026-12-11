import TierA.FlagEdgeEval
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Precompute a representative's edge list and cache the seven endpoint
categories when evaluating many rooted cut rows. -/
namespace FlagFastEdge
open FlagEdgeEval
abbrev AdjTable := V → V → Bool

def edgeList (A : AdjTable) (us vs : List V) : List (V × V) :=
  us.flatMap (fun u => (vs.filter (fun v => decide (u < v) && A u v)).map (fun v => (u,v)))

private theorem filtered (p : V → Bool) (f : V → ℤ) (l : List V) :
    ((l.filter p).map f).sum = (l.map (fun v => if p v then f v else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih]

private theorem flat_edges (A : AdjTable) (us vs : List V) (f : V → V → ℤ) :
    ((edgeList A us vs).map (fun e => f e.1 e.2)).sum =
      (us.map (fun u => (vs.map (fun v => if decide (u < v) && A u v then f u v else 0)).sum)).sum := by
  induction us with
  | nil => rfl
  | cons x xs ih =>
    simp only [edgeList, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons]
    rw [filtered]
    exact congrArg (_ + ·) ih

theorem edgeList_eq (G : Graph) [DecidableRel G.Adj] (A : AdjTable)
    (ha : ∀ u v, A u v = decide (G.Adj u v)) (f : V → V → ℤ) :
    ((edgeList A (List.finRange 7) (List.finRange 7)).map (fun e => f e.1 e.2)).sum = edgeSum G f := by
  rw [flat_edges]
  simp only [edgeSum, ha, Bool.and_eq_true, decide_eq_true_eq]

def bits (A : AdjTable) (v : V) : List V → ℕ
  | [] => 0
  | x :: xs => (A v x).toNat + 2 * bits A v xs

theorem bits_eq (G : Graph) [DecidableRel G.Adj] (A : AdjTable)
    (ha : ∀ u v, A u v = decide (G.Adj u v)) (v : V) {r : ℕ} (f : Fin r → V) :
    bits A v (List.ofFn f) = maskFn G f v := by
  induction r with
  | zero => simp [bits, maskFn]
  | succ r ih =>
    rw [List.ofFn_succ, bits, ih]
    simp only [maskFn, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ, ha]
    rw [Finset.mul_sum]
    congr 1
    · by_cases h : G.Adj v (f 0) <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : G.Adj v (f i.succ) <;> simp [h, pow_succ, mul_comm]

structure Info where
  inside : Bool
  color : Option Bool

structure Seven where
  a0 : Info
  a1 : Info
  a2 : Info
  a3 : Info
  a4 : Info
  a5 : Info
  a6 : Info

def Seven.get (x : Seven) (v : V) : Info :=
  match v.val with
  | 0 => x.a0 | 1 => x.a1 | 2 => x.a2 | 3 => x.a3 | 4 => x.a4 | 5 => x.a5 | _ => x.a6

def cache (f : V → Info) : Seven := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

@[simp] theorem cache_get (f : V → Info) (v : V) : (cache f).get v = f v := by fin_cases v <;> rfl

def lookup (negative positive raw : ℕ) : Option Bool :=
  if negative.testBit raw then some false else if positive.testBit raw then some true else none

def info (A : AdjTable) (r : ℕ) (xs : List V) (palette : ℕ → Option Bool) (v : V) : Info :=
  let ix := xs.idxOf v
  if ix < r then ⟨true, palette ix⟩ else ⟨false, palette (r + bits A v xs)⟩

private theorem info_color (G : Graph) [DecidableRel G.Adj] (A : AdjTable)
    (ha : ∀ u v, A u v = decide (G.Adj u v)) {r : ℕ} (f : Fin r → V)
    (palette : ℕ → Option Bool) (v : V) :
    (info A r (List.ofFn f) palette v).color = palette (label G f v) := by
  simp only [info, label, bits_eq G A ha]
  split <;> rfl

private theorem info_inside (A : AdjTable) {r : ℕ} (f : Fin r → V)
    (palette : ℕ → Option Bool) (v : V) :
    (info A r (List.ofFn f) palette v).inside = decide (v ∈ List.ofFn f) := by
  by_cases hv : v ∈ List.ofFn f
  · have lt := List.idxOf_lt_length_of_mem hv
    simp only [List.length_ofFn] at lt
    simp [info, lt, hv]
  · simp [info, hv]

/-- Each edge receives one of three scale factors, according to how many
endpoints lie among the roots. -/
def factor (r : ℕ) (a b : Info) : ℤ :=
  (if a.inside then if b.inside then (FlagEdgeRows.edgeScale r 0 : ℤ) else FlagEdgeRows.edgeScale r 1
   else if b.inside then FlagEdgeRows.edgeScale r 1 else FlagEdgeRows.edgeScale r 2) *
    FlagCutPolicy.weight a.color b.color

def cut (r : ℕ) (A : AdjTable) (edges : List (V × V)) (palette : ℕ → Option Bool)
    (xs : List V) : ℤ :=
  let T := cache (info A r xs palette)
  120*371450*26 - 2 * (edges.map (fun xy => factor r (T.get xy.1) (T.get xy.2))).sum

theorem cut_eq (G : Graph) [DecidableRel G.Adj] (A : AdjTable)
    (ha : ∀ u v, A u v = decide (G.Adj u v)) (edges : List (V × V))
    (he : edges = edgeList A (List.finRange 7) (List.finRange 7))
    {r : ℕ} (rootMask : ℕ) (signs : List ℤ) (palette : ℕ → Option Bool)
    (hp : ∀ n, palette n = FlagEdgeRows.expandedColor r rootMask signs n) (f : Fin r → V) :
    cut r A edges palette (List.ofFn f) = cutAt G f rootMask signs := by
  simp only [cut, cutAt, he, cache_get]
  rw [edgeList_eq G A ha (fun a b => factor r (info A r (List.ofFn f) palette a) (info A r (List.ofFn f) palette b))]
  congr 2
  apply congrArg (edgeSum G)
  funext a b
  simp only [factor, info_color G A ha, info_inside, hp, outsideCount]
  by_cases ha' : a ∈ List.ofFn f <;> by_cases hb' : b ∈ List.ofFn f <;> simp [ha',hb']

end FlagFastEdge
