import TierA.FlagTupleEnum
import TierA.FlagEdgeEval

/-! For four roots, choose the vertices sequentially, retaining candidates
whose adjacency to all earlier choices has the requested bits. -/
namespace FlagFourFold
open Finset FlagRoots FlagTupleEnum FlagEdgeEval

def seven (f : Fin 7 → ℤ) : ℤ := (List.ofFn f).sum

def raw (adj : Fin 7 → Fin 7 → Bool) (mask : ℕ) (F : (Fin 4 → Fin 7) → ℤ) : ℤ :=
  let pair (n : ℕ) (x y : Fin 7) := x ≠ y ∧ adj x y = mask.testBit n
  seven fun a => seven fun b => if pair 0 a b then
    seven fun c => if pair 1 a c ∧ pair 3 b c then
      seven fun d => if pair 2 a d ∧ pair 4 b d ∧ pair 5 c d then
        F ![a,b,c,d] else 0
    else 0
  else 0

def complete (G : Graph) [DecidableRel G.Adj] (mask : ℕ) (F : (Fin 4 → Fin 7) → ℤ) : ℤ :=
  raw (fun a b => decide (G.Adj a b)) mask F

private theorem mask_law : ∀ (z : Fin 64) (b0 b1 b2 b3 b4 b5 : Bool),
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) = z.val) ↔
      b0 = z.val.testBit 0 ∧ b1 = z.val.testBit 1 ∧ b2 = z.val.testBit 2 ∧
      b3 = z.val.testBit 3 ∧ b4 = z.val.testBit 4 ∧ b5 = z.val.testBit 5 := by
  intro z b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    revert z <;> decide +kernel

private theorem tuple_code (G : Graph) [DecidableRel G.Adj] (a b c d : Fin 7) :
    rootFn G ![a,b,c,d] =
    (if G.Adj a b then 1 else 0) + (if G.Adj a c then 2 else 0) +
    (if G.Adj a d then 4 else 0) + (if G.Adj b c then 8 else 0) +
    (if G.Adj b d then 16 else 0) + (if G.Adj c d then 32 else 0) := by
  simp [rootFn, Fin.sum_univ_succ, lexBit, Fin.reduceLT]
  ring

private theorem seven_ite (P : Prop) [Decidable P] (f : Fin 7 → ℤ) :
    (if P then seven f else 0) = seven (fun x => if P then f x else 0) := by
  by_cases h : P <;> simp [h, seven]

theorem complete_eq (G : Graph) [DecidableRel G.Adj] (z : Fin 64) (F : (Fin 4 → Fin 7) → ℤ) :
    complete G z F =
      enumerateDistinct 4 (fun f => if rootFn G f = z.val then F f else 0) := by
  dsimp only [complete, raw]
  change seven (fun a => seven (fun b => _)) =
    seven (fun a => seven (fun b => seven (fun c => seven (fun d => _))))
  congr 1
  funext a
  congr 1
  funext b
  rw [seven_ite]
  congr 1
  funext c
  rw [← ite_and, seven_ite]
  congr 1
  funext d
  let f : Fin 4 → Fin 7 := ![a,b,c,d]
  have nf : (List.ofFn f).Nodup ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp [f, List.ofFn_succ, and_assoc]
  have ms := mask_law z (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a d))
    (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj c d))
  simp only [decide_eq_true_eq] at ms
  change (if _ then if _ then F f else 0 else 0) =
    if (List.ofFn f).Nodup then if rootFn G f = z.val then F f else 0 else 0
  simp only [← ite_and]
  congr 1
  apply propext
  simp only [nf, show rootFn G f = _ from tuple_code G a b c d, ms]
  tauto

theorem raw_eq (G : Graph) [DecidableRel G.Adj] (A : Fin 7 → Fin 7 → Bool)
    (ha : ∀ x y, A x y = decide (G.Adj x y)) (z : Fin 64) (F : (Fin 4 → Fin 7) → ℤ) :
    raw A z F = enumerateDistinct 4 (fun f => if rootFn G f = z.val then F f else 0) := by
  rw [show A = (fun a b => decide (G.Adj a b)) from funext (fun a => funext (ha a))]
  exact complete_eq G z F

#print axioms raw_eq
end FlagFourFold
