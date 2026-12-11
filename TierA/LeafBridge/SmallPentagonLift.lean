import SmallPentagonTransversal
import PentagonPackingDensity
import HomDefect

/-! Finite profile templates for a pentagon with at most two unit defects. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SmallPentagonLift
open SmallPentagonTransversal WeightedExtremum IndependentFace

inductive Node
  | anchor (i : Fin 5)
  | double (i : Fin 5)
  | x | y | held (i : Bool)
deriving Fintype, DecidableEq, Repr

open Node

def around (i j : Fin 5) : Bool := decide (i+1=j ∨ j+1=i)

def heldType (k : Case) (t : Bool) : Fin 5 :=
  match k with | .misses i j => if t then j else i | _ => 0

def center (k : Case) : Node → Option (Fin 5)
  | .anchor i | .double i => some i | .held t => some (heldType k t) | _ => none

def singletonType (k : Case) (t : Bool) : Option (Fin 5) :=
  match k with
  | .one i => if t then none else some i
  | .two i j => some (if t then j else i)
  | _ => none

def toExtra (k : Case) (e : Bool) : Node → Bool
  | .anchor i => singletonType k e == some i
  | .double i =>
    match singletonType k e with
    | some j => !(around i j)
    | none => !e && (match k with | .blank | .misses _ _ => true | _ => false)
  | .held _ | .x | .y => false

def linked (k : Case) (i j : Node) : Bool :=
  match center k i, center k j with
  | some a,some b => around a b
  | some _,none => toExtra k (j == .y) i
  | none,some _ => toExtra k (i == .y) j
  | none,none => decide (i ≠ j ∧ k.link = 1)

private theorem sym (k : Case) (i j : Node) : linked k i j = linked k j i := by
  unfold linked
  cases a : center k i <;> cases b : center k j <;> simp [around,or_comm,ne_comm]

def template (k : Case) : SimpleGraph Node where
  Adj i j := linked k i j = true
  symm := ⟨fun i j h ↦ (sym k i j) ▸ h⟩
  loopless := ⟨fun i ↦ by
    unfold linked
    cases h : center k i <;> simp [around]⟩

instance (k : Case) : DecidableRel (template k).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (linked k i j = true))

def entry (v : Five) (i : Fin 5) : ℕ :=
  match i with | 0 => v.a | 1 => v.b | 2 => v.c | 3 => v.d | 4 => v.e

def weight (k : Case) (v : Five) : Node → ℕ
  | .anchor _ => 1
  | .double i => entry v i
  | .x => if k.count=0 then 0 else 1
  | .y => if k.count=2 then 1 else 0
  | .held _ => k.recorded/2

def col (k : Case) (r : Fin 5) (p q : Bool) (u : Node) : Bool :=
  match center k u with
  | some i => decide (i=r+2 ∨ i=r+4)
  | none => if u=.x then p else q

private def rows : List Node :=
  (List.finRange 5).map anchor ++ (List.finRange 5).map double ++ [.x,.y,.held false,.held true]

private theorem rows_spec : ∀ u : Node, u ∈ rows := by decide +kernel
private theorem nodup : rows.Nodup := by decide +kernel

private def numbered (u : Node) : ℕ :=
  match u with
  | .anchor i => i.val | .double i => i.val+5 | .x => 10 | .y => 11
  | .held false => 12 | .held true => 13

private def edges (k : Case) (r : Fin 5) (p q : Bool) : List (Node × Node) :=
  (rows.product rows).filter fun (i,j) ↦
    decide (numbered i < numbered j) && linked k i j && (col k r p q i == col k r p q j)

private def tally (w : Node → ℕ) (l : List (Node × Node)) : ℕ :=
  (l.map fun (i,j) ↦ w i * w j).sum

private theorem twice (k : Case) (r : Fin 5) (p q : Bool) (w : Node → ℕ) :
    form (template k) (col k r p q) (fun i ↦ (w i : ℝ)) (fun i ↦ (w i : ℝ)) =
    2*(tally w (edges k r p q) : ℝ) := by
  let f : Node × Node → ℕ := fun (i,j) ↦ w i*w j
  let P := fun t : Node × Node ↦ linked k t.1 t.2 = true ∧ col k r p q t.1=col k r p q t.2
  let L := edges k r p q
  have spec (i j : Node) : (i,j) ∈ L ↔ numbered i < numbered j ∧ P (i,j) := by
    simp [P,L,edges,rows_spec,and_assoc]
  have symP (i j : Node) : P (i,j) ↔ P (j,i) := by simp only [P,sym k i j,eq_comm (a := col k r p q i)]
  have neq {i j : Node} (h : P (i,j)) : numbered i ≠ numbered j := by
    have inj : Function.Injective numbered := by decide +kernel
    exact fun eq ↦ (template k).loopless.irrefl _ ((inj eq) ▸ h.1)
  have table : univ.filter P = (L ++ L.map Prod.swap).toFinset := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and,List.mem_toFinset,List.mem_append,List.mem_map]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (neq h) with lo|hi
      · exact Or.inl ((spec i j).mpr ⟨lo,h⟩)
      · exact Or.inr ⟨(j,i),(spec j i).mpr ⟨hi,(symP i j).mp h⟩,rfl⟩
    · rintro (h|⟨⟨a,b⟩,mem,eq⟩)
      · exact ((spec _ _).mp h).2
      · cases Prod.mk.inj eq with
        | intro l r => subst i; subst j; exact (symP _ _).mp ((spec _ _).mp mem).2
  have ndL : L.Nodup := (nodup.product nodup).filter _
  have nd : (L ++ L.map Prod.swap).Nodup := by
    rw [List.nodup_append]
    refine ⟨ndL,ndL.map Prod.swap_injective,?_⟩
    intro ⟨i,j⟩ ij ⟨a,b⟩ ji same
    obtain ⟨⟨v,u⟩,mem,eq⟩ := List.mem_map.mp ji
    have r := Prod.mk.inj (eq.trans same.symm)
    obtain ⟨rfl,rfl⟩ := r
    exact (not_lt_of_gt ((spec _ _).mp ij).1) ((spec _ _).mp mem).1
  have nat : (∑ i, ∑ j, if P (i,j) then f (i,j) else 0) = 2*tally w L := by
    rw [← Fintype.sum_prod_type (fun t ↦ if P t then f t else 0),
      ←sum_filter,table,List.sum_toFinset _ nd]
    have s : f ∘ Prod.swap = f := funext fun ⟨i,j⟩ ↦ mul_comm _ _
    simp [List.map_map,s,two_mul,tally,f]
  calc
    _ = ((∑ i, ∑ j, if P (i,j) then f (i,j) else 0 : ℕ) : ℝ) := by
      simp only [form,Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases yes : P (i,j)
      · obtain ⟨e,s⟩ := yes
        simp [kernel,template,e,s,P,f]
      · have h : ¬ ((template k).Adj i j ∧ col k r p q i = col k r p q j) := yes
        simp [kernel,h,yes]
    _ = _ := by exact_mod_cast nat

/- A factor is either the constant one or one of the five variable counts.
Reflection compares formal monomials once per cut, independently of the counts. -/
private abbrev Factor := Option (Fin 5)
private abbrev Term := Factor × Factor
private def fac (z : Five) (a : Factor) : ℕ := a.elim 1 (entry z)
private def rank (a : Factor) : ℕ := a.elim 0 (fun i ↦ i.val+1)
private def mon (a b : Factor) : Term := if rank a ≤ rank b then (a,b) else (b,a)
private def evalL (z : Five) (l : List Factor) := (l.map (fac z)).sum
private def evalT (z : Five) (l : List Term) :=
  (l.map (fun t ↦ fac z t.1 * fac z t.2)).sum
private def prodL (a b : List Factor) := a.flatMap (fun i ↦ b.map (mon i))

private theorem eval_mon (z : Five) (a b : Factor) :
    fac z (mon a b).1 * fac z (mon a b).2 = fac z a * fac z b := by
  unfold mon
  split <;> simp [mul_comm]

private theorem eval_append (z : Five) (a b : List Term) :
    evalT z (a++b) = evalT z a + evalT z b := by simp [evalT]

private theorem eval_prod (z : Five) (a b : List Factor) :
    evalT z (prodL a b) = evalL z a * evalL z b := by
  have row (i : Factor) : evalT z (b.map (mon i)) = fac z i * evalL z b := by
    induction b with
    | nil => simp [evalT,evalL]
    | cons j b ih =>
      simp only [List.map_cons,evalT,List.sum_cons] at ih ⊢
      rw [eval_mon,ih]
      simp [evalL,Nat.mul_add]
  induction a with
  | nil => simp [prodL,evalT,evalL]
  | cons i a ih =>
    change evalT z (b.map (mon i) ++ prodL a b) = _
    rw [eval_append,row,ih]
    simp [evalL,Nat.add_mul]

private def nodeL (k : Case) : Node → List Factor
  | .anchor _ => [none]
  | .double i => [some i]
  | .x => if k.count=0 then [] else [none]
  | .y => if k.count=2 then [none] else []
  | .held _ => if k.recorded=2 then [none] else []

private theorem eval_node (k : Case) (z : Five) (u : Node) : evalL z (nodeL k u) = weight k z u := by
  cases u <;> cases k <;> simp [weight,Case.recorded,nodeL,Case.count,evalL,fac]

private def source (k : Case) (l : List (Node × Node)) :=
  l.flatMap (fun t ↦ prodL (nodeL k t.1) (nodeL k t.2))
private theorem eval_source (k : Case) (z : Five) (l : List (Node × Node)) :
    evalT z (source k l) = tally (weight k z) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change evalT z (prodL _ _ ++ source k l) = _
    rw [eval_append,eval_prod,eval_node,eval_node,ih]
    cases t
    rfl

private def unitAt (i j : Fin 5) : List Factor := if i=j then [none] else []
private def coreL (k : Case) (i : Fin 5) : List Factor :=
  [some i,none] ++ (match k with | .misses a b => unitAt a i ++ unitAt b i | _ => [])
private def singleL (j i : Fin 5) : List Factor := unitAt j i ++ (if around i j then [] else [some i])
private def firstL (k : Case) (i : Fin 5) : List Factor :=
  match k with | .regular => [] | .one j | .two j _ => singleL j i | _ => [some i]
private def secondL (k : Case) (i : Fin 5) : List Factor :=
  match k with | .two _ j => singleL j i | _ => []

private theorem delta_entry : ∀ a i : Fin 5, entry (delta a) i = if a=i then 1 else 0 := by decide +kernel

private theorem add_entry (v w : Five) (i : Fin 5) : entry (v.add w) i = entry v i+entry w i := by
  fin_cases i <;> rfl

private theorem val_single (z : Five) (j i : Fin 5) : evalL z (singleL j i) = entry (SmallPentagonTransversal.singleton z j) i := by
  fin_cases j <;> fin_cases i <;>
    simp +decide [evalL,fac,singleL,unitAt,SmallPentagonTransversal.singleton,entry,Nat.add_comm]

private theorem val_core (k : Case) (z : Five) (i : Fin 5) :
    evalL z (coreL k i) = entry (k.doubleCounts z) i + 1 := by
  cases k with
  | misses a b =>
    by_cases aa : a=i <;> by_cases bb : b=i <;>
      simp [evalL,coreL,unitAt,fac,Case.doubleCounts,add_entry,delta_entry,aa,bb]
  | _ => simp [coreL,evalL,fac,Case.doubleCounts]

private theorem val_first (k : Case) (z : Five) (i : Fin 5) :
    evalL z (firstL k i) = entry (k.first z) i := by
  cases k <;> first | exact val_single _ _ _ | (fin_cases i <;> rfl)

private theorem val_second (k : Case) (z : Five) (i : Fin 5) :
    evalL z (secondL k i) = entry (k.second z) i := by
  cases k <;> first | exact val_single _ _ _ | (fin_cases i <;> rfl)

private def shore (L : Fin 5 → List Factor) (r : Fin 5) (p : Bool) : List Factor :=
  if p then L (r+2) ++ L (r+4) else L r ++ L (r+1) ++ L (r+3)

private def target (k : Case) (r : Fin 5) (p q : Bool) : List Term :=
  prodL (coreL k r) (coreL k (r+1)) ++
  prodL (shore (firstL k) r p) [none] ++ prodL (shore (secondL k) r q) [none] ++
  (if p=q ∧ k.link=1 then [(none,none)] else [])

private theorem val_shore (L : Fin 5 → List Factor) (z v : Five)
    (bound : ∀ i, evalL z (L i) = entry v i) (r : Fin 5) (b : Bool) :
    evalL z (shore L r b) = if b then (v.rotate r).c+(v.rotate r).e
      else (v.rotate r).a+(v.rotate r).b+(v.rotate r).d := by
  have append (s t) : evalL z (s++t) = evalL z s + evalL z t := by simp [evalL]
  cases b <;> simp only [shore,Bool.false_eq_true,if_false,if_true,append,bound] <;> fin_cases r <;> rfl

private theorem eval_target (k : Case) (z : Five) (r : Fin 5) (p q : Bool) :
    evalT z (target k r p q) = score k z r p q := by
  have firsta (v : Five) : entry v r = (v.rotate r).a := by fin_cases r <;> rfl
  have secondb (v : Five) : entry v (r+1) = (v.rotate r).b := by fin_cases r <;> rfl
  have lin : k.link = 0 ∨ k.link = 1 := by cases k <;> simp [Case.link,em]
  rw [target,eval_append,eval_append,eval_append,eval_prod,eval_prod,eval_prod,val_core,val_core,
    firsta,secondb,val_shore _ _ _ (val_first k z),val_shore _ _ _ (val_second k z)]
  have const : evalL z [none]=1 := rfl
  rw [const,mul_one,mul_one]
  rcases lin with zer|one <;> by_cases eq : p=q <;>
    simp_all [score,cutCost,evalT,fac]


private def Matches (k : Case) (r : Fin 5) (p q : Bool) :=
  (source k (edges k r p q)).Perm (target k r p q)

private instance (k : Case) (r : Fin 5) (p q : Bool) : Decidable (Matches k r p q) :=
  inferInstanceAs (Decidable ((source k (edges k r p q)).Perm (target k r p q)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem regular_matches : ∀ r p q, Matches .regular r p q := by decide +kernel
private theorem blank_matches : ∀ r p q, Matches .blank r p q := by decide +kernel
private theorem one_matches : ∀ i r p q, Matches (.one i) r p q := by decide +kernel
private theorem two_matches_0 : ∀ j r p q, Matches (.two 0 j) r p q := by decide +kernel
private theorem two_matches_1 : ∀ j r p q, Matches (.two 1 j) r p q := by decide +kernel
private theorem two_matches_2 : ∀ j r p q, Matches (.two 2 j) r p q := by decide +kernel
private theorem two_matches_3 : ∀ j r p q, Matches (.two 3 j) r p q := by decide +kernel
private theorem two_matches_4 : ∀ j r p q, Matches (.two 4 j) r p q := by decide +kernel
private theorem two_matches (i j r : Fin 5) (p q : Bool) : Matches (.two i j) r p q := by
  fin_cases i
  · exact two_matches_0 j r p q
  · exact two_matches_1 j r p q
  · exact two_matches_2 j r p q
  · exact two_matches_3 j r p q
  · exact two_matches_4 j r p q
private theorem misses_matches_0 : ∀ j r p q, Matches (.misses 0 j) r p q := by decide +kernel
private theorem misses_matches_1 : ∀ j r p q, Matches (.misses 1 j) r p q := by decide +kernel
private theorem misses_matches_2 : ∀ j r p q, Matches (.misses 2 j) r p q := by decide +kernel
private theorem misses_matches_3 : ∀ j r p q, Matches (.misses 3 j) r p q := by decide +kernel
private theorem misses_matches_4 : ∀ j r p q, Matches (.misses 4 j) r p q := by decide +kernel
private theorem misses_matches (i j r : Fin 5) (p q : Bool) : Matches (.misses i j) r p q := by
  fin_cases i
  · exact misses_matches_0 j r p q
  · exact misses_matches_1 j r p q
  · exact misses_matches_2 j r p q
  · exact misses_matches_3 j r p q
  · exact misses_matches_4 j r p q

private theorem term_perm (k : Case) (r : Fin 5) (p q : Bool) : Matches k r p q := by
  cases k with
  | regular => exact regular_matches r p q
  | blank => exact blank_matches r p q
  | one i => exact one_matches i r p q
  | two i j => exact two_matches i j r p q
  | misses i j => exact misses_matches i j r p q

/-- Each of the twenty cuts on the maximal template has exactly the symbolic score. -/
theorem form_eq_score (k : Case) (z : Five) (r : Fin 5) (p q : Bool) :
    form (template k) (col k r p q) (fun i ↦ (weight k z i : ℝ)) (fun i ↦ (weight k z i : ℝ)) =
    2*(score k z r p q : ℝ) := by
  rw [twice,←eval_source,←eval_target]
  have h := List.Perm.sum_eq ((term_perm k r p q).map (fun t ↦ fac z t.1 * fac z t.2))
  exact_mod_cast congrArg (fun m : ℕ ↦ 2*m) h

/-- Each admissible template has a cut reaching the unit-weight target. -/
theorem model_bound (n : ℕ) (small : n=2 ∨ n=3) (k : Case) (z : Five)
    (blank : k ≠ .blank ∨ n=2) (mass : z.total+5+k.count+k.recorded=5*n) :
    value (template k) (fun i ↦ (weight k z i : ℝ)) ≤ 2*(n:ℝ)^2 := by
  obtain ⟨r,p,q,cut⟩ := SmallPentagonTransversal.bounded n small k z blank mass
  apply (value_le (template k) _ (col k r p q)).trans
  rw [form_eq_score]
  exact_mod_cast Nat.mul_le_mul_left 2 (show score k z r p q ≤ n^2 by simpa [pow_two] using cut)

#print axioms model_bound

end Erdos23.SmallPentagonLift
