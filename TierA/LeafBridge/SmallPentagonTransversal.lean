import Mathlib.Tactic

/-! The five alternating cuts of a pentagon, with at most two exceptional vertices. -/
namespace Erdos23.SmallPentagonTransversal

/-- Counts of the five two-neighbor types, excluding the five pentagon vertices. -/
structure Five where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
deriving DecidableEq, Repr

def Five.total (v : Five) := v.a+v.b+v.c+v.d+v.e
def Five.rot (v : Five) : Five := ⟨v.b,v.c,v.d,v.e,v.a⟩
def Five.rotate (v : Five) (i : Fin 5) : Five :=
  match i with | 0 => v | 1 => v.rot | 2 => v.rot.rot | 3 => v.rot.rot.rot | 4 => v.rot.rot.rot.rot
def zero : Five := ⟨0,0,0,0,0⟩

/-- An exceptional vertex with the unique anchor neighbor i has these upper
bounds on the numbers of neighbors of the five core types (including their anchors). -/
def singleton (v : Five) (i : Fin 5) : Five :=
  match i with
  | 0 => ⟨v.a+1,0,v.c,v.d,0⟩
  | 1 => ⟨0,v.b+1,0,v.d,v.e⟩
  | 2 => ⟨v.a,0,v.c+1,0,v.e⟩
  | 3 => ⟨v.a,v.b,0,v.d+1,0⟩
  | 4 => ⟨0,v.b,v.c,0,v.e+1⟩

def delta (i : Fin 5) : Five :=
  match i with
  | 0 => ⟨1,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0⟩
  | 2 => ⟨0,0,1,0,0⟩
  | 3 => ⟨0,0,0,1,0⟩
  | 4 => ⟨0,0,0,0,1⟩

def Five.add (x y : Five) : Five := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩

inductive Case where
  | regular
  | one (i : Fin 5)
  | two (i j : Fin 5)
  | blank
  | misses (i j : Fin 5)
deriving DecidableEq, Repr

def Case.count : Case → ℕ
  | .regular => 0 | .two _ _ => 2 | _ => 1

/-- For a missing-neighbor certificate, v counts the remaining doubles after
two known nonneighbors of the exceptional vertex have been set aside. -/
def Case.recorded : Case → ℕ
  | .misses _ _ => 2 | _ => 0

def Case.doubleCounts (k : Case) (v : Five) : Five :=
  match k with | .misses i j => (v.add (delta i)).add (delta j) | _ => v

def Case.first (k : Case) (v : Five) : Five :=
  match k with | .regular => zero | .one i | .two i _ => singleton v i | _ => v

def Case.second (k : Case) (v : Five) : Five :=
  match k with | .two _ j => singleton v j | _ => zero

def Case.link : Case → ℕ
  | .two i j => if i=j then 0 else 1 | _ => 0

/-- The cut with a,b equal, followed by alternating c,d,e. Its binary true
shore contains c and e. The two further binary bits can be chosen independently. -/
def cutCost (core x y : Five) (t : ℕ) (p q : Bool) : ℕ :=
  (core.a+1)*(core.b+1) +
  (if p then x.c+x.e else x.a+x.b+x.d) +
  (if q then y.c+y.e else y.a+y.b+y.d) + (if p=q then t else 0)

def score (k : Case) (v : Five) (i : Fin 5) (p q : Bool) : ℕ :=
  cutCost ((k.doubleCounts v).rotate i) ((k.first v).rotate i) ((k.second v).rotate i) k.link p q

private def step (lim : ℕ) (t : ℕ) (v x y : Five) : Bool :=
  let lo := (v.a+1)*(v.b+1)
  let r := x.c+x.e
  let s := x.a+x.b+x.d
  let u := y.c+y.e
  let w := y.a+y.b+y.d
  decide (lo + min (min (r+u+t) (s+w+t)) (min (r+w) (s+u)) ≤ lim)

private def someCut (lim : ℕ) (k : Case) (z : Five) : Bool :=
  let v := k.doubleCounts z
  let x := k.first z
  let y := k.second z
  let one := step lim k.link
  one v x y || one v.rot x.rot y.rot || one v.rot.rot x.rot.rot y.rot.rot ||
    one v.rot.rot.rot x.rot.rot.rot y.rot.rot.rot || one v.rot.rot.rot.rot x.rot.rot.rot.rot y.rot.rot.rot.rot

private theorem step_spec (lim t : ℕ) (v x y : Five) (h : step lim t v x y = true) :
    ∃ p q, cutCost v x y t p q ≤ lim := by
  simp only [step,decide_eq_true_eq] at h
  by_contra! no
  have a := no true true
  have b := no false false
  have c := no true false
  have d := no false true
  simp only [cutCost,if_true,Bool.false_eq_true,if_false,reduceCtorEq,add_zero] at a b c d
  omega

private theorem someCut_spec (lim : ℕ) (k : Case) (z : Five) (h : someCut lim k z = true) :
    ∃ (i : Fin 5) (p q : Bool), score k z i p q ≤ lim := by
  simp only [someCut,Bool.or_eq_true] at h
  rcases h with (((h|h)|h)|h)|h
  · exact ⟨0,step_spec _ _ _ _ _ h⟩
  · exact ⟨1,step_spec _ _ _ _ _ h⟩
  · exact ⟨2,step_spec _ _ _ _ _ h⟩
  · exact ⟨3,step_spec _ _ _ _ _ h⟩
  · exact ⟨4,step_spec _ _ _ _ _ h⟩

def allCounts (t : ℕ) (f : Five → Bool) : Bool :=
  (List.range (t+1)).all fun a ↦ (List.range (t-a+1)).all fun b ↦
    (List.range (t-a-b+1)).all fun c ↦ (List.range (t-a-b-c+1)).all fun d ↦
      f ⟨a,b,c,d,t-a-b-c-d⟩

theorem counts_spec (z : Five) (t : ℕ) (f : Five → Bool)
    (mass : z.total=t) (ok : allCounts t f = true) : f z = true := by
  obtain ⟨a,b,c,d,e⟩ := z
  change a+b+c+d+e=t at mass
  simp only [allCounts,List.all_eq_true,List.mem_range] at ok
  have h := ok a (by omega) b (by omega) c (by omega) d (by omega)
  simpa only [show t-a-b-c-d=e by omega] using h

private def allCases (n : ℕ) (u : Case) : Bool :=
  allCounts (5*n-5-u.count-u.recorded) (someCut (n*n) u)

-- Blank is needed only at order ten. At order fifteen a blank vertex either
-- has two recorded nonneighbors or has degree at least eight.
private def allowed (n : ℕ) (u : Case) : Prop := u ≠ .blank ∨ n = 2

private theorem cases_comp (n : ℕ)
    (reg : allCases n .regular = true)
    (one : ∀ i, allCases n (.one i) = true)
    (two : ∀ i j, allCases n (.two i j) = true)
    (blank : n=2 → allCases n .blank = true)
    (miss : ∀ i j, allCases n (.misses i j) = true) :
    ∀ u, allowed n u → allCases n u = true := by
  intro u hu
  cases u with
  | regular => exact reg
  | one i => exact one i
  | two i j => exact two i j
  | blank => exact blank (hu.resolve_left (by simp))
  | misses i j => exact miss i j

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem ten : ∀ u, allowed 2 u → allCases 2 u = true := by
  apply cases_comp <;> decide +kernel

private theorem fifteen : ∀ u, allowed 3 u → allCases 3 u = true := by
  apply cases_comp <;> decide +kernel

/-- The finite arithmetic certificate. One of the five alternating cuts and two
binary exceptional labels puts the unordered upper score below the claimed integer cap. -/
theorem bounded (n : ℕ) (small : n=2 ∨ n=3) (k : Case) (z : Five)
    (blank : k ≠ .blank ∨ n=2) (mass : z.total+5+k.count+k.recorded=5*n) :
    ∃ (i : Fin 5) (p q : Bool), score k z i p q ≤ n*n := by
  have h : allCases n k = true := by
    rcases small with rfl|rfl
    · exact ten k blank
    · exact fifteen k blank
  exact someCut_spec _ _ _ (counts_spec z _ _ (by omega) h)

#print axioms bounded
end Erdos23.SmallPentagonTransversal
