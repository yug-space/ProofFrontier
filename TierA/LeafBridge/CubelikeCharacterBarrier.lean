import IntegralBlowup

/-! An in-band positive weighting on a seven-dimensional binary Cayley graph
for which every affine character cut exceeds the conjectured deletion allowance. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.CubelikeCharacterBarrier

abbrev W := Fin 128
private def generators : ℕ :=
  [4,13,14,27,33,34,36,43,46,50,51,52,56,73,78,95,97,100,102,110,112,114,115,120,121].foldl
    (fun mask i ↦ mask ||| (1 <<< i)) 0

def edge (x y : W) : Bool := generators.testBit (x.val ^^^ y.val)

def graph : SimpleGraph W where
  Adj x y := edge x y = true
  symm := ⟨fun x y h ↦ by simpa only [edge,Nat.xor_comm y.val x.val] using h⟩
  loopless := ⟨fun x h ↦ by simp [edge,generators] at h⟩

private def plus (x y : W) : W :=
  ⟨x.val ^^^ y.val,Nat.xor_lt_two_pow (n := 7) x.isLt y.isLt⟩

private theorem free : ∀ x y : W, generators.testBit x.val = true →
    generators.testBit y.val = true → generators.testBit (plus x y).val = false := by decide +kernel

theorem triangle_free : graph.CliqueFree 3 := by
  intro t ht
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
  have h := free (plus a b) (plus a c) ab ac
  have cancel : (plus (plus a b) (plus a c)).val = (b.val ^^^ c.val) := by
    change a.val ^^^ b.val ^^^ (a.val ^^^ c.val) = _
    rw [Nat.xor_comm a.val b.val,Nat.xor_assoc,←Nat.xor_assoc a.val,Nat.xor_self,Nat.zero_xor]
  change generators.testBit (b.val ^^^ c.val) = true at bc
  rw [cancel,bc] at h
  contradiction

/-- 193 copies at zero, 33 at each of the 25 generators, and one elsewhere. -/
def weight (x : W) : ℕ := if x=0 then 193 else if generators.testBit x.val then 33 else 1

private def parityBits (a x : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => parityBits a x n ^^ (a.testBit n && x.testBit n)

/-- The parity of the selected coordinates. Its complement gives the same cut. -/
def character (a x : W) : Bool := parityBits a.val x.val 7

private theorem parity_add (a x y n : ℕ) :
    parityBits a (x ^^^ y) n = (parityBits a x n ^^ parityBits a y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parityBits,ih,Nat.testBit_xor]
    cases parityBits a x n <;> cases parityBits a y n <;> cases a.testBit n <;>
      cases x.testBit n <;> cases y.testBit n <;> decide

private def isolate (x : W) : Bool := decide (x=0)

private def tally (c : W → Bool) : ℕ :=
  ∑ u : W, ∑ v : W, if edge u v && decide (c u = c v) then weight u * weight v else 0

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem counts : (∑ x : W, weight x) = 1120 ∧ tally (fun _ ↦ false) = 360000 ∧
    tally isolate = 41550 := by decide +kernel

private def corr (d : W) := ∑ u : W, weight u * weight (plus u d)

private theorem autocorrelation : ∀ d : W, generators.testBit d.val = true → corr d = 14400 := by
  decide +kernel

private theorem parity (a u d : W) : character a u = character a (plus u d) ↔
    character a d = false := by
  change parityBits a.val u.val 7 = parityBits a.val (u.val ^^^ d.val) 7 ↔ _
  rw [parity_add]
  unfold character
  cases parityBits a.val u.val 7 <;> cases parityBits a.val d.val 7 <;> decide

private def xorEquiv (u : W) : W ≃ W where
  toFun := plus u
  invFun := plus u
  left_inv x := Fin.ext (by simp [plus,←Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [plus,←Nat.xor_assoc])

private theorem cut_tally (a : W) : tally (character a) =
    ∑ d : W, if generators.testBit d.val && !(character a d) then corr d else 0 := by
  unfold tally
  have row (u : W) :
      (∑ v : W, if edge u v && decide (character a u = character a v) then weight u*weight v else 0) =
      ∑ d : W, if generators.testBit d.val && !(character a d) then weight u*weight (plus u d) else 0 := by
    rw [← Equiv.sum_comp (xorEquiv u) (fun v ↦ if edge u v && decide (character a u = character a v)
      then weight u*weight v else 0)]
    apply sum_congr rfl
    intro d _
    change (if edge u (plus u d) && decide (character a u = character a (plus u d)) then _ else _) = _
    have e : edge u (plus u d) = generators.testBit d.val := by simp [edge,plus,←Nat.xor_assoc]
    simp [e,parity,xorEquiv]
  rw [sum_congr rfl (fun u _ ↦ row u),sum_comm]
  apply sum_congr rfl
  intro d _
  split <;> simp_all [corr]

private def misses (a : W) := (univ.filter fun d : W ↦
  generators.testBit d.val && !(character a d)).card

private theorem least : (∀ a : W, 7 ≤ misses a) ∧ ∃ a : W, misses a = 7 := by decide +kernel

private theorem formula (a : W) : tally (character a) = misses a * 14400 := by
  rw [cut_tally]
  rw [←Finset.sum_filter]
  have eq (d : W) (h : d ∈ univ.filter (fun d : W ↦
      generators.testBit d.val && !(character a d))) : corr d = 14400 :=
    autocorrelation d (show generators.testBit d.val = true ∧ character a d = false by
      simpa using (mem_filter.mp h).2).1
  rw [sum_congr rfl eq]
  simp [misses]

abbrev expanded := IntegralBlowup.graph graph weight

private theorem transferred (c : W → Bool) :
    Blowup.loss expanded (c ∘ Sigma.fst) = tally c := by
  have h := IntegralBlowup.constant_loss graph weight c
  have eq : IndependentFace.form graph c (fun i ↦ (weight i : ℝ)) (fun i ↦ (weight i : ℝ)) =
      (tally c : ℝ) := by
    unfold IndependentFace.form tally
    push_cast
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    cases h : edge u v <;> by_cases a : c u = c v <;> simp [IndependentFace.kernel,graph,h,a]
  rw [eq] at h
  exact_mod_cast h

theorem expanded_counts : Fintype.card (IntegralBlowup.Clone weight) = 1120 ∧
    expanded.edgeFinset.card = 180000 := by
  refine ⟨by simpa [IntegralBlowup.Clone] using counts.1, ?_⟩
  have h := (transferred (fun _ ↦ false)).trans counts.2.1
  change Blowup.loss expanded (fun _ ↦ false) = 360000 at h
  rw [Blowup.twice_edges] at h
  simp only [eq_self,implies_true,filter_true] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem expanded_free : expanded.CliqueFree 3 := by
  intro t ht
  obtain ⟨u,v,x,uv,ux,vx,_⟩ := is3Clique_iff.mp ht
  exact OMA.R_Erdos23_erdos_23_R2.tri triangle_free (a := u.1) (b := v.1) (c := x.1) uv ux vx

/-- The minimum ordered loss over character cuts is 100800, versus an allowance of 100352. -/
theorem character_min : (∀ a : W, 100800 ≤ Blowup.loss expanded (character a ∘ Sigma.fst)) ∧
    ∃ a : W, Blowup.loss expanded (character a ∘ Sigma.fst) = 100800 := by
  constructor
  · intro a
    rw [transferred,formula]
    have := least.1 a
    omega
  obtain ⟨a,ha⟩ := least.2
  exact ⟨a,by rw [transferred,formula,ha]⟩

theorem explicit_cut : ∃ c, Blowup.loss expanded c = 41550 :=
  ⟨isolate ∘ Sigma.fst,(transferred isolate).trans counts.2.2⟩

/-- Two parity tests suffice on this example. The cut isolates their common kernel. -/
theorem two_characters :
    Blowup.loss expanded ((fun x ↦ character 5 x || character 33 x) ∘ Sigma.fst) = 28224 := by
  rw [transferred]
  set_option maxHeartbeats 0 in decide +kernel

theorem in_band : LeafBridge.Band 224 expanded.edgeFinset.card := by
  rw [expanded_counts.2]
  norm_num [LeafBridge.Band]

end Erdos23.CubelikeCharacterBarrier
