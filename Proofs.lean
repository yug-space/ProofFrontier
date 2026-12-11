import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-103196
-- Alexander Chervov · https://mathoverflow.net/questions/103196
section

namespace OMA.S_mo_103196

open Polynomial

def weight (q : (ZMod 2)[X]) : ℕ := q.support.card

noncomputable def f (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 3 + X ^ 2 + X + 1

noncomputable def g (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

private theorem bump (p q : (ZMod 2)[X]) :
    weight (p+q) ≤ weight p + weight q :=
  (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

private theorem small (n k : ℕ) :
    weight ((X : (ZMod 2)[X]) ^ (n+1) + X ^ n + X ^ k + 1) ≤ 4 := by
  apply (bump _ _).trans
  have h := bump ((X : (ZMod 2)[X]) ^ (n+1) + X ^ n) (X ^ k)
  have t := bump ((X : (ZMod 2)[X]) ^ (n+1)) (X ^ n)
  have one : (1 : (ZMod 2)[X]).support = {0} := by simpa only [pow_zero] using (support_X_pow (R := ZMod 2) 0)
  simp [weight, one] at h t ⊢
  omega

theorem main : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by
  intro N hN
  have two : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
      (show (2 : ZMod 2) = 0 by decide)
  have F : f N * (X+1) = X^(N+1)+X^N+X^4+1 := by
    calc
      _ = X^(N+1)+X^N+X^4+1 + 2*(X+X^2+X^3) := by unfold f; ring
      _ = _ := by rw [two,zero_mul,add_zero]
  have H : g N * (X+1) = X^(N+1)+X^N+X^5+1 := by
    calc
      _ = X^(N+1)+X^N+X^5+1 + 2*(X+X^2+X^3+X^4) := by unfold g; ring
      _ = _ := by rw [two,zero_mul,add_zero]
  have low : ({0,1,2,3} : Finset ℕ) ⊆ (f N).support := by
    intro i hi
    have lt : i ≤ 3 := by simp at hi; omega
    have ne : i ≠ N := by omega
    simp only [mem_support_iff, f, coeff_add, coeff_X_pow, if_neg ne]
    interval_cases i <;> norm_num [coeff_X,coeff_one]
  have high : ({0,1,2,3,4} : Finset ℕ) ⊆ (g N).support := by
    intro i hi
    have lt : i ≤ 4 := by simp at hi; omega
    have ne : i ≠ N := by omega
    simp only [mem_support_iff, g, coeff_add, coeff_X_pow, if_neg ne]
    interval_cases i <;> norm_num [coeff_X,coeff_one]
  refine ⟨fun e ↦ ?_,?_⟩
  · have h := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) e
    simp at h
  rw [F,H]
  have a : 4 ≤ weight (f N) := Finset.card_le_card low
  have b : 5 ≤ weight (g N) := Finset.card_le_card high
  exact lt_of_le_of_lt (add_le_add (small N 4) (small N 5)) (by omega)

#print axioms main
end OMA.S_mo_103196
end

-- https://lefttosolve.com/p/mo-126549
-- Michael Brown · https://mathoverflow.net/questions/126549
section

namespace OMA.S_mo_126549
open MeasureTheory Set
open scoped ENNReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (fX fY : ℝ → ℝ≥0∞), Measurable X → Measurable Y →
    Measurable fX → Measurable fY →
    (∀ S : Set ℝ, MeasurableSet S → P (X ⁻¹' S) = ∫⁻ t in S, fX t) →
    (∀ S : Set ℝ, MeasurableSet S → P (Y ⁻¹' S) = ∫⁻ t in S, fY t) →
    ∀ β a ε : ℝ, 1 < β → 0 < a → 0 < ε →
    (∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ Y ω ∧ Y ω ≤ β * X ω) →
    (∫⁻ t in Icc a (a * (1 + ε)), fY t) ≤ ∫⁻ t in Icc (a / β) (a * (1 + ε)), fX t := by
  intro Ω _ P _ X Y fX fY _ _ _ _ lawX lawY β a ε hβ _ _ bound
  rw [← lawY _ measurableSet_Icc, ← lawX _ measurableSet_Icc]
  apply measure_mono_ae
  filter_upwards [bound] with ω h
  intro y
  exact ⟨(div_le_iff₀ (by linarith : 0 < β)).mpr
    (by rw [mul_comm]; exact y.1.trans h.2.2), h.2.1.trans y.2⟩

#print axioms main
end OMA.S_mo_126549
end

-- https://lefttosolve.com/p/mo-134290
-- Stefan Kohl · https://mathoverflow.net/questions/134290
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section

namespace OMA.S_mo_134290

theorem main : ∀ a : ℝ, a = (9 - Real.sqrt 89) / 4 → ∀ p : ℝ → ℝ,
    (∀ x, p x = a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a) →
    p 1 = 1 ∧ p 2 = 1 ∧ p 3 = p (3 - p 2) + p (3 - p 1) ∧
    deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) + deriv p (3 - p 1) * (1 - deriv p 1) ∧
    ∀ x : ℝ, x ≤ 3 → 0 < p x := by
  intro a ha p hp
  have eq : 2*a^2-9*a-1 = 0 := by
    rw [ha]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 89)]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 89)
  have na : a ≤ 0 := by nlinarith [Real.sqrt_nonneg 89]
  have la : -1/4 ≤ a := by nlinarith [Real.sqrt_nonneg 89]
  have p1 : p 1 = 1 := by rw [hp]; ring
  have p2 : p 2 = 1 := by rw [hp]; ring
  have dp (x : ℝ) : deriv p x = a*(3*x^2)+(1/2-6*a)*(2*x)+(11*a-3/2) := by
    rw [funext hp]
    have d := hasDerivAt_id' x
    have h := (((((d.pow 3).const_mul a).add ((d.pow 2).const_mul (1/2-6*a))).add
      (d.const_mul (11*a-3/2))).add_const 2).sub_const (6*a)
    convert h.deriv using 1
    all_goals norm_num
  refine ⟨p1,p2,?_,?_,?_⟩
  · rw [p2,p1,show (3:ℝ)-1=2 by norm_num,p2,hp]; ring
  · rw [p2,p1,show (3:ℝ)-1=2 by norm_num,dp,dp,dp]
    nlinarith only [eq]
  intro x hx
  rw [hp]
  have nn : 0 ≤ 1/2 + a*(x-3) := by nlinarith
  by_cases h : 0 ≤ (x-1)*(x-2)
  · nlinarith only [mul_nonneg h nn]
  · have lo : 1 ≤ x := by nlinarith
    have hi : 1/2+a*(x-3) ≤ 1 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (x-3/2)) nn,hi]

#print axioms main
end OMA.S_mo_134290
end

-- https://lefttosolve.com/p/mo-138287
-- Mark Schmidt · https://mathoverflow.net/questions/138287
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section

namespace OMA.S_mo_138287

def weight (a b : ℝ) (v : Bool) : ℝ := if v then a else b

theorem main : ∀ (a b : ℝ) (u v w : Bool), u ≠ v → v ≠ w →
    weight a b u + weight a b v + weight a b w ≤ max (2*a+b) (a+2*b) := by
  intro a b u v w h k
  cases u <;> cases v <;> cases w <;> try contradiction
  · apply le_max_of_le_right
    simp only [weight, Bool.false_eq_true, if_false, if_true]
    linarith
  · apply le_max_of_le_left
    simp only [weight, Bool.false_eq_true, if_false, if_true]
    linarith

#print axioms main
end OMA.S_mo_138287
end

-- https://lefttosolve.com/p/mo-141970
-- Binzhou Xia · https://mathoverflow.net/questions/141970
-- Credit: @t1c1
section

namespace OMA.S_mo_141970

open Matrix

def IsZMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j ≤ 0

def IsNonsingularMMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsZMatrix A ∧ IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → IsZMatrix A →
    (fun _ => (1 : ℝ)) ᵥ* A = (fun _ => 1) → IsNonsingularMMatrix A := by
  intro n A sym z col
  have row (i : Fin n) : ∑ j, A i j = 1 := by
    have h := congrFun col i
    simpa only [vecMul, dotProduct, one_mul, sym.apply i] using h
  have positive (x : Fin n → ℝ) (h : ∀ i, 0 ≤ (A *ᵥ x) i) (i : Fin n) : 0 ≤ x i := by
    obtain ⟨k,_,lo⟩ := Finset.exists_min_image Finset.univ x ⟨i,Finset.mem_univ _⟩
    refine (h k).trans (le_trans ?_ (lo i (Finset.mem_univ _)))
    calc
      _ = ∑ j, A k j*x j := rfl
      _ ≤ ∑ j, A k j*x k := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases e : k = j
        · rw [e]
        exact mul_le_mul_of_nonpos_left (lo j hj) (z k j e)
      _ = x k := by rw [← Finset.sum_mul,row,one_mul]
  have unit : IsUnit A := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y h
    funext i
    apply le_antisymm
    · exact sub_nonneg.mp (positive (y-x) (by simp [mulVec_sub,h]) i)
    · exact sub_nonneg.mp (positive (x-y) (by simp [mulVec_sub,h]) i)
  refine ⟨z,unit,?_⟩
  intro i j
  have t := positive (A⁻¹ *ᵥ Pi.single j 1) (by
    rw [mulVec_mulVec,mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp unit),one_mulVec]
    intro k
    simp [Pi.single_apply]
    split <;> norm_num) i
  rw [mulVec_single_one] at t
  exact t

#print axioms main
end OMA.S_mo_141970
end

-- https://lefttosolve.com/p/mo-162476
-- Peter Dukes · https://mathoverflow.net/questions/162476
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section

namespace OMA.S_mo_162476

def cube : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![0, 4], ![0, 6]], ![![1, 4], ![2, 5]]]

def lineSum : Fin 3 × Fin 2 × Fin 2 → ℤ
  | (d, u, v) => ∑ t : Fin 2,
      if d = 0 then cube t u v else if d = 1 then cube u t v else cube u v t

theorem main :
    Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11 := by
  constructor
  · intro x y
    revert x y
    decide +kernel
  · decide +kernel

#print axioms main
end OMA.S_mo_162476
end

-- https://lefttosolve.com/p/mo-172405
-- H. Khas · https://mathoverflow.net/questions/172405
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section

open scoped Pointwise
namespace OMA.S_mo_172405

theorem main : ∀ (G : Type) [Group G], ∀ A : Set G, A ⊆ (A * A⁻¹) * A := by
  intro G _ A x hx
  exact ⟨x*x⁻¹, ⟨x,hx,x⁻¹,by simpa using hx,rfl⟩, x,hx,by simp⟩

#print axioms main
end OMA.S_mo_172405
end

-- https://lefttosolve.com/p/mo-184230
-- mojtaba · https://mathoverflow.net/questions/184230
section

namespace OMA.S_mo_184230

def Edge {V : Type*} (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

def rev {V : Type*} {G : SimpleGraph V} (e : Edge G) : Edge G :=
  ⟨(e.val.2, e.val.1), e.property.symm⟩

abbrev Raw {V : Type*} (G : SimpleGraph V) := V ⊕ (Σ _ : Edge G, unitInterval)

inductive Glue {V : Type*} (G : SimpleGraph V) : Raw G → Raw G → Prop
  | left (e : Edge G) : Glue G (.inr ⟨e, 0⟩) (.inl e.val.1)
  | right (e : Edge G) : Glue G (.inr ⟨e, 1⟩) (.inl e.val.2)
  | flip (e : Edge G) (t : unitInterval) : Glue G (.inr ⟨e, t⟩) (.inr ⟨rev e, unitInterval.symm t⟩)

abbrev Complex {V : Type*} (G : SimpleGraph V) := Quot (Glue G)

@[instance_reducible] noncomputable def complexTopology {V : Type*} (G : SimpleGraph V) : TopologicalSpace (Complex G) :=
  letI : TopologicalSpace V := ⊥
  inferInstanceAs (TopologicalSpace (Quot (Glue G)))

theorem main : ∀ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite], G.Connected →
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    letI := complexTopology G
    ∀ (i : Complex G → X), Topology.IsEmbedding i → DenseRange i → ConnectedSpace X := by
  intro V G _ conn X _ _ _ i hi hd
  let : TopologicalSpace V := ⊥
  let : TopologicalSpace (Complex G) := complexTopology G
  let q := Quot.mk (Glue G)
  let v := fun a ↦ q (Sum.inl a)
  let edge := fun (e : Edge G) (t : unitInterval) ↦ q (Sum.inr ⟨e,t⟩)
  let : Nonempty V := conn.nonempty
  let : Nonempty (Complex G) := ⟨v (Classical.arbitrary V)⟩
  have : PreconnectedSpace (Complex G) := by
    apply preconnectedSpace_of_forall_constant
    intro f hf
    have onEdge (e : Edge G) (t : unitInterval) : f (edge e t) = f (v e.val.1) := by
      have ce : Continuous (edge e) :=
        continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)
      have z : edge e 0 = v e.val.1 := Quot.sound (Glue.left e)
      rw [← z]
      exact isPreconnected_univ.constant (hf.comp ce).continuousOn
        (Set.mem_univ t) (Set.mem_univ 0)
    have onV (a b : V) : f (v a) = f (v b) := by
      obtain ⟨w⟩ := conn.preconnected a b
      induction w with
      | nil => rfl
      | @cons a b c e w ih =>
        let E : Edge G := ⟨(a,b),e⟩
        have h : edge E 1 = v b := Quot.sound (Glue.right E)
        exact (onEdge E 1).symm.trans ((congrArg f h).trans ih)
    let a := Classical.arbitrary V
    have all (x : Complex G) : f x = f (v a) := by
      induction x using Quot.inductionOn with
      | _ r =>
        rcases r with b|⟨e,t⟩
        · exact onV b a
        · exact (onEdge e t).trans (onV _ a)
    exact fun x y ↦ (all x).trans (all y).symm
  have : ConnectedSpace (Complex G) := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  apply connectedSpace_iff_univ.mpr
  rw [← hd.closure_range]
  exact (isConnected_range hi.continuous).closure

#print axioms main
end OMA.S_mo_184230
end

-- https://lefttosolve.com/p/mo-186227
-- Bob Spaghetti · https://mathoverflow.net/questions/186227
-- Credit: @t1c1
section

namespace OMA.S_mo_186227

noncomputable def G (p : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p,
    if n < m then
      |(∑ i ∈ Finset.Icc n m, (f i : ℝ)) / ((m : ℝ) - n + 1) -
        (∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) / p|
    else 0

def Adm (p k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 p, f i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 p, f i = k

private def Alt (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < p → f i + f (i+1) = 1

private theorem balance {p : ℕ} {f : ℕ → ℕ} (h : Alt p f)
    (_bit : ∀ i ∈ Finset.Icc 1 p, f i ≤ 1) {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) (hm : m ≤ p) :
    2*(∑ i ∈ Finset.Icc n m, f i) + 1 = (m+1-n) + f n + f m := by
  induction m, hnm using Nat.le_induction with
  | base => simp; omega
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have eq := h k (by omega) (by omega)
    have step := ih (by omega)
    omega

private noncomputable def cost (f : ℕ → ℕ) (n m : ℕ) : ℝ :=
  if n < m then |2*(∑ i ∈ Finset.Icc n m, (f i : ℝ)) - ((m : ℝ)-n+1)| /
    (2*((m : ℝ)-n+1)) else 0

private theorem total {p : ℕ} (hp : 0 < p) (ev : Even p)
    {f : ℕ → ℕ} (hf : Adm p (p/2) f) :
    G p f = ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p, cost f n m := by
  have one : (∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) / p = 1/2 := by
    have t : 2*(∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) = p := by
      rw [← Nat.cast_sum, hf.2]
      obtain ⟨k,hk⟩ := ev
      exact_mod_cast (show 2*(p/2) = p by omega)
    apply (div_eq_iff (by positivity : (p : ℝ) ≠ 0)).mpr
    linarith
  unfold G cost
  simp_rw [one]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with lt
  · have pos : 0 < (m : ℝ)-n+1 := by
      have h : (n : ℝ) < m := by exact_mod_cast lt
      linarith
    rw [← abs_of_pos (show 0 < 2*((m : ℝ)-n+1) by positivity),← abs_div]
    congr 1
    field_simp
  · rfl

private theorem best {p : ℕ} {f : ℕ → ℕ} (h : Alt p f)
    (bit : ∀ i ∈ Finset.Icc 1 p, f i ≤ 1) (g : ℕ → ℕ)
    (n : ℕ) (hn : n ∈ Finset.Icc 1 p) (m : ℕ) (hm : m ∈ Finset.Icc 1 p) :
    cost f n m ≤ cost g n m := by
  unfold cost
  split_ifs with lt
  · have pos : (n : ℝ) < m := by exact_mod_cast lt
    apply div_le_div_of_nonneg_right _ (by linarith)
    have t := balance h bit (Finset.mem_Icc.mp hn).1 lt.le (Finset.mem_Icc.mp hm).2
    have u := bit n hn
    have v := bit m hm
    rw [← Nat.cast_sum,← Nat.cast_sum]
    have zz : |2*((∑ i ∈ Finset.Icc n m, f i : ℕ) : ℤ) - ((m : ℤ)-n+1)| ≤
        |2*((∑ i ∈ Finset.Icc n m, g i : ℕ) : ℤ) - ((m : ℤ)-n+1)| := by
      rw [abs_eq_max_neg,abs_eq_max_neg]
      omega
    exact_mod_cast zz
  · exact le_rfl

private theorem neighbor (f : ℕ → ℕ) (i : ℕ) :
    cost f i (i+1) = 0 ↔ f i + f (i+1) = 1 := by
  simp only [cost,if_pos (Nat.lt_succ_self i),Finset.sum_Icc_succ_top (Nat.le_succ i),
    Finset.Icc_self,Finset.sum_singleton,Nat.cast_add,Nat.cast_one]
  rw [show (i : ℝ)+1-i+1 = 2 by ring]
  rw [div_eq_zero_iff,abs_eq_zero]
  constructor
  · intro h
    have t : (f i : ℝ)+f (i+1) = 1 := by rcases h with h|h <;> linarith
    exact_mod_cast t
  · intro h
    left
    rw [← Nat.cast_add,h]
    norm_num

theorem main : ∀ p : ℕ, 0 < p → Even p → ∀ α : ℕ → ℕ, Adm p (p / 2) α →
    ((∀ β : ℕ → ℕ, Adm p (p / 2) β → G p α ≤ G p β) ↔
      ((∀ i ∈ Finset.Icc 1 p, α i = (i + 1) % 2) ∨ (∀ i ∈ Finset.Icc 1 p, α i = i % 2))) := by
  intro p hp ev α ha
  let f := fun i : ℕ ↦ i % 2
  have af : Alt p f := by intro i _ _; dsimp [f]; omega
  have bit : ∀ i ∈ Finset.Icc 1 p, f i ≤ 1 := by intro i _; dsimp [f]; omega
  have hf : Adm p (p/2) f := by
    refine ⟨bit,?_⟩
    have t := balance af bit (n := 1) (m := p) le_rfl hp le_rfl
    have z : f p = 0 := Nat.even_iff.mp ev
    have o : f 1 = 1 := rfl
    omega
  constructor
  · intro opt
    have cmp := opt f hf
    rw [total hp ev ha,total hp ev hf] at cmp
    have rows := fun n hn ↦ Finset.sum_le_sum (best af bit α n hn)
    have eq := (Finset.sum_eq_sum_iff_of_le rows).mp (le_antisymm (Finset.sum_le_sum rows) cmp)
    have alt : Alt p α := by
      intro i hi lt
      have mem : i ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hi,lt.le⟩
      have same := (Finset.sum_eq_sum_iff_of_le (best af bit α i mem)).mp
        (eq i mem) (i+1) (Finset.mem_Icc.mpr ⟨by omega,lt⟩)
      exact (neighbor α i).mp (same.symm.trans ((neighbor f i).mpr (af i hi lt)))
    have formula (i : ℕ) (hi : 1 ≤ i) (le : i ≤ p) :
        α i = (i + 1 + α 1) % 2 := by
      have t := ha.1 1 (Finset.mem_Icc.mpr ⟨le_rfl,hp⟩)
      induction i, hi using Nat.le_induction with
      | base => omega
      | succ k hk ih =>
        have b := alt k hk le
        have a := ih (by omega)
        omega
    have t := ha.1 1 (Finset.mem_Icc.mpr ⟨le_rfl,hp⟩)
    by_cases z : α 1 = 0
    · left
      intro i hi
      rw [formula i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,z,add_zero]
    · right
      intro i hi
      rw [formula i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]
      omega
  · intro pattern β hb
    have alt : Alt p α := by
      intro i hi lt
      rcases pattern with h|h <;>
        rw [h i (Finset.mem_Icc.mpr ⟨hi,lt.le⟩),h (i+1) (Finset.mem_Icc.mpr ⟨by omega,lt⟩)] <;> omega
    rw [total hp ev ha,total hp ev hb]
    exact Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum (best alt ha.1 β n hn)

#print axioms main
end OMA.S_mo_186227
end

-- https://lefttosolve.com/p/mo-187699
-- user62071 · https://mathoverflow.net/questions/187699
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section

namespace OMA.S_mo_187699

theorem main : ∀ p : ℕ, Nat.Prime p →
    (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧
    (∀ a b : ℕ, a + p * b = p ↔ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by
  intro p hp
  refine ⟨fun d hd ↦ (Nat.dvd_prime hp).mp hd, ?_⟩
  intro a b
  constructor
  · intro h
    have hb : b ≤ 1 := by
      apply le_of_mul_le_mul_left _ hp.pos
      omega
    interval_cases b <;> simp_all
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

#print axioms main
end OMA.S_mo_187699
end

-- https://lefttosolve.com/p/mo-22532
-- Pat · https://mathoverflow.net/questions/22532
section
namespace OMA.S_mo_22532
abbrev Data := Fin 2 → Fin 3 → Fin 2 → Fin 6 → ℝ
noncomputable def cells (d : Data) (w : Fin 6 → ℝ) (x : Fin 2) (y : Fin 3) : ℝ :=
  (∑ s, ∑ t, w t * d x y s t) / 2
noncomputable def xSS {k : ℕ} (u : Fin 2 → Fin k → ℝ) (n : Fin k → ℝ) : ℝ :=
  (∑ j, (u 1 j - u 0 j)) ^ 2 / (∑ j, 2 / n j)
noncomputable def pooled (u : Fin 2 → Fin 3 → ℝ) (x : Fin 2) (j : Fin 2) : ℝ :=
  if j = 0 then (u x 0 + u x 1) / 2 else u x 2
noncomputable def change (d : Data) (w : Fin 6 → ℝ) : ℝ :=
  xSS (cells d w) (fun _ => 2) - xSS (pooled (cells d w)) (fun j => if j = 0 then 4 else 2)
noncomputable def avg (_ : Fin 6) : ℝ := 1/6
noncomputable def contrast (t : Fin 6) : ℝ := if t = 0 then 1 / Real.sqrt 2 else if t = 1 then -(1 / Real.sqrt 2) else 0

theorem main : ∀ B : ℝ, ∃ d : Data, B < change d avg ∧ B < change d contrast := by
  intro B
  let t := |B| + 1
  let d : Data := fun x y _ j ↦
    if x = 0 ∨ j ≠ 0 then 0 else if y = 2 then -(12*t) else 12*t
  have calcSS (w : Fin 6 → ℝ) : change d w = 48*t^2*(w 0)^2 := by
    norm_num [change,xSS,cells,pooled,d,Fin.sum_univ_succ,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
    ring
  refine ⟨d,?_⟩
  rw [calcSS,calcSS]
  have big : B < t^2 := by
    dsimp [t]
    nlinarith [le_abs_self B,abs_nonneg B,sq_nonneg |B|]
  norm_num [avg,contrast,div_pow,Real.sq_sqrt]
  constructor <;> nlinarith [sq_nonneg t]

#print axioms main
end OMA.S_mo_22532
end

-- https://lefttosolve.com/p/mo-111562
-- dima · https://mathoverflow.net/questions/111562
section
namespace OMA.S_mo_111562

def Θ := Set.Ioo (-(1/4):ℝ) (1/4)
def y (i : Fin 3) : ℝ := ![-1,0,1] i

theorem main : sSup ((fun t : ℝ => ‖t - 0‖) '' {t ∈ Θ | |t - 0| ≤ 2}) = 1/4 ∧
  ∀ a ∈ Set.Ioo (1/4:ℝ) 1, ∃ p : ℝ → Fin 3 → ℝ,
    (∀ θ ∈ Θ, (∀ i, 0 < p θ i ∧ |y i - θ| ≤ 2 ∧ DifferentiableAt ℝ (fun t => p t i) θ) ∧
      (∑ i, p θ i) = 1 ∧ (∑ i, y i * p θ i) = θ) ∧
    (∑ i, (deriv (fun t => p t i) 0)^2 / p 0 i)⁻¹ = a := by
  constructor
  · apply le_antisymm
    · apply csSup_le
      · refine ⟨_,0,⟨?_,?_⟩,rfl⟩ <;> norm_num [Θ]
      rintro _ ⟨t,⟨ht,_⟩,rfl⟩
      change ‖t - 0‖ ≤ 1/4
      rw [sub_zero,Real.norm_eq_abs,abs_le]
      exact ⟨ht.1.le,ht.2.le⟩
    · by_contra! h
      obtain ⟨t,lt,hi⟩ := exists_between (max_lt h (show (0:ℝ) < 1/4 by norm_num))
      obtain ⟨low,pos⟩ := max_lt_iff.mp lt
      have mem : ‖t-0‖ ∈ (fun x : ℝ ↦ ‖x - 0‖) '' {x ∈ Θ | |x - 0| ≤ 2} := by
        refine ⟨t,⟨⟨by linarith,hi⟩,?_⟩,rfl⟩
        rw [sub_zero,abs_of_pos pos]; linarith
      have bnd : BddAbove ((fun x : ℝ ↦ ‖x - 0‖) '' {x ∈ Θ | |x - 0| ≤ 2}) := by
        refine ⟨2,?_⟩
        rintro _ ⟨x,⟨_,hx⟩,rfl⟩
        simpa only [Real.norm_eq_abs] using hx
      have hle := le_csSup bnd mem
      rw [sub_zero,Real.norm_eq_abs,abs_of_pos pos] at hle
      exact low.not_ge hle
  intro a ha
  obtain ⟨lo,hi⟩ := ha
  refine ⟨fun t ↦ ![(a-t)/2,1-a,(a+t)/2],?_,?_⟩
  · intro θ h
    obtain ⟨h₁,h₂⟩ := h
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [y,abs_le] <;>
        (repeat' apply And.intro) <;> first | fun_prop | linarith
    · simp [Fin.sum_univ_succ]; ring
    · simp [Fin.sum_univ_succ,y]; ring
  · have a0 : a ≠ 0 := by linarith
    have ha1 : deriv (fun t : ℝ ↦ (a-t)/2) 0 = -1/2 := by
      simp [(((hasDerivAt_id' (0 : ℝ)).const_sub a).div_const 2).deriv]
    have ha2 : deriv (fun t : ℝ ↦ (a+t)/2) 0 = 1/2 := by
      simp [(((hasDerivAt_id' (0 : ℝ)).const_add a).div_const 2).deriv]
    simp [Fin.sum_univ_succ,ha1,ha2]
    field_simp
    ring

#print axioms main
end OMA.S_mo_111562
end

-- https://lefttosolve.com/p/mo-139793
-- Basics · https://mathoverflow.net/questions/139793
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_139793

theorem main : ∀ (G : Type*) [Group G] (σ : G ≃* G),
    (∀ x, σ (σ x) = x) → ∀ a u : G,
    (u⁻¹*a*σ u) * σ (u⁻¹*a*σ u) = u⁻¹ * (a*σ a) * u := by
  intro G _ σ h a u
  rw [map_mul,map_mul,map_inv,h]
  group

#print axioms main
end OMA.S_mo_139793
end

-- https://lefttosolve.com/p/mo-194961
-- Alexey Milovanov · https://mathoverflow.net/questions/194961
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_194961

theorem main : Fintype.card {x : Fin 2 → ZMod 2 // x 0 = 0} = 2 := by
  decide +kernel

#print axioms main
end OMA.S_mo_194961
end

-- https://lefttosolve.com/p/mo-224341
-- Arnold Neumaier · https://mathoverflow.net/questions/224341
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_224341
def sign (b : Bool) : ℝ := if b then 1 else -1
def form (a b : ℝ) (v : Bool × Bool) : ℝ :=
  a*(sign v.1)^2 + 2*b*(sign v.1)*(sign v.2) - a*(sign v.2)^2
noncomputable def count (a b : ℝ) : ℕ :=
  (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v)).card
theorem main : ∀ a b : ℝ, 2 ≤ count a b ∧ (b ≠ 0 → count a b = 2) := by
  intro a b
  have all : (Finset.univ : Finset (Bool × Bool)) =
      {(false,false),(false,true),(true,false),(true,true)} := by decide
  unfold count
  rw [all]
  rcases lt_trichotomy b 0 with h|h|h
  · have neg : 2*b < 0 := by linarith
    norm_num [Finset.filter_insert, Finset.filter_singleton,form,sign,show ¬0 ≤ 2*b by linarith,
      show 0 ≤ -(2*b) by linarith]
  · subst b
    norm_num [Finset.filter_insert, Finset.filter_singleton,form,sign]
  · norm_num [Finset.filter_insert, Finset.filter_singleton,form,sign,show 0 ≤ 2*b by linarith,
      show ¬0 ≤ -(2*b) by linarith]

#print axioms main
end OMA.S_mo_224341
end

-- https://lefttosolve.com/p/mo-242487
-- A.C. · https://mathoverflow.net/questions/242487
section
namespace OMA.S_mo_242487

theorem main : ∀ R : ℕ → ℕ → Bool,
    (∃ l : List ℕ, l.Nodup ∧ ∀ i, i ∈ l ↔ ∃ w, R i w = true) ∨
    (∃ f : ℕ → ℕ, Function.Injective f ∧
      (∀ i, (∃ w, R i w = true) ↔ ∃ m, f m = i) ∧
      ∃ D : ℕ → ℕ → ℕ → Bool, ∀ m i, f m = i ↔ ∃ t, D m i t = true) := by
  intro R
  let p := fun i ↦ ∃ w, R i w = true
  rcases (Set.ofPred p).finite_or_infinite with h|h
  · left
    exact ⟨h.toFinset.toList, Finset.nodup_toList _, fun i ↦ by simp [p]⟩
  · right
    refine ⟨Nat.nth p,Nat.nth_injective h,?_,fun m i _ ↦ decide (Nat.nth p m = i),?_⟩
    · intro i
      change i ∈ Set.ofPred p ↔ i ∈ Set.range (Nat.nth p)
      rw [Nat.range_nth_of_infinite h]
    · simp

#print axioms main
end OMA.S_mo_242487
end

-- https://lefttosolve.com/p/mo-250339
-- leo · https://mathoverflow.net/questions/250339
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section
namespace OMA.S_mo_250339

open Filter Topology

theorem main : ∀ a b : ℝ, 1 < a → 1 < b →
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by
  intro a b ha hb
  have h : 0 < 1/b := one_div_pos.mpr (by linarith)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.le
    (show 1/b < 1 by rwa [div_lt_one (by linarith : 0 < b)])).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have small := (ht.const_mul a).eventually (gt_mem_nhds (show a*0 < (1:ℝ)/2 by norm_num))
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [small] with i hi
  have pa : 0 < a := by linarith
  simp only [Function.comp_apply] at hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [pow_succ a,pow_succ (2:ℕ),mul_two,pow_add]
  calc
    _ = (a * (1/b)^(2^i)) * (a^i * (1/b)^(2^i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi.le (by positivity)

#print axioms main
end OMA.S_mo_250339
end

-- https://lefttosolve.com/p/mo-254572
-- Moonwalker · https://mathoverflow.net/questions/254572
section
namespace OMA.S_mo_254572

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

open Topology
theorem main : ∀ (n m : ℕ) (S : Finset (Space n)) (z : Space n), z ∉ S →
    ∀ (H : Space n → ℝ) (B : ℝ), ∃ f : Space n → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ x ∈ S, f x = 0 ∧ ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) ∧
      B < |f z - H z| := by
  intro n m S z hz H B
  have neigh : (↑S : Set (Space n))ᶜ ∈ 𝓝 z :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  obtain ⟨g,supp,_,smooth,_,one⟩ := exists_contDiff_tsupport_subset (n := ⊤) neigh
  let c := H z + |B| + 1
  let f := fun x ↦ c * g x
  have sub : tsupport f ⊆ tsupport g :=
    tsupport_mul_subset_right (f := fun _ ↦ c) (g := g)
  refine ⟨f,contDiff_const.mul smooth,?_,?_⟩
  · intro x hx
    have outside : x ∉ tsupport f := fun h ↦ supp (sub h) hx
    constructor
    · exact image_eq_zero_of_notMem_tsupport outside
    · intro k _
      by_contra ne
      exact outside (support_iteratedFDeriv_subset (𝕜 := ℝ) k ne)
  · dsimp only [f,c]
    rw [one,mul_one]
    exact lt_of_lt_of_le (by linarith [le_abs_self B]) (le_abs_self _)

#print axioms main
end OMA.S_mo_254572
end

-- https://lefttosolve.com/p/mo-262054
-- Max Alekseyev · https://mathoverflow.net/questions/262054
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_262054

theorem main : ∀ a b c t : ℚ, t ≠ 0 →
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * c +
      b * (a + c) * (t + t⁻¹) + a * c * (t + t⁻¹) ^ 2 =
    (a + b * t + c * t ^ 2) * (a + b * t⁻¹ + c * (t⁻¹) ^ 2) := by
  intro a b c t h
  field_simp
  ring

#print axioms main
end OMA.S_mo_262054
end

-- https://lefttosolve.com/p/mo-263535
-- Bidyut Sanki · https://mathoverflow.net/questions/263535
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_263535

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → Even n := by
  intro n G _ h
  have e := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
  rw [Nat.even_iff]
  omega

#print axioms main
end OMA.S_mo_263535
end

-- https://lefttosolve.com/p/mo-266008
-- Kurisuto Asutora · https://mathoverflow.net/questions/266008
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_266008

theorem main : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (Y : ℝ),
  (∀ p ∈ S, Nat.Prime p ∧ 0 ≤ f p ∧ f p < 1) →
  (∏ p ∈ S, (1 - f p)⁻¹) ≤ Y →
  (∏ p ∈ S, (1 - f p / p)⁻¹) ≤ Y := by
  intro S f Y hyp bound
  refine le_trans (Finset.prod_le_prod ?_ ?_) bound
  · intro p hp
    obtain ⟨prime,lo,hi⟩ := hyp p hp
    have h : (1 : ℝ) ≤ p := by exact_mod_cast prime.one_le
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_self lo h).trans hi.le))
  · intro p hp
    obtain ⟨prime,lo,hi⟩ := hyp p hp
    have h : (1 : ℝ) ≤ p := by exact_mod_cast prime.one_le
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hi) (sub_le_sub_left (div_le_self lo h) 1)

#print axioms main
end OMA.S_mo_266008
end

-- https://lefttosolve.com/p/mo-275343
-- THC · https://mathoverflow.net/questions/275343
-- Formalization: AI-generated with Codex, submitted by @Genbox.
section
namespace OMA.S_mo_275343

open scoped Matrix

theorem main : ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ j, Even (∑ i : Fin n, A i j)) → A.det ≠ 1 ∧ A.det ≠ -1 := by
  intro n hn A col
  have nonunit : ¬ IsUnit A.det := by
    intro h
    let v := (fun _ : Fin n ↦ (1:ℤ)) ᵥ* A
    have even (j : Fin n) : Even (v j) := by
      simpa [v,Matrix.vecMul,dotProduct] using col j
    let j : Fin n := ⟨0,hn⟩
    have e : Even ((v ᵥ* A⁻¹) j) := by
      unfold Matrix.vecMul dotProduct
      rw [even_iff_two_dvd]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (even_iff_two_dvd.mp (even i)) _
    unfold v at e
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ h,Matrix.vecMul_one] at e
    norm_num at e
  constructor <;> intro e <;> apply nonunit <;> rw [e] <;> simp

#print axioms main
end OMA.S_mo_275343
end

-- https://lefttosolve.com/p/mo-316613
-- Empy2 · https://mathoverflow.net/questions/316613
-- Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.
section
namespace OMA.S_mo_316613

theorem main : ∀ (m : ℝ) (_hm : 1 ≤ m),
    let good := m^3 + 3*m*(m*(m-1)/2)
    let total := (3*m)*(3*m-1)*(3*m-2)/6
    9*good - 5*total = 9*m^2 - 5*m ∧ 5*total ≤ 9*good := by
  intro m h
  dsimp
  constructor
  · ring
  · nlinarith [show 0 ≤ m*(m-1) by nlinarith]

#print axioms main
end OMA.S_mo_316613
end

-- https://lefttosolve.com/p/mo-320464
-- Turbo · https://mathoverflow.net/questions/320464
-- Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.
section
namespace OMA.S_mo_320464

theorem main : ∀ (p : Polynomial ℤ) (a b : ℤ), Irreducible p →
    ((Finset.Icc a b).filter fun x => p.eval x = 0).card ≤ 1 := by
  intro p a b hp
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have div : Polynomial.X - Polynomial.C x ∣ p :=
    Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hx).2
  have rev := (Polynomial.irreducible_X_sub_C x).dvd_symm hp div
  have dy : Polynomial.X - Polynomial.C y ∣ p :=
    Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hy).2
  have h := Polynomial.dvd_iff_isRoot.mp (dy.trans rev)
  simpa [Polynomial.IsRoot,sub_eq_zero,eq_comm] using h

#print axioms main
end OMA.S_mo_320464
end

-- https://lefttosolve.com/p/mo-321862
-- James Propp · https://mathoverflow.net/questions/321862
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section
namespace OMA.S_mo_321862

theorem main : (∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
  constructor
  · intro n hn
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num
  · intro x hx y hy e
    simp only [Set.mem_Icc] at hx hy
    dsimp at e
    have t (z : ℕ) (h : 1 ≤ z) : z ≤ z^2 := by nlinarith
    have eq : x^2+y = y^2+x := by have := t x hx.1; have := t y hy.1; omega
    nlinarith

#print axioms main
end OMA.S_mo_321862
end

-- https://lefttosolve.com/p/mo-322767
-- Gagar · https://mathoverflow.net/questions/322767
section
namespace OMA.S_mo_322767
open MeasureTheory ProbabilityTheory Set

open Filter
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (p : ℝ), 0 < p → (∀ n, MeasurableSet (A n)) → iIndepSet A P →
    (∀ n, P (A n) = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-p))) →
    P {ω | ∀ N : ℕ, ∃ n ≥ N, ω ∈ A n} = if p ≤ 1 then 1 else 0 := by
  intro Ω _ P _ A p _ meas indep law
  have event : {ω | ∀ N : ℕ, ∃ n ≥ N, ω ∈ A n} = limsup A atTop := by
    ext ω
    simp [mem_limsup_iff_frequently_mem, frequently_atTop]
  rw [event]
  let f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)
  have pos (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have crit : Summable f ↔ -p < -1 :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)^(-p)) 1).trans Real.summable_nat_rpow
  split_ifs with h
  · apply measure_limsup_eq_one meas indep
    by_contra bad
    have t := ENNReal.summable_toReal bad
    have u : Summable f := t.congr (fun i ↦ by rw [law]; exact ENNReal.toReal_ofReal (pos i))
    linarith [crit.mp u]
  · apply measure_limsup_atTop_eq_zero
    simp_rw [law]
    rw [← ENNReal.ofReal_tsum_of_nonneg pos (crit.mpr (by linarith))]
    exact ENNReal.ofReal_ne_top

#print axioms main
end OMA.S_mo_322767
end

-- https://lefttosolve.com/p/mo-336955
-- Stanley Yao Xiao · https://mathoverflow.net/questions/336955
-- Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.
section
namespace OMA.S_mo_336955

theorem main : ∀ p k : ℕ, p.Prime → (p^k).divisors.card = k+1 := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

#print axioms main
end OMA.S_mo_336955
end

-- https://lefttosolve.com/p/mo-337619
-- Trung · https://mathoverflow.net/questions/337619
section
namespace OMA.S_mo_337619

structure Network (n : ℕ) where
  graph : SimpleGraph (Fin n)
  decAdj : DecidableRel graph.Adj
  node : Fin n → ℚ
  link : Fin n → Fin n → ℚ
  link_symm : ∀ x y, link x y = link y x
  link_nonneg : ∀ x y, 0 ≤ link x y

instance {n} (B : Network n) : DecidableRel B.graph.Adj := B.decAdj

abbrev Allocation (n m : ℕ) := Fin n → Finset (Fin m)

def Crossing {n m : ℕ} (B : Network m) (f : Allocation n m) (a c : Fin n) :
    Finset (Fin m × Fin m) :=
  ((f a).product (f c)).filter (fun p => B.graph.Adj p.1 p.2)

def NodesOK {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m) : Prop :=
  (∀ a, (f a).Nonempty ∧ A.node a < ∑ b ∈ f a, B.node b) ∧
  (∀ a c, a ≠ c → Disjoint (f a) (f c))

def LinksOK {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m)
    (g : Fin n → Fin n → Finset (Fin m × Fin m)) : Prop :=
  ∀ a c, a < c → A.graph.Adj a c →
    (g a c).Nonempty ∧ g a c ⊆ Crossing B f a c ∧
    A.link a c < ∑ p ∈ g a c, B.link p.1 p.2

def Feasible {n m : ℕ} (A : Network n) (B : Network m) : Prop :=
  ∃ f : Allocation n m, ∃ g, NodesOK A B f ∧ LinksOK A B f g

def test {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m) : Bool :=
  decide ((∀ a, (f a).Nonempty ∧ A.node a < ∑ b ∈ f a, B.node b) ∧
    (∀ a c, a ≠ c → Disjoint (f a) (f c)) ∧
    (∀ a c, a < c → A.graph.Adj a c →
      (Crossing B f a c).Nonempty ∧
      A.link a c < ∑ p ∈ Crossing B f a c, B.link p.1 p.2))

def search {n m : ℕ} (A : Network n) (B : Network m)
    (candidates : List (Allocation n m)) : Option (Allocation n m) :=
  candidates.find? (test A B)

theorem main : ∀ {n m : ℕ} (A : Network n) (B : Network m)
    (candidates : List (Allocation n m)),
    (∀ f, f ∈ candidates) →
    ((∀ f, search A B candidates = some f →
      NodesOK A B f ∧ LinksOK A B f (Crossing B f)) ∧
    (search A B candidates = none ↔ ¬ Feasible A B)) := by
  intro n m A B xs full
  have iffTest (f : Allocation n m) :
      test A B f = true ↔ NodesOK A B f ∧ LinksOK A B f (Crossing B f) := by
    simp [test,NodesOK,LinksOK,and_assoc]
  constructor
  · intro f h
    exact (iffTest f).mp (List.find?_some h)
  · rw [search,List.find?_eq_none]
    constructor
    · rintro no ⟨f,g,nodes,links⟩
      apply no f (full f)
      apply (iffTest f).mpr
      refine ⟨nodes,?_⟩
      intro a c lt adj
      obtain ⟨has,sub,bound⟩ := links a c lt adj
      exact ⟨has.mono sub,Finset.Subset.refl _,bound.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ ↦ B.link_nonneg _ _)⟩
    · intro no f _ h
      exact no ⟨f,Crossing B f,(iffTest f).mp h⟩

#print axioms main
end OMA.S_mo_337619
end
