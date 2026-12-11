import PrismGrid
import PrismImbalance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Free shore mass with the exact penalty in the obstruction test. -/
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Erdos23.PrismFreeMass
open PrismRounding PrismGrid FractionalPrism IndependentFace
variable {V : Type} [Fintype V]

/-- Half the variable portion of the obstruction test in ordered-edge units. -/
noncomputable def score (G : SimpleGraph V) (w : V → ℝ) (l r : V → Fin 4) (x : V → ℝ) : ℝ :=
  cost G w l r x + (4/25)*((∑ i, x i)-(∑ i, w i)/2)^2

private theorem curvature_score (G : SimpleGraph V) (w x h : V → ℝ) (l r : V → Fin 4) :
    ∃ B : ℝ, ∀ t : ℝ, score G w l r (shift x h t) = score G w l r x + t*B +
      t^2*(defect G h (fun i ↦ -h i) l r + (4/25)*(∑ i, h i)^2) := by
  obtain ⟨b,poly⟩ := quadratic G w x h l r
  refine ⟨b+(8/25)*((∑ i, x i)-(∑ i, w i)/2)*(∑ i, h i),fun t ↦ ?_⟩
  unfold score
  rw [poly]
  simp only [shift,sum_add_distrib,←mul_sum]
  ring

private theorem square_midpoint (x h : V → ℝ) (t : ℝ) :
    squareMass (shift x h t)+squareMass (shift x h (-t)) =
      2*squareMass x+2*t^2*squareMass h := by
  unfold squareMass shift
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem secondary (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (l r : V → Fin 4) :
    ∃ x ∈ Set.Icc 0 w, (∀ y ∈ Set.Icc 0 w, score G w l r x ≤ score G w l r y) ∧
      ∀ y ∈ Set.Icc 0 w, score G w l r y = score G w l r x → squareMass y ≤ squareMass x := by
  let f := score G w l r
  have cont : Continuous f := (continuous_cost G w l r).add (by fun_prop)
  obtain ⟨a,ha,best⟩ := (isCompact_Icc (a := (0 : V → ℝ)) (b := w)).exists_isMinOn
    ⟨0,le_rfl,nn⟩ cont.continuousOn
  let S := Set.Icc 0 w ∩ {y | f y=f a}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_eq cont continuous_const)
  have cs : Continuous (squareMass (V := V)) := by unfold squareMass;fun_prop
  obtain ⟨x,hx,maximal⟩ := compact.exists_isMaxOn ⟨a,ha,rfl⟩ cs.continuousOn
  have eq : f x=f a := hx.2
  exact ⟨x,hx.1,fun y hy ↦ eq.le.trans (best hy),fun y hy same ↦ maximal ⟨hy,same.trans eq⟩⟩

private theorem no_direction (G : SimpleGraph V) (w x h : V → ℝ) (l r : V → Fin 4)
    (box : x ∈ Set.Icc 0 w) (best : ∀ y ∈ Set.Icc 0 w, score G w l r x ≤ score G w l r y)
    (secondaryMax : ∀ y ∈ Set.Icc 0 w, score G w l r y = score G w l r x → squareMass y ≤ squareMass x)
    (nonzero : ∃ i, h i ≠ 0) (interior : ∀ i, h i ≠ 0 → i ∈ splitSet w x) :
    0 < defect G h (fun i ↦ -h i) l r + (4/25)*(∑ i, h i)^2 := by
  have event : ∀ᶠ t : ℝ in 𝓝 0, shift x h t ∈ Set.Icc 0 w := by
    have e (i : V) : ∀ᶠ t : ℝ in 𝓝 0, shift x h t i ∈ Set.Icc 0 (w i) := by
      by_cases zero : h i=0
      · exact .of_forall fun t ↦ by simpa [shift,zero] using (show x i ∈ Set.Icc 0 (w i) from ⟨box.1 i,box.2 i⟩)
      obtain ⟨a,b⟩ : 0<x i ∧ x i<w i := (mem_filter.mp (interior i zero)).2
      have cont : Continuous (fun t : ℝ ↦ shift x h t i) := by unfold shift; fun_prop
      have openMem : Set.Ioo 0 (w i) ∈ 𝓝 (shift x h 0 i) := by simpa [shift] using Ioo_mem_nhds a b
      exact (cont.continuousAt.eventually_mem openMem).mono (fun _ hit ↦ ⟨hit.1.le,hit.2.le⟩)
    exact (Filter.eventually_all.mpr e).mono fun _ ht ↦ ⟨fun i ↦ (ht i).1,fun i ↦ (ht i).2⟩
  have neg : ∀ᶠ t : ℝ in 𝓝 0, shift x h (-t) ∈ Set.Icc 0 w := by
    have tend : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ))
    exact tend.eventually event
  have both := (event.and neg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,plus,minus⟩ := (positive.and both).exists
  have pos : 0<t := ht
  obtain ⟨B,poly⟩ := curvature_score G w x h l r
  have a := best _ plus
  have b := best _ minus
  by_contra! q
  have sign := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) q
  have bothEq : score G w l r (shift x h t)=score G w l r x ∧
      score G w l r (shift x h (-t))=score G w l r x := by
    constructor <;> nlinarith only [a,b,poly t,poly (-t),sign]
  have nonneg : 0 < squareMass h := by
    obtain ⟨i,hi⟩ := nonzero
    exact sum_pos' (fun j _ ↦ sq_nonneg (h j)) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  nlinarith only [secondaryMax _ plus bothEq.1,secondaryMax _ minus bothEq.2,
    square_midpoint x h t,mul_pos (sq_pos_of_pos pos) nonneg]

/-- For every graph and every fixed assignment of labels, the unrestricted-mass prism
objective attains its minimum with at most one original vertex split. -/
theorem exists_min_one (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (l r : V → Fin 4) :
    ∃ x ∈ Set.Icc 0 w, (∀ y ∈ Set.Icc 0 w, score G w l r x ≤ score G w l r y) ∧
      (splitSet w x).card ≤ 1 := by
  obtain ⟨x,box,best,maximal⟩ := secondary G w nn l r
  refine ⟨x,box,best,?_⟩
  by_contra! big
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp big
  let f := movement p q
  let g (i : V) := point p i + point q i
  have sf : ∑ i, f i=0 := by simp [f,movement,sum_sub_distrib]
  have sg : ∑ i, g i=2 := by simp [g,point,sum_add_distrib];norm_num
  have affected (i : V) (h : i=p ∨ i=q) : i ∈ splitSet w x := h.elim (fun e ↦ e ▸ hp) (fun e ↦ e ▸ hq)
  have pf := no_direction G w x f l r box best maximal ⟨p,by simp [f,movement,ne]⟩ (fun i h ↦
    affected i (by by_contra! miss; exact h (by simp [f,movement,miss.1,miss.2])))
  have pg := no_direction G w x g l r box best maximal ⟨p,by simp [g,point,ne]⟩ (fun i h ↦
    affected i (by by_contra! miss; exact h (by simp [g,point,miss.1,miss.2])))
  rw [sf] at pf
  rw [sg] at pg
  have high : 2 ≤ defect G f (fun i ↦ -f i) l r := by
    by_cases adj : G.Adj p q
    · rw [show f=movement p q from rfl,curvature G l r adj] at pf ⊢
      split_ifs at * <;> norm_num at * 
    · obtain ⟨s,aff⟩ := affine G w x l r adj
      obtain ⟨b,quad⟩ := quadratic G w x f l r
      have A := (aff 1).symm.trans (quad 1)
      have B := (aff (-1)).symm.trans (quad (-1))
      linarith
  have rev := opposite_curvature G l r p q
  change defect G g (fun i ↦ -g i) l r = -defect G f (fun i ↦ -f i) l r at rev
  linarith

private theorem int_sum (f : V → ℝ) (hf : ∀ i, Integral (f i)) : Integral (∑ i, f i) := by
  choose a eq using hf
  exact ⟨∑ i, a i,by simp [eq]⟩

private theorem atom {w x : V → ℝ} (box : x ∈ Set.Icc 0 w) (integer : ∀ i, Integral (w i))
    {i : V} (out : i ∉ splitSet w x) : Integral (x i) := by
  by_cases zero : x i=0
  · exact ⟨0,by simp [zero]⟩
  have eq : x i=w i := by
    by_contra ne
    exact out (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (box.1 i) (Ne.symm zero),
      lt_of_le_of_ne (box.2 i) ne⟩)
  exact eq ▸ integer i

private theorem quarter {G : SimpleGraph V} {w x : V → ℝ} {l r : V → Fin 4}
    (integer : ∀ i, Integral (w i)) (box : x ∈ Set.Icc 0 w)
    (best : ∀ y ∈ Set.Icc 0 w, score G w l r x ≤ score G w l r y) (one : (splitSet w x).card ≤ 1)
    (p : V) : Integral (4*x p) := by
  by_cases inside : p ∈ splitSet w x
  swap
  · obtain ⟨k,eq⟩ := atom box integer inside
    exact ⟨4*k,by simp [eq]⟩
  obtain ⟨lo,hi⟩ := (mem_filter.mp inside).2
  let z (i : V) := if i=p then 0 else x i
  have az (i : V) : Integral (z i) := by
    by_cases ip : i=p
    · exact ⟨0,by simp [z,ip]⟩
    · have out : i ∉ splitSet w x := fun h ↦ ip (card_le_one.mp one _ h _ inside)
      simpa [z,ip] using atom box integer out
  obtain ⟨B,line⟩ := point_affine G w z l r integer az p
  let s := ∑ i, z i
  let W := ∑ i, w i
  let f (t : ℝ) := cost G w l r z + 2*(B:ℝ)*t + (4/25)*(s+t-W/2)^2
  have eq (t : ℝ) : score G w l r (shift z (point p) t) = f t := by
    unfold score
    rw [line]
    simp [f,s,W,shift,point,sum_add_distrib,mul_ite]
  have orig : shift z (point p) (x p) = x := by
    ext i
    by_cases ip : i=p <;> simp [shift,z,point,ip]
  have localMin : IsLocalMin f (x p) := by
    filter_upwards [Ioo_mem_nhds lo hi] with t ht
    change f (x p) ≤ f t
    rw [←eq,←eq,orig]
    apply best
    have bound (i : V) : shift z (point p) t i ∈ Set.Icc 0 (w i) := by
      by_cases ip : i=p
      · simpa [ip,z,point,shift] using (show t ∈ Set.Icc 0 (w p) from ⟨ht.1.le,ht.2.le⟩)
      · simpa [ip,z,point,shift] using (show x i ∈ Set.Icc 0 (w i) from ⟨box.1 i,box.2 i⟩)
    exact ⟨fun i ↦ (bound i).1,fun i ↦ (bound i).2⟩
  have deriv := ((hasDerivAt_id (x p)).const_mul (2*(B:ℝ))).const_add (cost G w l r z)
  have poly := ((((hasDerivAt_id (x p)).const_add s).sub_const (W/2)).pow 2).const_mul (4/25 : ℝ)
  have stat := localMin.hasDerivAt_eq_zero (deriv.add poly)
  obtain ⟨k,hk⟩ := int_sum z az
  obtain ⟨n,hn⟩ := int_sum w integer
  refine ⟨2*n-4*k-25*B,?_⟩
  change s = (k:ℝ) at hk
  change W = (n:ℝ) at hn
  push_cast
  norm_num [id_eq] at stat
  nlinarith only [stat,hk,hn]

/-- Exact finite search for an integral weighting: all but at most one allocation are
endpoints and the remaining one is a multiple of a quarter. -/
theorem exists_min_grid (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (integer : ∀ i, Integral (w i)) (l r : V → Fin 4) :
    ∃ x ∈ Set.Icc 0 w, (∀ y ∈ Set.Icc 0 w, score G w l r x ≤ score G w l r y) ∧
      (splitSet w x).card ≤ 1 ∧ ∀ i, Integral (4*x i) := by
  obtain ⟨x,box,best,one⟩ := exists_min_one G w nn l r
  exact ⟨x,box,best,one,quarter integer box best one⟩

/-- Joint minimization over both finite label maps and over real shore allocations has an
exact finite search with one possible split and four subdivisions per integral unit. -/
theorem joint_grid (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (integer : ∀ i, Integral (w i)) :
    ∃ (l r : V → Fin 4) (x : V → ℝ), x ∈ Set.Icc 0 w ∧
      (∀ l' r' y, y ∈ Set.Icc 0 w → score G w l r x ≤ score G w l' r' y) ∧
      (splitSet w x).card ≤ 1 ∧ ∀ i, Integral (4*x i) := by
  let L := (V → Fin 4) × (V → Fin 4)
  choose x hbox bound done using fun (a : L) ↦ exists_min_grid G w nn integer a.1 a.2
  let f (a : L) := score G w a.1 a.2 (x a)
  obtain ⟨a,_,best⟩ := exists_min_image (univ : Finset L) f univ_nonempty
  refine ⟨a.1,a.2,x a,hbox a,?_,(done a).1,(done a).2⟩
  intro l r y hy
  exact (best (l,r) (mem_univ _)).trans (bound (l,r) y hy)

open WeightedNeighborhood WeightedTransfer

/-- A node records its excess over the conjectured threshold. Its two child excesses are
discounted by the five-cut inequality. The leaves are bipartite on their positive support. -/
inductive Budget (G : SimpleGraph V) : (V → ℝ) → ℝ → Prop where
  | leaf (w : V → ℝ) (c : V → Bool)
      (zero : ∀ i j, G.Adj i j → c i=c j → w i=0 ∨ w j=0) :
      Budget G w (-(2/25)*(∑ i, w i)^2)
  | split (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (l r : V → Fin 4)
      {a b : ℝ} (left : Budget G x a) (right : Budget G y b) :
      Budget G (fun i ↦ x i+y i)
        ((density G (fun i ↦ x i+y i) + 2*defect G x y l r +
          (8/25)*((∑ i, x i)-(∑ i, (x i+y i))/2)^2 - (8/25)*(∑ i, (x i+y i))^2 + 2*(a+b))/5)

/-- Arbitrary imbalance and failed edges are allowed at every recursion level. The root
budget controls ordered loss, including savings below the target on either child. -/
theorem budget_bound {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (tree : Budget G w b) :
    WeightedExtremum.value G w ≤ (2/25)*(∑ i, w i)^2+b := by
  induction tree with
  | leaf z c zero =>
    have low := WeightedExtremum.value_le G z c
    have eq : form G c z z = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      by_cases e : G.Adj i j ∧ c i=c j
      · rcases zero i j e.1 e.2 with a|b
        · simp [a]
        · simp [b]
      · simp [kernel,e]
    linarith
  | split x y hx hy l r _ _ left right =>
    have h := combined G x y l r
    unfold doubled at h
    rw [RealTwins.value_sum G x y hx hy,RealTwins.density_sum] at h
    simp only [sum_add_distrib]
    nlinarith only [h,left,right]

/-- A nonpositive root budget certifies the weighted conjecture with no paper inputs. -/
theorem bounded_of_budget {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}
    (tree : Budget G w b) (saving : b ≤ 0) : WeightedTransfer.Bounded G w := by
  unfold WeightedTransfer.Bounded
  linarith only [budget_bound tree,saving]

namespace Sharp

/-- One edge of weights 20 and 1; its two fragment labels coincide at both endpoints. -/
def graph : SimpleGraph (Fin 2) := ⊤

def weights : Fin 2 → ℝ := ![20,1]

private def label (_ : Fin 2) : Fin 4 := 0

private theorem formula (x : Fin 2 → ℝ) :
    score graph weights label label x =
      2*(x 0*x 1 + (20-x 0)*(1-x 1)) + (4/25)*(x 0+x 1-21/2)^2 := by
  unfold score cost defect PrismCuts.errorMass
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,doubled,graph,weights,label]
  ring

private theorem lower (x : Fin 2 → ℝ) (box : x ∈ Set.Icc 0 weights) :
    51/4 ≤ score graph weights label label x := by
  have a : 0 ≤ x 1 := box.1 1
  have b : x 1 ≤ 1 := box.2 1
  rw [formula]
  nlinarith only [sq_nonneg (x 0+(27/2)*x 1-67/4),mul_nonneg a (sub_nonneg.mpr b)]

/-- For fixed labels the quarter grid is sharp, even without a prescribed shore mass.
The exact global minimum is 51/4, whereas every half-grid allocation costs at least 319/25. -/
theorem quarter_necessary :
    (∃ x ∈ Set.Icc 0 weights, (∀ i, Integral (4*x i)) ∧
      score graph weights (fun _ ↦ 0) (fun _ ↦ 0) x = 51/4) ∧
    (∀ x ∈ Set.Icc 0 weights, 51/4 ≤ score graph weights (fun _ ↦ 0) (fun _ ↦ 0) x) ∧
    (∀ x ∈ Set.Icc 0 weights, (∀ i, Integral (2*x i)) →
      319/25 ≤ score graph weights (fun _ ↦ 0) (fun _ ↦ 0) x) := by
  refine ⟨?_,lower,?_⟩
  · let x : Fin 2 → ℝ := ![67/4,0]
    refine ⟨x,⟨fun i ↦ ?_,fun i ↦ ?_⟩,fun i ↦ ?_,?_⟩
    · fin_cases i <;> norm_num [x]
    · fin_cases i <;> norm_num [x,weights]
    · fin_cases i
      · exact ⟨67,by norm_num [x]⟩
      · exact ⟨0,by norm_num [x]⟩
    · change score graph weights label label x=51/4
      norm_num [formula,x]
  · intro x box grid
    obtain ⟨i,hi⟩ := grid 0
    obtain ⟨j,hj⟩ := grid 1
    let n : ℤ := 25*(i*j+40-20*j-i)+(i+j-21)^2
    have scaled : 25*score graph weights label label x = (n:ℝ) := by
      rw [formula]
      dsimp [n]
      push_cast
      rw [←hi,←hj]; ring
    have bound := lower x box
    have large : (1275:ℝ) ≤ 4*(n:ℝ) := by linarith only [scaled,bound]
    have largeInt : (1275:ℤ) ≤ 4*n := by exact_mod_cast large
    have round : (319:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (319:ℤ) ≤ n by omega)
    change 319/25 ≤ score graph weights label label x
    linarith only [scaled,round]

end Sharp

#print axioms Sharp.quarter_necessary
#print axioms budget_bound
#print axioms bounded_of_budget
#print axioms exists_min_one
#print axioms exists_min_grid
#print axioms joint_grid
end Erdos23.PrismFreeMass
