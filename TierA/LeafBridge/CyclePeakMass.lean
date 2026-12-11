import WeightedExtremum
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-! Equality of the fiber masses at an odd-cycle maximum and the exact
five-cycle tradeoff with the mass of an independent pair. -/
open Finset
namespace Erdos23.CyclePeakMass

private theorem two_le_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a*b) :
    2 ≤ a+b := by
  by_contra! small
  have prod := mul_pos (sub_pos.mpr small) (show 0<a+b+2 by linarith)
  nlinarith only [prod,h,sq_nonneg (a-b)]

/-- Scale the fiber weights by the number of cycle vertices. Attaining the
uniform edge threshold forces each scaled weight to equal one. -/
theorem equal_fibers {n : ℕ} [NeZero n] (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (mass : ∑ i, x i = n) (edges : ∀ i, 1 ≤ x i*x (i+1)) : ∀ i, x i = 1 := by
  have each (i : Fin n) : 0 ≤ x i + x (i+1)-2 :=
    sub_nonneg.mpr (two_le_sum (hx i) (hx _) (edges i))
  have shifted : (∑ i : Fin n, x (i+1)) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight 1) x
  have zero : ∑ i : Fin n, (x i+x (i+1)-2) = 0 := by
    simp only [sum_sub_distrib,sum_add_distrib,shifted,mass,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  intro i
  have pair := (sum_eq_zero_iff_of_nonneg fun j _ ↦ each j).mp zero i (mem_univ i)
  have same : x (i+1) = 2-x i := by linarith
  have bound := edges i
  rw [same] at bound
  nlinarith [sq_nonneg (x i-1), sq_eq_zero_iff (a := x i-1)]

/-- On a five-cycle in cyclic order (u,x,v,y,z), s=u+v is independent.
If r² is at most each edge product, its upper bound depends just on s. -/
theorem pentagon_pair {u x v y z r s : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 ≤ s) (mass : u+x+v+y+z=1) (independent : u+v=s)
    (ux : r^2 ≤ u*x) (xv : r^2 ≤ x*v) (yz : r^2 ≤ y*z) :
    2*r^2+2*s*r ≤ s*(1-s) := by
  have twice : 2*r ≤ y+z := by
    by_contra! bad
    have positive : 0 < 2*r+y+z := by linarith
    have prod := mul_pos (sub_pos.mpr bad) positive
    nlinarith only [prod,yz,sq_nonneg (y-z)]
  have side := mul_nonneg hs (sub_nonneg.mpr twice)
  have eqx : s*x=u*x+x*v := by rw [← independent]; ring
  have full : s*x+s*y+s*z = s*(1-s) := by
    have : x+y+z=1-s := by linarith
    rw [← this]
    ring
  nlinarith only [side,eqx,ux,xv,full]

noncomputable def radius (s : ℝ) := (Real.sqrt (s*(2-s))-s)/2

theorem radius_spec (s : ℝ) (lo : 2/5 ≤ s) (hi : s ≤ 1) :
    0 ≤ radius s ∧ radius s ≤ s/2 ∧
    2*(radius s)^2+2*s*(radius s)=s*(1-s) := by
  have hs : 0 < s := by linarith
  have rad : 0 ≤ s*(2-s) := mul_nonneg hs.le (by linarith)
  have sq := Real.sq_sqrt rad
  have pos := Real.sqrt_nonneg (s*(2-s))
  unfold radius
  constructor
  · have h : s ≤ Real.sqrt (s*(2-s)) := by
      apply (sq_le_sq₀ hs.le pos).mp
      nlinarith only [sq,mul_nonneg hs.le (sub_nonneg.mpr hi)]
    linarith
  constructor
  · have h : Real.sqrt (s*(2-s)) ≤ 2*s := by
      apply (sq_le_sq₀ pos (by positivity)).mp
      nlinarith only [sq,mul_nonneg hs.le (show 0≤5*s-2 by linarith)]
    linarith
  · nlinarith only [sq]

theorem radius_upper (s r : ℝ) (lo : 2/5 ≤ s) (hi : s ≤ 1)
    (bound : 2*r^2+2*s*r ≤ s*(1-s)) : r ≤ radius s := by
  have spec := radius_spec s lo hi
  by_contra! bad
  have plus : 0 < r + radius s + s := by linarith [spec.1]
  have prod := mul_pos (sub_pos.mpr bad) plus
  nlinarith only [prod,bound,spec.2.2]

/-- The symmetric assignment (s/2,2r²/s,s/2,r,r) attains the radius for
every independently prescribed pair mass s between two-fifths and one. -/
theorem radius_attained (s : ℝ) (lo : 2/5 ≤ s) (hi : s ≤ 1) :
    let r := radius s
    let x := 2*r^2/s
    0 ≤ x ∧ s/2+x+s/2+r+r=1 ∧ s/2*x=r^2 ∧ r^2 ≤ s/2*r := by
  let r := radius s
  have spec := radius_spec s lo hi
  have hs : 0<s := by linarith
  change 0 ≤ 2*r^2/s ∧ _ ∧ _ ∧ _
  refine ⟨by positivity,?_,?_,?_⟩
  · change s/2+2*r^2/s+s/2+r+r=1
    field_simp
    have balance : 2*r^2+2*s*r=s*(1-s) := spec.2.2
    nlinarith only [balance]
  · field_simp
  · have cmp := mul_nonneg spec.1 (sub_nonneg.mpr spec.2.1)
    change (radius s)^2 ≤ s/2*radius s
    nlinarith only [cmp]

open IndependentFace WeightedExtremum
open scoped Classical

abbrev C5 := SimpleGraph.cycleGraph 5

private theorem c5adj : ∀ i j : Fin 5, C5.Adj i j ↔ j=i+1 ∨ j=i-1 := by decide +kernel
private theorem distinct : ∀ i : Fin 5, i+1 ≠ i-1 := by decide +kernel
private theorem mono : ∀ c : Fin 5 → Bool, ∃ i, c i=c (i+1) := by decide +kernel
private theorem one : ∀ i : Fin 5, ∃ c : Fin 5 → Bool, ∀ j, c j=c (j+1) ↔ j=i := by decide +kernel

private theorem cost (w : Fin 5 → ℝ) (c : Fin 5 → Bool) :
    form C5 c w w = 2*∑ i, if c i=c (i+1) then w i*w (i+1) else 0 := by
  let F (i j : Fin 5) : ℝ := if c i=c j then w i*w j else 0
  have sym (i j : Fin 5) : F i j=F j i := by
    by_cases same : c i = c j <;> simp [F,same,eq_comm (a := c j),mul_comm]
  have row (i : Fin 5) : (∑ j, kernel C5 c i j*w i*w j) = F i (i+1)+F i (i-1) := by
    calc
      _ = ∑ j, ((if j=i+1 then F i j else 0)+(if j=i-1 then F i j else 0)) := by
        apply sum_congr rfl
        intro j _
        by_cases left : j=i+1 <;> by_cases right : j=i-1
        · exact (distinct i (left.symm.trans right)).elim
        all_goals by_cases same : c i=c j <;> simp [kernel,c5adj,F,left,right,same,distinct i,(distinct i).symm]
      _ = _ := by simp [sum_add_distrib]
  have reverse : (∑ i : Fin 5, F i (i-1)) = ∑ i, F i (i+1) := by
    calc
      _ = ∑ i : Fin 5, F (i-1) ((i-1)+1) := sum_congr rfl (fun i _ ↦ by rw [sub_add_cancel,sym])
      _ = _ := by simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-1 : Fin 5)) (fun i ↦ F i (i+1))
  unfold form
  simp_rw [row]
  rw [sum_add_distrib,reverse,two_mul]

/-- The minimum ordered weighted loss of an actual five-cycle is twice the
smallest cyclic edge product, including zero weights. -/
theorem pentagon_value (w : Fin 5 → ℝ) (nn : ∀ i, 0 ≤ w i) :
    value C5 w = 2*univ.inf' univ_nonempty (fun i ↦ w i*w (i+1)) := by
  let f := fun i : Fin 5 ↦ w i*w (i+1)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin 5))) univ_nonempty f
  obtain ⟨c,onlyi⟩ := one i
  apply le_antisymm
  · apply (value_le C5 w c).trans
    rw [cost]
    simp_rw [onlyi]
    simp [hi,f]
  · apply (le_inf'_iff _ _).mpr
    intro d _
    obtain ⟨j,hj⟩ := mono d
    rw [cost]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (inf'_le _ (mem_univ j)).trans
    have nonneg (k : Fin 5) : 0 ≤ (if d k=d (k+1) then w k*w (k+1) else 0) := by
      split
      · exact mul_nonneg (nn _) (nn _)
      · exact le_rfl
    have h := single_le_sum (s := (univ : Finset (Fin 5))) (fun k _ ↦ nonneg k) (mem_univ j)
    simpa only [hj,if_true] using h

private theorem close_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (prod : 399/10000 ≤ x*y) : 1997/5000 ≤ x+y := by
  by_contra! bad
  have h := mul_pos (sub_pos.mpr bad) (show 0<x+y+1997/5000 by linarith)
  nlinarith only [h,prod,sq_nonneg (x-y)]

private theorem consecutive_sum (z : Fin 5 → ℝ) (i : Fin 5) :
    ∑ j, z j = z i + z (i+1) + z (i+2) + z (i+3) + z (i+4) := by
  calc
    _ = ∑ j : Fin 5, z (i+j) := (Equiv.sum_comp (Equiv.addLeft i) z).symm
    _ = _ := by
      simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty,add_zero]
      change z i + (z (i+1) + (z (i+2) + (z (i+3) + z (i+4)))) = _
      ring

/-- On a graph mapping to the five-cycle, z are the fiber masses and a the
parts of any independent set in those fibers. Every class-pair bound follows
by coloring the five-cycle with just that pair monochromatic. -/
theorem near_critical_independent (z a : Fin 5 → ℝ)
    (na : ∀ i, 0 ≤ a i) (sub : ∀ i, a i ≤ z i) (mass : ∑ i, z i = 1)
    (edge : ∀ i, 399/10000 ≤ z i*z (i+1) - a i*a (i+1)) :
    (∑ i, a i) < 17/40 := by
  have nz (i : Fin 5) : 0 ≤ z i := (na i).trans (sub i)
  have pairs (i : Fin 5) : 1997/5000 ≤ z i+z (i+1) := close_pair (nz i) (nz _)
    (by linarith [edge i,mul_nonneg (na i) (na (i+1))])
  have add2 (i : Fin 5) : i+1+1=i+2 := by abel
  have add3 (i : Fin 5) : i+2+1=i+3 := by abel
  have add4 (i : Fin 5) : i+3+1=i+4 := by abel
  have wrap (i : Fin 5) : i+4+1=i := by omega
  have cap (i : Fin 5) : z i ≤ 503/2500 := by
    have a := pairs (i+1)
    have b := pairs (i+3)
    rw [add2] at a
    rw [add4] at b
    linarith [consecutive_sum z i]
  have small (i : Fin 5) : a i*a (i+1) ≤ 3/5000 := by
    have h := mul_le_mul (cap i) (cap (i+1)) (nz _) (show (0:ℝ)≤503/2500 by norm_num)
    linarith [edge i]
  have acap (i : Fin 5) := (sub i).trans (cap i)
  by_contra! total
  obtain ⟨i,hi⟩ : ∃ i, 2/25 ≤ a i := by
    by_contra! no
    have := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 5))) univ_nonempty (fun j _ ↦ no j)
    norm_num at this
    linarith
  have first := mul_le_mul_of_nonneg_right hi (na (i+1))
  have b : a (i+1) ≤ 3/400 := by linarith [small i]
  have last := mul_le_mul_of_nonneg_left hi (na (i+4))
  have edge4 := small (i+4)
  rw [wrap] at edge4
  have e : a (i+4) ≤ 3/400 := by linarith
  have inner := small (i+2)
  rw [add3] at inner
  have S := consecutive_sum a i
  by_cases c : 1/10 ≤ a (i+2)
  · have prod := mul_le_mul_of_nonneg_right c (na (i+3))
    linarith only [prod,inner,total,S,b,e,acap i,acap (i+2)]
  · have d : 1/10 ≤ a (i+3) := by linarith [acap i]
    have prod := mul_le_mul_of_nonneg_left d (na (i+2))
    linarith only [prod,inner,total,S,b,e,acap i,acap (i+3)]

#print axioms near_critical_independent

/-- At the Erdős threshold the uniform weighting is the only possible one. -/
theorem pentagon_unique (w : Fin 5 → ℝ) (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i=1)
    (high : 2/25 ≤ value C5 w) : ∀ i, w i=1/5 := by
  rw [pentagon_value w nn] at high
  have fibers := equal_fibers (n := 5) (fun i ↦ 5*w i) (fun i ↦ mul_nonneg (by norm_num) (nn i))
    (by rw [← mul_sum,mass]; norm_num) (fun i ↦ by
      have h := inf'_le (fun j : Fin 5 ↦ w j*w (j+1)) (mem_univ i)
      nlinarith only [h,high])
  intro i
  linarith [fibers i]

#print axioms pentagon_unique

#print axioms pentagon_value

#print axioms equal_fibers
#print axioms pentagon_pair
#print axioms radius_upper
#print axioms radius_attained
end Erdos23.CyclePeakMass
