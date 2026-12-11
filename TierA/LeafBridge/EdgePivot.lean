import RealTwins

/-! A weighted edge and the two neighborhoods it forces a cut to separate. -/
open Finset
open scoped Classical
namespace Erdos23.EdgePivot
open IndependentFace WeightedExtremum WeightedNeighborhood
variable {V : Type} [Fintype V]

/-- Weighted Mantel bound, with ordered edges and arbitrary total vertex mass. -/
theorem mantel (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    2*density G w ≤ (∑ i, w i)^2 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => simp [density]
  | inr h =>
    obtain ⟨r,_,top⟩ := univ.exists_max_image (deg G w) univ_nonempty
    let D := deg G w r
    let M := ∑ i, w i
    have root := rooted G tf w r
    have nnForm : 0 ≤ form G (fun i ↦ decide (G.Adj r i)) w w := by
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      have k : 0 ≤ kernel G (fun i ↦ decide (G.Adj r i)) i j := by unfold kernel; split <;> norm_num
      exact mul_nonneg (mul_nonneg k (nn i)) (nn j)
    have bound := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left
      (top i (mem_univ i)) (show 0 ≤ w i - adj G r i*w i by
        by_cases e : G.Adj r i <;> simp [adj,e,nn i]))
    simp only [sub_mul,sum_sub_distrib,← sum_mul] at bound
    change density G w - _ ≤ M*D-D*D at bound
    nlinarith only [root,nnForm,bound,sq_nonneg (M-2*D)]

/-- Fractional colors may be rounded to an ordinary cut without increasing expected loss. -/
theorem fractional_cut (G : SimpleGraph V) (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) :
    value G (fun i ↦ x i+y i) ≤ density G x + density G y := by
  rw [← RealTwins.value_sum G x y hx hy]
  apply (value_le _ _ Sum.isLeft).trans_eq
  rw [WeightApproximation.density_eq,WeightApproximation.density_eq]
  simp [form,kernel,Fintype.sum_sum_type,SimpleGraph.comap_adj]

private noncomputable def prob (G : SimpleGraph V) (u v i : V) : ℝ :=
  if G.Adj u i then 0 else if G.Adj v i then 1 else 1/2

/-- Put the endpoints of an edge on opposite shores and cut all their incident edges.
Every edge away from the two endpoints is lost with probability at most one half. -/
theorem residual (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) {u v : V} (uv : G.Adj u v) :
    2*value G w ≤ density G (fun i ↦ if i=u ∨ i=v then 0 else w i) := by
  let p := prob G u v
  let x := fun i ↦ p i*w i
  let y := fun i ↦ (1-p i)*w i
  let z := fun i ↦ if i=u ∨ i=v then 0 else w i
  have box (i : V) : 0 ≤ p i ∧ p i ≤ 1 := by
    by_cases a : G.Adj u i <;> by_cases b : G.Adj v i <;> norm_num [p,prob,a,b]
  have h := fractional_cut G x y (fun i ↦ mul_nonneg (box i).1 (nn i))
    (fun i ↦ mul_nonneg (sub_nonneg.mpr (box i).2) (nn i))
  have total : (fun i ↦ x i+y i) = w := by ext i; dsimp [x,y]; ring
  rw [total] at h
  have around {i j : V} (e : G.Adj i j) :
      2*(p i*p j + (1-p i)*(1-p j)) ≤
        (if i=u ∨ i=v then (0:ℝ) else 1)*(if j=u ∨ j=v then 0 else 1) := by
    have tri {a b c : V} := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf a b c
    by_cases iu : i = u
    · subst i
      simp [p,prob,e,uv.symm]
    by_cases iv : i = v
    · subst i
      have no : ¬G.Adj u j := fun a ↦ tri uv a e
      simp [p,prob,uv,no,e]
    by_cases ju : j = u
    · subst j
      simp [p,prob,e.symm,uv.symm]
    by_cases jv : j = v
    · subst j
      have no : ¬G.Adj u i := fun a ↦ tri uv a e.symm
      simp [p,prob,no,e.symm,uv]
    have noU : G.Adj u i → ¬G.Adj u j := fun a b ↦ tri a b e
    have noV : G.Adj v i → ¬G.Adj v j := fun a b ↦ tri a b e
    by_cases a : G.Adj u i <;> by_cases b : G.Adj u j <;>
      by_cases c : G.Adj v i <;> by_cases d : G.Adj v j <;> first | exact ((noU a) b).elim | exact ((noV c) d).elim | norm_num [p,prob,iu,iv,ju,jv,a,b,c,d]
  have cell (i j : V) : 2*(x i*(adj G i j*x j)+y i*(adj G i j*y j)) ≤ z i*(adj G i j*z j) := by
    by_cases e : G.Adj i j
    · have t := mul_le_mul_of_nonneg_right (around e) (mul_nonneg (nn i) (nn j))
      by_cases a : i=u ∨ i=v <;> by_cases b : j=u ∨ j=v <;>
        simp only [z,adj,e,if_true,one_mul,a,b,if_false,zero_mul,mul_zero] at t ⊢ <;>
        dsimp only [x,y] <;> nlinarith only [t]
    · simp [adj,e]
  have bound := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ cell i j))
  simp only [mul_add,sum_add_distrib,← mul_sum] at bound
  change 2*density G x+2*density G y ≤ density G z at bound
  change 2*value G w ≤ density G z
  linarith only [bound,h]

/-- At a violation of the conjecture every adjacent pair has total mass strictly
less than one half. The quantitative inequality is valid for every weighting. -/
theorem pair_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    {u v : V} (uv : G.Adj u v) : 4*value G w ≤ ((∑ i, w i)-w u-w v)^2 := by
  classical
  let z := fun i ↦ if i=u ∨ i=v then 0 else w i
  have h := mantel G tf z (fun i ↦ by dsimp [z]; split <;> simp [nn])
  have pivot := residual G tf w nn uv
  have identity (i : V) : z i = w i - (if u=i then w u else 0) - (if v=i then w v else 0) := by
    by_cases a : u=i <;> by_cases b : v=i <;> simp_all [z,eq_comm]
  have total : (∑ i, z i) = (∑ i, w i)-w u-w v := by simp [identity,sum_sub_distrib]
  rw [total] at h
  change 2*value G w ≤ density G z at pivot
  linarith

theorem pair_lt_half (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (unit : w ∈ stdSimplex ℝ V) (bad : 2/25 < value G w) {u v : V} (uv : G.Adj u v) :
    w u+w v < 1/2 := by
  classical
  have pair := pair_bound G tf w unit.1 uv
  rw [unit.2] at pair
  have total : w u+w v ≤ 1 := by
    have bound := sum_le_univ_sum_of_nonneg (s := ({u,v} : Finset V)) (fun i ↦ unit.1 i)
    simpa [uv.ne,unit.2] using bound
  by_contra! large
  have prod := mul_nonneg (sub_nonneg.mpr total) (sub_nonneg.mpr large)
  nlinarith only [prod,pair,bad,total,large]

#print axioms pair_lt_half
#print axioms mantel
#print axioms residual
#print axioms pair_bound
end Erdos23.EdgePivot
