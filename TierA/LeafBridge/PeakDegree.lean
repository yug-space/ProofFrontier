import IndependentRank

/-! Pointwise necessary weighted degree bounds at an extremum. -/
open Finset
open scoped Classical
namespace Erdos23.PeakDegree
open IndependentFace WeightedExtremum IndependentRank
variable {V : Type} [Fintype V]

noncomputable def degree (G : SimpleGraph V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, if G.Adj i j then w j else 0

/-- Every distribution on the support tests the tight-cut degree profiles. -/
theorem profile_test {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (y : V → ℝ) (mass : ∑ j, y j = 1) (off : ∀ i, w i = 0 → y i = 0) :
    ∃ c, form G c w w = b ∧ b ≤ ∑ i, y i * monoDegree G c w i := by
  let h := fun i ↦ w i - y i
  obtain ⟨c,tight,stop⟩ := no_ascent peak h (by simp [h,sum_sub_distrib,peak.1.1.2,mass])
    (fun i hi ↦ by simp [h,hi,off i hi])
  rw [derivative] at stop
  have eq : ∑ i, w i * monoDegree G c w i = b := by
    rw [← tight]
    unfold monoDegree form
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros
    ring
  simp only [h,sub_mul,sum_sub_distrib,eq] at stop
  exact ⟨c,tight,by linarith⟩

private noncomputable def gap (G : SimpleGraph V) (c : V → Bool) (i j : V) : ℝ :=
  (if G.Adj i j then 1 else 0) - 2*kernel G c i j

theorem flip_loss (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (v : V) :
    form G (fun i ↦ if i = v then !(c i) else c i) w w - form G c w w =
    2*w v*(degree G w v - 2*monoDegree G c w v) := by
  let f := fun i ↦ if i = v then !(c i) else c i
  let a := fun j ↦ gap G c v j * w v * w j
  have cell (i j : V) :
      kernel G f i j * w i * w j - kernel G c i j * w i * w j =
      (if i = v then a j else 0) + (if j = v then a i else 0) := by
    by_cases hi : i = v <;> by_cases hj : j = v
    · subst i; subst j; simp [f,a,gap,kernel]
    · subst i
      by_cases e : G.Adj v j <;> cases hv : c v <;> cases hc : c j <;>
        simp [f,a,gap,kernel,hj,e,hv,hc] <;> ring
    · subst j
      by_cases e : G.Adj v i <;> cases hv : c v <;> cases hc : c i <;>
        simp [f,a,gap,kernel,hi,e,hv,hc,G.adj_comm i v] <;> ring
    · simp [f,kernel,hi,hj]
  change form G f w w - _ = _
  unfold form
  simp_rw [← sum_sub_distrib,cell,sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have row : ∑ j, a j = w v * (degree G w v - 2*monoDegree G c w v) := by
    unfold degree monoDegree
    simp only [mul_sub,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases e : G.Adj v j <;> by_cases colors : c v = c j <;> (simp [a,gap,e,kernel,colors]; try ring)
  simp [row]
  ring

/-- Strictly positive-support vertices have weighted degree at least twice the
optimal ordered cut loss. At a counterexample this exceeds 4/25. -/
theorem degree_lower {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (i : V) (pos : 0 < w i) : 2*b ≤ degree G w i := by
  let y := fun j ↦ if j=i then (1:ℝ) else 0
  obtain ⟨c,tight,row⟩ := profile_test peak y (by simp [y]) (by
    intro j hj
    have ne : j ≠ i := fun h ↦ pos.ne' (h ▸ hj)
    simp [y,ne])
  simp [y,ite_mul] at row
  have best := peak.1.2.1 (fun j ↦ if j=i then !(c j) else c j)
  have changeCost := flip_loss G c w i
  rw [tight] at changeCost
  have nonneg : 0 ≤ 2*w i*(degree G w i - 2*monoDegree G c w i) := by linarith only [best,changeCost]
  have := nonneg_of_mul_nonneg_right nonneg (by positivity : 0<2*w i)
  linarith

/-- Removing vertex i, taking a best cut, and inserting i on its cheaper side
increases ordered loss by at most its mass times its weighted degree. -/
theorem delete_vertex (G : SimpleGraph V) (w : V → ℝ) (i : V) :
    value G w ≤ value G (fun j ↦ if j=i then 0 else w j) + w i * degree G w i := by
  let x := fun j ↦ if j=i then 0 else w j
  obtain ⟨c,_,best⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (V → Bool)))
    univ_nonempty (fun c ↦ form G c x x)
  change value G x = form G c x x at best
  let a := fun j ↦ kernel G c i j * w i * w j
  have cell (u v : V) :
      kernel G c u v * w u * w v - kernel G c u v * x u * x v =
      (if u=i then a v else 0) + (if v=i then a u else 0) := by
    by_cases hu : u=i <;> by_cases hv : v=i
    · subst u; subst v; simp [x,a,kernel]
    · subst u; simp [x,a,hv]
    · subst v
      have sym : kernel G c u i = kernel G c i u := by simp [kernel,G.adj_comm u i,eq_comm (a := c u)]
      simp [x,a,hu,sym]
      ring
    · simp [x,a,hu,hv]
  have remove : form G c w w - form G c x x = 2*(w i*monoDegree G c w i) := by
    unfold form
    simp_rw [← sum_sub_distrib,cell,sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,if_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
    have row : ∑ j, a j = w i * monoDegree G c w i := by
      unfold monoDegree
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [a]
      ring
    simp [row]
    ring
  have flip := flip_loss G c w i
  have a₁ := value_le G w c
  have a₂ := value_le G w (fun j ↦ if j=i then !(c j) else c j)
  change value G w ≤ value G x + _
  rw [best]
  linarith only [remove,flip,a₁,a₂]

#print axioms delete_vertex
#print axioms profile_test
#print axioms degree_lower
end Erdos23.PeakDegree
