import SaturatedPeak

/-! Quantitative comparison with every smaller triangle-free template. -/
open Finset
open scoped Classical
namespace Erdos23.HomDefect
open IndependentFace WeightedExtremum SaturatedPeak
variable {V U : Type} [Fintype V] [Fintype U]

/-- Ordered mass of edges that fail to map to edges. -/
noncomputable def defect (G : SimpleGraph V) (K : SimpleGraph U) (f : V → U) (w : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ ¬K.Adj (f i) (f j) then w i*w j else 0

noncomputable def load (f : V → U) (w : V → ℝ) (j : U) :=
  ∑ i, if f i=j then w i else 0

theorem sum_load (f : V → U) (w : V → ℝ) (g : U → ℝ) :
    ∑ j, load f w j*g j = ∑ i, w i*g (f i) := by
  simp only [load,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

private theorem load_simplex (f : V → U) {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V) :
    load f w ∈ stdSimplex ℝ U := by
  refine ⟨fun i ↦ sum_nonneg (fun j _ ↦ ?_), ?_⟩
  · split <;> simp [hw.1 j]
  · simpa using (sum_load f w (fun _ ↦ 1)).trans (by simpa using hw.2)

theorem row_form {A : Type} [Fintype A] (G : SimpleGraph A) (c : A → Bool) (w : A → ℝ) :
    form G c w w = ∑ i, w i*∑ j, w j*kernel G c i j := by
  unfold form
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

/-- An optimal target cut pulls back with at most the mass of the unsatisfied edges. -/
theorem pullback (G : SimpleGraph V) (K : SimpleGraph U) (f : V → U) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) : value G w ≤ value K (load f w) + defect G K f w := by
  obtain ⟨c,_,best⟩ := exists_mem_eq_inf' (s := (univ : Finset (U → Bool))) univ_nonempty
    (fun c ↦ form K c (load f w) (load f w))
  change value K (load f w) = _ at best
  rw [best]
  apply (value_le G w (c ∘ f)).trans
  rw [row_form K, sum_load]
  simp_rw [sum_load]
  unfold form defect
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases a : G.Adj i j <;> by_cases k : K.Adj (f i) (f j) <;>
    by_cases e : c (f i) = c (f j) <;>
    simp [kernel,a,k,e,Function.comp_apply,mul_nonneg (nn i) (nn j),mul_comm]

theorem distance {t : ℝ} {N : ℕ} (H : Witness t N) (small : SmallerSafe H)
    (K : SimpleGraph U) (tf : K.CliqueFree 3)
    (less : Fintype.card U < @Fintype.card H.V H.fintype) (f : H.V → U) :
    H.b - t ≤ @defect H.V U H.fintype H.graph K f H.w := by
  let := H.fintype
  have upper := small U K less tf _ (load_simplex f H.peak.1.1)
  have cost := pullback H.graph K f H.w H.peak.1.1.1
  rw [H.peak.2.1] at cost
  linarith

#print axioms pullback
#print axioms distance
end Erdos23.HomDefect
