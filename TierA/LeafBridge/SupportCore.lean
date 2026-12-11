import IndependentFace

/-! Every endomorphism of the graph on a secondary peak's positive support is injective. -/
open Finset
open scoped Classical
namespace Erdos23.SupportCore
open IndependentFace
variable {V : Type} [Fintype V]

noncomputable def push (f : V → V) (w : V → ℝ) (j : V) : ℝ :=
  ∑ i, if f i = j then w i else 0

private theorem sum_push (f : V → V) (w a : V → ℝ) :
    ∑ j, push f w j * a j = ∑ i, w i * a (f i) := by
  classical
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem push_simplex (f : V → V) {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V) :
    push f w ∈ stdSimplex ℝ V := by
  refine ⟨fun j ↦ sum_nonneg (fun i _ ↦ ?_), ?_⟩
  · split <;> simp [hw.1 i]
  · simpa using (sum_push f w (fun _ ↦ 1)).trans (by simpa using hw.2)

private theorem form_reorder (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) :
    form G c w w = ∑ i, w i * ∑ j, w j * kernel G c i j := by
  unfold form
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

private theorem push_loss (G : SimpleGraph V) (f : V → V) (w : V → ℝ)
    (nonneg : ∀ i, 0 ≤ w i)
    (hom : ∀ i j, w i ≠ 0 → w j ≠ 0 → G.Adj i j → G.Adj (f i) (f j))
    (c : V → Bool) : form G (c ∘ f) w w ≤ form G c (push f w) (push f w) := by
  rw [form_reorder, form_reorder, sum_push]
  simp_rw [sum_push]
  apply sum_le_sum
  intro i _
  rcases eq_or_ne (w i) 0 with hi|hi
  · simp [hi]
  apply mul_le_mul_of_nonneg_left _ (nonneg i)
  apply sum_le_sum
  intro j _
  rcases eq_or_ne (w j) 0 with hj|hj
  · simp [hj]
  apply mul_le_mul_of_nonneg_left _ (nonneg j)
  by_cases edge : G.Adj i j ∧ c (f i) = c (f j)
  · simp [kernel, edge, hom i j hi hj edge.1]
  · simp [kernel, edge]
    split <;> norm_num

private theorem push_mass_lt (f : V → V) (w : V → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (x y : V) (diff : x ≠ y) (same : f x = f y) (xp : 0 < w x) (yp : 0 < w y) :
    squareMass w < squareMass (push f w) := by
  classical
  have inc (i : V) : w i ≤ push f w (f i) := by
    simpa [push] using (single_le_sum (s := (univ : Finset V))
      (f := fun j ↦ if f j = f i then w j else 0)
      (fun j _ ↦ by split <;> simp [nonneg j]) (mem_univ i))
  have both : w x + w y ≤ push f w (f x) := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun j ↦ if f j = f x then w j else 0)
      (subset_univ ({x,y} : Finset V)) (fun i _ _ ↦ by split <;> simp [nonneg i])
    simpa [push, diff, same] using h
  unfold squareMass
  simp only [pow_two]
  rw [sum_push]
  apply sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (inc i) (nonneg i))
  exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left (by linarith only [both,yp]) xp⟩

/-- A map which preserves adjacency between positive-weight vertices cannot identify two
of them at a secondary cut-floor maximum. -/
theorem injective_on_support {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}
    (peak : Peak G b w) (f : V → V)
    (hom : ∀ i j, w i ≠ 0 → w j ≠ 0 → G.Adj i j → G.Adj (f i) (f j))
    {x y : V} (hx : w x ≠ 0) (hy : w y ≠ 0) (equal : f x = f y) : x = y := by
  by_contra diff
  obtain ⟨hw, floor, maximum⟩ := peak
  have low (c : V → Bool) := (floor (c ∘ f)).trans (push_loss G f w hw.1 hom c)
  have hi := maximum _ (push_simplex f hw) low
  exact (push_mass_lt f w hw.1 x y diff equal (lt_of_le_of_ne (hw.1 x) hx.symm)
    (lt_of_le_of_ne (hw.1 y) hy.symm)).not_ge hi

/-- The induced graph on the positive support is a core in the endomorphism sense. -/
theorem support_core {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : Peak G b w)
    (φ : G.induce {i | w i ≠ 0} →g G.induce {i | w i ≠ 0}) : Function.Injective φ := by
  classical
  let f (i : V) : V := if h : w i ≠ 0 then φ ⟨i,h⟩ else i
  have hom (i j : V) (hi : w i ≠ 0) (hj : w j ≠ 0) (edge : G.Adj i j) :
      G.Adj (f i) (f j) := by
    simpa only [f, dif_pos hi, dif_pos hj, SimpleGraph.induce_adj] using
      (φ.map_adj (show (G.induce {i | w i ≠ 0}).Adj ⟨i,hi⟩ ⟨j,hj⟩ from edge))
  intro x y eq
  apply Subtype.ext
  apply injective_on_support peak f hom x.property y.property
  have hx : w x.val ≠ 0 := x.property
  have hy : w y.val ≠ 0 := y.property
  simpa only [f, dif_pos hx, dif_pos hy] using congrArg Subtype.val eq

#print axioms support_core
end Erdos23.SupportCore
