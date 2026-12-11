import IndependentFace
import Mathlib.GroupTheory.GroupAction.Basic

/-! Signed perturbations of uniform weights on vertex-transitive cut templates. -/
open Finset
open scoped Classical
namespace Erdos23.TransitiveWeights
open IndependentFace

variable {V Γ : Type} [Fintype V] [Fintype Γ] [Group Γ] [MulAction Γ V]

omit [Fintype V] [Fintype Γ] in
private theorem smul_form (G : SimpleGraph V) (c : V → Bool)
    (action : ∀ (g : Γ) x y, G.Adj (g • x) (g • y) ↔ G.Adj x y) (g : Γ) (u v : V) :
    kernel G (fun x ↦ c (g • x)) u v = kernel G c (g • u) (g • v) := by
  simp only [kernel, action]

omit [Fintype V] in
private theorem symmetric (G : SimpleGraph V) (c : V → Bool) (u v : V) :
    kernel G c u v = kernel G c v u := by simp [kernel,G.adj_comm,eq_comm]

/-- The sum of incident monochromatic degrees over translated cuts is constant. -/
theorem incident_constant [MulAction.IsPretransitive Γ V] (G : SimpleGraph V) (c : V → Bool)
    (action : ∀ (g : Γ) x y, G.Adj (g • x) (g • y) ↔ G.Adj x y) (i j : V) :
    (∑ g : Γ, ∑ v : V, kernel G (fun x ↦ c (g • x)) i v) =
      ∑ g : Γ, ∑ v : V, kernel G (fun x ↦ c (g • x)) j v := by
  have shift (g : Γ) (u : V) : (∑ v : V, kernel G (fun x ↦ c (g • x)) u v) =
      ∑ v : V, kernel G c (g • u) v := by
    simp_rw [smul_form G c action]
    exact Equiv.sum_comp (MulAction.toPerm g) (kernel G c (g • u))
  simp_rw [shift]
  obtain ⟨h,rfl⟩ := MulAction.exists_smul_eq Γ i j
  simp_rw [← mul_smul]
  exact
    (Equiv.sum_comp (Equiv.mulRight h) (fun g : Γ ↦ ∑ v : V, kernel G c (g • i) v)).symm

private theorem regular_bound (p : V → V → ℝ) (k : ℝ) (w : V → ℝ) (t : ℝ)
    (hk : 0 ≤ k) (row : ∀ u, ∑ v, p u v=k) (col : ∀ v, ∑ u, p u v=k)
    (perturb : (∑ u, ∑ v, p u v*(w u-t)*(w v-t)) ≤ 0) :
    (Fintype.card V:ℝ)*(∑ u, ∑ v, p u v*w u*w v) ≤ k*(∑ u, w u)^2 := by
  have r : (∑ u, ∑ v, p u v*w u) = k*(∑ u, w u) := by simp_rw [← sum_mul, row, ← mul_sum]
  have c : (∑ u, ∑ v, p u v*w v) = k*(∑ u, w u) := by rw [sum_comm]; simp_rw [← sum_mul, col, ← mul_sum]
  have all : (∑ u, ∑ v, p u v) = (Fintype.card V:ℝ)*k := by simp [row]
  have fact : (∑ u, ∑ v, p u v*(w u-t)*(w v-t)) =
      (∑ u, ∑ v, p u v*w u*w v) -
      t*((∑ u, ∑ v, p u v*w u)+(∑ u, ∑ v, p u v*w v)) + t^2*(∑ u, ∑ v, p u v) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  rw [fact, r, c, all] at perturb
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card V) (α := ℝ)) perturb,
    mul_nonneg hk (sq_nonneg ((∑ u, w u) - (Fintype.card V:ℝ)*t))]

/-- Some translate of a base cut preserves its normalized deletion bound under
arbitrary deviations whose products on edges are nonpositive. -/
theorem translated_cut [Nonempty V] [MulAction.IsPretransitive Γ V] (G : SimpleGraph V)
    (c : V → Bool) (action : ∀ (g : Γ) x y, G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w : V → ℝ) (t : ℝ) (opposite : ∀ u v, G.Adj u v → (w u-t)*(w v-t) ≤ 0) :
    ∃ g : Γ, (Fintype.card V:ℝ)^2 * form G (fun x ↦ c (g • x)) w w ≤
      form G c (fun _ ↦ 1) (fun _ ↦ 1) * (∑ u, w u)^2 := by
  classical
  let p (u v : V) := ∑ g : Γ, kernel G (fun x ↦ c (g • x)) u v
  let k := ∑ v, p (Classical.arbitrary V) v
  have row (u : V) : ∑ v, p u v = k := by
    unfold p k
    rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset Γ)) (f := fun v g ↦ kernel G
      (fun x ↦ c (g • x)) (Classical.arbitrary V) v)]
    exact incident_constant G c action _ _
  have col (v : V) : ∑ u, p u v = k := by
    rw [← row v]; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro g _; exact symmetric G _ _ _
  have nonneg (u v : V) : 0 ≤ p u v := by unfold p kernel; apply sum_nonneg; intros; split <;> norm_num
  have hk : 0 ≤ k := sum_nonneg fun v _ ↦ nonneg _ v
  have signed : (∑ u, ∑ v, p u v*(w u-t)*(w v-t)) ≤ 0 := by
    apply sum_nonpos; intro u _
    apply sum_nonpos; intro v _
    by_cases adj : G.Adj u v
    · rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (nonneg _ _) (opposite u v adj)
    · simp [p,kernel,adj]
  have aggregate (q : V → ℝ) : (∑ g : Γ, form G (fun x ↦ c (g • x)) q q) =
      ∑ u, ∑ v, p u v*q u*q v := by
    unfold form p
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    exact sum_comm
  have mass : (Fintype.card V:ℝ)*k = (Fintype.card Γ:ℝ)*form G c (fun _ ↦ 1) (fun _ ↦ 1) := by
    have same (g : Γ) : form G (fun x ↦ c (g • x)) (fun _ ↦ 1) (fun _ ↦ 1) =
        form G c (fun _ ↦ 1) (fun _ ↦ 1) := by
      simp only [form, mul_one, smul_form G c action]
      simp_rw [show ∀ u : V, (∑ v : V, kernel G c (g • u) (g • v)) = ∑ v, kernel G c (g • u) v
        from fun u ↦ Equiv.sum_comp (MulAction.toPerm g) (kernel G c (g • u))]
      exact Equiv.sum_comp (MulAction.toPerm g) (fun u ↦ ∑ v, kernel G c u v)
    have h := aggregate (fun _ ↦ 1)
    simp only [same, mul_one, row, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.symm
  have bound := regular_bound p k w t hk row col signed
  rw [← aggregate] at bound
  by_contra! bad
  have lower := sum_lt_sum_of_nonempty (s := (univ : Finset Γ)) univ_nonempty (fun g _ ↦ bad g)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at lower
  have upper := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (Fintype.card V) (α := ℝ))
  rw [← mul_assoc (Fintype.card V:ℝ) k, mass] at upper
  nlinarith only [lower,upper]

#print axioms translated_cut
end Erdos23.TransitiveWeights
