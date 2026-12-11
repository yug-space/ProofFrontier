import WeightedNeighborhood
import Mathlib.Analysis.SpecificLimits.Basic

/-! Lifting homogeneous closed statements from integer multiplicities to real masses. -/
open Finset Filter Topology
open scoped Classical
namespace Erdos23.WeightApproximation
open IndependentFace WeightedExtremum WeightedNeighborhood
variable {V : Type} [Fintype V]

theorem form_scale (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (s : ℝ) :
    form G c (fun i ↦ s*w i) (fun i ↦ s*w i) = s^2 * form G c w w := by
  unfold form
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

theorem value_scale (G : SimpleGraph V) (w : V → ℝ) (s : ℝ) :
    value G (fun i ↦ s*w i) = s^2 * value G w := by
  have hit (y : V → ℝ) : ∃ c, value G y = form G c y y := by
    obtain ⟨c,_,e⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
      (fun c ↦ form G c y y)
    exact ⟨c,e⟩
  obtain ⟨a,ha⟩ := hit w
  obtain ⟨b,hb⟩ := hit (fun i ↦ s*w i)
  apply le_antisymm
  · rw [ha,← form_scale]
    exact value_le _ _ _
  · rw [hb,form_scale]
    exact mul_le_mul_of_nonneg_left (value_le _ _ _) (sq_nonneg s)

theorem density_eq (G : SimpleGraph V) (w : V → ℝ) :
    density G w = form G (fun _ ↦ false) w w := by
  unfold density deg adj form kernel
  simp only [and_true,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

@[fun_prop] theorem value_continuous (G : SimpleGraph V) : Continuous (value G) := by
  apply Continuous.finset_inf'_apply
  intro c _
  unfold form
  fun_prop

@[fun_prop] theorem density_continuous (G : SimpleGraph V) : Continuous (density G) := by
  unfold density deg
  fun_prop

omit [Fintype V] in
/-- Each mesh point has vertex multiplicities divisible by five. A closed cone containing
all such points contains every nonnegative weight vector, including the boundary faces. -/
theorem of_integral (P : Set (V → ℝ)) (closed : IsClosed P)
    (scale : ∀ x ∈ P, ∀ s : ℝ, 0 ≤ s → (fun i ↦ s*x i) ∈ P)
    (integers : ∀ k : V → ℕ, (fun i ↦ (5:ℝ)*(k i:ℝ)) ∈ P)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : w ∈ P := by
  let approx (n : ℕ) (i : V) := (⌊w i*(n:ℝ)⌋₊ : ℝ) / (n:ℝ)
  have tend : Tendsto approx atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_nat_floor_mul_div_atTop (nn i)).comp tendsto_natCast_atTop_atTop
  apply closed.mem_of_tendsto tend
  apply Eventually.of_forall
  intro n
  let k (i : V) := ⌊w i*(n:ℝ)⌋₊
  have e : approx n = fun i ↦ ((1:ℝ)/(5*n))*((5:ℝ)*k i) := by
    funext i
    simp [approx,k,div_eq_mul_inv,mul_comm,mul_left_comm]
  rw [e]
  exact scale _ (integers k) _ (by positivity)

/-- An ordinary bipartite deletion certificate bounds the ordered cut minimum. -/
theorem of_subgraph (G H : SimpleGraph V) (bip : H.IsBipartite) (n : ℕ)
    (bound : (G.edgeFinset \ H.edgeFinset).card ≤ n^2) : Blowup.minimum G ≤ 2*n^2 := by
  classical
  obtain ⟨col⟩ := bip
  let c (i : V) := decide (col i = 0)
  have inject : ∀ x y : Fin 2, decide (x = 0) = decide (y = 0) → x = y := by decide
  have sub : G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, c x=c y) ⊆
      G.edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨ge,same⟩ := mem_filter.mp he
    refine mem_sdiff.mpr ⟨ge,?_⟩
    induction e using Sym2.ind with
    | h u v =>
      intro existsEdge
      have edge : H.Adj u v := by simpa using existsEdge
      exact col.valid edge (inject _ _ (same u (by simp) v (by simp)))
  apply (Blowup.minimum_le G c).trans
  rw [Blowup.twice_edges]
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans bound)

#print axioms of_integral
#print axioms of_subgraph
end Erdos23.WeightApproximation
