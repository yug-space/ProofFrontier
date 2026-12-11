import WeightedTransfer

/-! Independent-set distributions produce cut covers at arbitrary graph order. -/
open Finset
open scoped Classical
namespace Erdos23.IndependentCover
open IndependentFace WeightedExtremum WeightedNeighborhood WeightedTransfer

/-- For a distribution of independent sets, an edge crosses the cut at exactly
one endpoint whenever either endpoint is covered. -/
theorem bound {V T : Type} [Fintype V] [Fintype T] (paper : LeafBridge.PublishedTails)
    (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (I : T → Finset V) (ind : ∀ t i, i ∈ I t → ∀ j, j ∈ I t → ¬ G.Adj i j)
    (μ : T → ℝ) (pos : ∀ t, 0 ≤ μ t) (mass : ∑ t, μ t = 1)
    (covered : ∀ i, (2397:ℝ)/6394 ≤ ∑ t, if i ∈ I t then μ t else 0) : Bounded G w := by
  classical
  let c (t : T) (i : V) := decide (i ∈ I t)
  have edge (i j : V) : ∑ t, μ t*kernel G (c t) i j ≤ (800/3197)*adj G i j := by
    by_cases e : G.Adj i j
    · have cell (t : T) : μ t*kernel G (c t) i j = μ t -
          (if i ∈ I t then μ t else 0) - (if j ∈ I t then μ t else 0) := by
        by_cases a : i ∈ I t <;> by_cases b : j ∈ I t
        · exact ((ind t i a j b) e).elim
        all_goals simp [kernel,c,e,a,b]
      simp_rw [cell,sum_sub_distrib,mass]
      simp only [adj,if_pos e,mul_one]
      linarith only [covered i,covered j]
    · simp [kernel,adj,e]
  have averaged := sum_le_sum (s := univ) (fun t _ ↦ mul_le_mul_of_nonneg_left
    (value_le G w (c t)) (pos t))
  rw [← sum_mul, mass, one_mul] at averaged
  have rate : value G w ≤ (800/3197)*density G w := by
    apply averaged.trans
    unfold form density deg
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right (edge i j) (mul_nonneg (nn i) (nn j))
    calc
      _ = (∑ t, μ t*kernel G (c t) i j)*(w i*w j) := by
        rw [sum_mul]
        apply sum_congr rfl
        intros
        ring
      _ ≤ _ := h.trans_eq (by ring)
  rcases closed_band paper G tf w nn with done | ⟨_,upper⟩
  · exact done
  unfold Bounded
  linarith

#print axioms bound
end Erdos23.IndependentCover
