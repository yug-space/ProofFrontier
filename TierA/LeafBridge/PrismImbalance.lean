import FractionalPrism

/-! The exact cost of allowing unequal shore masses in the five-cut argument. -/
open Finset
namespace Erdos23.PrismImbalance
open IndependentFace WeightedExtremum WeightedNeighborhood FractionalPrism
variable {V : Type} [Fintype V]

theorem scale_shore {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) (z : V → ℝ) (nn : ∀ i, 0 ≤ z i) :
    value G z ≤ (∑ i, z i)^2*b := by
  let m := ∑ i, z i
  have h : 0 ≤ m := sum_nonneg (fun i _ ↦ nn i)
  rcases h.eq_or_lt with zero | pos
  · have allzero : z = 0 := funext fun i ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ nn j).mp zero.symm i (mem_univ i)
    have scale := WeightApproximation.value_scale G z (0 : ℝ)
    simp [allzero] at scale ⊢
    exact scale.le
  · let u := fun i ↦ z i / m
    have unit : u ∈ stdSimplex ℝ V := ⟨fun i ↦ div_nonneg (nn i) pos.le, by
      rw [show (∑ i, u i) = m/m by simp [u,m,sum_div],div_self pos.ne']⟩
    have gap := peak.2.2 _ unit
    have eq : (fun i ↦ m*u i) = z := funext fun i ↦ by dsimp [u]; field_simp
    have scale := WeightApproximation.value_scale G u m
    rw [eq] at scale
    exact scale.le.trans (mul_le_mul_of_nonneg_left gap (sq_nonneg m))

/-- The quadratic imbalance penalty allows any shore mass, including zero. -/
theorem test {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (parts : (fun i ↦ x i + y i) = w) (l r : V → Fin 4) :
    4*b ≤ density G w + 2*defect G x y l r + 4*b*((∑ i, x i)-1/2)^2 := by
  have h := combined G x y l r
  unfold doubled at h
  rw [RealTwins.value_sum G x y hx hy,RealTwins.density_sum,parts,peak.2.1] at h
  have unit := peak.1.1.2
  rw [← parts,sum_add_distrib] at unit
  have total : (∑ i, y i) = 1-∑ i, x i := by linarith
  have a := scale_shore peak x hx
  have c := scale_shore peak y hy
  rw [total] at c
  nlinarith only [a,c,h]

/-- For a strict obstruction the threshold uses the fixed target 2/25 in the penalty. -/
theorem necessary {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w)
    (bad : 2/25 < b) (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (parts : (fun i ↦ x i + y i) = w) (l r : V → Fin 4) :
    8/25 < density G w + 2*defect G x y l r + (8/25)*((∑ i, x i)-1/2)^2 := by
  have bound := test peak x y hx hy parts l r
  have unit := peak.1.1.2
  rw [← parts,sum_add_distrib] at unit
  have a := sum_nonneg (s := univ) (fun i _ ↦ hx i)
  have c := sum_nonneg (s := univ) (fun i _ ↦ hy i)
  have width : (∑ i, x i)-1/2 ≤ 1/2 := by linarith
  have lower : -(1/2 : ℝ) ≤ (∑ i, x i)-1/2 := by linarith
  have positive : 0 < 1-((∑ i, x i)-1/2)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr width) (sub_nonneg.mpr lower)]
  nlinarith only [bound,mul_pos (sub_pos.mpr bad) positive]

/-- A label assignment with sufficiently small combined defect and imbalance at
each minimal obstruction would finish the conjecture. -/
theorem general_of_cover (paper : LeafBridge.PublishedTails)
    (covers : ∀ (N : ℕ) (H : SaturatedPeak.Witness (2/25) N), SaturatedPeak.SmallerSafe H →
      WeightedObstruction.Conditions H → letI := H.fintype
      ∃ (x y : H.V → ℝ) (l r : H.V → Fin 4), (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
        (fun i ↦ x i+y i) = H.w ∧ density H.graph H.w + 2*defect H.graph x y l r +
          (8/25)*((∑ i, x i)-1/2)^2 ≤ 8/25) : Erdos23.Statements.general := by
  apply (WeightedObstruction.general_iff paper).mpr
  rintro ⟨N,H,small,conditions⟩
  let := H.fintype
  obtain ⟨x,y,l,r,hx,hy,parts,bound⟩ := covers N H small conditions
  exact (not_lt_of_ge bound) (necessary H.peak H.above x y hx hy parts l r)

#print axioms general_of_cover
#print axioms test
#print axioms necessary
end Erdos23.PrismImbalance
