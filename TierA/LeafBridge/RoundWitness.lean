import WeightedTransfer

/-! An explicit finite order for detecting a strict real-weighted violation. -/
open Finset
open scoped Classical
namespace Erdos23.RoundWitness
open WeightedExtremum IndependentFace IntegralBlowup WeightApproximation
variable {V : Type} [Fintype V]

/-- Removing mass decreases any cut loss by at most the removed ordered-pair mass. -/
theorem continuity_bound (G : SimpleGraph V) (w z : V → ℝ) (nn : ∀ i, 0 ≤ z i)
    (lower : ∀ i, z i ≤ w i) :
    value G w - value G z ≤ (∑ i, w i)^2 - (∑ i, z i)^2 := by
  obtain ⟨c,_,best⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c z z)
  change value G z = _ at best
  rw [best]
  apply (sub_le_sub_right (value_le G w c) _).trans
  unfold form
  simp only [sq,sum_mul,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases edge : G.Adj i j ∧ c i = c j
  · simp only [kernel,if_pos edge,one_mul]
    nlinarith only [mul_comm (w i) (w j),mul_comm (z i) (z j)]
  · simpa [kernel,edge,mul_comm] using
      (sub_nonneg.mpr (mul_le_mul (lower i) (lower j) (nn j) ((nn i).trans (lower i))))

/-- For margin γ in ordered loss and M > 2|V|/γ, use exactly 5 floor(M wᵢ) clones
of vertex i. Their graph has at most 5M vertices, order divisible by five, and violates
the unweighted target strictly on every cut. -/
theorem round_counterexample (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (M : ℕ) (hM : 0 < M)
    (margin : 2*(Fintype.card V : ℝ) < (M:ℝ)*(value G w-2/25)) :
    let k := fun i ↦ ⌊(M:ℝ)*w i⌋₊
    let K := graph G (fun i ↦ 5*k i)
    (∑ i, k i) ≤ M ∧ Fintype.card (Clone (fun i ↦ 5*k i)) = 5*∑ i, k i ∧
    K.CliqueFree 3 ∧ 2*(∑ i, k i)^2 < Blowup.minimum K := by
  intro k K
  have mp : 0 < (M:ℝ) := by exact_mod_cast hM
  let z := fun i ↦ (k i:ℝ)/(M:ℝ)
  have nonneg (i : V) : 0 ≤ z i := by dsimp [z]; positivity
  have below (i : V) : z i ≤ w i :=
    (div_le_iff₀ mp).mpr (by simpa only [mul_comm (w i)] using Nat.floor_le (mul_nonneg mp.le (hw.1 i)))
  have diff (i : V) : w i-z i ≤ 1/(M:ℝ) := by
    have h := Nat.lt_floor_add_one ((M:ℝ)*w i)
    change w i - (k i:ℝ)/M ≤ _
    apply (le_div_iff₀ mp).mpr
    rw [sub_mul,div_mul_cancel₀ _ mp.ne']
    dsimp [k]
    linarith
  let total := ∑ i, z i
  have upper : total ≤ 1 := (sum_le_sum (fun i _ ↦ below i)).trans_eq hw.2
  have lost : 1-total ≤ (Fintype.card V:ℝ) / M := by
    have h := sum_le_sum (s := univ) (fun i _ ↦ diff i)
    simpa [sum_sub_distrib,hw.2,total,div_eq_mul_inv] using h
  have delta := continuity_bound G w z nonneg below
  rw [hw.2] at delta
  change value G w - value G z ≤ 1^2-total^2 at delta
  have gap : 2*((Fintype.card V:ℝ)/M) < value G w-2/25 := by
    rw [mul_div_assoc'] 
    exact (div_lt_iff₀ mp).mpr (by linarith only [margin])
  have high : 2/25 < value G z := by nlinarith only [gap,lost,delta,sq_nonneg (1-total)]
  have total_eq : total*(M:ℝ) = ∑ i, (k i:ℝ) := by
    dsimp [total,z]
    simp [sum_mul,mp.ne']
  have cap : (∑ i, k i) ≤ M := by
    have h := mul_le_mul_of_nonneg_right upper mp.le
    rw [total_eq,one_mul] at h
    exact_mod_cast h
  refine ⟨cap,by simp [Clone,mul_sum],?_,?_⟩
  · intro s hs
    obtain ⟨u,v,x,uv,ux,vx,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact OMA.R_Erdos23_erdos_23_R2.tri tf (a := u.1) (b := v.1) (c := x.1) uv ux vx
  · have scaled : (fun i ↦ ((5*k i:ℕ):ℝ)) = fun i ↦ (5*(M:ℝ))*z i := by
      ext i
      dsimp [z]
      push_cast
      field_simp
    have h := IntegralBlowup.minimum G (fun i ↦ 5*k i)
    change (Blowup.minimum K:ℝ) = _ at h
    rw [scaled,value_scale] at h
    have big : 2*(M:ℝ)^2 < (Blowup.minimum K:ℝ) := by
      nlinarith only [h,mul_lt_mul_of_pos_right high (sq_pos_of_pos mp)]
    have ne : 2*M^2 < Blowup.minimum K := by exact_mod_cast big
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)) ne

#print axioms round_counterexample
end Erdos23.RoundWitness
