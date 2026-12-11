import CounterRamseyCover
import WeightApproximation

/-! Quantitative weighted distance of a violation from the two Ramsey templates. -/
open Finset
open scoped Classical
namespace Erdos23.ApproxRamsey
open IndependentFace WeightedExtremum WeightedNeighborhood CounterRamseyCover
variable {V : Type} [Fintype V]

/-- Signed difference of the ordered weighted edge masses. Under containment it
is the total ordered weight of omitted edges. -/
noncomputable def omitted (G J : SimpleGraph V) (w : V → ℝ) : ℝ := density G w - density J w

theorem omitted_eq {G J : SimpleGraph V} (sub : J ≤ G) (w : V → ℝ) :
    omitted G J w = ∑ i, ∑ j, if G.Adj i j ∧ ¬J.Adj i j then w i*w j else 0 := by
  unfold omitted density deg adj
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : J.Adj i j
  · simp [e, sub e]
  · by_cases g : G.Adj i j <;> simp [e,g]

theorem subgraph_loss {G J : SimpleGraph V} (sub : J ≤ G) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) : value G w ≤ value J w + omitted G J w := by
  obtain ⟨c,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form J c w w)
  change value J w = form J c w w at hit
  apply (value_le G w c).trans
  rw [hit, omitted_eq sub]
  unfold form
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases e : J.Adj i j
  · simp [kernel, e, sub e]
  · by_cases g : G.Adj i j <;> by_cases same : c i = c j <;>
      simp [kernel,e,g,same,mul_nonneg (nn i) (nn j)]

noncomputable def expected (G : SimpleGraph V) (f : V → ℕ) (w : V → ℝ)
    (cuts : Certificate) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then (score (f i) (f j) cuts : ℝ)*w i*w j else 0

theorem count (G : SimpleGraph V) (f : V → ℕ) (w : V → ℝ) (cuts : Certificate) :
    (mass cuts : ℝ) * value G w ≤ expected G f w cuts := by
  induction cuts with
  | nil => simp [mass, expected, score]
  | cons pair rest ih =>
    obtain ⟨c,k⟩ := pair
    have cost := mul_le_mul_of_nonneg_left
      (value_le G w (fun i ↦ c.testBit (f i))) (Nat.cast_nonneg (α := ℝ) k)
    simp only [mass, Nat.cast_add, add_mul]
    apply (add_le_add cost ih).trans_eq
    unfold expected form
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : G.Adj i j <;> by_cases eq : c.testBit (f i) = c.testBit (f j) <;>
      simp [kernel,score,e,eq]
    all_goals ring

theorem cover (G : SimpleGraph V) (f : V → ℕ) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (cuts : Certificate) (k : ℕ)
    (bound : ∀ i j, G.Adj i j → score (f i) (f j) cuts ≤ k) :
    (mass cuts : ℝ)*value G w ≤ k*density G w := by
  apply (count G f w cuts).trans
  unfold expected density deg adj
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases e : G.Adj i j
  · have h : (score (f i) (f j) cuts : ℝ) ≤ k := by exact_mod_cast bound i j e
    simpa [e,mul_assoc] using mul_le_mul_of_nonneg_right h (mul_nonneg (nn i) (nn j))
  · simp [e]

private theorem first : ∀ i j : Fin 17, (firstRows[i.val]!).testBit j.val = true →
    score i.val j.val firstCuts ≤ 20 := by decide +kernel
private theorem second : ∀ i j : Fin 17, (secondRows[i.val]!).testBit j.val = true →
    score i.val j.val secondCuts ≤ 24 := by decide +kernel

theorem weighted_first (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (f : V → Fin 17) (mapping : maps G false f) : 41*value G w ≤ 10*density G w := by
  have h := cover G (fun i ↦ (f i).val) w nn firstCuts 20
    (fun i j e ↦ first _ _ (mapping i j e))
  rw [show mass firstCuts = 82 by decide +kernel] at h
  norm_num at h
  linarith

theorem weighted_second (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (f : V → Fin 17) (mapping : maps G true f) : 49*value G w ≤ 12*density G w := by
  have h := cover G (fun i ↦ (f i).val) w nn secondCuts 24
    (fun i j e ↦ second _ _ (mapping i j e))
  rw [show mass secondCuts = 98 by decide +kernel] at h
  norm_num at h
  linarith

theorem lacks_first {G J : SimpleGraph V} (sub : J ≤ G) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (bad : 2/25 < value G w) (band : density G w ≤ 3197/10000)
    (f : V → Fin 17) (mapping : maps J false f) : 83/31000 < omitted G J w := by
  have loss := subgraph_loss sub w nn
  have coverJ := weighted_first J w nn f mapping
  unfold omitted at *
  linarith

/-- Every approximately Ramsey-mappable spanning subgraph of a violation must
omit this much ordered weighted edge mass. Density and violation are normalized. -/
theorem lacks_ramsey {G J : SimpleGraph V} (sub : J ≤ G) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (bad : 2/25 < value G w) (band : density G w ≤ 3197/10000)
    (t : Bool) (f : V → Fin 17) (mapping : maps J t f) : 209/92500 < omitted G J w := by
  cases t
  · linarith [lacks_first sub w nn bad band f mapping]
  · have loss := subgraph_loss sub w nn
    have coverJ := weighted_second J w nn f mapping
    unfold omitted at *
    linarith

/-- Peak formulation for subsequent witness reductions. -/
theorem peak_lacks_ramsey {G J : SimpleGraph V} {b : ℝ} {w : V → ℝ}
    (pk : OptimalPeak G b w) (bad : 2/25 < b) (band : density G w ≤ 3197/10000)
    (sub : J ≤ G) (t : Bool) (f : V → Fin 17) (mapping : maps J t f) :
    209/92500 < omitted G J w :=
  lacks_ramsey sub w pk.1.1.1 (bad.trans_eq pk.2.1.symm) band t f mapping

/-- A regular triangle-free target with neighborhood proportion greater than 5/17
cannot receive a map from a 17-vertex graph with independence number at most five.
The same statement allows a non-uniform target weight distribution. -/
theorem no_dense_target {T : Type} [Fintype T] (G : SimpleGraph V) (H : SimpleGraph T)
    (order : Fintype.card V = 17)
    (alpha : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) → S.card ≤ 5)
    (tf : H.CliqueFree 3) (w : T → ℝ) (hw : w ∈ stdSimplex ℝ T)
    (dense : ∀ t, 5/17 < deg H w t) : IsEmpty (G →g H) := by
  classical
  constructor
  intro f
  have nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let := nonempty
  have large := sum_lt_sum_of_nonempty (s := (univ : Finset V)) univ_nonempty
    (fun u _ ↦ dense (f u))
  have localBound (t : T) : (∑ u : V, adj H (f u) t) ≤ 5 := by
    let S := (univ : Finset V).filter (fun u ↦ H.Adj (f u) t)
    have n := alpha S (by
      intro u hu v hv uv
      have ut : H.Adj (f u) t := (mem_filter.mp hu).2
      have vt : H.Adj (f v) t := (mem_filter.mp hv).2
      exact OMA.R_Erdos23_erdos_23_R2.tri tf ut.symm vt.symm (f.map_adj uv))
    have cast : (S.card : ℝ) ≤ 5 := by exact_mod_cast n
    simpa [S,adj,Finset.sum_boole] using cast
  have small : (∑ u : V, deg H w (f u)) ≤ 5 := by
    unfold deg
    rw [sum_comm]
    calc
      _ = ∑ t, (∑ u : V, adj H (f u) t)*w t := by simp [sum_mul]
      _ ≤ ∑ t, 5*w t := sum_le_sum (fun t _ ↦ mul_le_mul_of_nonneg_right (localBound t) (hw.1 t))
      _ = 5 := by rw [← mul_sum,hw.2,mul_one]
  simp only [sum_const, card_univ, order, nsmul_eq_mul] at large
  linarith

#print axioms no_dense_target

#print axioms weighted_first
#print axioms weighted_second
#print axioms lacks_ramsey
end Erdos23.ApproxRamsey
