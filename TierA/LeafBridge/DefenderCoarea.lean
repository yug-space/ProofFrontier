import LeafBridge

/-! Maximum cuts control sums of absolute differences by threshold cuts. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23.DefenderCoarea

private theorem threshold_count (R x y : ℕ) (hx : x ≤ R) (hy : y ≤ R) :
    (∑ i ∈ range R, if decide (i < x) ≠ decide (i < y) then (1:ℤ) else 0) =
      |(x:ℤ) - y| := by
  classical
  have dir (a b : ℕ) (ab : a ≤ b) (br : b ≤ R) :
      (∑ i ∈ range R, if decide (i < a) ≠ decide (i < b) then (1:ℤ) else 0) = b-a := by
    rw [← sum_filter]
    have eq : (range R).filter (fun i ↦ decide (i < a) ≠ decide (i < b)) = Ico a b := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico, ne_eq, decide_eq_decide]
      omega
    rw [eq]
    simp [ab]
  rcases le_total x y with h|h
  · rw [dir _ _ h hy, abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega), ← dir _ _ h hx]
    apply sum_congr rfl
    intro i _
    by_cases h : decide (i < x) = decide (i < y) <;> simp [h, eq_comm]

noncomputable def edgeSign {V : Type} (G : SimpleGraph V) (c : V → Bool) (u v : V) : ℤ :=
  if G.Adj u v then (if c u = c v then -1 else 1) else 0

/-- Each integer-valued coordinate gives a nonnegative linear inequality for
a maximum cut. Summing coordinates yields the same claim for all L1 embeddings. -/
theorem nonnegative {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (hc : Blowup.loss G c = Blowup.minimum G) (R : ℕ) (x : V → ℕ) (hx : ∀ v, x v ≤ R) :
    0 ≤ ∑ u, ∑ v, edgeSign G c u v * |(x u:ℤ) - x v| := by
  classical
  have step (i : ℕ) : 0 ≤ ∑ u, ∑ v, edgeSign G c u v *
      (if decide (i < x u) ≠ decide (i < x v) then (1:ℤ) else 0) := by
    have h := LeafBridge.switch_nonnegative G c (fun v ↦ decide (i < x v)) hc
    convert h using 1
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases adj : G.Adj u v <;> by_cases d : decide (i < x u) ≠ decide (i < x v) <;>
      simp [edgeSign, adj, d]
  calc 0 ≤ ∑ i ∈ range R, ∑ u, ∑ v, edgeSign G c u v *
        (if decide (i < x u) ≠ decide (i < x v) then (1:ℤ) else 0) :=
      sum_nonneg (fun i _ ↦ step i)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← mul_sum, threshold_count R _ _ (hx u) (hx v)]

#print axioms nonnegative
end Erdos23.DefenderCoarea
