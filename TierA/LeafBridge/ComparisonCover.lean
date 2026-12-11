import WeightedCover

/-! Adaptive cut certificates using comparisons between two vertex masses. -/
open Finset
open scoped Classical
namespace Erdos23.ComparisonCover
open WeightedExtremum WeightedNeighborhood CounterRamseyCover
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

/-- At a common neighbour k, q wᵢ ≤ p wⱼ allows a signed adjustment to the
edge scores. Both orientations receive the same adjustment. -/
structure Move (n : ℕ) where
  i : V n
  j : V n
  k : V n
  q : ℕ
  p : ℕ

def mark (i j a b : V n) : ℤ := if i=a ∧ j=b then 1 else 0

def delta (m : Move n) (a b : V n) : ℤ :=
  m.q*(mark a b m.i m.k + mark a b m.k m.i) -
    m.p*(mark a b m.j m.k + mark a b m.k m.j)

def price (ms : List (Move n)) (a b : V n) : ℤ := (ms.map fun m ↦ delta m a b).sum

private theorem atom (w : V n → ℝ) (u v : V n) :
    (∑ a, ∑ b, (mark a b u v : ℝ)*w a*w b) = w u*w v := by
  classical
  simp [mark,ite_and,ite_mul]

private theorem total_price (ms : List (Move n)) (w : V n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (branch : ∀ m ∈ ms, (m.q:ℝ)*w m.i ≤ m.p*w m.j) :
    (∑ a, ∑ b, (price ms a b:ℝ)*w a*w b) ≤ 0 := by
  induction ms with
  | nil => simp [price]
  | cons m ms ih =>
    have step := mul_le_mul_of_nonneg_right (branch m (by simp)) (nn m.k)
    have sub := ih (fun x hx ↦ branch x (by simp [hx]))
    simp only [price,List.map_cons,List.sum_cons,Int.cast_add,add_mul,sum_add_distrib]
    change (∑ a, ∑ b, (delta m a b:ℝ)*w a*w b) + (∑ a, ∑ b, (price ms a b:ℝ)*w a*w b) ≤ 0
    apply add_nonpos _ sub
    have linear (a b : V n) : (delta m a b:ℝ)*w a*w b =
        m.q*((mark a b m.i m.k:ℝ)*w a*w b + (mark a b m.k m.i:ℝ)*w a*w b) -
        m.p*((mark a b m.j m.k:ℝ)*w a*w b + (mark a b m.k m.j:ℝ)*w a*w b) := by
      simp only [delta,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast]; ring
    simp_rw [linear,sum_sub_distrib,← mul_sum,sum_add_distrib,atom]
    nlinarith only [step]

/-- The graph bits and every price coefficient can be verified with integer arithmetic.
The supplied inequalities on the vertex masses justify the price adjustment. -/
theorem checked (G : SimpleGraph (V n)) (edge : V n → V n → Bool)
    (correct : ∀ i j, edge i j = true ↔ G.Adj i j) (w : V n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (cuts : Certificate) (ms : List (Move n)) (positive : 0 < mass cuts)
    (branch : ∀ m ∈ ms, (m.q:ℝ)*w m.i ≤ m.p*w m.j)
    (cert : ∀ i j, (if edge i j then (4:ℤ)*(score i j cuts) else 0) ≤
      (if edge i j then (mass cuts : ℤ) else 0) + 4*price ms i j) :
    4*value G w ≤ density G w := by
  have base := ApproxRamsey.count G (fun i ↦ i.val) w cuts
  have total := total_price ms w nn branch
  have weighted : 4*ApproxRamsey.expected G (fun i ↦ i.val) w cuts ≤
      (mass cuts:ℝ)*density G w + 4*(∑ a, ∑ b, (price ms a b:ℝ)*w a*w b) := by
    unfold ApproxRamsey.expected density deg
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have ineq := cert i j
    by_cases e : G.Adj i j
    · have yes := (correct i j).mpr e
      simp only [yes,ite_true] at ineq
      have real : 4*(score i j cuts:ℝ) ≤ mass cuts + 4*(price ms i j:ℝ) := by exact_mod_cast ineq
      simp [adj,e]
      nlinarith only [mul_le_mul_of_nonneg_right real (mul_nonneg (nn i) (nn j))]
    · have no : edge i j = false := Bool.eq_false_iff.mpr (fun h ↦ e ((correct i j).mp h))
      simp only [no,Bool.false_eq_true,if_false,zero_add] at ineq
      have real : 0 ≤ 4*(price ms i j:ℝ) := by exact_mod_cast ineq
      simp [adj,e]
      nlinarith only [mul_nonneg real (mul_nonneg (nn i) (nn j))]
  by_contra! bad
  have plus : (0:ℝ)<mass cuts := by exact_mod_cast positive
  nlinarith only [base,total,weighted,mul_lt_mul_of_pos_left bad plus]

#print axioms checked
end Erdos23.ComparisonCover
