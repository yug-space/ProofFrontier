import PeakDegree
import DefenderClebsch

/-! A cut at a random neighbourhood and a complementary fractional cover criterion. -/
open Finset
open scoped Classical
namespace Erdos23.WeightedNeighborhood
open WeightedExtremum IndependentFace
variable {V : Type} [Fintype V]

noncomputable def adj (G : SimpleGraph V) (i j : V) : ℝ := if G.Adj i j then 1 else 0

noncomputable def deg (G : SimpleGraph V) (w : V → ℝ) (i : V) := ∑ j, adj G i j * w j

noncomputable def density (G : SimpleGraph V) (w : V → ℝ) := ∑ i, w i * deg G w i

omit [Fintype V] in
private theorem sym (G : SimpleGraph V) (i j : V) : adj G i j = adj G j i := by
  simp [adj,G.adj_comm i j]

theorem rooted (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (r : V) :
    form G (fun i ↦ decide (G.Adj r i)) w w =
      density G w - 2*∑ i, adj G r i * w i * deg G w i := by
  let a := adj G
  have cell (i j : V) : kernel G (fun k ↦ decide (G.Adj r k)) i j =
      a i j - a r i*a i j - a r j*a i j := by
    have nt := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf r i j
    by_cases e : G.Adj i j <;> by_cases x : G.Adj r i <;> by_cases y : G.Adj r j <;>
      simp_all [a,adj,kernel]
  let h (i j : V) := adj G r i*w i*(adj G i j*w j)
  have row (i : V) : ∑ j, h i j = adj G r i*w i*deg G w i := by simp [h,deg,mul_sum]
  have rows : (∑ i, ∑ j, h i j) = ∑ i, adj G r i*w i*deg G w i := by simp_rw [row]
  have rev : (∑ i, ∑ j, h j i) = ∑ i, adj G r i*w i*deg G w i := sum_comm.trans rows
  calc
    _ = (∑ i, ∑ j, w i*(adj G i j*w j)) - (∑ i, ∑ j, h i j) - (∑ i, ∑ j, h j i) := by
      unfold form
      simp only [← sum_sub_distrib,cell]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp [a,h]
      rw [sym G j i]
      ring
    _ = _ := by
      rw [rows,rev]
      have e : (∑ i, ∑ j, w i * (adj G i j * w j)) = density G w := by
        simp [density,deg,mul_sum]
      rw [e]
      ring

/-- The exact random-root bound retains the second moment of the weighted degrees. -/
theorem second_moment (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) :
    value G w ≤ density G w - 2 * ∑ i, w i*(deg G w i)^2 := by
  have bound (r : V) := mul_le_mul_of_nonneg_left
    ((value_le G w _).trans_eq (rooted G tf w r)) (hw.1 r)
  have h := sum_le_sum (s := univ) (fun r _ ↦ bound r)
  have moment : (∑ r, w r * (∑ i, adj G r i*w i*deg G w i)) = ∑ i, w i*(deg G w i)^2 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    calc
      _ = (∑ r, adj G i r*w r) * (w i*deg G w i) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro r _
        rw [sym G i r]
        ring
      _ = _ := by change deg G w i * _ = _; ring
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul] at h
  have twice : (∑ r, w r * (2 * ∑ i, adj G r i*w i*deg G w i)) =
      2 * ∑ r, w r * (∑ i, adj G r i*w i*deg G w i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rwa [twice,moment] at h

/-- If a cut loses at most one fifth of the weighted edge mass, the conjectured
absolute bound follows at every density by combining that cut with a neighbourhood cut. -/
theorem one_fifth (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (cover : 5*value G w ≤ density G w) : value G w ≤ 2/25 := by
  let d := density G w
  have var := sum_nonneg (s := (univ : Finset V))
    (fun i _ ↦ mul_nonneg (hw.1 i) (sq_nonneg (deg G w i-d)))
  have spread : (∑ i, w i*(deg G w i-d)^2) =
      (∑ i, w i*(deg G w i)^2) - d^2 := by
    calc
      _ = (∑ i, w i*(deg G w i)^2) - (∑ i, w i*deg G w i)*(2*d) + (∑ i, w i)*d^2 := by
        simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
        apply sum_congr rfl
        intros
        ring
      _ = _ := by change _ - d*(2*d) + _ = _; rw [hw.2]; ring
  rw [spread] at var
  have h := second_moment G tf w hw
  change 5*value G w ≤ d at cover
  change value G w ≤ d - _ at h
  by_cases low : d ≤ 2/5
  · linarith
  · have e : 0 ≤ (d-2/5)*(d-1/10) := mul_nonneg (by linarith) (by linarith)
    nlinarith

#print axioms rooted
#print axioms second_moment
#print axioms one_fifth
end Erdos23.WeightedNeighborhood
