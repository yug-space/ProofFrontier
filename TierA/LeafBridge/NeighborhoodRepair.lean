import WeightedNeighborhood

/-! Recoloring an independent set outside a root's neighborhood. -/
open Finset
open scoped Classical
namespace Erdos23.NeighborhoodRepair
open WeightedNeighborhood IndependentFace WeightedExtremum
variable {V : Type} [Fintype V]

noncomputable def common (G : SimpleGraph V) (w : V → ℝ) (r i : V) :=
  ∑ j, adj G r j * (adj G i j * w j)

/-- The shore consists of the full root neighborhood and the selected independent set. -/
noncomputable def shore (G : SimpleGraph V) (r : V) (S : Finset V) (i : V) : Bool :=
  decide (G.Adj r i ∨ i ∈ S)

/-- Exact loss of the repaired root cut. Each added vertex has gain equal to its
weighted degree less twice its weighted common neighborhood with the root. -/
theorem exact_loss (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (r : V) (S : Finset V)
    (outside : ∀ i ∈ S, ¬G.Adj r i) (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) :
    form G (shore G r S) w w = density G w - 2*(∑ i, adj G r i * w i * deg G w i)
      - 2*∑ i ∈ S, w i*(deg G w i - 2*common G w r i) := by
  classical
  let old := fun i ↦ decide (G.Adj r i)
  let g := fun i j ↦ if i ∈ S then w i * ((1-2*adj G r j)*(adj G i j*w j)) else 0
  have cell (i j : V) : kernel G old i j*w i*w j - kernel G (shore G r S) i j*w i*w j =
      g i j + g j i := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have no := indep i hi j hj
      simp [g,kernel,hi,hj,adj,no,show ¬G.Adj j i from fun h ↦ no h.symm]
    · have no := outside i hi
      by_cases e : G.Adj i j <;> by_cases y : G.Adj r j <;>
        (simp [g,kernel,hi,hj,adj,no,e,y,old,shore]; try ring)
    · have no := outside j hj
      by_cases e : G.Adj j i <;> by_cases x : G.Adj r i <;>
        simp [g,kernel,hi,hj,adj,no,e,x,old,shore,G.adj_comm i j] <;> ring
    · simp [g,kernel,hi,hj,shore,old]
  have row (i : V) : ∑ j, g i j =
      if i ∈ S then w i*(deg G w i-2*common G w r i) else 0 := by
    by_cases h : i ∈ S
    · simp only [g,h,if_true,deg,common,mul_sum,←sum_sub_distrib,mul_sub]
      apply sum_congr rfl
      intro j _
      ring
    · simp [g,h]
  have rows : (∑ i, ∑ j, g i j) = ∑ i ∈ S, w i*(deg G w i-2*common G w r i) := by
    simp [row,sum_ite_mem]
  have rev : (∑ i, ∑ j, g j i) = _ := sum_comm.trans rows
  have eq : form G old w w - form G (shore G r S) w w = 2*∑ i ∈ S, w i*(deg G w i-2*common G w r i) := by
    unfold form
    simp only [←sum_sub_distrib,cell,sum_add_distrib]
    linarith only [rows,rev]
  have rooted := WeightedNeighborhood.rooted G tf w r
  change form G old w w = _ at rooted
  linarith only [eq,rooted]

/-- Credit available at a vertex eligible to join the first shore. -/
noncomputable def credit (G : SimpleGraph V) (w : V → ℝ) (r i : V) :=
  if ¬G.Adj r i ∧ 0 < deg G w i - 2*common G w r i then
    w i*(deg G w i - 2*common G w r i) else 0

/-- Use any distribution on a second root. Its neighborhood supplies a compatible
set of profitable moves. The choice of distribution may depend on the first root. -/
theorem sampled_repair (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (r : V)
    (p : V → ℝ) (hp : p ∈ stdSimplex ℝ V) :
    value G w ≤ density G w - 2*(∑ i, adj G r i*w i*deg G w i)
      - 2*∑ i, deg G p i * credit G w r i := by
  classical
  let base := density G w - 2*(∑ i, adj G r i*w i*deg G w i)
  have one (t : V) : value G w ≤ base - 2*∑ i, adj G t i * credit G w r i := by
    let S := univ.filter fun i ↦ G.Adj t i ∧ ¬G.Adj r i ∧ 0 < deg G w i - 2*common G w r i
    have mem (i : V) : i ∈ S ↔ G.Adj t i ∧ ¬G.Adj r i ∧ 0 < deg G w i - 2*common G w r i := by simp [S]
    have eq := exact_loss G tf w r S (fun i hi ↦ ((mem i).mp hi).2.1)
      (fun i hi j hj ↦ fun e ↦ @OMA.R_Erdos23_erdos_23_R2.tri _ G tf t i j
        ((mem i).mp hi).1 ((mem j).mp hj).1 e)
    have total : (∑ i ∈ S, w i*(deg G w i-2*common G w r i)) = ∑ i, adj G t i * credit G w r i := by
      rw [show S = univ.filter _ from rfl,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases e : G.Adj t i <;> by_cases h : ¬G.Adj r i ∧ 0 < deg G w i - 2*common G w r i <;>
        simp [credit,adj,e,h]
    rw [total] at eq
    exact (value_le G w _).trans_eq eq
  have avg := sum_le_sum (s := univ) fun t _ ↦ mul_le_mul_of_nonneg_left (one t) (hp.1 t)
  have score : (∑ t, p t*(2*∑ i, adj G t i * credit G w r i)) =
      2*∑ i, deg G p i * credit G w r i := by
    simp only [mul_sum,deg,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro t _
    simp only [adj,G.adj_comm t i]
    ring
  simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.2,one_mul,score] at avg
  exact avg

#print axioms sampled_repair
#print axioms exact_loss
end Erdos23.NeighborhoodRepair
