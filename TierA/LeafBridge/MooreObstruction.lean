import DominatingPair
import PeakDegree
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-! A weighted obstruction with no four-cycle reduces to the cubic Moore parameters. -/
open Finset SimpleGraph Matrix
open scoped Classical
namespace Erdos23.MooreObstruction
open SaturatedPeak
variable {V : Type} [Fintype V]

private theorem square_entry (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (i j : V) : (G.adjMatrix ℕ ^ 2) i j = Fintype.card (G.commonNeighbors i j) := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  exact @Fintype.card_congr _ _ (G.fintypeSetWalkLength i j 2) _
    (G.walkLengthTwoEquivCommonNeighbors i j)

private theorem degree_equal (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (two : ∀ x y : V, x ≠ y → (G.adjMatrix ℕ ^ 2) x y =
      if G.Adj x y then 0 else 1) (u v : V) (missing : ¬G.Adj u v) :
    G.degree u = G.degree v := by
  let A := G.adjMatrix ℕ
  have three (x y : V) (no : ¬G.Adj x y) :
      (A ^ 3) x y + (A^2) x y = G.degree x := by
    change ((G.adjMatrix ℕ)^3) x y + ((G.adjMatrix ℕ)^2) x y = _
    rw [pow_succ' _ 2, G.adjMatrix_mul_apply, show ((G.adjMatrix ℕ)^2) x y =
       ∑ z ∈ G.neighborFinset x, G.adjMatrix ℕ z y by rw [pow_two,G.adjMatrix_mul_apply],
       ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ G.neighborFinset x, 1 := by
        apply sum_congr rfl
        intro z hz
        have ne : z ≠ y := fun eq ↦ no (eq ▸ (G.mem_neighborFinset x z).mp hz)
        rw [two z y ne]
        by_cases e : G.Adj z y <;> simp [adjMatrix_apply,e]
      _ = _ := by simp
  obtain ⟨l,r⟩ := And.intro (three u v missing) (three v u (fun e ↦ missing e.symm))
  rw [← l, ← r]
  congr 1
  · exact ((G.isSymm_adjMatrix (α := ℕ)).pow 3).apply v u
  · exact ((G.isSymm_adjMatrix (α := ℕ)).pow 2).apply v u

private def coeff (k : ZMod 7) : ℕ → ZMod 7 × ZMod 7 × ZMod 7
  | 0 => (1,0,0)
  | n+1 => let (a,b,c) := coeff k n
           ((k-1)*b,a-b,b+k*c)

private theorem powers {X : Type} [Fintype X] [DecidableEq X] (A J : Matrix X X (ZMod 7))
    (k : ZMod 7) (AA : A*A = (k-1) • 1 + (-1 : ZMod 7) • A + J) (JA : J*A = k • J) (d : ℕ) :
    A^d = (coeff k d).1 • 1 + (coeff k d).2.1 • A + (coeff k d).2.2 • J := by
  induction d with
  | zero => simp [coeff]
  | succ d ih =>
    obtain ⟨a,b,c,eq⟩ : ∃ a b c, coeff k d = (a,b,c) := ⟨_,_,_,rfl⟩
    rw [pow_succ,ih,coeff,eq]
    simp only [add_mul,smul_mul_assoc,one_mul,AA,JA,smul_add,smul_smul]
    module

private theorem trace_obstruction (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {n k : ℕ} (srg : G.IsSRGWith n k 0 1) (order : n = k*k+1) (low : 3 ≤ k) (high : k ≤ 6) :
    k = 3 := by
  let A := G.adjMatrix (ZMod 7)
  let J : Matrix V V (ZMod 7) := of (fun _ _ ↦ 1)
  have AA : A*A = ((k:ZMod 7)-1) • 1 + (-1 : ZMod 7) • A + J := by
    change G.adjMatrix (ZMod 7) * _ = _
    rw [← pow_two,srg.matrix_eq]
    ext i j
    by_cases eq : i = j
    · subst j
      simp [A,J, adjMatrix_apply,Matrix.natCast_apply]
    · by_cases e : G.Adj i j <;>
        simp [A,J, adjMatrix_apply,Matrix.natCast_apply,eq,e,compl_adj]
  have JA : J*A = (k : ZMod 7) • J := by
    ext i j
    change (J*G.adjMatrix (ZMod 7)) i j = _
    rw [G.mul_adjMatrix_apply]
    simp [J,srg.regular j]
  have trJ : trace J = (n : ZMod 7) := by simp [J,Matrix.trace,srg.card]
  have trA : trace A = 0 := G.trace_adjMatrix _
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := ZMod.trace_pow_card A
  rw [powers A J (k : ZMod 7) AA JA 7] at h
  simp only [trace_add,trace_smul,trace_one,trJ,trA,srg.card,smul_eq_mul,mul_zero,add_zero,
    zero_pow (by decide : 7 ≠ 0),order,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at h
  have numeric : ∀ j : Fin 7, 3 ≤ j.val →
      (coeff (j.val : ZMod 7) 7).1 * ((j.val:ZMod 7)*(j.val:ZMod 7)+1) +
      (coeff (j.val : ZMod 7) 7).2.2 * ((j.val:ZMod 7)*(j.val:ZMod 7)+1) = 0 →
      j.val = 3 := by decide +kernel
  exact numeric ⟨k,by omega⟩ low h

private theorem sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (total : ∑ i, w i = 1) {k : ℕ} (reg : G.IsRegularOfDegree k) :
    ∑ i, PeakDegree.degree G w i = k := by
  unfold PeakDegree.degree
  rw [sum_comm]
  calc
    _ = ∑ j, (k:ℝ)*w j := by
      apply sum_congr rfl
      intro j _
      rw [← reg j,← G.card_neighborFinset_eq_degree]
      simp only [neighborFinset_eq_filter,G.adj_comm j,← nsmul_eq_mul]
      rw [← Finset.sum_const]
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : G.Adj i j <;> simp [h]
    _ = _ := by rw [← mul_sum,total,mul_one]

/-- In a positive saturated obstruction, absence of two common neighbors for any
distinct pair forces ten vertices and cubic Moore parameters. -/
theorem cubic_or_square {N : ℕ} (H : Witness (2/25) N) :
    letI := H.fintype
    (Fintype.card H.V = 10 ∧ H.graph.IsSRGWith 10 3 0 1) ∨
    ∃ u v : H.V, u ≠ v ∧ 2 ≤ Fintype.card (H.graph.commonNeighbors u v) := by
  classical
  let := H.fintype
  by_cases sq : ∃ u v : H.V, u ≠ v ∧ 2 ≤ Fintype.card (H.graph.commonNeighbors u v)
  · exact Or.inr sq
  push Not at sq
  have adjZero (i j : H.V) (e : H.graph.Adj i j) : Fintype.card (H.graph.commonNeighbors i j) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun z ↦ OMA.R_Erdos23_erdos_23_R2.tri H.triangleFree e z.property.1 z.property.2⟩
  have missingOne (i j : H.V) (ne : i ≠ j) (e : ¬H.graph.Adj i j) :
      Fintype.card (H.graph.commonNeighbors i j) = 1 := by
    obtain ⟨z,iz,jz⟩ := H.common ne e
    have p : 0 < Fintype.card (H.graph.commonNeighbors i j) := Fintype.card_pos_iff.mpr ⟨⟨z,iz,jz⟩⟩
    have := sq i j ne
    omega
  have two (i j : H.V) (ne : i ≠ j) : (H.graph.adjMatrix ℕ ^ 2) i j =
      if H.graph.Adj i j then 0 else 1 := by
    rw [square_entry]
    by_cases e : H.graph.Adj i j <;> simp [e, adjZero,missingOne i j ne]
  have inhab : Nonempty H.V := by
    by_contra! empty
    have one := H.peak.1.1.2
    simp at one
  obtain ⟨v⟩ := inhab
  let k := H.graph.degree v
  have reg : H.graph.IsRegularOfDegree k := by
    intro u
    have none := DominatingPair.no_pair H u v
    unfold DominatingPair.Dominates at none
    push Not at none
    obtain ⟨x,_,_,ux,vx⟩ := none
    exact (degree_equal H.graph two u x ux).trans (degree_equal H.graph two v x vx).symm
  have srg : H.graph.IsSRGWith (Fintype.card H.V) k 0 1 :=
    ⟨rfl,reg,adjZero,fun i j ne e ↦ missingOne i j ne e⟩
  have low : 3 ≤ k := DominatingPair.degree_three H v
  have cardPos : 0 < Fintype.card H.V := Fintype.card_pos_iff.mpr ⟨v⟩
  have param := srg.param_eq H.graph cardPos
  have lt : k < Fintype.card H.V := H.graph.degree_lt_card_verts v
  have order : Fintype.card H.V = k*k+1 := by
    have kk : k ≤ k*k := by nlinarith [Nat.zero_le ((k-1)*(k-1))]
    simp only [Nat.sub_zero,Nat.mul_sub,Nat.mul_one] at param
    omega
  have point (i : H.V) : (4:ℝ)/25 < PeakDegree.degree H.graph H.w i := by
    linarith only [H.above,PeakDegree.degree_lower H.peak i (H.positive i)]
  have weighted := sum_lt_sum_of_nonempty (s := (univ : Finset H.V))
    ⟨v,mem_univ v⟩ (fun i _ ↦ point i)
  rw [sum_degrees H.graph H.w H.peak.1.1.2 reg] at weighted
  simp only [sum_const,card_univ,nsmul_eq_mul,order,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at weighted
  have high : k ≤ 6 := by
    by_contra! far
    have h7 : (7:ℝ) ≤ k := by exact_mod_cast far
    nlinarith only [weighted,mul_nonneg (sub_nonneg.mpr h7) (by linarith : 0 ≤ (k:ℝ))]
  have eq := trace_obstruction H.graph srg order low high
  have ten : Fintype.card H.V = 10 := by rw [order,eq]
  exact Or.inl ⟨ten,ten ▸ eq ▸ srg⟩

#print axioms cubic_or_square
end Erdos23.MooreObstruction
