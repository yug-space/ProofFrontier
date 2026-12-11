import BinaryWalsh
import BinaryHyperplane
import Blowup

/-! Character cuts on triangle-free Cayley graphs over finite binary vector spaces. -/
open Finset
open Erdos23.BinaryWalsh
namespace Erdos23.BinaryCuts

private theorem remove_two {V : Type} [Fintype V] [DecidableEq V]
    (f : V → ℚ) (u v : V) (h : v ≠ u) :
    (∑ i ∈ (univ.erase u).erase v, f i) = ∑ i, f i - f u - f v := by
  have h₁ := sum_erase_add (s := (univ : Finset V)) f (mem_univ u)
  have h₂ := sum_erase_add (s := univ.erase u) f (mem_erase.mpr ⟨h,mem_univ v⟩)
  linarith

private theorem fibre_coeff {r : ℕ} (s : Finset (Cube r)) (j : Cube r) :
    let A := s.filter (fun x ↦ dot j x = 0)
    let B := s.filter (fun x ↦ ¬ dot j x = 0)
    (∀ k, coeff s k = coeff A k + coeff B k) ∧
    (∀ k, coeff s (k+j) = coeff A k - coeff B k) := by
  classical
  dsimp only
  constructor
  · intro k
    unfold coeff
    rw [sum_filter_add_sum_filter_not]
  · intro k
    have add (x : Cube r) : sign (k+j) x = sign k x * sign j x := by
      rw [sign_comm, sign_add, sign_comm x k, sign_comm x j]
    unfold coeff
    simp_rw [add]
    simp only [sum_filter]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : dot j x = 0 <;> simp [sign, h]

/-- Some linear functional vanishes on at most 5/64 of the ambient
space's size in generators of every sum-free binary connection set. -/
theorem sparse_kernel {r : ℕ} (s : Finset (Cube r))
    (free : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ≠ 0) :
    ∃ j : Cube r, 64*(s.filter (fun x ↦ dot j x = 0)).card ≤ 5*Fintype.card (Cube r) := by
  classical
  have nozero : 0 ∉ s := fun h ↦ (free 0 h 0 h 0 h) (by simp)
  have sumZero : ∑ k : Cube r, coeff s k = 0 := by
    unfold coeff
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    have h : x ≠ 0 := by rintro rfl; exact nozero hx
    rw [orthogonal, if_neg h]
  obtain ⟨j,_,hj⟩ := univ.exists_min_image (coeff s) univ_nonempty
  have hmin (k : Cube r) : coeff s j ≤ coeff s k := hj k (mem_univ _)
  have hneg : coeff s j ≤ 0 := by
    by_contra! pos
    have := sum_pos (s := (univ : Finset (Cube r))) (fun k _ ↦ pos.trans_le (hmin k)) univ_nonempty
    linarith
  have Mpos : 0 < Fintype.card (Cube r) := Fintype.card_pos
  by_cases jz : j = 0
  · rw [jz, coeff_zero] at hneg
    have hs : s.card = 0 := by exact_mod_cast (le_antisymm hneg (Nat.cast_nonneg _) : (s.card:ℚ)=0)
    simp [card_eq_zero.mp hs]
  let A := s.filter (fun x ↦ dot j x = 0)
  let B := s.filter (fun x ↦ ¬dot j x = 0)
  let n : ℚ := Fintype.card (Cube r)
  let a : ℚ := A.card
  let b : ℚ := B.card
  let K := (univ.erase (0 : Cube r)).erase j
  have np : 0 < n := by dsimp [n]; exact_mod_cast Mpos
  obtain ⟨sumc,diff⟩ := fibre_coeff s j
  have vj : coeff s j = a-b := by simpa [a,b,A,B] using diff 0
  have aj : coeff A j = a := by
    unfold coeff
    apply Eq.trans (sum_congr rfl (g := fun _ ↦ (1:ℚ)) fun x hx ↦ by
      simp [sign, (mem_filter.mp hx).2])
    simp [a]
  have bj : coeff B j = -b := by
    unfold coeff
    apply Eq.trans (sum_congr rfl (g := fun _ ↦ (-1:ℚ)) fun x hx ↦ by
      simp [sign, (mem_filter.mp hx).2])
    simp [b]
  have ab : a ≤ b := by linarith
  have ext (k : Cube r) : |coeff B k| ≤ b-a+coeff A k := by
    have h₁ := hmin k
    have h₂ := hmin (k+j)
    rw [vj, sumc] at h₁
    rw [vj, diff] at h₂
    apply abs_le.mpr
    constructor <;> dsimp only [A,B] at * <;> linarith
  have ea : ∑ i ∈ K, (coeff A i)^2 = n*a - 2*a^2 := by
    rw [remove_two _ _ _ jz, parseval, coeff_zero, aj]; change n*a-a^2-a^2=_; ring
  have eb : ∑ i ∈ K, (coeff B i)^2 = n*b - 2*b^2 := by
    rw [remove_two _ _ _ jz, parseval, coeff_zero, bj]; change n*b-b^2-(-b)^2=_; ring
  have tri : ∑ i ∈ K, coeff A i*(coeff B i)^2 = -(2*a*b^2) := by
    have h := triple_zero A B B (fun x hx y hy z hz ↦
      free x (filter_subset _ _ hx) y (filter_subset _ _ hy) z (filter_subset _ _ hz))
    simp_rw [mul_assoc, ← sq] at h
    rw [remove_two _ _ _ jz, h, coeff_zero, coeff_zero, aj, bj]
    change 0-a*b^2-a*(-b)^2=_; ring
  have ht := sum_le_sum (s := K) (fun i _ ↦ Erdos23.BinaryHyperplane.signed_pair
    (b-a) (coeff A i) (coeff B i) (sub_nonneg.mpr ab) (ext i))
  simp only [sum_neg_distrib, mul_assoc, ← mul_sum, sum_add_distrib, tri, ea, eb] at ht
  refine ⟨j, ?_⟩
  change 64*A.card ≤ 5*Fintype.card (Cube r)
  by_contra! bad
  have bad' : 5*n < 64*a := by dsimp [n,a]; exact_mod_cast bad
  have ca : (5/32:ℚ) < 2*a/n := by apply (lt_div_iff₀ np).mpr; linarith
  have cb : 2*a/n ≤ 2*b/n := by apply div_le_div_of_nonneg_right _ np.le; linarith
  have hh := Erdos23.BinaryHyperplane.scalar_sharp _ _ ca cb
  field_simp [ne_of_gt np] at hh
  nlinarith only [hh,ht]

private theorem self_add {r : ℕ} (u : Cube r) : u+u = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (u i)

/-- Convert triangle-freeness of the Cayley graph into the three-generator condition. -/
theorem sumfree_of_graph {r : ℕ} (G : SimpleGraph (Cube r)) (s : Finset (Cube r))
    (cayley : ∀ u v, G.Adj u v ↔ u+v ∈ s) (tf : G.CliqueFree 3) :
    ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ≠ 0 := by
  intro x hx y hy z hz h
  have zxy : x+y = z := by
    have := congrArg (fun t ↦ t+z) h
    simpa [add_assoc, self_add] using this
  have adj₁ : G.Adj 0 x := (cayley _ _).mpr (by simpa using hx)
  have adj₂ : G.Adj 0 z := (cayley _ _).mpr (by simpa using hz)
  have adj₃ : G.Adj x z := (cayley _ _).mpr (by simpa [← zxy, ← add_assoc, self_add] using hy)
  exact OMA.R_Erdos23_erdos_23_R2.tri tf adj₁ adj₂ adj₃

/-- The characteristic cut loses one ordered edge per vertex and per kernel generator. -/
theorem linear_cut_loss {r : ℕ} (G : SimpleGraph (Cube r)) (s : Finset (Cube r))
    (cayley : ∀ u v, G.Adj u v ↔ u+v ∈ s) (j : Cube r) :
    Blowup.loss G (fun x ↦ decide (dot j x = 0)) =
      Fintype.card (Cube r) * (s.filter (fun x ↦ dot j x = 0)).card := by
  classical
  have color (u v : Cube r) :
      (decide (dot j u = 0) = decide (dot j v = 0)) ↔ dot j (u+v) = 0 := by
    have h : dot j (u+v) = dot j u + dot j v := by simp [dot, mul_add, sum_add_distrib]
    rw [h]
    exact (show ∀ a b : ZMod 2, (decide (a=0)=decide (b=0)) ↔ a+b=0 by decide +kernel) _ _
  let f (x : Cube r) : ℕ := if x ∈ s ∧ dot j x = 0 then 1 else 0
  have inner (u : Cube r) : (∑ v : Cube r, f (u+v)) = (s.filter (fun x ↦ dot j x=0)).card := by
    rw [show (∑ v : Cube r, f (u+v)) = ∑ v, f v from Equiv.sum_comp (Equiv.addLeft u) f]
    simp [f]
    congr 1
    ext v
    simp
  simp only [Blowup.loss, cayley, color]
  change (∑ u : Cube r, ∑ v : Cube r, f (u+v)) = _
  simp [inner]

/-- Unconditional ordered bipartization bound, equivalent to 5/128 in unordered edges. -/
theorem cubelike_bound {r : ℕ} (G : SimpleGraph (Cube r)) (s : Finset (Cube r))
    (cayley : ∀ u v, G.Adj u v ↔ u+v ∈ s) (tf : G.CliqueFree 3) :
    64*Blowup.minimum G ≤ 5*(Fintype.card (Cube r))^2 := by
  obtain ⟨j,h⟩ := sparse_kernel s (sumfree_of_graph G s cayley tf)
  have hmin := Blowup.minimum_le G (fun x ↦ decide (dot j x=0))
  rw [linear_cut_loss G s cayley] at hmin
  calc
    _ ≤ 64*(Fintype.card (Cube r)*(s.filter (fun x ↦ dot j x=0)).card) :=
      Nat.mul_le_mul_left _ hmin
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (Fintype.card (Cube r)) h]

#print axioms sparse_kernel
#print axioms cubelike_bound
end Erdos23.BinaryCuts
