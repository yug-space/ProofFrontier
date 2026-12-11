import BinaryCuts
import LeafBridge

open Finset Erdos23.BinaryWalsh
namespace Erdos23.BinaryFibres

noncomputable def load {V : Type} [Fintype V] {r : ℕ}
    (f : V → Cube r) (x : Cube r) : ℕ := (univ.filter (fun u ↦ f u=x)).card

private theorem group_sum {V : Type} [Fintype V] {r : ℕ} (f : V → Cube r) (g : Cube r → ℕ) :
    (∑ v, g (f v)) = ∑ x, load f x*g x := by
  classical
  calc
    _ = ∑ v : V, ∑ x : Cube r, if f v=x then g x else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      simp [load, ← Finset.sum_filter]

private theorem autocorrelation {r : ℕ} (w : Cube r → ℕ) (s : Cube r) :
    (∑ u, w u*w (u+s)) ≤ ∑ u, (w u)^2 := by
  have h := sum_le_sum (s := (univ : Finset (Cube r))) (fun u _ ↦ two_mul_le_add_sq (w u) (w (u+s)))
  have shift : (∑ u, (w (u+s))^2) = ∑ u, (w u)^2 :=
    Equiv.sum_comp (Equiv.addRight s) (fun u ↦ (w u)^2)
  simp only [mul_assoc, ← mul_sum, sum_add_distrib, shift] at h
  omega

private theorem pairs {V : Type} [Fintype V] {r : ℕ} (f : V → Cube r) (T : Finset (Cube r)) :
    (∑ u, ∑ v, if f u + f v ∈ T then 1 else 0) ≤ T.card * ∑ x, (load f x)^2 := by
  classical
  calc
    _ = ∑ u : V, ∑ v : V, ∑ s ∈ T, if f u+f v=s then 1 else 0 := by simp
    _ = ∑ s ∈ T, ∑ u : V, ∑ v : V, if f u+f v=s then 1 else 0 := by
      simp_rw [show ∀ u : V, (∑ v : V, ∑ s ∈ T, if f u+f v=s then 1 else 0) =
        ∑ s ∈ T, ∑ v : V, if f u+f v=s then 1 else 0 from fun _ ↦ sum_comm]
      rw [sum_comm]
    _ = ∑ s ∈ T, ∑ x, load f x*load f (x+s) := by
      apply sum_congr rfl
      intro s _
      have eqn (u v : V) : f u + f v=s ↔ f v=f u+s := by
        have hh : f u+f u=0 := by funext i; exact CharTwo.add_self_eq_zero _
        constructor
        · intro h; rw [← h, ← add_assoc, hh, zero_add]
        · intro h; rw [h, ← add_assoc, hh, zero_add]
      simp_rw [eqn, sum_boole]
      exact group_sum f (fun x ↦ load f (x+s))
    _ ≤ _ := by simpa using sum_le_sum (s := T) (fun s _ ↦ autocorrelation (load f) s)

/-- Count both orientations of every edge with a difference outside the template. -/
noncomputable def exceptions {V : Type} [Fintype V] {r : ℕ} (G : SimpleGraph V)
    (f : V → Cube r) (s : Finset (Cube r)) : ℕ := by
  classical
  exact ∑ u, ∑ v, if G.Adj u v ∧ f u+f v ∉ s then 1 else 0

/-- The same character cuts tolerate unequal fibres and edges outside the binary template. -/
theorem approximate_bound {V : Type} [Fintype V] {r : ℕ} (G : SimpleGraph V) (f : V → Cube r)
    (s : Finset (Cube r)) (free : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ≠ 0)
    (budget : 125*Fintype.card (Cube r)*(∑ x, (load f x)^2) + 1600*exceptions G f s
      ≤ 128*(Fintype.card V)^2) :
    25*Blowup.minimum G ≤ 2*(Fintype.card V)^2 := by
  classical
  obtain ⟨j,hj⟩ := BinaryCuts.sparse_kernel s free
  let T := s.filter (fun x ↦ dot j x=0)
  let col (v : V) := decide (dot j (f v)=0)
  have cut : Blowup.loss G col ≤ (∑ u, ∑ v, if f u+f v ∈ T then 1 else 0) + exceptions G f s := by
    unfold exceptions
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases h : G.Adj u v ∧ col u = col v
    · simp only [if_pos h]
      by_cases edge : f u+f v ∈ s
      · have hdot : dot j (f u+f v) = dot j (f u)+dot j (f v) := by
          simp [dot, mul_add, sum_add_distrib]
        have zero := (show ∀ a b : ZMod 2, decide (a=0)=decide (b=0) → a+b=0 by
          decide +kernel) _ _ h.2
        simp [T, edge, hdot, zero]
      · simp [h.1, edge]
    · simp [h]
  have bound := (Blowup.minimum_le G col).trans (cut.trans (Nat.add_le_add_right (pairs f T) _))
  have mul := Nat.mul_le_mul_right (∑ x, (load f x)^2) hj
  change 64*T.card*(∑ x, (load f x)^2) ≤ _ at mul
  nlinarith only [budget, mul, bound]

/-- With every edge mapped, the fibre second moment may be 128/125 times its uniform value. -/
theorem mapped_bound {V : Type} [Fintype V] {r : ℕ} (G : SimpleGraph V) (f : V → Cube r)
    (s : Finset (Cube r)) (free : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ≠ 0)
    (map_edges : ∀ u v, G.Adj u v → f u+f v ∈ s)
    (moment : 125*Fintype.card (Cube r)*(∑ x, (load f x)^2) ≤ 128*(Fintype.card V)^2) :
    25*Blowup.minimum G ≤ 2*(Fintype.card V)^2 := by
  classical
  have no_exception (u v : V) : ¬(G.Adj u v ∧ f u+f v ∉ s) := fun h ↦ h.2 (map_edges u v h.1)
  apply approximate_bound G f s free
  simpa [exceptions, no_exception] using moment

#print axioms approximate_bound

#print axioms mapped_bound
end Erdos23.BinaryFibres
