import LeafBridge

/-! Biased independent extensions of a partial cut, in ordered-edge units. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23.DefenderExtension

def spin : Bool → ℤ
  | true => 1
  | false => -1

noncomputable def form {V : Type} [Fintype V] (G : SimpleGraph V)
    (x y : V → ℤ) : ℤ := ∑ u, ∑ v, if G.Adj u v then x u * y v else 0

theorem spin_loss {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    2 * (Blowup.loss G c : ℤ) =
      form G (fun _ ↦ 1) (fun _ ↦ 1) + form G (spin ∘ c) (spin ∘ c) := by
  classical
  simp only [Blowup.loss, form, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj u v <;> cases hu : c u <;> cases hv : c v <;> simp [h, hu, hv, spin]

theorem form_blowup {V A : Type} [Fintype V] [Fintype A] (G : SimpleGraph V)
    (x y : V × A → ℤ) : form (G.comap Prod.fst) x y =
      form G (fun v ↦ ∑ i, x (v,i)) (fun v ↦ ∑ i, y (v,i)) := by
  classical
  simp only [form, Fintype.sum_prod_type, comap_adj]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases adj : G.Adj u v <;> simp [adj, sum_mul, mul_sum]
  exact sum_comm

theorem constant_form {V : Type} [Fintype V] (G : SimpleGraph V) (p q : ℤ)
    (x y : V → ℤ) : form G (fun u ↦ p * x u) (fun v ↦ q * y v) = p*q * form G x y := by
  classical
  simp only [form, mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases adj : G.Adj u v <;> simp [adj]
  ring

private theorem realize {A : Type} [Fintype A] (q : ℕ) (size : Fintype.card A = 2*q)
    (z : ℤ) (lo : -(q:ℤ) ≤ z) (hi : z ≤ q) :
    ∃ c : A → Bool, ∑ i, spin (c i) = 2*z := by
  classical
  let k := ((q : ℤ) + z).toNat
  have small : k ≤ (univ : Finset A).card := by simp [k, size]; omega
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq small
  use fun a ↦ decide (a ∈ S)
  have unit (a : A) : spin (decide (a ∈ S)) = (if a ∈ S then (2:ℤ) else 0) - 1 := by
    by_cases h : a ∈ S <;> simp [h, spin]
  simp_rw [unit]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [← sum_filter]
  simp [hS, size, k]
  omega

/-- For any signed integer fields with magnitude at most q, independently round
each sign with its prescribed mean. Some cut costs at most the resulting quadratic. -/
theorem round_field {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ) (pos : 0 < q)
    (x : V → ℤ) (box : ∀ v, -(q : ℤ) ≤ x v ∧ x v ≤ q) :
    2 * (q : ℤ)^2 * (Blowup.minimum G : ℤ) ≤
      (q : ℤ)^2 * form G (fun _ ↦ 1) (fun _ ↦ 1) + form G x x := by
  classical
  let _ : NeZero (2*q) := ⟨by omega⟩
  let A := ZMod (2*q)
  have card : Fintype.card A = 2*q := ZMod.card _
  choose c hc using fun v ↦ realize (A := A) q card (x v) (box v).1 (box v).2
  let colour (u : V × A) := c u.1 u.2
  have h := Blowup.minimum_le (G.comap (Prod.fst : V × A → V)) colour
  rw [Blowup.minimum_blowup, card] at h
  have h' : 2 * (((2*q)^2 * Blowup.minimum G : ℕ) : ℤ) ≤
      2 * (Blowup.loss (G.comap Prod.fst) colour : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 h
  rw [spin_loss, form_blowup, form_blowup] at h'
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, card, Function.comp_apply, colour, hc] at h'
  rw [constant_form G 2 2 x x] at h'
  have hh := constant_form G (2*(q:ℤ)) (2*(q:ℤ)) (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mul_one] at hh
  push_cast at h'
  rw [hh] at h'
  linarith

theorem form_symm {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V → ℤ) :
    form G x y = form G y x := by
  classical
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [adj_comm, mul_comm]

/-- Signed neighbour sum for the fixed part of the cut. -/
noncomputable def imbalance {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → ℤ) (v : V) :
    ℤ := ∑ u, if G.Adj u v then x u else 0

/-- Outside the fixed part, oppose the local majority. The tie field may be 0. -/
noncomputable def extension {V : Type} [Fintype V] (G : SimpleGraph V) (a tie : V → ℤ)
    (v : V) : ℤ := if a v ≠ 0 then 0 else
      if 0 < imbalance G a v then -1 else if imbalance G a v < 0 then 1 else tie v

private theorem cross_term {V : Type} [Fintype V] (G : SimpleGraph V) (a tie : V → ℤ) :
    form G a (extension G a tie) = -∑ v, if a v = 0 then |imbalance G a v| else 0 := by
  classical
  unfold form
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro v _
  have eq : (∑ u, if G.Adj u v then a u * extension G a tie v else 0) =
      imbalance G a v * extension G a tie v := by
    simp only [imbalance, sum_mul]
    apply sum_congr rfl
    intro u _
    by_cases adj : G.Adj u v <;> simp [adj]
  rw [eq]
  by_cases fixed : a v = 0
  · by_cases pos : 0 < imbalance G a v
    · simp [extension, fixed, pos, abs_of_pos pos]
    · by_cases neg : imbalance G a v < 0
      · simp [extension, fixed, pos, neg, abs_of_neg neg]
      · have zero : imbalance G a v = 0 := by omega
        simp [zero]
  · simp [extension, fixed]

theorem quadratic_expansion {V : Type} [Fintype V] (G : SimpleGraph V) (a r : V → ℤ) (p q : ℤ) :
    form G (fun u ↦ q*a u + p*r u) (fun v ↦ q*a v + p*r v) =
      q^2 * form G a a + 2*p*q * form G a r + p^2 * form G r r := by
  classical
  have h : form G (fun u ↦ q*a u + p*r u) (fun v ↦ q*a v + p*r v) =
      q^2 * form G a a + p*q * form G a r + p*q * form G r a + p^2 * form G r r := by
    simp only [form, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases adj : G.Adj u v <;> simp [adj]
    ring
  rw [h, form_symm G r a]
  ring

/-- Freeze the nonzero spins of a partial cut. Bias every remaining spin
against its signed number of neighbours in the fixed part, with strength p/q. -/
theorem biased_extension {V : Type} [Fintype V] (G : SimpleGraph V) (a tie : V → ℤ)
    (ha : ∀ v, -1 ≤ a v ∧ a v ≤ 1) (ht : ∀ v, -1 ≤ tie v ∧ tie v ≤ 1)
    (p q : ℕ) (pos : 0 < q) (hp : p ≤ q) :
    2 * (q : ℤ)^2 * (Blowup.minimum G : ℤ) ≤
      (q : ℤ)^2 * (form G (fun _ ↦ 1) (fun _ ↦ 1) + form G a a)
      - 2*(p:ℤ)*q * (∑ v, if a v = 0 then |imbalance G a v| else 0)
      + (p : ℤ)^2 * form G (extension G a tie) (extension G a tie) := by
  classical
  let r := extension G a tie
  have bound (v : V) : -(q:ℤ) ≤ (q:ℤ)*a v + p*r v ∧ (q:ℤ)*a v + p*r v ≤ q := by
    have hb := ha v
    have tt := ht v
    rcases (show a v = -1 ∨ a v = 0 ∨ a v = 1 by omega) with h|h|h <;>
      simp [r, extension, h]
    split_ifs <;> first | omega | (rcases (show tie v = -1 ∨ tie v = 0 ∨ tie v = 1 by omega) with h|h|h <;> simp [h] <;> omega)
  have h := round_field G q pos (fun v ↦ (q:ℤ)*a v + p*r v) bound
  rw [quadratic_expansion] at h
  change _ ≤ _ + (_ + _ * form G a (extension G a tie) + _) at h
  rw [cross_term] at h
  linarith

#print axioms round_field
#print axioms biased_extension
end Erdos23.DefenderExtension
