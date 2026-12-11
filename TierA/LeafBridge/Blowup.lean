import Erdos23.Interface
import Mathlib.Data.ZMod.Basic

open Finset SimpleGraph
open scoped Classical
namespace Erdos23.Blowup

/-- Ordered monochromatic edge count. -/
noncomputable def loss {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

theorem twice_edges {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    loss G c = 2 * (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have edges : K.edgeFinset = G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, c x = c y) := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_filter, Sym2.mem_iff]
      change (G.Adj u v ∧ c u = c v) ↔ _
      constructor
      · rintro ⟨h,d⟩
        exact ⟨h, by rintro x (rfl|rfl) y (rfl|rfl) <;> simp_all⟩
      · rintro ⟨h,d⟩
        exact ⟨h, d u (Or.inl rfl) v (Or.inr rfl)⟩
  rw [← edges, ← K.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro u _
  rw [← K.card_neighborFinset_eq_degree, sum_boole]
  apply congrArg Finset.card
  ext v
  simp [K]

private theorem shift_sum {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A]
    (u v : V) (ne : u ≠ v) (f : A → A → ℕ) (i j : A) :
    (∑ s : V → A, f (s u + i) (s v + j)) = ∑ s : V → A, f (s u) (s v) := by
  classical
  let k : V → A := fun x ↦ if x = u then i else if x = v then j else 0
  have h := Equiv.sum_comp (Equiv.addRight k) (fun s : V → A ↦ f (s u) (s v))
  simpa [Equiv.addRight, k, ne, ne.symm] using h

private theorem pair_average {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A]
    (u v : V) (ne : u ≠ v) (f : A → A → ℕ) :
    Fintype.card A ^ 2 * (∑ s : V → A, f (s u) (s v)) =
      Fintype.card (V → A) * ∑ i, ∑ j, f i j := by
  classical
  have H (s : V → A) : (∑ i, ∑ j, f (s u + i) (s v + j)) = ∑ i, ∑ j, f i j := by
    simp_rw [show ∀ i, (∑ j, f (s u + i) (s v + j)) = ∑ j, f (s u + i) j from
      fun i ↦ Equiv.sum_comp (Equiv.addLeft (s v)) (f (s u + i))]
    exact Equiv.sum_comp (Equiv.addLeft (s u)) (fun i ↦ ∑ j, f i j)
  calc
    _ = ∑ i : A, ∑ j : A, ∑ s : V → A, f (s u + i) (s v + j) := by
      simp_rw [shift_sum u v ne f]
      simp [pow_two, Nat.mul_assoc]
    _ = ∑ s : V → A, ∑ i : A, ∑ j : A, f (s u + i) (s v + j) := by
      conv_lhs => enter [2, i]; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by simp [H]

/-- Averaging one representative from each twin class, with integral normalization. -/
theorem section_average {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A]
    (G : SimpleGraph V) (c : V × A → Bool) :
    Fintype.card A ^ 2 * (∑ s : V → A, loss G (fun u ↦ c (u, s u))) =
      Fintype.card (V → A) * loss (G.comap Prod.fst) c := by
  classical
  let w (u v : V) (i j : A) : ℕ := if G.Adj u v ∧ c (u,i) = c (v,j) then 1 else 0
  change _ * (∑ s : V → A, ∑ u, ∑ v, w u v (s u) (s v)) = _
  rw [sum_comm]
  conv_lhs => enter [2, 2, u]; rw [sum_comm]
  simp only [loss, Fintype.sum_prod_type, comap_adj]
  conv_rhs => enter [2, 2, u]; rw [sum_comm]
  simp_rw [mul_sum]
  refine sum_congr rfl (fun u _ ↦ sum_congr rfl (fun v _ ↦ ?_))
  by_cases h : u = v
  · subst v
    simp [w]
  · simpa only [mul_sum] using pair_average u v h (w u v)

/-- Some choice of one twin per class is at least as good as the average. -/
theorem choose_section {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A]
    (G : SimpleGraph V) (c : V × A → Bool) :
    ∃ s : V → A, Fintype.card A ^ 2 * loss G (fun u ↦ c (u,s u)) ≤
      loss (G.comap Prod.fst) c := by
  classical
  by_contra! h
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset (V → A)))
    univ_nonempty (fun s _ ↦ h s)
  rw [sum_const, card_univ, smul_eq_mul, ← mul_sum, section_average] at strict
  exact (lt_irrefl _ strict)

theorem constant_fibres {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A]
    (G : SimpleGraph V) (c : V → Bool) :
    loss (G.comap (Prod.fst : V × A → V)) (c ∘ Prod.fst) = Fintype.card A ^ 2 * loss G c := by
  have h := section_average G (c ∘ (Prod.fst : V × A → V))
  simp only [Function.comp_apply, sum_const, card_univ, smul_eq_mul] at h
  have pos : 0 < Fintype.card (V → A) := Fintype.card_pos
  exact Nat.eq_of_mul_eq_mul_left pos (by rw [← h]; ac_rfl)

private noncomputable def best {V : Type} [Fintype V] (G : SimpleGraph V) : V → Bool :=
  Classical.choose (univ.exists_min_image (loss G) univ_nonempty)

noncomputable def minimum {V : Type} [Fintype V] (G : SimpleGraph V) := loss G (best G)

theorem minimum_le {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    minimum G ≤ loss G c :=
  (Classical.choose_spec (univ.exists_min_image (loss G) univ_nonempty)).2 c (mem_univ c)

theorem minimum_blowup {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A]
    (G : SimpleGraph V) :
    minimum (G.comap (Prod.fst : V × A → V)) = Fintype.card A ^ 2 * minimum G := by
  let K := G.comap (Prod.fst : V × A → V)
  obtain ⟨s, hs⟩ := choose_section G (best K)
  apply le_antisymm
  · exact (minimum_le K (best G ∘ Prod.fst)).trans_eq (constant_fibres G (best G))
  · exact (Nat.mul_le_mul_left _ (minimum_le G (fun u ↦ best K (u, s u)))).trans hs

#print axioms minimum_blowup
end Erdos23.Blowup
