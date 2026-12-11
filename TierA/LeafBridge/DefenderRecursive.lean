import DefenderExtension

/-! Orient two already coloured blocks and optimize each remaining independent vertex. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23.DefenderRecursive
open DefenderExtension

noncomputable def response {V : Type} [Fintype V] (G : SimpleGraph V)
    (a b : V → ℤ) (e : ℤ) : ℤ :=
  ∑ v, if a v = 0 ∧ b v = 0 then |imbalance G a v + e*imbalance G b v| else 0

/-- Independently optimize all as yet uncoloured vertices. -/
theorem independent_recut {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℤ)
    (box : ∀ v, -1 ≤ f v ∧ f v ≤ 1)
    (indep : ∀ u v, G.Adj u v → f u = 0 → f v ≠ 0) :
    2*(Blowup.minimum G : ℤ) ≤ form G (fun _ ↦ 1) (fun _ ↦ 1) + form G f f
      - 2*∑ v, if f v = 0 then |imbalance G f v| else 0 := by
  classical
  have h := biased_extension G f (fun _ ↦ 0) box (fun _ ↦ by norm_num) 1 1
    (by decide) (by decide)
  have zz : form G (extension G f (fun _ ↦ 0)) (extension G f (fun _ ↦ 0)) = 0 := by
    unfold form
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    by_cases edge : G.Adj u v
    · rcases eq_or_ne (f u) 0 with hu|hu
      · simp [edge, extension, indep u v edge hu]
      · simp [edge, extension, hu]
    · simp [edge]
  simpa [zz] using h

private theorem combine {V : Type} [Fintype V] (G : SimpleGraph V)
    (a b : V → ℤ) (e : ℤ) (sign : e = 1 ∨ e = -1)
    (ha : ∀ v, -1 ≤ a v ∧ a v ≤ 1) (hb : ∀ v, -1 ≤ b v ∧ b v ≤ 1)
    (disjoint : ∀ v, a v = 0 ∨ b v = 0)
    (indep : ∀ u v, G.Adj u v → a u = 0 → b u = 0 → ¬(a v = 0 ∧ b v = 0)) :
    2*(Blowup.minimum G : ℤ) ≤ form G (fun _ ↦ 1) (fun _ ↦ 1)
      + form G a a + form G b b + 2*e*form G a b - 2*response G a b e := by
  classical
  let f v := a v + e*b v
  have zero (v : V) : f v = 0 ↔ a v = 0 ∧ b v = 0 := by
    rcases disjoint v with h|h <;> rcases sign with h'|h' <;> simp [f,h,h']
  have box (v : V) : -1 ≤ f v ∧ f v ≤ 1 := by
    rcases disjoint v with k|k <;> rcases sign with h|h <;> simp [f,k,h] <;>
      have := ha v <;> have := hb v <;> omega
  have noedge (u v : V) (edge : G.Adj u v) (hu : f u = 0) : f v ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := (zero u).mp hu
    exact fun hv ↦ indep u v edge h₁ h₂ ((zero v).mp hv)
  have component (v : V) : imbalance G f v = imbalance G a v + e*imbalance G b v := by
    simp only [imbalance, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases edge : G.Adj u v <;> simp [edge,f]
  have h := independent_recut G f box noedge
  simp_rw [zero, component] at h
  change _ ≤ _ + form G f f - 2*response G a b e at h
  have q := quadratic_expansion G a b e 1
  simp only [one_mul, one_pow, mul_one] at q
  change form G f f = _ at q
  rw [q] at h
  rcases sign with rfl|rfl <;> simp_all <;> linarith

/-- Both relative orientations are available. The absolute-value term retains
the correlation between cross-block edges and the adaptive independent vertices. -/
theorem adaptive_two_blocks {V : Type} [Fintype V] (G : SimpleGraph V) (a b : V → ℤ)
    (ha : ∀ v, -1 ≤ a v ∧ a v ≤ 1) (hb : ∀ v, -1 ≤ b v ∧ b v ≤ 1)
    (disjoint : ∀ v, a v = 0 ∨ b v = 0)
    (indep : ∀ u v, G.Adj u v → a u = 0 → b u = 0 → ¬(a v = 0 ∧ b v = 0)) :
    2*(Blowup.minimum G : ℤ) ≤ form G (fun _ ↦ 1) (fun _ ↦ 1)
      + form G a a + form G b b - response G a b 1 - response G a b (-1)
      - |2*form G a b - response G a b 1 + response G a b (-1)| := by
  have pos := combine G a b 1 (Or.inl rfl) ha hb disjoint indep
  have neg := combine G a b (-1) (Or.inr rfl) ha hb disjoint indep
  rcases le_total 0 (2*form G a b - response G a b 1 + response G a b (-1)) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

#print axioms independent_recut
#print axioms adaptive_two_blocks
end Erdos23.DefenderRecursive
