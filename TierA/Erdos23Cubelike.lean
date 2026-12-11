import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! A spectral reduction for Cayley graphs of finite elementary abelian
2-groups. Every signless Laplacian eigenvalue is realized by a character
cut. The external input for the numerical estimate is the small eigenvalue
theorem of Balogh, Clemen, Lidický, Norin and Volec (arXiv:2204.00093). -/
namespace Erdos23Cubelike
open Finset SimpleGraph
open scoped Classical

variable {A : Type*} [Fintype A] [AddCommGroup A]

private def shiftSum (S : Finset A) : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f x := ∑ s ∈ S, (f x + f (x + s))
  map_add' f g := by
    funext x
    change (∑ s ∈ S, ((f x + g x) + (f (x + s) + g (x + s)))) = _
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    ring
  map_smul' a f := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_add]

omit [Fintype A] in
private theorem shift_character (S : Finset A) (ψ : AddChar A ℂ) :
    shiftSum S ψ = (∑ s ∈ S, (1 + ψ s)) • (ψ : A → ℂ) := by
  funext x
  change (∑ s ∈ S, (ψ x + ψ (x + s))) = (∑ s ∈ S, (1 + ψ s)) * ψ x
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  rw [ψ.map_add_eq_mul]
  ring

omit [Fintype A] in
private theorem character_value (two : ∀ x : A, x + x = 0) (ψ : AddChar A ℂ) (x : A) :
    ψ x = 1 ∨ ψ x = -1 := by
  have h : ψ x * ψ x = 1 := by rw [← ψ.map_add_eq_mul, two, ψ.map_zero_eq_one]
  rcases mul_eq_zero.mp (show (ψ x - 1) * (ψ x + 1) = 0 by linear_combination h) with j | j
  · exact Or.inl (sub_eq_zero.mp j)
  · exact Or.inr (eq_neg_of_add_eq_zero_left j)

private theorem exists_character_eigenvalue (S : Finset A) (q : ℝ) (f : A → ℂ)
    (nonzero : f ≠ 0) (eigen : ∀ x, (∑ s ∈ S, (f x + f (x + s))) = (q : ℂ) * f x) :
    ∃ ψ : AddChar A ℂ, ∑ s ∈ S, (1 + ψ s) = (q : ℂ) := by
  let b := AddChar.complexBasis A
  have e : shiftSum S f = (q : ℂ) • f := funext eigen
  have expanded : shiftSum S f =
      ∑ ψ : AddChar A ℂ, (b.repr f ψ * ∑ s ∈ S, (1 + ψ s)) • b ψ := by
    calc
      shiftSum S f = shiftSum S (∑ ψ, b.repr f ψ • b ψ) := congrArg _ (b.sum_repr f).symm
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro ψ _
        simp only [map_smul, b, AddChar.complexBasis_apply]
        rw [shift_character, smul_smul]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, b.repr f ψ ≠ 0 := by
    by_contra! h
    exact nonzero (by rw [← b.sum_repr f]; simp [h])
  have h := congrArg (fun g => b.repr g ψ) (expanded.symm.trans e)
  rw [Module.Basis.repr_sum_self, map_smul, Finsupp.smul_apply] at h
  exact ⟨ψ, mul_left_cancel₀ hψ (h.trans (mul_comm _ _))⟩

/-- The eigenvalue of a Cayley graph on an elementary abelian 2-group is twice
the number of generators preserved by some character cut. -/
theorem eigenvalue_eq_twice_generators (two : ∀ x : A, x + x = 0) (S : Finset A)
    (q : ℝ) (f : A → ℂ) (nonzero : f ≠ 0)
    (eigen : ∀ x, (∑ s ∈ S, (f x + f (x + s))) = (q : ℂ) * f x) :
    ∃ ψ : AddChar A ℂ, q = 2 * ((S.filter (fun s => ψ s = 1)).card : ℝ) := by
  obtain ⟨ψ, hψ⟩ := exists_character_eigenvalue S q f nonzero eigen
  have values (s : A) : 1 + ψ s = if ψ s = 1 then (2 : ℂ) else 0 := by
    rcases character_value two ψ s with h | h <;> simp [h] <;> norm_num
  have h := hψ
  simp_rw [values] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  exact ⟨ψ, by exact_mod_cast h.symm.trans (mul_comm _ _)⟩

/-- The spectral bound (15N/94) implies the sharp numerical threshold for
the number of edges missed by the character cut. -/
theorem small_character (two : ∀ x : A, x + x = 0) (S : Finset A)
    (q : ℝ) (f : A → ℂ) (nonzero : f ≠ 0)
    (eigen : ∀ x, (∑ s ∈ S, (f x + f (x + s))) = (q : ℂ) * f x)
    (small : 94 * q ≤ 15 * Fintype.card A) :
    ∃ ψ : AddChar A ℂ, 188 * (S.filter (fun s => ψ s = 1)).card ≤ 15 * Fintype.card A := by
  obtain ⟨ψ, hψ⟩ := eigenvalue_eq_twice_generators two S q f nonzero eigen
  refine ⟨ψ, ?_⟩
  exact_mod_cast (show 188 * ((S.filter (fun s => ψ s = 1)).card : ℝ) ≤
    15 * Fintype.card A by linarith)

omit [Fintype A] in
private theorem cayley_adj (two : ∀ x : A, x + x = 0) (S : Finset A) (h0 : 0 ∉ S)
    (x y : A) : (addCayley (S : Set A)).Adj x y ↔ ∃ s ∈ S, x + s = y := by
  rw [addCayley_adj']
  constructor
  · rintro ⟨_, s, hs, h | h⟩
    · exact ⟨s, hs, h⟩
    · exact ⟨s, hs, by rw [h, add_assoc, two, add_zero]⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨?_, s, hs, Or.inl h⟩
    intro eq
    have zero : s = 0 := add_left_cancel (h.trans (eq.symm.trans (add_zero x).symm))
    exact h0 (zero ▸ hs)

private theorem cayley_degree (two : ∀ x : A, x + x = 0) (S : Finset A) (h0 : 0 ∉ S)
    (x : A) : (addCayley (S : Set A)).degree x = S.card := by
  have neighbors : (addCayley (S : Set A)).neighborFinset x = S.map (Equiv.addLeft x).toEmbedding := by
    ext y
    rw [mem_neighborFinset, cayley_adj two S h0]
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    rfl
  rw [← card_neighborFinset_eq_degree, neighbors, Finset.card_map]

/-- The signless Laplacian eigenvalue bound (q\le 15N/94), supplied as a
premise, gives a bipartite subgraph after at most (15N^2/376) deletions. -/
theorem cut_of_small_eigenvalue (two : ∀ x : A, x + x = 0) (S : Finset A) (h0 : 0 ∉ S)
    (q : ℝ) (f : A → ℂ) (nonzero : f ≠ 0)
    (eigen : ∀ x, (∑ s ∈ S, (f x + f (x + s))) = (q : ℂ) * f x)
    (small : 94 * q ≤ 15 * Fintype.card A) :
    ∃ H : SimpleGraph A, H ≤ addCayley (S : Set A) ∧ H.IsBipartite ∧
      376 * ((addCayley (S : Set A)).edgeFinset \ H.edgeFinset).card ≤ 15 * Fintype.card A ^ 2 := by
  obtain ⟨ψ, bound⟩ := small_character two S q f nonzero eigen small
  let T := S.filter (fun s => ψ s = 1)
  let U := S.filter (fun s => ψ s ≠ 1)
  let H := addCayley (U : Set A)
  let J := addCayley (T : Set A)
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have t0 : 0 ∉ T := fun h => h0 (mem_filter.mp h).1
  have u0 : 0 ∉ U := fun h => h0 (mem_filter.mp h).1
  have sub : H ≤ addCayley (S : Set A) := addCayley_mono (filter_subset _ _)
  let colour (x : A) : Fin 2 := if ψ x = 1 then 0 else 1
  have bip : H.IsBipartite := by
    refine ⟨Coloring.mk colour (fun {x y} adj eq => ?_)⟩
    obtain ⟨s, hs, xy⟩ := (cayley_adj two U u0 x y).mp adj
    have ne : ψ x ≠ ψ y := by
      intro e
      have prod : ψ x * ψ s = ψ x := by rw [← ψ.map_add_eq_mul, xy, e]
      have nz : ψ x ≠ 0 := by rcases character_value two ψ x with h | h <;> simp [h]
      exact (mem_filter.mp hs).2 (mul_left_cancel₀ nz (prod.trans (mul_one _).symm))
    rcases character_value two ψ x with hx | hx <;>
      rcases character_value two ψ y with hy | hy <;> simp_all [colour]
  have difference : (addCayley (S : Set A)).edgeFinset \ H.edgeFinset ⊆ J.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨adj, miss⟩ := mem_sdiff.mp he
      obtain ⟨s, hs, xy⟩ := (cayley_adj two S h0 x y).mp (mem_edgeFinset.mp adj)
      by_cases h : ψ s = 1
      · exact mem_edgeFinset.mpr ((cayley_adj two T t0 x y).mpr ⟨s, mem_filter.mpr ⟨hs, h⟩, xy⟩)
      · exact (miss (mem_edgeFinset.mpr ((cayley_adj two U u0 x y).mpr
          ⟨s, mem_filter.mpr ⟨hs, h⟩, xy⟩))).elim
  have twice : 2 * J.edgeFinset.card = Fintype.card A * T.card := by
    rw [← J.sum_degrees_eq_twice_card_edges]
    simp [J, cayley_degree two T t0]
  refine ⟨H, sub, bip, (Nat.mul_le_mul_left 376 (card_le_card difference)).trans ?_⟩
  calc
    376 * J.edgeFinset.card = 188 * (Fintype.card A * T.card) := by rw [← twice]; ring
    _ ≤ 15 * Fintype.card A ^ 2 := by
      convert Nat.mul_le_mul_left (Fintype.card A) bound using 1 <;> ring

#print axioms eigenvalue_eq_twice_generators
#print axioms small_character
#print axioms cut_of_small_eigenvalue
end Erdos23Cubelike
