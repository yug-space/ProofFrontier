import WeightedExtremum
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Independent directions in the face of active optimal cuts. -/
open Finset
open scoped Classical
namespace Erdos23.IndependentRank
open IndependentFace
variable {V : Type} [Fintype V]

/-- Fix one root colour to count a bipartition once. -/
abbrev Active (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) (root : V) :=
  {c : V → Bool // form G c w w = b ∧ c root = false}

noncomputable def monoDegree (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, kernel G c i j * w j

omit [Fintype V] in
private theorem kernel_symm (G : SimpleGraph V) (c : V → Bool) (i j : V) :
    kernel G c i j = kernel G c j i := by
  unfold kernel
  by_cases k : G.Adj i j ∧ c i = c j
  · obtain ⟨e, h⟩ := k
    simp [e, e.symm, h]
  · have no : ¬(G.Adj j i ∧ c j = c i) := fun t ↦ k ⟨t.1.symm, t.2.symm⟩
    simp [k, no]

theorem derivative (G : SimpleGraph V) (c : V → Bool) (w h : V → ℝ) :
    form G c w h + form G c h w = 2 * ∑ i, h i * monoDegree G c w i := by
  unfold form monoDegree
  rw [sum_comm (f := fun i j ↦ kernel G c i j * w i * h j)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [kernel_symm G c j i]
  ring

omit [Fintype V] in
private theorem comp_kernel (G : SimpleGraph V) (c : V → Bool) (i j : V) :
    kernel G (fun x ↦ !(c x)) i j = kernel G c i j := by simp [kernel]

noncomputable def extend (S : Finset V) (t : S → ℝ) (i : V) : ℝ :=
  if h : i ∈ S then t ⟨i,h⟩ else 0

private theorem collapse (S : Finset V) (t : S → ℝ) (f : V → ℝ) :
    ∑ i, extend S t i*f i = ∑ i : S, t i*f i.val := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S)]
  have a (i : S) : extend S t i.val = t i := by simp [extend, i.property]
  have n (i : {i // i ∉ S}) : extend S t i.val = 0 := by simp [extend, i.property]
  simp only [a, n, zero_mul, sum_const_zero, add_zero]
  congr 1
  ext i
  simp

/-- The cut rows, with one mass constraint, give an injective measurement
of coordinates on every independent subset of the positive support at a peak. -/
theorem detect {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : Peak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) (t : S → ℝ)
    (mass : ∑ i, t i = 0)
    (rows : ∀ c : Active G b w root, ∑ i : S, t i * monoDegree G c.val w i = 0) : t = 0 := by
  classical
  by_contra ne
  obtain ⟨v,hv⟩ : ∃ v, t v ≠ 0 := by by_contra! vanish; exact ne (funext vanish)
  let h := extend S t
  have hs : ∑ i, h i = 0 := by
    simpa [h] using (collapse S t (fun _ ↦ 1)).trans (by simpa using mass)
  have supp : ∀ i, w i = 0 → h i = 0 := by
    intro i hi
    have ni : i ∉ S := fun m ↦ pos i m hi
    simp [h, extend, ni]
  have independent : ∀ i j, G.Adj i j → h i = 0 ∨ h j = 0 := by
    intro i j edge
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [h,extend]
  have nz : ∃ i, h i ≠ 0 := ⟨v,by simpa [h,extend,v.property] using hv⟩
  have even (c : V → Bool) (hc : form G c w w = b) : ∑ i, h i*monoDegree G c w i = 0 := by
    change ∑ i, extend S t i * _ = 0
    rw [collapse]
    cases col : c root
    · exact rows ⟨c,hc,col⟩
    · let a : Active G b w root := ⟨fun x ↦ !(c x), by simpa [form,comp_kernel] using hc, by simp [col]⟩
      simpa [a,monoDegree,comp_kernel] using rows a
  rcases le_total 0 (∑ i, w i*h i) with sign|sign
  · obtain ⟨c,hc,lt⟩ := descent peak h hs supp independent nz sign
    rw [derivative, even c hc] at lt
    linarith
  · have hs' : ∑ i, -h i = 0 := by simp [sum_neg_distrib, hs]
    have orient : 0 ≤ ∑ i, w i * (-h i) := by simp [sum_neg_distrib]; linarith
    obtain ⟨c,hc,lt⟩ := descent peak (fun i ↦ -h i) hs'
      (fun i hi ↦ by simp [supp i hi]) (fun i j hij ↦ by simpa using independent i j hij)
      ⟨v, by simpa [h,extend,v.property] using hv⟩ orient
    rw [derivative] at lt
    simp only [neg_mul, sum_neg_distrib, even c hc, neg_zero, mul_zero, lt_self_iff_false] at lt

private noncomputable def dotMap {S I : Type*} [Fintype S] (row : I → S → ℝ) :
    (S → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun t := fun i ↦ ∑ j, t j*row i j
  map_add' t u := by ext i; simp [add_mul,sum_add_distrib]
  map_smul' r t := by ext i; simp [mul_assoc,mul_sum]

private noncomputable def cutMap (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) (root : V)
    (S : Finset V) : (S → ℝ) →ₗ[ℝ] (Option (Active G b w root) → ℝ) :=
  dotMap fun r ↦ match r with
    | none => fun _ ↦ 1
    | some c => fun i ↦ monoDegree G c.val w i

private theorem cutMap_inj {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : Peak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) : Function.Injective (cutMap G b w root S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro t ht
  apply detect peak root S pos indep t
  · simpa [cutMap,dotMap] using congrFun ht none
  · intro c
    simpa [cutMap,dotMap] using congrFun ht (some c)

/-- There are at least |S|−1 distinct active cut bipartitions. -/
theorem active_count {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : Peak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) :
    S.card ≤ Fintype.card (Active G b w root) + 1 := by
  simpa [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (cutMap_inj peak root S pos indep)

/-- If the preceding lower bound is attained with equality, a single independent
transfer has zero total mass and strictly increases every active cut to first order. -/
theorem ascent_of_small_count {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : Peak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) (few : Fintype.card (Active G b w root) < S.card) :
    ∃ h : V → ℝ, (∑ i, h i = 0) ∧ (∀ i, w i = 0 → h i = 0) ∧
      (∀ i j, G.Adj i j → h i = 0 ∨ h j = 0) ∧
      (∀ c, form G c w w = b → 0 < form G c w h + form G c h w) := by
  classical
  have bound := active_count peak root S pos indep
  have dim : Module.finrank ℝ (S → ℝ) = Module.finrank ℝ (Option (Active G b w root) → ℝ) := by
    simp
    omega
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (cutMap_inj peak root S pos indep)
  let target : Option (Active G b w root) → ℝ := fun r ↦ match r with
    | none => 0
    | some _ => 1
  obtain ⟨t, ht⟩ := surj target
  have mass : ∑ i, t i = 0 := by simpa [cutMap,dotMap,target] using congrFun ht none
  have rows (c : Active G b w root) : ∑ i : S, t i * monoDegree G c.val w i = 1 := by
    simpa [cutMap,dotMap,target] using congrFun ht (some c)
  refine ⟨extend S t, ?_, ?_, ?_, ?_⟩
  · simpa using (collapse S t (fun _ ↦ 1)).trans (by simpa using mass)
  · intro i hi
    have ni : i ∉ S := fun m ↦ pos i m hi
    simp [extend, ni]
  · intro i j edge
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [extend]
  · intro c hc
    rw [derivative, collapse]
    have one : ∑ i : S, t i * monoDegree G c w i = 1 := by
      cases col : c root
      · exact rows ⟨c,hc,col⟩
      · let a : Active G b w root := ⟨fun x ↦ !(c x), by simpa [form,comp_kernel] using hc,
            by simp [col]⟩
        simpa [a,monoDegree,comp_kernel] using rows a
    rw [one]
    norm_num

/-- A joint maximum of cut floor and squared mass requires at least one
tight bipartition per independent positive-support vertex. -/
theorem optimal_count {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}
    (peak : WeightedExtremum.OptimalPeak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) :
    S.card ≤ Fintype.card (Active G b w root) := by
  by_contra! few
  obtain ⟨h, mass, supp, _, rise⟩ := ascent_of_small_count peak.1 root S pos indep few
  obtain ⟨c, hc, stop⟩ := WeightedExtremum.no_ascent peak h mass supp
  exact (rise c hc).not_ge stop

/-- Distinct degree profiles matter: repetitions of a row from tight cuts differing
on zero-mass vertices (or ties) add nothing to the lower bound. -/
theorem profile_cover_count {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}
    (peak : WeightedExtremum.OptimalPeak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j)
    {P : Type*} [Fintype P] (profile : P → S → ℝ)
    (cover : ∀ c : Active G b w root, ∃ p, ∀ i : S, monoDegree G c.val w i = profile p i) :
    S.card ≤ Fintype.card P := by
  classical
  let row : Option P → S → ℝ
    | none => fun _ ↦ 1
    | some p => profile p
  let L := dotMap row
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro t ht
    apply detect peak.1 root S pos indep t
    · simpa [L, dotMap, row] using congrFun ht none
    · intro c
      obtain ⟨p, hp⟩ := cover c
      simp_rw [hp]
      simpa [L, dotMap, row] using congrFun ht (some p)
  by_contra! few
  have le : S.card ≤ Fintype.card P + 1 := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj
  have dim : Module.finrank ℝ (S → ℝ) = Module.finrank ℝ (Option P → ℝ) := by simp; omega
  let target : Option P → ℝ := fun r ↦ match r with
    | none => 0
    | some _ => 1
  obtain ⟨t,ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj target
  have mass : ∑ i, t i = 0 := by simpa [L,dotMap,row,target] using congrFun ht none
  have rows (c : Active G b w root) : ∑ i : S, t i * monoDegree G c.val w i = 1 := by
    obtain ⟨p,hp⟩ := cover c
    simp_rw [hp]
    simpa [L,dotMap,row,target] using congrFun ht (some p)
  have supp (i : V) (hi : w i = 0) : extend S t i = 0 := by
    have ni : i ∉ S := fun m ↦ pos i m hi
    simp [extend, ni]
  have mass' : ∑ i, extend S t i = 0 := by
    simpa using (collapse S t (fun _ ↦ 1)).trans (by simpa using mass)
  obtain ⟨c,hc,stop⟩ := WeightedExtremum.no_ascent peak (extend S t) mass' supp
  rw [derivative,collapse] at stop
  have hit : ∑ i : S, t i * monoDegree G c w i = 1 := by
    cases col : c root
    · exact rows ⟨c,hc,col⟩
    · let a : Active G b w root := ⟨fun x ↦ !(c x), by simpa [form,comp_kernel] using hc,
          by simp [col]⟩
      simpa [a,monoDegree,comp_kernel] using rows a
  linarith only [stop, hit]

/-- The rank bound uses only the distinct monochromatic neighbor-mass vectors. -/
theorem distinct_profile_count {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}
    (peak : WeightedExtremum.OptimalPeak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) :
    S.card ≤ (univ.image (fun (c : Active G b w root) (i : S) ↦ monoDegree G c.val w i)).card := by
  classical
  let T := univ.image (fun (c : Active G b w root) (i : S) ↦ monoDegree G c.val w i)
  have h := profile_cover_count peak root S pos indep (P := T) (fun p ↦ p.val)
    (fun c ↦ ⟨⟨_,mem_image.mpr ⟨c,mem_univ _,rfl⟩⟩,fun _ ↦ rfl⟩)
  simpa [T] using h

/-- With a nonzero constant averaging identity for the active monochromatic
degrees, the cut measurements alone recover the mass constraint. -/
theorem balanced_count {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : Peak G b w)
    (root : V) (S : Finset V) (pos : ∀ i ∈ S, w i ≠ 0)
    (indep : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j)
    (μ : Active G b w root → ℝ) (k : ℝ) (hk : k ≠ 0)
    (balanced : ∀ i : S, ∑ c, μ c*monoDegree G c.val w i = k) :
    S.card ≤ Fintype.card (Active G b w root) := by
  classical
  let L := dotMap (S := S) (fun (c : Active G b w root) i ↦ monoDegree G c.val w i)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro t ht
    have rows (c : Active G b w root) : ∑ i : S, t i*monoDegree G c.val w i = 0 :=
      congrFun ht c
    apply detect peak root S pos indep t _ rows
    have prod : (∑ i, t i)*k = 0 := by
      calc
        _ = ∑ i, t i*(∑ c, μ c*monoDegree G c.val w i) := by simp_rw [balanced, sum_mul]
        _ = ∑ c, μ c*(∑ i, t i*monoDegree G c.val w i) := by
          simp only [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl
          intro c _
          apply sum_congr rfl
          intros
          ring
        _ = 0 := by simp only [rows, mul_zero, sum_const_zero]
    exact (mul_eq_zero.mp prod).resolve_right hk
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

#print axioms detect
#print axioms active_count
#print axioms optimal_count
#print axioms distinct_profile_count
#print axioms balanced_count
end Erdos23.IndependentRank
