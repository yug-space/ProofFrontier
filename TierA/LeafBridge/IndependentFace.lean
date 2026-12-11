import Blowup
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-! Reweighting on independent sets of a finite triangle-free counterexample. -/
open Finset Filter Topology
open scoped Classical
namespace Erdos23.IndependentFace

variable {V : Type} [Fintype V]

noncomputable def kernel (G : SimpleGraph V) (c : V → Bool) (u v : V) : ℝ :=
  if G.Adj u v ∧ c u = c v then 1 else 0

noncomputable def form (G : SimpleGraph V) (c : V → Bool) (x y : V → ℝ) : ℝ :=
  ∑ u, ∑ v, kernel G c u v * x u * y v

def squareMass (x : V → ℝ) : ℝ := ∑ u, (x u)^2

def shift (w h : V → ℝ) (t : ℝ) (u : V) := w u + t*h u

theorem expansion (G : SimpleGraph V) (c : V → Bool) (w h : V → ℝ) (t : ℝ) :
    form G c (shift w h t) (shift w h t) = form G c w w +
      t*(form G c w h + form G c h w) + t^2*form G c h h := by
  unfold form shift
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem mass_shift (w h : V → ℝ) (t : ℝ) :
    squareMass (shift w h t) = squareMass w + 2*t*(∑ u, w u*h u) + t^2*squareMass h := by
  unfold squareMass shift
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Among weights achieving the cut floor b, pick one with greatest squared mass. -/
def Peak (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) : Prop :=
  w ∈ stdSimplex ℝ V ∧ (∀ c, b ≤ form G c w w) ∧
    ∀ z ∈ stdSimplex ℝ V, (∀ c, b ≤ form G c z z) → squareMass z ≤ squareMass w

theorem exists_peak (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V)
    (floor : ∀ c, b ≤ form G c w w) : ∃ z, Peak G b z := by
  let S := stdSimplex ℝ V ∩ ⋂ c : V → Bool, {z | b ≤ form G c z z}
  have closed (c : V → Bool) : IsClosed {z | b ≤ form G c z z} := by
    apply isClosed_le continuous_const
    unfold form
    fun_prop
  have compact : IsCompact S := (isCompact_stdSimplex ℝ V).inter_right (isClosed_iInter closed)
  have mem (z : V → ℝ) : z ∈ S ↔ z ∈ stdSimplex ℝ V ∧ ∀ c, b ≤ form G c z z := by simp [S]
  have cs : Continuous (squareMass (V := V)) := by unfold squareMass; fun_prop
  obtain ⟨z,hz,maximal⟩ := compact.exists_isMaxOn ⟨w,(mem w).mpr ⟨hw,floor⟩⟩ cs.continuousOn
  exact ⟨z,(mem z).mp hz |>.1,(mem z).mp hz |>.2,fun y hy hy' ↦ maximal ((mem y).mpr ⟨hy,hy'⟩)⟩

/-- A direction supported on positive weights remains feasible for small positive steps. -/
theorem shift_nonnegative {w h : V → ℝ} (hw : w ∈ stdSimplex ℝ V)
    (supported : ∀ i, w i = 0 → h i = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ shift w h t i := by
  rw [Filter.eventually_all]
  intro i
  by_cases eq : w i=0
  · exact .of_forall fun t ↦ by simp [shift,eq,supported i eq]
  have pos : 0 < w i := lt_of_le_of_ne (hw.1 i) (Ne.symm eq)
  have cont : Continuous (fun t : ℝ ↦ shift w h t i) := by unfold shift; fun_prop
  have tmp := cont.continuousAt (x := (0:ℝ)) |>.eventually (lt_mem_nhds (by simpa [shift] using pos : 0 < shift w h 0 i))
  exact (tmp.filter_mono nhdsWithin_le_nhds).mono fun _ hh ↦ le_of_lt hh

/-- A feasible transfer increasing squared mass must decrease a tight cut to
first or second order. This permits directions with edges in their support. -/
theorem second_order {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : Peak G b w) (h : V → ℝ)
    (zeroSum : ∑ i, h i = 0) (supported : ∀ i, w i = 0 → h i = 0)
    (nonzero : ∃ i, h i ≠ 0) (orient : 0 ≤ ∑ i, w i*h i) :
    ∃ c, form G c w w = b ∧ (form G c w h + form G c h w < 0 ∨
      (form G c w h + form G c h w = 0 ∧ form G c h h < 0)) := by
  obtain ⟨hw,floor,maximum⟩ := peak
  by_contra contrary
  have weights := shift_nonnegative hw supported
  have cuts : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c, b ≤ form G c (shift w h t) (shift w h t) := by
    rw [Filter.eventually_all]
    intro c
    by_cases eq : form G c w w=b
    · let slope := form G c w h + form G c h w
      let q := form G c h h
      have slow : 0 ≤ slope := le_of_not_gt (fun neg ↦ contrary ⟨c,eq,Or.inl neg⟩)
      by_cases flat : slope = 0
      · have convex : 0 ≤ q := le_of_not_gt (fun neg ↦ contrary ⟨c,eq,Or.inr ⟨flat,neg⟩⟩)
        exact .of_forall fun t ↦ by
          rw [expansion, eq]
          change b ≤ b + t*slope + t^2*q
          rw [flat]
          nlinarith only [mul_nonneg (sq_nonneg t) convex]
      have pos : 0 < slope := lt_of_le_of_ne slow (Ne.symm flat)
      have cont : Continuous (fun t : ℝ ↦ slope + t*q) := by fun_prop
      have eventuallyPos := cont.continuousAt (x := (0:ℝ)) |>.eventually
        (lt_mem_nhds (by simpa using pos : 0 < slope + 0*q))
      filter_upwards [eventuallyPos.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with t ht ht'
      rw [expansion, eq]
      change b ≤ b + t*slope + t^2*q
      nlinarith only [mul_pos (show 0<t from ht') ht]
    have pos := lt_of_le_of_ne (floor c) (Ne.symm eq)
    have cont : Continuous (fun t : ℝ ↦ form G c (shift w h t) (shift w h t)) := by
      unfold form shift; fun_prop
    have hs : shift w h 0 = w := funext fun i ↦ by simp [shift]
    have tmp := cont.continuousAt (x := (0:ℝ)) |>.eventually
      (lt_mem_nhds (by simpa only [hs] using pos :
        b < form G c (shift w h 0) (shift w h 0)))
    exact (tmp.filter_mono nhdsWithin_le_nhds).mono fun _ hh ↦ le_of_lt hh
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hw',hc⟩ := (positive.and (weights.and cuts)).exists
  have ht' : 0<t := ht
  have simplex : shift w h t ∈ stdSimplex ℝ V :=
    ⟨hw', by simp [shift, sum_add_distrib, ← mul_sum, zeroSum, hw.2]⟩
  have upper := maximum _ simplex hc
  obtain ⟨i,hi⟩ := nonzero
  have mass : 0 < squareMass h := by
    apply sum_pos'
    · intros; positivity
    · exact ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  rw [mass_shift] at upper
  nlinarith only [upper, mul_pos (sq_pos_of_pos ht') mass, mul_nonneg ht'.le orient]

/-- If opposite signs never occur across an edge, the quadratic term on
every cut is nonnegative, so a tight cut must drop to first order. -/
theorem signed_descent {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : Peak G b w) (h : V → ℝ)
    (zeroSum : ∑ i, h i = 0) (supported : ∀ i, w i = 0 → h i = 0)
    (aligned : ∀ u v, G.Adj u v → 0 ≤ h u * h v)
    (nonzero : ∃ i, h i ≠ 0) (orient : 0 ≤ ∑ i, w i*h i) :
    ∃ c, form G c w w = b ∧ form G c w h + form G c h w < 0 := by
  obtain ⟨c,tight,neg | ⟨_,curved⟩⟩ := second_order peak h zeroSum supported nonzero orient
  · exact ⟨c,tight,neg⟩
  · have convex : 0 ≤ form G c h h := by
      unfold form
      apply sum_nonneg
      intro u _
      apply sum_nonneg
      intro v _
      by_cases e : G.Adj u v ∧ c u = c v
      · simpa [kernel,e] using aligned u v e.1
      · simp [kernel,e]
    exact (curved.not_ge convex).elim

/-- Every nonzero independent-support transfer pointing toward larger squared mass
strictly lowers some cut already at the floor. The weights outside the support stay fixed. -/
theorem descent {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : Peak G b w) (h : V → ℝ)
    (zeroSum : ∑ i, h i = 0) (supported : ∀ i, w i = 0 → h i = 0)
    (independent : ∀ u v, G.Adj u v → h u = 0 ∨ h v = 0)
    (nonzero : ∃ i, h i ≠ 0) (orient : 0 ≤ ∑ i, w i*h i) :
    ∃ c, form G c w w = b ∧ form G c w h + form G c h w < 0 := by
  apply signed_descent peak h zeroSum supported _ nonzero orient
  intro u v e
  rcases independent u v e with hu | hv <;> simp [*]

#print axioms second_order
#print axioms signed_descent
#print axioms exists_peak
#print axioms descent
end Erdos23.IndependentFace
