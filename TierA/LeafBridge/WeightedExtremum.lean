import IndependentFace
import LeafBridge

/-! Reduce an original finite cut target to a lexicographically selected weighted extremum. -/
open Finset Filter Topology
open scoped Classical
namespace Erdos23.WeightedExtremum
open IndependentFace
variable {V : Type} [Fintype V]

noncomputable def value (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun c : V → Bool ↦ form G c w w)

theorem value_le (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) : value G w ≤ form G c w w :=
  inf'_le _ (mem_univ c)

def OptimalPeak (G : SimpleGraph V) (b : ℝ) (w : V → ℝ) : Prop :=
  Peak G b w ∧ value G w = b ∧ ∀ y ∈ stdSimplex ℝ V, value G y ≤ b

theorem exists_optimal_peak (G : SimpleGraph V) (z : V → ℝ) (hz : z ∈ stdSimplex ℝ V) :
    ∃ b w, value G z ≤ b ∧ OptimalPeak G b w := by
  have cont : Continuous (value G) := by
    apply Continuous.finset_inf'_apply
    intro c _
    unfold form
    fun_prop
  obtain ⟨y,hy,opt⟩ := (isCompact_stdSimplex ℝ V).exists_isMaxOn ⟨z,hz⟩ cont.continuousOn
  obtain ⟨w,pw⟩ := exists_peak G (value G y) y hy (value_le G y)
  have lo : value G y ≤ value G w := (le_inf'_iff _ _).mpr (fun c _ ↦ pw.2.1 c)
  exact ⟨_,w,opt hz,pw,le_antisymm (opt pw.1) lo,fun x hx ↦ opt hx⟩

/-- At a primary maximum every feasible direction has a tight cut of nonpositive slope. -/
theorem no_ascent {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (h : V → ℝ) (sumZero : ∑ i, h i=0) (supp : ∀ i, w i=0 → h i=0) :
    ∃ c, form G c w w=b ∧ form G c w h + form G c h w ≤ 0 := by
  classical
  obtain ⟨⟨hw,low,_⟩,_,opt⟩ := peak
  by_contra! all
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have improving : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c, b < form G c (shift w h t) (shift w h t) := by
    rw [Filter.eventually_all]
    intro c
    by_cases eq : form G c w w=b
    · let s := form G c w h + form G c h w
      have slope : 0 < s := all c eq
      have cont : Continuous (fun t : ℝ ↦ s+t*form G c h h) := by fun_prop
      have near := cont.continuousAt (x := (0:ℝ)) |>.eventually
        (lt_mem_nhds (by simpa using slope : 0<s+0*form G c h h))
      filter_upwards [positive, near.filter_mono nhdsWithin_le_nhds] with t ht hg
      rw [expansion,eq]
      dsimp [s] at hg
      nlinarith only [mul_pos ht hg]
    have pos := lt_of_le_of_ne (low c) (Ne.symm eq)
    have cont : Continuous (fun t : ℝ ↦ form G c (shift w h t) (shift w h t)) := by
      unfold form shift; fun_prop
    have hs : shift w h 0 = w := funext fun i ↦ by simp [shift]
    exact (cont.continuousAt (x := (0:ℝ)) |>.eventually
      (lt_mem_nhds (by simpa only [hs] using pos :
        b < form G c (shift w h 0) (shift w h 0)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,nonneg,cuts⟩ := ((shift_nonnegative hw supp).and improving).exists
  have simplex : shift w h t ∈ stdSimplex ℝ V :=
    ⟨nonneg, by simp [shift, sum_add_distrib, ← mul_sum, sumZero, hw.2]⟩
  obtain ⟨c,_,hit⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (V → Bool)))
    univ_nonempty (fun c ↦ form G c (shift w h t) (shift w h t))
  exact (not_lt_of_ge (opt _ simplex)) (lt_of_lt_of_eq (cuts c) hit.symm)

private theorem uniform_form (G : SimpleGraph V) (c : V → Bool) (t : ℝ) :
    form G c (fun _ ↦ t) (fun _ ↦ t) = t^2 * (Blowup.loss G c : ℝ) := by
  classical
  unfold form Blowup.loss
  push_cast
  simp only [mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases e : G.Adj u v ∧ c u = c v <;> simp [kernel,e]; ring

/-- Failure of the ordinary conjecture on this graph gives a true weighted maximizer
above 2/25, with the additional squared-mass extremality on its cut superlevel set. -/
theorem from_bad (G : SimpleGraph V) (n : ℕ) (hn : 0<n) (hc : Fintype.card V=5*n)
    (bad : ¬ LeafBridge.Good G n) : ∃ b w, 2/25 < b ∧ OptimalPeak G b w := by
  classical
  let N : ℝ := Fintype.card V
  have np : 0<N := by dsimp [N]; exact_mod_cast (show 0<Fintype.card V by omega)
  let z : V → ℝ := fun _ ↦ N⁻¹
  have hz : z ∈ stdSimplex ℝ V := ⟨fun i ↦ inv_nonneg.mpr np.le, by
    simp [z, N, ne_of_gt (show (0:ℝ)<Fintype.card V from np)]⟩
  obtain ⟨b,w,low,peak⟩ := exists_optimal_peak G z hz
  obtain ⟨c,_,achieves⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (V → Bool)))
    univ_nonempty (fun c ↦ form G c z z)
  have badcut : 2*n^2 < Blowup.loss G c := by
    by_contra! small
    exact bad ((LeafBridge.good_iff G n).2 ⟨c,small⟩)
  have bound : (2:ℝ)*(n:ℝ)^2 < (Blowup.loss G c : ℝ) := by exact_mod_cast badcut
  change value G z = form G c z z at achieves
  rw [achieves, uniform_form] at low
  have nc : N=5*(n:ℝ) := by dsimp [N]; exact_mod_cast hc
  refine ⟨b,w,lt_of_lt_of_le ?_ low,peak⟩
  rw [inv_pow, ← div_eq_inv_mul]
  apply (lt_div_iff₀ (sq_pos_of_pos np)).mpr
  rw [nc]
  nlinarith only [bound]

#print axioms exists_optimal_peak
#print axioms no_ascent
#print axioms from_bad
end Erdos23.WeightedExtremum
