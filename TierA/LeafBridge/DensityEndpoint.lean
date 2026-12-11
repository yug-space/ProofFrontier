import WeightApproximation

/-! Strict density endpoints from the positive support of a strict weighted violation. -/
open Filter Finset Topology
open scoped Classical
namespace Erdos23.DensityEndpoint
open IndependentFace WeightedExtremum WeightedNeighborhood WeightApproximation
variable {V : Type} [Fintype V]

private noncomputable def deviation (G : SimpleGraph V) (q : ℝ) (w : V → ℝ) : ℝ :=
  density G w - q*(∑ i, w i)^2

private theorem sum_shift (w y : V → ℝ) (s : ℝ) :
    (∑ i, shift w y s i) = (∑ i, w i) + s*(∑ i, y i) := by
  simp [shift,sum_add_distrib,mul_sum]

private theorem symmetric (G : SimpleGraph V) (q : ℝ) (w y : V → ℝ) (s : ℝ) :
    deviation G q (shift w y s) + deviation G q (shift w y (-s)) =
    2*deviation G q w + 2*s^2*deviation G q y := by
  unfold deviation
  simp only [density_eq,expansion,sum_shift]
  ring

private def Bad (G : SimpleGraph V) (z : V → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (2/25)*(∑ i, z i)^2 < value G z

private theorem two_perturbations (G : SimpleGraph V) (w y : V → ℝ) (pos : ∀ i, 0 < w i)
    (hw : w ∈ stdSimplex ℝ V) (bad : 2/25 < value G w) :
    ∃ s : ℝ, 0 < s ∧ Bad G (shift w y s) ∧ Bad G (shift w y (-s)) := by
  have near (a : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, Bad G (shift w y (a*s)) := by
    have nonneg : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, 0 ≤ shift w y (a*s) i := by
      rw [Filter.eventually_all]
      intro i
      have cont : Continuous (fun s : ℝ ↦ shift w y (a*s) i) := by unfold shift; fun_prop
      have gt := (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0:ℝ)) 0).eventually_lt
        cont.continuousAt (by simpa [shift] using pos i)
      exact gt.mono (fun _ h ↦ h.le)
    have left : Continuous (fun s : ℝ ↦ (2/25 : ℝ)*(∑ i, shift w y (a*s) i)^2) := by
      unfold shift; fun_prop
    have right : Continuous (fun s : ℝ ↦ value G (shift w y (a*s))) := by
      unfold shift; fun_prop
    have atzero : shift w y 0 = w := funext fun i ↦ by simp [shift]
    exact nonneg.and (left.continuousAt.eventually_lt right.continuousAt
      (by simpa [atzero,hw.2] using bad))
  have signs : ∀ᶠ s : ℝ in 𝓝[>] 0, Bad G (shift w y s) ∧ Bad G (shift w y (-s)) := by
    simpa only [one_mul,neg_one_mul] using
      (((near 1).and (near (-1))).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have positive : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := self_mem_nhdsWithin
  exact (positive.and signs).exists

private noncomputable def atom (v : V) (i : V) : ℝ := if i = v then 1 else 0

private theorem mass_atom (i : V) : ∑ j, atom i j = 1 := by classical simp [atom]

private theorem atom_edge (G : SimpleGraph V) (i j : V) :
    form G (fun _ ↦ false) (atom i) (atom j) = adj G i j := by
  classical
  simp [form,atom,adj,kernel,mul_ite]

/-- Closed homogeneous density tails already imply strict endpoints for a positive
simplex weighting with a strict violation of the cut target. -/
theorem strict_band (G : SimpleGraph V) (w : V → ℝ) (pos : ∀ i, 0 < w i)
    (hw : w ∈ stdSimplex ℝ V) (bad : 2/25 < value G w)
    (closed : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (2/25)*(∑ i, z i)^2 < value G z →
      (2486/10000)*(∑ i, z i)^2 ≤ density G z ∧
      density G z ≤ (3197/10000)*(∑ i, z i)^2) :
    2486/10000 < density G w ∧ density G w < 3197/10000 := by
  classical
  obtain ⟨u,v,edge⟩ : ∃ u v, G.Adj u v := by
    by_contra! empty
    have no : density G w = 0 := by simp [density,deg,adj,empty]
    have lower := value_le G w (fun _ ↦ false)
    rw [← density_eq,no] at lower
    linarith
  have posQ (z : V → ℝ) (hz : Bad G z) : 0 ≤ deviation G (2486/10000) z :=
    sub_nonneg.mpr (closed z hz.1 hz.2).1
  have negQ (z : V → ℝ) (hz : Bad G z) : deviation G (3197/10000) z ≤ 0 :=
    sub_nonpos.mpr (closed z hz.1 hz.2).2
  constructor
  · obtain ⟨s,hs,p,m⟩ := two_perturbations G w (atom u) pos hw bad
    have curve := symmetric G (2486/10000) w (atom u) s
    have sign := add_nonneg (posQ _ p) (posQ _ m)
    rw [curve] at sign
    have vertex : deviation G (2486/10000) (atom u) = -(2486/10000) := by
      simp [deviation,density_eq,atom_edge,adj,mass_atom]
    rw [vertex] at sign
    unfold deviation at sign
    rw [hw.2] at sign
    nlinarith only [sign,sq_pos_of_pos hs]
  · let y := shift (atom u) (atom v) 1
    obtain ⟨s,hs,p,m⟩ := two_perturbations G w y pos hw bad
    have curve := symmetric G (3197/10000) w y s
    have sign := add_nonpos (negQ _ p) (negQ _ m)
    rw [curve] at sign
    have pair : deviation G (3197/10000) y = 2-4*(3197/10000) := by
      simp [deviation,y,density_eq,expansion,atom_edge,adj,edge,edge.symm,sum_shift,mass_atom]
      ring
    rw [pair] at sign
    unfold deviation at sign
    rw [hw.2] at sign
    nlinarith only [sign,sq_pos_of_pos hs]

#print axioms strict_band
end Erdos23.DensityEndpoint
