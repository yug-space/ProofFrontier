import WeightedExtremum

/-! Removing zero-weight vertices preserves the two extremal properties. -/
open Finset
open scoped Classical
namespace Erdos23.PositiveSupport
open IndependentFace WeightedExtremum
variable {V : Type} [Fintype V]

private noncomputable def extend {A : Type} [Zero A] (S : Finset V) (x : S → A) (i : V) : A :=
  if hi : i ∈ S then x ⟨i,hi⟩ else 0

omit [Fintype V] in
private theorem on_set {A : Type} [Zero A] (S : Finset V) (x : S → A) (i : S) :
    extend S x i = x i := by simp [extend]

private theorem sum_restrict (S : Finset V) (f : V → ℝ) (off : ∀ i ∉ S, f i = 0) :
    ∑ i, f i = ∑ i : S, f i := by
  rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl) f]
  exact (sum_subset (subset_univ S) (fun i _ hi ↦ off i hi)).symm

private theorem form_restrict (G : SimpleGraph V) (S : Finset V) (x : V → ℝ)
    (off : ∀ i ∉ S, x i = 0) (c : V → Bool) :
    form G c x x = form (G.comap (fun i : S ↦ i.val)) (fun i ↦ c i) (fun i ↦ x i) (fun i ↦ x i) := by
  unfold form
  rw [sum_restrict S _ (fun i hi ↦ by simp [off i hi])]
  apply sum_congr rfl
  intro i _
  exact sum_restrict S _ (fun j hj ↦ by simp [off j hj])

theorem value_restrict (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) (off : ∀ i ∉ S, x i = 0) :
    value G x = value (G.comap (fun i : S ↦ i.val)) (fun i ↦ x i) := by
  apply le_antisymm
  · apply (le_inf'_iff _ _).2
    intro c _
    let ext (i : V) : Bool := if hi : i ∈ S then c ⟨i,hi⟩ else false
    have eq : (fun i : S ↦ ext i.val) = c := funext fun i ↦ by simp [ext]
    simpa only [form_restrict G S x off ext, eq] using value_le G x ext
  · apply (le_inf'_iff _ _).2
    intro c _
    rw [form_restrict G S x off c]
    exact value_le _ _ _

/-- Count tight cuts on the actual support, where zero-weight vertices cannot
create extra cuts by taking either colour freely. -/
theorem restrict_peak {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (S : Finset V) (off : ∀ i ∉ S, w i = 0) :
    OptimalPeak (G.comap (fun i : S ↦ i.val)) b (fun i ↦ w i) := by
  obtain ⟨⟨hw,_,secondary⟩,eq,primary⟩ := peak
  have val := (value_restrict G S w off).symm.trans eq
  have extOff (y : S → ℝ) : ∀ i ∉ S, extend S y i = 0 := fun i hi ↦ by simp [extend,hi]
  have extOn (y : S → ℝ) : (fun i : S ↦ extend S y i.val) = y := funext (on_set S y)
  have feasible (y : S → ℝ) (hy : y ∈ stdSimplex ℝ S) : extend S y ∈ stdSimplex ℝ V := by
    constructor
    · intro i
      by_cases hi : i ∈ S
      · simpa [extend,hi] using hy.1 ⟨i,hi⟩
      · simp [extend,hi]
    · rw [sum_restrict S _ (extOff y), extOn]
      exact hy.2
  have extValue (y : S → ℝ) : value G (extend S y) = value (G.comap (fun i : S ↦ i.val)) y := by
    rw [value_restrict G S _ (extOff y), extOn]
  refine ⟨⟨⟨fun i ↦ hw.1 i, (sum_restrict S w off).symm.trans hw.2⟩,
    fun c ↦ val ▸ value_le _ _ c, ?_⟩, val, ?_⟩
  · intro y hy floor
    have lower : b ≤ value (G.comap (fun i : S ↦ i.val)) y := (le_inf'_iff _ _).mpr fun c _ ↦ floor c
    have bound := secondary _ (feasible y hy) (fun c ↦ (lower.trans_eq (extValue y).symm).trans (value_le _ _ c))
    unfold squareMass at *
    rw [sum_restrict S _ (fun i hi ↦ by simp [extOff y i hi]),
      sum_restrict S (fun i ↦ w i ^ 2) (fun i hi ↦ by simp [off i hi])] at bound
    simpa only [on_set] using bound
  · intro y hy
    rw [← extValue]
    exact primary _ (feasible y hy)

#print axioms restrict_peak
end Erdos23.PositiveSupport
