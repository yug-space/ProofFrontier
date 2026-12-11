import PrismCuts
import RealTwins

/-! Balanced prism partitions may divide the mass at every vertex between their two sides. -/
open Finset
open scoped Classical
namespace Erdos23.FractionalPrism
open IndependentFace WeightedExtremum WeightedNeighborhood PrismCuts
variable {V : Type} [Fintype V]

abbrev doubled (G : SimpleGraph V) := G.comap (Sum.elim id id : V ⊕ V → V)
private noncomputable def left (V : Type) [Fintype V] : Finset (V ⊕ V) :=
  univ.filter (fun z ↦ z.isLeft)

private theorem sum_left (g : V ⊕ V → ℝ) :
    ∑ i : left V, g i.val = ∑ i, g (.inl i) := by
  rw [← sum_subtype (left V) (fun _ ↦ Iff.rfl)]
  simp [left,sum_filter,Fintype.sum_sum_type]

private theorem sum_right (g : V ⊕ V → ℝ) :
    ∑ i : ↥((left V)ᶜ), g i.val = ∑ i, g (.inr i) := by
  have comp : (left V)ᶜ = univ.filter (fun z : V ⊕ V ↦ ¬z.isLeft) := by ext z; simp [left]
  rw [← sum_subtype (left V)ᶜ (fun _ ↦ Iff.rfl),comp]
  simp [sum_filter,Fintype.sum_sum_type]

private theorem local_loss (G : SimpleGraph V) (x y z : V → ℝ) (S : Finset (V ⊕ V))
    (inc : V → V ⊕ V) (proj : ∀ i, Sum.elim id id (inc i) = i)
    (mass : ∀ i, Sum.elim x y (inc i) = z i)
    (rows : ∀ g : V ⊕ V → ℝ, (∑ i : S, g i.val) = ∑ i, g (inc i)) :
    value ((doubled G).comap (fun i : S ↦ i.val)) (fun i ↦ Sum.elim x y i.val) ≤ value G z := by
  obtain ⟨c,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c z z)
  let col := c ∘ (Sum.elim id id : V ⊕ V → V)
  have low := value_le ((doubled G).comap (fun i : S ↦ i.val)) (fun i ↦ Sum.elim x y i.val)
    (fun i ↦ col i.val)
  apply low.trans_eq
  change value G z = form G c z z at hit
  rw [hit]
  let f (i j : V ⊕ V) := kernel (doubled G) col i j * Sum.elim x y i * Sum.elim x y j
  change (∑ i : S, ∑ j : S, f i.val j.val) = _
  simp only [rows (f _)]
  rw [rows (fun i ↦ ∑ j, f i (inc j))]
  simp [f,kernel,doubled,col,form,mass,proj]

/-- Ordered mass of failed edges after splitting each original vertex between the two
shores. The two fragments of a vertex can receive different labels. -/
noncomputable def defect (G : SimpleGraph V) (x y : V → ℝ) (l r : V → Fin 4) : ℝ :=
  errorMass (doubled G) (Sum.elim x y) Sum.isLeft (Sum.elim l r)

theorem combined (G : SimpleGraph V) (x y : V → ℝ) (l r : V → Fin 4) :
    5*value (doubled G) (Sum.elim x y) ≤ density (doubled G) (Sum.elim x y) +
      2*defect G x y l r + 2*(value G x + value G y) := by
  classical
  let S := left V
  have c := decompose_four (doubled G) (Sum.elim x y) S (Sum.elim l r)
  have de : (fun a b : V ⊕ V ↦ Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (V ⊕ V)) := Subsingleton.elim _ _
  rw [de] at c
  have L := local_loss G x y x S Sum.inl (fun _ ↦ rfl) (fun _ ↦ rfl) sum_left
  have R := local_loss G x y y Sᶜ Sum.inr (fun _ ↦ rfl) (fun _ ↦ rfl) sum_right
  apply c.trans
  apply add_le_add
  · apply le_of_eq
    congr 2
    unfold defect
    congr 1
    funext i
    cases i <;> simp [S,left]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add L R

private theorem half_bound {G : SimpleGraph V} {b : ℝ} {w : V → ℝ} (peak : OptimalPeak G b w)
    (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) (half : ∑ i, x i = 1/2) : 4*value G x ≤ b := by
  have h : (fun i ↦ 2*x i) ∈ stdSimplex ℝ V :=
    ⟨fun i ↦ mul_nonneg (by norm_num) (nn i),by rw [← mul_sum,half]; norm_num⟩
  have bound := peak.2.2 _ h
  rw [WeightApproximation.value_scale] at bound
  norm_num at bound
  exact bound

/-- On equal-mass fractional shores, every four-label assignment at a normalized
global weighting maximum has at least half the gap between four losses and the density. -/
theorem peak_test {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (split : (fun i ↦ x i+y i) = w) (leftHalf : ∑ i, x i = 1/2) (rightHalf : ∑ i, y i = 1/2)
    (l r : V → Fin 4) : 4*b ≤ density G w + 2*defect G x y l r := by
  have h := combined G x y l r
  unfold doubled at h
  rw [RealTwins.value_sum G x y hx hy,RealTwins.density_sum,split,peak.2.1] at h
  linarith only [h,half_bound peak x hx leftHalf,half_bound peak y hy rightHalf]

/-- A sufficient remaining goal for Erdős 23. Each fragment can have its own label and
every vertex mass can be divided, so exact balance is available for every real weighting. -/
theorem general_of_fractional_cover (paper : LeafBridge.PublishedTails)
    (covers : ∀ (N : ℕ) (H : SaturatedPeak.Witness (2/25) N), SaturatedPeak.SmallerSafe H →
      WeightedObstruction.Conditions H → letI := H.fintype
      ∃ (x y : H.V → ℝ) (l r : H.V → Fin 4), (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
        (fun i ↦ x i+y i) = H.w ∧ (∑ i, x i) = 1/2 ∧ (∑ i, y i) = 1/2 ∧
        density H.graph H.w + 2*defect H.graph x y l r ≤ 8/25) :
    Erdos23.Statements.general := by
  apply (WeightedObstruction.general_iff paper).mpr
  rintro ⟨N,H,small,conditions⟩
  let := H.fintype
  obtain ⟨x,y,l,r,hx,hy,sum,m₁,m₂,bound⟩ := covers N H small conditions
  have h := peak_test H.peak x y hx hy sum m₁ m₂ l r
  linarith only [h,bound,H.above]

#print axioms peak_test
#print axioms general_of_fractional_cover
end Erdos23.FractionalPrism
