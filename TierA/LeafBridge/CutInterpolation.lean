import WeightedTransfer

/-! Interpolating two vertex weightings while retaining a single binary cut. -/
open Finset
open scoped Classical
namespace Erdos23.CutInterpolation
open IndependentFace WeightedNeighborhood WeightedExtremum
variable {V : Type} [Fintype V]

def mix (x y : V → ℝ) (t : ℝ) (i : V) := (1-t)*x i+t*y i

theorem simplex {x y : V → ℝ} (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : mix x y t ∈ stdSimplex ℝ V := by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i))
    (mul_nonneg ht.1 (hy.1 i)),?_⟩
  simp only [mix,sum_add_distrib,←mul_sum,hx.2,hy.2,mul_one,sub_add_cancel]

/-- The correction to linear interpolation is exactly the quadratic form on
the change in vertex weights. This is an identity for every cut. -/
theorem interpolation (G : SimpleGraph V) (c : V → Bool) (x y : V → ℝ) (t : ℝ) :
    form G c (mix x y t) (mix x y t) + t*(1-t)*form G c (x-y) (x-y) =
      (1-t)*form G c x x + t*form G c y y := by
  unfold form
  simp only [mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [mix,Pi.sub_apply]
  ring

/-- If the varying vertices are independent, every cut and the edge density
interpolate linearly. The optimal cut may still change in the interior. -/
def IndependentChange (G : SimpleGraph V) (x y : V → ℝ) :=
  ∀ i j, G.Adj i j → x i=y i ∨ x j=y j

theorem affine (G : SimpleGraph V) (c : V → Bool) {x y : V → ℝ}
    (ind : IndependentChange G x y) (t : ℝ) :
    form G c (mix x y t) (mix x y t) = (1-t)*form G c x x+t*form G c y y := by
  have zero : form G c (x-y) (x-y)=0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases e : G.Adj i j
    · rcases ind i j e with h|h <;> simp [h]
    · simp [kernel,e]
  simpa only [zero,mul_zero,add_zero] using interpolation G c x y t

theorem density_affine (G : SimpleGraph V) {x y : V → ℝ} (ind : IndependentChange G x y)
    (t : ℝ) : density G (mix x y t) = (1-t)*density G x+t*density G y := by
  simpa only [WeightApproximation.density_eq] using affine G (fun _ ↦ false) ind t

private theorem agrees (G : SimpleGraph V) (a c : V → Bool) (x : V → ℝ)
    (h : ∀ i, x i ≠ 0 → c i = a i) : form G c x x = form G a x x := by
  unfold form
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases xi : x i=0
  · simp [xi]
  by_cases xj : x j=0
  · simp [xj]
  simp [kernel,h i xi,h j xj]

/-- Endpoint-optimal cuts can be joined if they agree on the overlap of their
supports. Edges between oppositely varying vertices are the only ones that can
contribute negative curvature. -/
theorem compatible (G : SimpleGraph V) {x y : V → ℝ} (a b : V → Bool)
    (left : form G a x x=value G x) (right : form G b y y=value G y)
    (overlap : ∀ i, x i ≠ 0 → y i ≠ 0 → a i=b i)
    (aligned : ∀ i j, G.Adj i j → 0 ≤ (x i-y i)*(x j-y j)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    value G (mix x y t) ≤ (1-t)*value G x+t*value G y := by
  let c (i : V) := if x i=0 then b i else a i
  have l := agrees G a c x (fun i h ↦ by simp [c,h])
  have r := agrees G b c y (fun i h ↦ by
    by_cases z : x i=0
    · simp [c,z]
    · simpa [c,z] using overlap i z h)
  have pos : 0 ≤ form G c (x-y) (x-y) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    by_cases e : G.Adj i j ∧ c i=c j
    · simpa [kernel,e] using aligned i j e.1
    · simp [kernel,e]
  have eq := interpolation G c x y t
  rw [l,r,left,right] at eq
  linarith only [eq,value_le G (mix x y t) c,
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) pos]

/-- Two branches meeting only at one vertex can always orient their optimal
cuts to match there. Each branch may have arbitrary internal structure. -/
theorem one_terminal (G : SimpleGraph V) {x y : V → ℝ} (r : V)
    (single : ∀ i, x i≠0 → y i≠0 → i=r)
    (aligned : ∀ i j, G.Adj i j → 0≤(x i-y i)*(x j-y j)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    value G (mix x y t) ≤ (1-t)*value G x+t*value G y := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun a ↦ form G a x x)
  obtain ⟨b,_,hb⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun b ↦ form G b y y)
  change value G y = form G b y y at hb
  by_cases eq : a r=b r
  · exact compatible G a b ha.symm hb.symm (fun i xi yi ↦ single i xi yi ▸ eq) aligned t ht
  · apply compatible G a (fun i ↦ !(b i)) ha.symm _ _ aligned t ht
    · simpa [form,kernel] using hb.symm
    · intro i xi yi
      rw [single i xi yi]
      exact Bool.eq_not_of_ne eq

/-- A cut satisfies the homogeneous budget throughout a finitely generated
cone of weights whenever its bilinear cost meets the budget on every generator
pair. This is the quadratic coefficient check used on a subdivided simplex. -/
theorem cone_bound {I : Type} [Fintype I] (G : SimpleGraph V) (c : V → Bool)
    (x : I → V → ℝ) (p : I → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (corners : ∀ i j, 25*form G c (x i) (x j) ≤ 2*(∑ v, x i v)*(∑ v, x j v)) :
    WeightedTransfer.Bounded G (fun v ↦ ∑ i, p i*x i v) := by
  let z (v : V) := ∑ i, p i*x i v
  have expand : form G c z z = ∑ i, ∑ j, p i*p j*form G c (x i) (x j) := by
    unfold form z
    simp only [mul_sum,sum_mul]
    simp_rw [sum_comm (f := fun (v : V) (i : I) ↦ _)]
    conv_lhs => rw [sum_comm]
    repeat' apply sum_congr rfl <;> intro _ _
    ring
  let M (i : I) := ∑ v, x i v
  have mass : (∑ v, z v) = ∑ i, p i*(∑ v, x i v) := by
    unfold z
    rw [sum_comm]
    simp only [mul_sum]
  change 25*value G z ≤ 2*(∑ v, z v)^2
  apply (mul_le_mul_of_nonneg_left (value_le G z c) (by norm_num : (0:ℝ) ≤ 25)).trans
  rw [expand,mass,pow_two]
  change _ ≤ 2*((∑ i, p i*M i)*(∑ i, p i*M i))
  simp only [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have bound := mul_le_mul_of_nonneg_left (corners i j) (mul_nonneg (nonneg i) (nonneg j))
  dsimp only [M]
  linarith only [bound]

#print axioms cone_bound
#print axioms affine
#print axioms density_affine
#print axioms compatible
#print axioms one_terminal
end Erdos23.CutInterpolation
