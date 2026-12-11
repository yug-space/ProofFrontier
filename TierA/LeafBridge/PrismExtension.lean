import PrismCuts

/-! Quantitative slack from a sparse prism split and the cost of arbitrary vertex extensions. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PrismExtension
open IndependentFace WeightedExtremum WeightedTransfer WeightedNeighborhood MinimalExpansion PrismCuts
variable {V : Type} [Fintype V]

private theorem mass_split (S : Finset V) (w : V → ℝ) :
    (∑ i : S, w i) + (∑ j : ↥(Sᶜ), w j) = ∑ i, w i := by
  rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl),← Finset.sum_subtype Sᶜ (fun _ ↦ Iff.rfl)]
  exact S.sum_add_sum_compl w

/-- The top split gives a seven-percent bound, plus a quadratic penalty for imbalance. -/
theorem core_slack (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) (label : V → Fin 3)
    (ok : ∀ i j, G.Adj i j → ((i ∈ S ↔ j ∈ S) ↔ label i ≠ label j))
    (sparse : 100*density G w ≤ 27*(∑ i, w i)^2)
    (left : Bounded (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i))
    (right : Bounded (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ w j)) :
    500*value G w ≤ 35*(∑ i, w i)^2 + 8*((∑ i : S, w i)-(∑ j : ↥(Sᶜ), w j))^2 := by
  have zero : errorMass G w (fun i ↦ decide (i ∈ S)) label = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases e : G.Adj i j
    · have hh := ok i j e
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all
    · simp [e]
  have glue := decompose G w S label
  rw [zero] at glue
  unfold Bounded at left right
  rw [← mass_split S w] at sparse ⊢
  nlinarith only [glue,left,right,sparse]

private theorem integral_loss (G : SimpleGraph V) :
    ∃ a : ℕ, value G (fun _ ↦ 1) = (a : ℝ) := by
  obtain ⟨c,_,h⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c (fun _ ↦ 1) (fun _ ↦ 1))
  refine ⟨Blowup.loss G c,h.trans ?_⟩
  unfold form kernel Blowup.loss
  push_cast
  simp

/-- An almost-equal unweighted split has the exact seven-percent bound even at odd orders. -/
theorem unit_core_slack (G : SimpleGraph V) (S : Finset V) (label : V → Fin 3)
    (ok : ∀ i j, G.Adj i j → ((i ∈ S ↔ j ∈ S) ↔ label i ≠ label j))
    (sparse : 100*density G (fun _ ↦ 1) ≤ 27*(Fintype.card V : ℝ)^2)
    (balanced : S.card ≤ Sᶜ.card+1 ∧ Sᶜ.card ≤ S.card+1)
    (left : Bounded (G.comap (fun i : S ↦ i.val)) (fun _ ↦ 1))
    (right : Bounded (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun _ ↦ 1)) :
    100*value G (fun _ ↦ 1) ≤ 7*(Fintype.card V : ℝ)^2 := by
  have h := core_slack G (fun _ ↦ 1) S label ok (by simpa using sparse) left right
  obtain ⟨a,ha⟩ := integral_loss G
  simp only [ha,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe] at h ⊢
  have l : (S.card : ℝ) ≤ (Sᶜ.card : ℝ)+1 := by exact_mod_cast balanced.1
  have r : (Sᶜ.card : ℝ) ≤ (S.card : ℝ)+1 := by exact_mod_cast balanced.2
  have near := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
  have bound : 500*a ≤ 35*(Fintype.card V)^2+8 := by
    exact_mod_cast (show 500*(a:ℝ) ≤ 35*(Fintype.card V : ℝ)^2+8 by nlinarith only [near,h])
  suffices small : 100*a ≤ 7*(Fintype.card V)^2 by exact_mod_cast small
  by_contra! large
  have eq : 100*a = 7*(Fintype.card V)^2+1 := by omega
  have cast := congrArg (fun x : ℕ ↦ (x : ZMod 5)) eq
  push_cast at cast
  have ban : ∀ x : ZMod 5, 7*x^2+1 ≠ 0 := by decide
  exact ban _ (cast.symm.trans (by rw [show (100 : ZMod 5) = 0 by decide,zero_mul]))

omit [Fintype V] in
private theorem cross_bound (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (S T : Finset V) : cross G S T w ≤ (∑ i : S, w i)*(∑ j : T, w j) := by
  unfold cross
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum fun j _ ↦ by
    by_cases e : G.Adj i j <;> simp [e,mul_nonneg (nn _) (nn _)]

private theorem form_bound (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (c : V → Bool) : form G c w w ≤ (∑ i, w i)^2 := by
  unfold form
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : G.Adj i j ∧ c i = c j <;> simp [kernel,e,mul_nonneg (nn _) (nn _)]

private theorem attained (G : SimpleGraph V) (w : V → ℝ) :
    ∃ a, form G a w w = value G w := by
  obtain ⟨a,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun a ↦ form G a w w)
  exact ⟨a,hit.symm⟩

/-- For fixed colours on every vertex, the entire extra loss is bounded by every ordered
pair touching the new set. Neither side needs to change its chosen colours. -/
theorem fixed_cut (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset V)
    (c : V → Bool) : form G c w w ≤
    form (G.comap (fun i : S ↦ i.val)) (fun i ↦ c i) (fun i ↦ w i) (fun i ↦ w i) +
    2*(∑ i : S, w i)*(∑ j : ↥(Sᶜ), w j) + (∑ j : ↥(Sᶜ), w j)^2 := by
  let f (i j : V) := kernel G c i j*w i*w j
  have bound (A B : Finset V) :
      (∑ i : A, ∑ j : B, f i j) ≤ (∑ i : A, w i)*(∑ j : B, w j) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases edge : G.Adj i j ∧ c i = c j <;> simp [f,kernel,edge,mul_nonneg (nn _) (nn _)]
  have core : (∑ i : S, ∑ j : S, f i j) =
      form (G.comap (fun i : S ↦ i.val)) (fun i ↦ c i) (fun i ↦ w i) (fun i ↦ w i) := by
    simp only [form,kernel,comap_adj,f]
  change (∑ i, ∑ j, f i j) ≤ _
  rw [← mass_split S (fun i ↦ ∑ j, f i j)]
  simp only [← mass_split S (f _),sum_add_distrib,core]
  nlinarith only [bound S Sᶜ,bound Sᶜ S,bound Sᶜ Sᶜ]

/-- Every colouring of the new vertices works when their mass is at most 1/185 of the
old mass and the old colouring satisfies the seven-percent bound. -/
theorem fixed_cut_bound (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset V)
    (c : V → Bool)
    (core : 100*form (G.comap (fun i : S ↦ i.val)) (fun i ↦ c i) (fun i ↦ w i)
      (fun i ↦ w i) ≤ 7*(∑ i : S, w i)^2)
    (size : 185*(∑ j : ↥(Sᶜ), w j) ≤ ∑ i : S, w i) :
    25*form G c w w ≤ 2*(∑ i, w i)^2 := by
  let n := ∑ i : S, w i
  let k := ∑ j : ↥(Sᶜ), w j
  have hn : 0 ≤ n := sum_nonneg fun i _ ↦ nn i
  have hk : 0 ≤ k := sum_nonneg fun j _ ↦ nn j
  have ratio : 0 ≤ n-185*k := sub_nonneg.mpr size
  have cost := fixed_cut G w nn S c
  rw [← mass_split S w]
  change 25*form G c w w ≤ 2*(n+k)^2
  change 100*_ ≤ 7*n^2 at core
  change form G c w w ≤ _ + 2*n*k + k^2 at cost
  nlinarith only [core,cost,mul_nonneg ratio hn,mul_nonneg ratio hk,sq_nonneg k]

/-- Extending an optimal core cut costs at most the product of the old and new masses
plus the square of the new mass. The new edges are arbitrary. -/
theorem extension (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset V) :
    value G w ≤ value (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i) +
      (∑ i : S, w i)*(∑ j : ↥(Sᶜ), w j) + (∑ j : ↥(Sᶜ), w j)^2 := by
  obtain ⟨a,hit⟩ := attained (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i)
  let b : ↥(Sᶜ) → Bool := fun _ ↦ false
  have h := two_cuts G S w a b
  rw [hit] at h
  have inside := form_bound (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ w j)
    (fun j ↦ nn j) b
  linarith only [h,inside,cross_bound G w nn S Sᶜ,
    abs_nonneg (2*same G S Sᶜ w a b-cross G S Sᶜ w)]

/-- A seven-percent core tolerates arbitrary additional vertices of total mass at most
one eighty-sixth of the core mass, while retaining the sharp Erdős bound. -/
theorem extension_bound (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset V)
    (core : 100*value (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i) ≤ 7*(∑ i : S, w i)^2)
    (size : 86*(∑ j : ↥(Sᶜ), w j) ≤ ∑ i : S, w i) : Bounded G w := by
  let n := ∑ i : S, w i
  let k := ∑ j : ↥(Sᶜ), w j
  have hn : 0 ≤ n := sum_nonneg fun i _ ↦ nn i
  have hk : 0 ≤ k := sum_nonneg fun j _ ↦ nn j
  have ratio : 0 ≤ n-86*k := sub_nonneg.mpr size
  have cost := extension G w nn S
  unfold Bounded
  rw [← mass_split S w]
  change 25*value G w ≤ 2*(n+k)^2
  change 100*_ ≤ 7*n^2 at core
  change value G w ≤ _ + n*k + k^2 at cost
  nlinarith only [core,cost,mul_nonneg ratio hn,mul_nonneg ratio hk,sq_nonneg k]

#print axioms core_slack
#print axioms unit_core_slack
#print axioms fixed_cut_bound
#print axioms extension
#print axioms extension_bound
end Erdos23.PrismExtension
