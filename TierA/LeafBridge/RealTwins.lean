import HomDefect
import IndependentDeletion
import WeightApproximation

/-! Exact compression of independent twin classes of arbitrary nonnegative real masses. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.RealTwins
open IndependentFace WeightedExtremum IndependentDeletion HomDefect WeightedNeighborhood
variable {V U : Type} [Fintype V] [Fintype U]

/-- Every target cut has exactly its pullback cost, with the weight in each fibre summed. -/
theorem form_comap (K : SimpleGraph U) (f : V → U) (w : V → ℝ) (c : U → Bool) :
    form (K.comap f) (c ∘ f) w w = form K c (load f w) (load f w) := by
  rw [row_form K,sum_load]
  simp_rw [sum_load]
  rw [row_form]
  rfl

omit [Fintype U] in
private theorem round_one (K : SimpleGraph U) (f : V → U) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (c : V → Bool) (v : U) : ∃ d : V → Bool,
      form (K.comap f) d w w ≤ form (K.comap f) c w w ∧
      (∀ x, f x ≠ v → d x = c x) ∧ ∃ b, ∀ x, f x = v → d x = b := by
  let S := univ.filter (fun x ↦ f x ≠ v)
  let G := K.comap f
  let c₀ := fun x : S ↦ c x.val
  let a := cheaper G S w c₀
  let d := joined S c₀ a
  have label (i : Outside S) : f i.val = v := by simpa [S] using i.property
  have edgeless (i j : Outside S) : ¬G.Adj i j := by simp [G,label]
  have same (i j : Outside S) : a i = a j := by
    have sides (b : Bool) : side G S w c₀ i b = side G S w c₀ j b := by
      unfold side
      simp only [G,comap_adj,label]
    simp only [a,cheaper,sides]
  refine ⟨d,minimizes_reinsertion G S w nn c₀ edgeless c (fun _ ↦ rfl),?_,?_⟩
  · intro x ne
    have mem : x ∈ S := by simp [S,ne]
    simp [d,joined,mem,c₀]
  · by_cases occupied : ∃ x, f x = v
    · obtain ⟨p,eq⟩ := occupied
      have out : p ∉ S := by simp [S,eq]
      refine ⟨a ⟨p,out⟩,fun x hx ↦ ?_⟩
      have ox : x ∉ S := by simp [S,hx]
      simpa only [d,joined,dif_neg ox] using same ⟨x,ox⟩ ⟨p,out⟩
    · exact ⟨false,fun x hx ↦ (occupied ⟨x,hx⟩).elim⟩

/-- Any cut on the split vertices can be rounded to a target cut, even with empty fibres
or with zero weights. -/
theorem round (K : SimpleGraph U) (f : V → U) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (c : V → Bool) : ∃ a : U → Bool, form K a (load f w) (load f w) ≤ form (K.comap f) c w w := by
  let cost (d : V → Bool) := form (K.comap f) d w w
  have processed (s : Finset U) : ∃ d, cost d ≤ cost c ∧
      ∀ u ∈ s, ∃ b, ∀ x, f x = u → d x = b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨c,le_rfl,by simp⟩
    | insert u s hu ih =>
      obtain ⟨d,low,uniform⟩ := ih
      obtain ⟨e,better,others,one⟩ := round_one K f w nn d u
      refine ⟨e,better.trans low,fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl|inside
      · exact one
      · obtain ⟨b,consistent⟩ := uniform j inside
        exact ⟨b,fun x eq ↦ (others x (fun clash ↦ hu (clash ▸ eq ▸ inside))).trans
          (consistent x eq)⟩
  obtain ⟨d,low,uniform⟩ := processed univ
  let a (u : U) := (uniform u (mem_univ u)).choose
  have agrees : d = a ∘ f := funext fun x ↦ (uniform (f x) (mem_univ _)).choose_spec x rfl
  refine ⟨a,?_⟩
  rw [← form_comap,← agrees]
  exact low

private theorem attained {X : Type} [Fintype X] (G : SimpleGraph X) (w : X → ℝ) :
    ∃ c, form G c w w = value G w := by
  obtain ⟨c,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (X → Bool))) univ_nonempty
    (fun c ↦ form G c w w)
  exact ⟨c,hit.symm⟩

/-- Exact real-weighted compression for any pullback of a simple graph. -/
theorem value_comap (K : SimpleGraph U) (f : V → U) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    value (K.comap f) w = value K (load f w) := by
  obtain ⟨a,ha⟩ := attained K (load f w)
  obtain ⟨c,hc⟩ := attained (K.comap f) w
  obtain ⟨b,low⟩ := round K f w nn c
  refine le_antisymm ((value_le _ _ (a ∘ f)).trans_eq ((form_comap K f w a).trans ha)) ?_
  exact (value_le _ _ b).trans (low.trans_eq hc)

/-- The ordered edge density has the same compression identity, even for signed weights. -/
theorem density_comap (K : SimpleGraph U) (f : V → U) (w : V → ℝ) :
    density (K.comap f) w = density K (load f w) := by
  rw [WeightApproximation.density_eq,WeightApproximation.density_eq]
  exact form_comap K f w (fun _ ↦ false)

theorem load_sum (x y : V → ℝ) :
    load (Sum.elim id id : V ⊕ V → V) (Sum.elim x y) = (fun i ↦ x i+y i) := by
  funext i
  have one (z : V → ℝ) : (∑ a, if a = i then z a else 0) = z i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  simp only [load,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,id_eq]
  exact congrArg₂ (·+·) (one x) (one y)

/-- A vertex may be split independently into left and right masses without changing the cut minimum. -/
theorem value_sum (G : SimpleGraph V) (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    value (G.comap (Sum.elim id id : V ⊕ V → V)) (Sum.elim x y) = value G (fun i ↦ x i+y i) := by
  rw [value_comap,load_sum]
  rintro (i|i)
  · exact hx i
  · exact hy i

theorem density_sum (G : SimpleGraph V) (x y : V → ℝ) :
    density (G.comap (Sum.elim id id : V ⊕ V → V)) (Sum.elim x y) = density G (fun i ↦ x i+y i) := by
  rw [density_comap,load_sum]

#print axioms value_comap
#print axioms density_comap
#print axioms value_sum
#print axioms density_sum
end Erdos23.RealTwins
