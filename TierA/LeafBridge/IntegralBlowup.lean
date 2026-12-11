import IndependentDeletion

/-! Arbitrary integer twin multiplicities, including empty classes. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.IntegralBlowup
open IndependentFace WeightedExtremum IndependentDeletion
variable {V : Type} [Fintype V]

abbrev Clone (k : V → ℕ) := Σ i, Fin (k i)

abbrev graph (G : SimpleGraph V) (k : V → ℕ) : SimpleGraph (Clone k) :=
  G.comap (Sigma.fst : Clone k → V)

private theorem raw_loss {X : Type} [Fintype X] (K : SimpleGraph X) (c : X → Bool) :
    (Blowup.loss K c : ℝ) = form K c (fun _ ↦ 1) (fun _ ↦ 1) := by
  unfold Blowup.loss form kernel
  push_cast
  simp

private theorem sum_clone (k : V → ℕ) (f : V → ℝ) :
    (∑ x : Clone k, f x.1) = ∑ i, (k i : ℝ) * f i := by
  rw [Fintype.sum_sigma]
  change (∑ i, ∑ _ : Fin (k i), f i) = _
  simp

/-- Pulling a base cut back to all its clones gives its exact integer-weighted loss. -/
theorem constant_loss (G : SimpleGraph V) (k : V → ℕ) (c : V → Bool) :
    (Blowup.loss (graph G k) (c ∘ Sigma.fst) : ℝ) =
      form G c (fun i ↦ (k i : ℝ)) (fun i ↦ (k i : ℝ)) := by
  have same (x y : Clone k) : kernel (graph G k) (c ∘ Sigma.fst) x y =
      kernel G c x.1 y.1 := by simp [kernel,graph]
  rw [raw_loss]
  unfold form
  simp only [same, mul_one]
  have inner (x : Clone k) : (∑ y : Clone k, kernel G c x.1 y.1) =
      ∑ j, (k j : ℝ) * kernel G c x.1 j := sum_clone k _
  simp only [inner]
  rw [sum_clone k (fun i ↦ ∑ j, (k j : ℝ) * kernel G c i j)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

private theorem round_one (G : SimpleGraph V) (k : V → ℕ) (c : Clone k → Bool) (v : V) :
    ∃ d : Clone k → Bool,
      form (graph G k) d (fun _ ↦ 1) (fun _ ↦ 1) ≤ form (graph G k) c (fun _ ↦ 1) (fun _ ↦ 1) ∧
      (∀ x : Clone k, x.1 ≠ v → d x = c x) ∧ (∃ b, ∀ a : Fin (k v), d ⟨v,a⟩ = b) := by
  classical
  let S := univ.filter (fun x : Clone k ↦ x.1 ≠ v)
  let K := graph G k
  let c₀ := fun x : S ↦ c x.val
  let a := cheaper K S (fun _ ↦ 1) c₀
  let d := joined S c₀ a
  have label (i : Outside S) : i.val.1 = v := by simpa [S] using i.property
  have edgeless (i j : Outside S) : ¬ K.Adj i j := by
    change ¬G.Adj i.val.1 j.val.1
    simp [label]
  have same (i j : Outside S) : a i = a j := by
    have sides (b : Bool) : side K S (fun _ ↦ 1) c₀ i b = side K S (fun _ ↦ 1) c₀ j b := by
      unfold side
      apply sum_congr rfl
      intro x _
      simp only [K, graph, comap_adj, label]
    simp only [a,cheaper,sides]
  refine ⟨d,minimizes_reinsertion K S _ (fun _ ↦ zero_le_one) c₀ edgeless c (fun _ ↦ rfl), ?_, ?_⟩
  · intro x h
    have hx : x ∈ S := by simp [S,h]
    simp [d,joined,hx,c₀]
  · by_cases h : Nonempty (Fin (k v))
    · obtain ⟨p⟩ := h
      have outside (q : Fin (k v)) : (⟨v,q⟩ : Clone k) ∉ S := by simp [S]
      refine ⟨a ⟨⟨v,p⟩,outside p⟩,fun q ↦ ?_⟩
      simpa only [d,joined,dif_neg (outside q)] using same ⟨⟨v,q⟩,outside q⟩ ⟨⟨v,p⟩,outside p⟩
    · exact ⟨false,fun q ↦ (h ⟨q⟩).elim⟩

/-- Round every class to a binary label that appeared in that class originally.
The representative condition is vacuous on empty classes. -/
theorem round_supported (G : SimpleGraph V) (k : V → ℕ) (c : Clone k → Bool) :
    ∃ f : V → Bool, form G f (fun i ↦ (k i : ℝ)) (fun i ↦ (k i : ℝ)) ≤
      (Blowup.loss (graph G k) c : ℝ) ∧
      ∀ i, 0 < k i → ∃ a : Fin (k i), f i = c ⟨i,a⟩ := by
  classical
  let cost := fun d ↦ form (graph G k) d (fun _ ↦ 1) (fun _ ↦ 1)
  let supported := fun (d : Clone k → Bool) ↦
    ∀ x : Clone k, ∃ a : Fin (k x.1), d x = c ⟨x.1,a⟩
  have processed (s : Finset V) : ∃ d, cost d ≤ cost c ∧ supported d ∧
      ∀ i ∈ s, ∃ b, ∀ a : Fin (k i), d ⟨i,a⟩ = b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨c,le_rfl,fun x ↦ ⟨x.2,rfl⟩,by simp⟩
    | insert v s hv ih =>
      obtain ⟨d,improve,supp,uniform⟩ := ih
      by_cases same : ∃ b, ∀ a : Fin (k v), d ⟨v,a⟩ = b
      · refine ⟨d,improve,supp,fun i hi ↦ ?_⟩
        rcases mem_insert.mp hi with rfl|inside
        · exact same
        · exact uniform i inside
      obtain ⟨e,better,others,one⟩ := round_one G k d v
      refine ⟨e,better.trans improve,?_,fun i hi ↦ ?_⟩
      · rintro ⟨i,p⟩
        by_cases eq : i=v
        · subst i
          have hit : ∃ a : Fin (k v), e ⟨v,p⟩ = d ⟨v,a⟩ := by
            by_contra! miss
            apply same
            refine ⟨!(e ⟨v,p⟩), fun a ↦ ?_⟩
            exact Bool.eq_not_of_ne (miss a).symm
          obtain ⟨a,ha⟩ := hit
          obtain ⟨b,hb⟩ := supp ⟨v,a⟩
          exact ⟨b,ha.trans hb⟩
        · obtain ⟨a,ha⟩ := supp ⟨i,p⟩
          exact ⟨a,(others ⟨i,p⟩ eq).trans ha⟩
      · rcases mem_insert.mp hi with rfl|inside
        · exact one
        · obtain ⟨b,consistent⟩ := uniform i inside
          have ne : i ≠ v := fun eq ↦ hv (eq ▸ inside)
          exact ⟨b,fun p ↦ (others ⟨i,p⟩ ne).trans (consistent p)⟩
  obtain ⟨d,cheap,supp,uniform⟩ := processed univ
  let f := fun i ↦ (uniform i (mem_univ i)).choose
  have agrees : d = f ∘ Sigma.fst := by
    funext ⟨i,p⟩
    exact (uniform i (mem_univ i)).choose_spec p
  refine ⟨f,?_,?_⟩
  · rw [← constant_loss,raw_loss,raw_loss]
    exact agrees ▸ cheap
  · intro i hi
    obtain ⟨a,ha⟩ := supp ⟨i,⟨0,hi⟩⟩
    exact ⟨a,(congrFun agrees ⟨i,⟨0,hi⟩⟩).symm.trans ha⟩

/-- One representative from each positive class inherits a cut at no extra
cost. Any additional coloring on the clones can be read at the same representatives. -/
theorem round_representatives (G : SimpleGraph V) (k : V → ℕ) (positive : ∀ i, 0 < k i)
    (c : Clone k → Bool) :
    ∃ rep : ∀ i, Fin (k i), form G (fun i ↦ c ⟨i,rep i⟩) (fun i ↦ (k i : ℝ))
      (fun i ↦ (k i : ℝ)) ≤ (Blowup.loss (graph G k) c : ℝ) := by
  obtain ⟨f,bound,supp⟩ := round_supported G k c
  choose rep agrees using (fun i ↦ supp i (positive i))
  exact ⟨rep,(funext agrees) ▸ bound⟩

/-- Deterministically round every split class without increasing ordered cut loss. -/
theorem round (G : SimpleGraph V) (k : V → ℕ) (c : Clone k → Bool) :
    ∃ f : V → Bool, form G f (fun i ↦ (k i : ℝ)) (fun i ↦ (k i : ℝ)) ≤
      (Blowup.loss (graph G k) c : ℝ) := by
  obtain ⟨f,bound,_⟩ := round_supported G k c
  exact ⟨f,bound⟩

/-- Arbitrary nonnegative integral weights have exactly the cut minimum of their
ordinary finite blowup. Split classes and zero cardinalities are allowed. -/
theorem minimum (G : SimpleGraph V) (k : V → ℕ) :
    (Blowup.minimum (graph G k) : ℝ) = value G (fun i ↦ (k i : ℝ)) := by
  classical
  let w := fun i ↦ (k i : ℝ)
  obtain ⟨c,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c w w)
  change value G w = form G c w w at hit
  apply le_antisymm
  · have low : (Blowup.minimum (graph G k) : ℝ) ≤ Blowup.loss (graph G k) (c ∘ Sigma.fst) := by
      exact_mod_cast Blowup.minimum_le (graph G k) (c ∘ Sigma.fst)
    exact low.trans_eq ((constant_loss G k c).trans hit.symm)
  · obtain ⟨d,best⟩ : ∃ d, Blowup.loss (graph G k) d = Blowup.minimum (graph G k) := by
      unfold Blowup.minimum
      exact ⟨_,rfl⟩
    obtain ⟨f,cheap⟩ := round G k d
    rw [best] at cheap
    exact (value_le G w f).trans cheap

#print axioms constant_loss
#print axioms round
#print axioms minimum
end Erdos23.IntegralBlowup
