import IndependentDeletion

/-! Cut expansion and optimized relative orientations at a least-order weighted obstruction. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.MinimalExpansion
open IndependentFace WeightedExtremum SaturatedPeak
variable {V : Type} [Fintype V]

noncomputable def cross (G : SimpleGraph V) (S T : Finset V) (w : V → ℝ) : ℝ :=
  ∑ i : S, ∑ j : T, if G.Adj i j then w i*w j else 0

noncomputable def same (G : SimpleGraph V) (S T : Finset V) (w : V → ℝ)
    (a : S → Bool) (b : T → Bool) : ℝ :=
  ∑ i : S, ∑ j : T, if G.Adj i j ∧ a i = b j then w i*w j else 0

private noncomputable def joined (S : Finset V) (a : S → Bool) (b : ↥(Sᶜ) → Bool) (i : V) : Bool :=
  if h : i ∈ S then a ⟨i,h⟩ else b ⟨i,Finset.mem_compl.mpr h⟩

private theorem separate (S : Finset V) (f : V → ℝ) :
    ∑ i, f i = (∑ i : S, f i.val) + ∑ j : ↥(Sᶜ), f j.val := by
  rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl),← Finset.sum_subtype Sᶜ (fun _ ↦ Iff.rfl)]
  exact (S.sum_add_sum_compl f).symm

private theorem joined_cost (G : SimpleGraph V) (S : Finset V) (w : V → ℝ)
    (a : S → Bool) (b : ↥(Sᶜ) → Bool) :
    form G (joined S a b) w w =
      form (G.comap (fun i : S ↦ i.val)) a (fun i ↦ w i) (fun i ↦ w i) +
      form (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) b (fun j ↦ w j) (fun j ↦ w j) +
      2*same G S Sᶜ w a b := by
  let f (i j : V) := kernel G (joined S a b) i j * w i * w j
  have na (i : ↥(Sᶜ)) : i.val ∉ S := mem_compl.mp i.property
  have l (i j : S) : f i j = kernel (G.comap (fun x : S ↦ x.val)) a i j * w i * w j := by
    simp only [f,kernel,joined,dif_pos i.property,dif_pos j.property,comap_adj]
  have r (i j : ↥(Sᶜ)) : f i j = kernel (G.comap (fun x : ↥(Sᶜ) ↦ x.val)) b i j * w i * w j := by
    simp only [f,kernel,joined,dif_neg (na i),dif_neg (na j),comap_adj]
  have lr (i : S) (j : ↥(Sᶜ)) : f i j = if G.Adj i j ∧ a i=b j then w i*w j else 0 := by
    by_cases hit : G.Adj i j ∧ a i = b j <;> simp [f,kernel,joined,i.property,na j,hit]
  have rl (i : ↥(Sᶜ)) (j : S) : f i j = f j i := by
    by_cases hit : G.Adj i j ∧ joined S a b i = joined S a b j
    · obtain ⟨h,e⟩ := hit
      simp [f,kernel,h,h.symm,e,mul_comm]
    · have no : ¬(G.Adj j i ∧ joined S a b j = joined S a b i) :=
        fun h ↦ hit ⟨h.1.symm,h.2.symm⟩
      simp [f,kernel,hit,no]
  have rev : (∑ i : ↥(Sᶜ), ∑ j : S, f i j) = same G S Sᶜ w a b := by
    rw [sum_comm]
    simp only [rl,lr,same]
  change (∑ i, ∑ j, f i j) = _
  rw [separate S (fun i ↦ ∑ j, f i j)]
  simp only [separate S (f _),sum_add_distrib,l,r,rev,lr,form,same]
  ring

/-- Given cuts on two parts, optimize the relative orientation. The absolute value
is the weighted signed boundary, which may yield a strict improvement over averaging. -/
theorem two_cuts (G : SimpleGraph V) (S : Finset V) (w : V → ℝ)
    (a : S → Bool) (b : ↥(Sᶜ) → Bool) :
    value G w + |2*same G S Sᶜ w a b - cross G S Sᶜ w| ≤
      form (G.comap (fun i : S ↦ i.val)) a (fun i ↦ w i) (fun i ↦ w i) +
      form (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) b (fun j ↦ w j) (fun j ↦ w j) + cross G S Sᶜ w := by
  let rev := fun j ↦ !(b j)
  have eq : form (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) rev (fun j ↦ w j) (fun j ↦ w j) =
      form (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) b (fun j ↦ w j) (fun j ↦ w j) := by simp [form,kernel,rev]
  have total : same G S Sᶜ w a rev + same G S Sᶜ w a b = cross G S Sᶜ w := by
    unfold same cross
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases a i <;> cases hb : b j <;> simp [rev,hb]
  have one := value_le G w (joined S a b)
  have two := value_le G w (joined S a rev)
  rw [joined_cost] at one
  rw [joined_cost,eq] at two
  rcases le_total 0 (2*same G S Sᶜ w a b - cross G S Sᶜ w) with sign|sign
  · rw [abs_of_nonneg sign]; linarith only [two,total]
  · rw [abs_of_nonpos sign]; linarith only [one]

private theorem attained {X : Type} [Fintype X] (G : SimpleGraph X) (w : X → ℝ) :
    ∃ c, form G c w w = value G w := by
  obtain ⟨c,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (X → Bool))) univ_nonempty
    (fun c ↦ form G c w w)
  exact ⟨c,hit.symm⟩

/-- Every pair of optimal subcuts forces this lower bound on the crossing edge mass
of their partition in a minimal witness. -/
theorem minimal_signed {t : ℝ} {N : ℕ} (H : Witness t N) (small : SmallerSafe H)
    (S : Finset H.V) : letI := H.fintype
    S.Nonempty → Sᶜ.Nonempty → ∀ (a : S → Bool) (b : ↥(Sᶜ) → Bool),
    form (H.graph.comap (fun i : S ↦ i.val)) a (fun i ↦ H.w i) (fun i ↦ H.w i) =
      value (H.graph.comap (fun i : S ↦ i.val)) (fun i ↦ H.w i) →
    form (H.graph.comap (fun j : ↥(Sᶜ) ↦ j.val)) b (fun j ↦ H.w j) (fun j ↦ H.w j) =
      value (H.graph.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ H.w j) →
    H.b - t + 2*t*(∑ i : S, H.w i.val)*(∑ j : ↥(Sᶜ), H.w j.val) +
      |2*same H.graph S Sᶜ H.w a b - cross H.graph S Sᶜ H.w| ≤ cross H.graph S Sᶜ H.w := by
  let := H.fintype
  intro left right a b ca cb
  have nS : S ≠ univ := by intro h; simp [h] at right
  have nT : Sᶜ ≠ univ := by
    intro h
    have e : S = ∅ := by simpa using congrArg compl h
    exact left.ne_empty e
  have al := IndependentDeletion.restriction H small S left nS
  have br := IndependentDeletion.restriction H small Sᶜ right nT
  have joint := two_cuts H.graph S H.w a b
  rw [H.peak.2.1,ca,cb] at joint
  have mass := separate S H.w
  rw [H.peak.1.1.2] at mass
  have unit := congrArg (fun x : ℝ ↦ t*x^2) mass
  nlinarith only [unit,al,br,joint]

/-- Each nontrivial partition has normalized weighted boundary density above twice
the target, equaling 4/25 for the Erdős conjecture. -/
theorem cut_expansion {t : ℝ} {N : ℕ} (H : Witness t N) (small : SmallerSafe H) (S : Finset H.V) :
    letI := H.fintype
    S.Nonempty → Sᶜ.Nonempty →
    2*t*(∑ i : S, H.w i.val)*(∑ j : ↥(Sᶜ), H.w j.val) < cross H.graph S Sᶜ H.w := by
  let := H.fintype
  intro l r
  obtain ⟨a,ea⟩ := attained (H.graph.comap (fun i : S ↦ i.val)) (fun i ↦ H.w i.val)
  obtain ⟨b,eb⟩ := attained (H.graph.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ H.w j.val)
  have h := minimal_signed H small S l r a b ea eb
  linarith only [h, H.above, abs_nonneg (2*same H.graph S Sᶜ H.w a b-cross H.graph S Sᶜ H.w)]

#print axioms two_cuts
#print axioms minimal_signed
#print axioms cut_expansion
end Erdos23.MinimalExpansion
