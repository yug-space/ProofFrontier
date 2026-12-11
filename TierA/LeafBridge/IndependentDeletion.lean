import SaturatedPeak
import PeakDegree

/-! Exact optimal reinsertion after deleting an independent set from a weighted graph. -/
open Finset
open scoped Classical
namespace Erdos23.IndependentDeletion
open IndependentFace WeightedExtremum SaturatedPeak

variable {V : Type} [Fintype V]

/-- The vertices to reinsert after coloring the retained set. -/
abbrev Outside (S : Finset V) := {i : V // i ∉ S}

noncomputable def joined (S : Finset V) (c : S → Bool) (a : Outside S → Bool) (i : V) : Bool :=
  if hi : i ∈ S then c ⟨i,hi⟩ else a ⟨i,hi⟩

/-- Neighbor mass in a specified color class of the retained cut. -/
noncomputable def side (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (c : S → Bool)
    (i : V) (b : Bool) : ℝ := ∑ j : S, if G.Adj i j ∧ c j = b then w j else 0

noncomputable def cheaper (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (c : S → Bool)
    (i : Outside S) : Bool := decide (side G S w c i true ≤ side G S w c i false)

private theorem split_sum (S : Finset V) (f : V → ℝ) :
    ∑ i, f i = (∑ i : S, f i.val) + ∑ i : Outside S, f i.val := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S)]
  congr 1
  congr 1
  ext i
  simp

/-- Once the retained cut is fixed, the cost of an independent set of new vertices
is a sum of separate linear contributions, valid for any choice of their colors. -/
theorem joined_form (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (c : S → Bool)
    (a : Outside S → Bool) (indep : ∀ i j : Outside S, ¬G.Adj i j) :
    form G (joined S c a) w w =
      form (G.comap (fun i : S ↦ i.val)) c (fun i ↦ w i) (fun i ↦ w i) +
      2 * ∑ i : Outside S, w i * side G S w c i (a i) := by
  classical
  let f (i j : V) := kernel G (joined S c a) i j * w i * w j
  have inside (i j : S) : f i j = kernel (G.comap (fun p : S ↦ p.val)) c i j * w i * w j := by
    simp only [f,kernel,joined,dif_pos i.property,dif_pos j.property, SimpleGraph.comap_adj]
  have outside (i j : Outside S) : f i j = 0 := by simp [f, kernel, indep i j]
  have row (i : Outside S) : ∑ j : S, f i j = w i * side G S w c i (a i) := by
    unfold side
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases p : G.Adj i j ∧ c j = a i
    · obtain ⟨e,h⟩ := p
      simp [f,kernel,joined,i.property,j.property,e,h]
    · have q : ¬(G.Adj i j ∧ a i = c j) := fun h ↦ p ⟨h.1,h.2.symm⟩
      simp [f,kernel,joined,i.property,j.property,p,q]
  have symm (i j : V) : f i j = f j i := by
    by_cases p : G.Adj i j ∧ joined S c a i = joined S c a j
    · obtain ⟨e,h⟩ := p
      simp [f,kernel,e,e.symm,h,mul_comm]
    · have q : ¬ (G.Adj j i ∧ joined S c a j = joined S c a i) :=
        fun h ↦ p ⟨h.1.symm,h.2.symm⟩
      simp [f,kernel,p,q]
  have cross : (∑ i : S, ∑ j : Outside S, f i j) = ∑ j : Outside S, w j * side G S w c j (a j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← row]
    exact sum_congr rfl fun i _ ↦ symm i j
  change (∑ i, ∑ j, f i j) = _
  rw [split_sum S (fun i ↦ ∑ j, f i j)]
  simp only [split_sum S (f _), sum_add_distrib, inside, outside, row, cross, sum_const_zero, add_zero]
  unfold form
  ring

/-- The best reinserted colors achieve the degree contribution minus the absolute
imbalance, exactly. All losses here count both orientations of each edge. -/
theorem exact_reinsertion (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (c : S → Bool)
    (indep : ∀ i j : Outside S, ¬G.Adj i j) :
    ∃ d : V → Bool, (∀ i : S, d i = c i) ∧ form G d w w =
      form (G.comap (fun i : S ↦ i.val)) c (fun i ↦ w i) (fun i ↦ w i) +
      ∑ i : Outside S, w i * (side G S w c i false + side G S w c i true -
        |side G S w c i false - side G S w c i true|) := by
  classical
  refine ⟨joined S c (cheaper G S w c),fun i ↦ by simp [joined,i.property], ?_⟩
  rw [joined_form G S w c _ indep, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases le_total (side G S w c i true) (side G S w c i false) with h|h
  · simp [cheaper,h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rcases eq_or_lt_of_le h with eq|lt
    · simp [cheaper,eq]; ring
    · simp [cheaper,not_le.mpr lt,abs_of_nonpos (sub_nonpos.mpr h)]
      ring

/-- The constructed reinserted colors minimize over every extension of this retained cut. -/
theorem minimizes_reinsertion (G : SimpleGraph V) (S : Finset V) (w : V → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (c : S → Bool) (indep : ∀ i j : Outside S, ¬G.Adj i j)
    (d : V → Bool) (agrees : ∀ i : S, d i = c i) :
    form G (joined S c (cheaper G S w c)) w w ≤ form G d w w := by
  let a := fun i : Outside S ↦ d i
  have join : joined S c a = d := by
    ext i
    by_cases k : i ∈ S
    · simpa [joined,k] using (agrees ⟨i,k⟩).symm
    · simp [joined,k,a]
  rw [← join, joined_form G S w c _ indep, joined_form G S w c _ indep]
  gcongr with i
  · exact nonneg _
  · by_cases h : side G S w c i true ≤ side G S w c i false <;>
      cases col : a i <;> (simp [cheaper,h]; try linarith)

private theorem split_degree (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (c : S → Bool)
    (indep : ∀ i j : Outside S, ¬G.Adj i j) (i : Outside S) :
    side G S w c i false + side G S w c i true = PeakDegree.degree G w i := by
  unfold PeakDegree.degree side
  rw [split_sum S (fun j ↦ if G.Adj i j then w j else 0)]
  have zero : (∑ j : Outside S, if G.Adj i j then w j else 0) = 0 :=
    sum_eq_zero fun j _ ↦ by simp [indep i j]
  rw [zero,add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases edge : G.Adj i j <;> cases c j <;> simp [edge]

/-- The weighted sum of the absolute neighbor imbalances is a certified saving
against the half-incidence reinsertion bound for every retained cut. -/
theorem imbalance_bound (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (c : S → Bool)
    (indep : ∀ i j : Outside S, ¬G.Adj i j) :
    value G w + (∑ i : Outside S, w i * |side G S w c i false - side G S w c i true|) ≤
      form (G.comap (fun i : S ↦ i.val)) c (fun i ↦ w i) (fun i ↦ w i) +
      ∑ i : Outside S, w i * PeakDegree.degree G w i := by
  obtain ⟨d,_,eq⟩ := exact_reinsertion G S w c indep
  have upper := value_le G w d
  rw [eq] at upper
  simp_rw [split_degree G S w c indep, mul_sub, sum_sub_distrib] at upper
  linarith

private theorem attained (G : SimpleGraph V) (w : V → ℝ) : ∃ c, value G w = form G c w w := by
  obtain ⟨c,_,best⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c w w)
  exact ⟨c,best⟩

/-- Every proper retained set has a cut with cost at most the threshold times
its squared total mass. The bound applies to every optimal retained cut. -/
theorem restriction {t : ℝ} {N : ℕ} (H : Witness t N) (small : SmallerSafe H)
    (S : Finset H.V) (keep : S.Nonempty) (proper : S ≠ @univ H.V H.fintype) :
    value (H.graph.comap (fun j : S ↦ j.val)) (fun j ↦ H.w j.val) ≤
      t*(∑ j : S, H.w j.val)^2 := by
  classical
  let := H.fintype
  let K := H.graph.comap (fun j : S ↦ j.val)
  let m := ∑ j : S, H.w j.val
  have pos : 0 < m := sum_pos (fun (j : S) _ ↦ H.positive j)
    ⟨⟨keep.choose,keep.choose_spec⟩,mem_univ _⟩
  let y := fun j : S ↦ H.w j.val/m
  have simplex : y ∈ stdSimplex ℝ S := ⟨fun j ↦ div_nonneg (H.positive j).le pos.le, by
    change (∑ j : S, H.w j.val / m) = 1
    rw [← sum_div,show (∑ j : S, H.w j.val) = m from rfl,div_self pos.ne']⟩
  have order : Fintype.card S < Fintype.card H.V := by
    rw [Fintype.card_coe]
    exact (card_lt_card (ssubset_of_subset_of_ne (subset_univ S) proper)).trans_eq card_univ
  have tri : K.CliqueFree 3 := H.triangleFree.comap
    (SimpleGraph.Embedding.induce (G := H.graph) (S : Set H.V)).isContained
  have safe := small S K order tri y simplex
  obtain ⟨c,hits⟩ := attained K y
  rw [hits] at safe
  have scale : form K c (fun j : S ↦ H.w j.val) (fun j ↦ H.w j.val) = m^2*form K c y y := by
    unfold form
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only [y]
    field_simp
  change value K _ ≤ t*m^2
  exact (value_le K _ c).trans (scale.le.trans (by simpa only [mul_comm t] using
    (mul_le_mul_of_nonneg_left safe (sq_nonneg m))))

/-- At a minimum-order obstruction every optimal cut of the retained graph has too
little imbalance to restore the target after reinserting the deleted independent set. -/
theorem minimal_imbalance {t : ℝ} {N : ℕ} (H : Witness t N) (small : SmallerSafe H)
    (S : Finset H.V) (keep : S.Nonempty) (proper : S ≠ @univ H.V H.fintype)
    (indep : ∀ i j : Outside S, ¬H.graph.Adj i j) (c : S → Bool)
    (optimal : form (H.graph.comap (fun j : S ↦ j.val)) c (fun j ↦ H.w j.val) (fun j ↦ H.w j.val) =
      value (H.graph.comap (fun j : S ↦ j.val)) (fun j ↦ H.w j.val)) :
    letI := H.fintype
    H.b + (∑ i : Outside S, H.w i * |side H.graph S H.w c i false - side H.graph S H.w c i true|) ≤
      t*(∑ j : S, H.w j.val)^2 +
      ∑ i : Outside S, H.w i * @PeakDegree.degree H.V H.fintype H.graph H.w i := by
  let := H.fintype
  have upper := imbalance_bound H.graph S H.w c indep
  rw [H.peak.2.1,optimal] at upper
  exact upper.trans (add_le_add (restriction H small S keep proper) le_rfl)

#print axioms exact_reinsertion
#print axioms minimizes_reinsertion
#print axioms minimal_imbalance
end Erdos23.IndependentDeletion
