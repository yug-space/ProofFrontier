import SeparatorSixSpectral
import IntegralBlowup
import SeparatorFour

/-! A 3010-vertex unweighted counterexample to the relative quarter bound. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SeparatorSix

def multiplicity (v : U) : ℕ := if v.val < 150 then 20 else if v.val < 156 then 1 else 2

def directedEdges : ℕ :=
  ∑ u : U, ∑ v : U, if edge u v then multiplicity u * multiplicity v else 0

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem size_check : (∑ v : U, multiplicity v) = 3010 ∧ directedEdges = 852044 := by decide +kernel

private abbrev Core := Fin 3 × I
private def embed : Core ↪ U :=
  ⟨fun p ↦ idx p.1 p.2,by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have eq := congrArg Fin.val h
    change 50*a.val+u.val = 50*b.val+v.val at eq
    have ab : a=b := Fin.ext (by omega)
    have uv : u=v := Fin.ext (by omega)
    simp [ab,uv]⟩

private theorem restrict_sum (f : U → ℝ) (nn : ∀ i, 0≤f i) :
    (∑ p : Core, f (embed p)) ≤ ∑ u, f u := by
  rw [← Finset.sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ nn i)

private theorem multiplicity_idx (i : Fin 3) (u : I) : multiplicity (idx i u)=20 := by
  have h : 50*i.val+u.val<150 := by omega
  simp [idx,multiplicity,h]

private theorem pair_comm (b c : I → Bool) : pairLoss b c=pairLoss c b := by
  unfold pairLoss
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [hs_symm j i,eq_comm (a := b j) (b := c i)]

private theorem layer_sum (g : Fin 3 → Fin 3 → ℝ) (sym : ∀ i j, g i j=g j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, if i=j then 0 else g i j)=2*(g 0 1+g 0 2+g 1 2) := by
  simp only [Fin.sum_univ_three]
  simp (disch := decide)
  rw [sym 1 0,sym 2 0,sym 2 1]
  ring

private theorem core_sum (f : U → Bool) :
  (∑ p : Core, ∑ q : Core, IndependentFace.kernel graph f (embed p) (embed q)) =
      2*(productLoss (fun i u ↦ f (idx i u)) : ℝ) := by
  let c := fun i u ↦ f (idx i u)
  have pair (i j : Fin 3) :
      (∑ u : I, ∑ v : I, IndependentFace.kernel graph f (idx i u) (idx j v)) =
       if i=j then 0 else (pairLoss (c i) (c j) : ℝ) := by
    by_cases eq : i=j
    · subst j
      simp [IndependentFace.kernel,graph,product_edges]
    · unfold pairLoss
      push_cast
      simp [IndependentFace.kernel,graph,product_edges,eq,c]
  simp only [Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ u : I, ∑ j : Fin 3, ∑ v : I,
    IndependentFace.kernel graph f (idx i u) (idx j v)) = _
  have swap (i : Fin 3) :
      (∑ u : I, ∑ j : Fin 3, ∑ v : I, IndependentFace.kernel graph f (idx i u) (idx j v)) =
      ∑ j : Fin 3, (if i=j then 0 else (pairLoss (c i) (c j) : ℝ)) := by
    rw [sum_comm]
    simp only [pair]
  rw [sum_congr rfl (fun i _ ↦ swap i)]
  rw [layer_sum (fun i j ↦ (pairLoss (c i) (c j) : ℝ)) (fun i j ↦ by rw [pair_comm (c i) (c j)])]
  simp only [productLoss,Nat.cast_add,c]

/-- The product core alone forces the cut lower bound whenever each of its vertices
has at least twenty twins. -/
theorem core_lower (m : U → ℕ) (large : ∀ i u, 20 ≤ m (idx i u)) (c : IntegralBlowup.Clone m → Bool) :
    213600 ≤ Blowup.loss (IntegralBlowup.graph graph m) c := by
  obtain ⟨f,cheap⟩ := IntegralBlowup.round graph m c
  let cost := fun i j ↦ IndependentFace.kernel graph f i j * (m i : ℝ) * (m j : ℝ)
  have nn (i j : U) : 0 ≤ cost i j := by
    change 0 ≤ IndependentFace.kernel graph f i j * (m i : ℝ) * (m j : ℝ)
    have hk : 0 ≤ IndependentFace.kernel graph f i j := by
      unfold IndependentFace.kernel
      split <;> norm_num
    exact mul_nonneg (mul_nonneg hk (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have restrict : (∑ p : Core, ∑ q : Core, cost (embed p) (embed q)) ≤ ∑ i : U, ∑ j : U, cost i j :=
    (sum_le_sum (fun p _ ↦ restrict_sum (cost (embed p)) (nn _))).trans
      (restrict_sum (fun i ↦ ∑ j, cost i j) (fun i ↦ sum_nonneg (fun j _ ↦ nn i j)))
  have scale (p q : Core) : IndependentFace.kernel graph f (embed p) (embed q)*400 ≤
      cost (embed p) (embed q) := by
    have hp : (20 : ℝ) ≤ m (embed p) := by exact_mod_cast large p.1 p.2
    have hq : (20 : ℝ) ≤ m (embed q) := by exact_mod_cast large q.1 q.2
    have cell : (400:ℝ) ≤ (m (embed p):ℝ)*m (embed q) := by
      calc
        (400 : ℝ) = 20 * 20 := by norm_num
        _ ≤ _ := mul_le_mul hp hq (by norm_num) (Nat.cast_nonneg _)
    unfold cost IndependentFace.kernel
    split <;> simp [cell]
  have low := (sum_le_sum (s := univ) (fun p _ ↦ sum_le_sum (s := univ) (fun q _ ↦ scale p q))).trans restrict
  simp only [←sum_mul,core_sum] at low
  have lo : (267 : ℝ) ≤ productLoss (fun i u ↦ f (idx i u)) := by exact_mod_cast product_loss_ge _
  change (∑ i : U, ∑ j : U, cost i j) ≤ _ at cheap
  have r : (213600 : ℝ) ≤ Blowup.loss (IntegralBlowup.graph graph m) c := by linarith
  exact_mod_cast r

theorem blowup_loss_ge (c : IntegralBlowup.Clone multiplicity → Bool) :
    213600 ≤ Blowup.loss (IntegralBlowup.graph graph multiplicity) c :=
  core_lower multiplicity (fun i u ↦ (multiplicity_idx i u).ge) c

abbrev expansion := IntegralBlowup.graph graph multiplicity

theorem expansion_order : Fintype.card (IntegralBlowup.Clone multiplicity)=3010 := by
  simpa [IntegralBlowup.Clone] using size_check.1

private theorem twice_card (m : U → ℕ) :
    2 * (IntegralBlowup.graph graph m).edgeFinset.card =
      ∑ u : U, ∑ v : U, if edge u v then m u * m v else 0 := by
  let d := ∑ u : U, ∑ v : U, if edge u v then m u * m v else 0
  let f : U → Bool := fun _ ↦ false
  have constant := IntegralBlowup.constant_loss graph m f
  have form_edges : IndependentFace.form graph f (fun i ↦ (m i : ℝ))
      (fun i ↦ (m i : ℝ)) = (d : ℝ) := by
    unfold IndependentFace.form d
    push_cast
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    cases h : edge u v <;> simp [IndependentFace.kernel,graph,h,f]
  rw [form_edges] at constant
  have ordered : Blowup.loss (IntegralBlowup.graph graph m) (f ∘ Sigma.fst)=2*(IntegralBlowup.graph graph m).edgeFinset.card := by
    rw [Blowup.twice_edges]
    simp [f]
    congr 1
  rw [ordered] at constant
  exact_mod_cast constant

theorem expansion_edges : expansion.edgeFinset.card = 426022 := by
  have h := twice_card multiplicity
  change 2 * expansion.edgeFinset.card = directedEdges at h
  rw [size_check.2] at h
  omega

theorem expansion_triangle_free : expansion.CliqueFree 3 := by
  intro s hs
  obtain ⟨u,v,x,uv,ux,vx,_⟩ := is3Clique_iff.mp hs
  exact OMA.R_Erdos23_erdos_23_R2.tri triangle_free (a := u.1) (b := v.1) (c := x.1) uv ux vx

private theorem positive (i : U) : 0<multiplicity i := by unfold multiplicity; split_ifs <;> decide

private def firstClone {m : U → ℕ} (pos : ∀ i, 0 < m i) (i : U) : IntegralBlowup.Clone m :=
  ⟨i, ⟨0, pos i⟩⟩

private def neighbor (i : U) : U := ⟨rows[i.val]!.log2%158, by omega⟩

set_option maxHeartbeats 0 in
private theorem nonisolated : ∀ i : U, edge i (neighbor i)=true := by decide +kernel

private theorem twins_diameter_two {m : U → ℕ} (pos : ∀ i, 0 < m i) (u v : IntegralBlowup.Clone m) (miss : ¬(IntegralBlowup.graph graph m).Adj u v) :
    ∃ x, (IntegralBlowup.graph graph m).Adj u x ∧ (IntegralBlowup.graph graph m).Adj v x := by
  by_cases same : u.1=v.1
  · refine ⟨firstClone pos (neighbor u.1),nonisolated u.1,?_⟩
    change graph.Adj v.1 (neighbor u.1)
    rw [←same]
    exact nonisolated u.1
  · obtain ⟨w,p,q⟩ := diameter_two u.1 v.1 same miss
    exact ⟨firstClone pos w,p,q⟩

theorem expansion_diameter_two (u v : IntegralBlowup.Clone multiplicity) (miss : ¬expansion.Adj u v) :
    ∃ x, expansion.Adj u x ∧ expansion.Adj v x := twins_diameter_two positive u v miss

private def shore (v : U) : Option Bool :=
  if v.val < 150 then some false else if v.val < 156 then none else some true

set_option maxHeartbeats 0 in
private theorem apart_base : ∀ u v : U, shore u = some false → shore v = some true →
    edge u v = false := by decide +kernel

private def baseSeparation {m : U → ℕ} (pos : ∀ i, 0 < m i) :
    SeparatorFour.Separation (IntegralBlowup.graph graph m) where
  shore v := shore v.1
  apart u v hu hv h := by
    have z := apart_base _ _ hu hv
    change edge u.1 v.1 = true at h
    simp_all
  left b := firstClone pos (if b then idx 1 1 else idx 0 0)
  right b := firstClone pos (if b then root 1 else root 0)
  left_on b := by cases b <;> rfl
  right_on b := by cases b <;> rfl
  left_edge := product_edge_exists
  right_edge := root_edge

def expansion_separation : SeparatorFour.Separation expansion := baseSeparation positive

set_option maxHeartbeats 0 in
theorem expansion_separator_size :
    (univ.filter (fun v ↦ expansion_separation.shore v = none)).card = 6 := by decide +kernel

theorem relative_quarter_fails (c : IntegralBlowup.Clone multiplicity → Bool) :
    2*expansion.edgeFinset.card < 4*Blowup.loss expansion c := by
  rw [expansion_edges]
  have h := blowup_loss_ge c
  change 213600 ≤ Blowup.loss expansion c at h
  omega

/-- Concentrating the two extra twins on a product vertex leaves the far shore a single edge. -/
def singleMultiplicity (i : U) : ℕ := if i = 0 then 22 else if i.val < 150 then 20 else 1

abbrev singleExpansion := IntegralBlowup.graph graph singleMultiplicity

private theorem single_pos (i : U) : 0 < singleMultiplicity i := by
  unfold singleMultiplicity
  split_ifs <;> decide

def singleSeparation : SeparatorFour.Separation singleExpansion := baseSeparation single_pos

set_option maxHeartbeats 0 in
theorem single_shores :
    (univ.filter (fun v ↦ singleSeparation.shore v = none)).card = 6 ∧
    (univ.filter (fun v ↦ singleSeparation.shore v = some true)).card = 2 := by decide +kernel

theorem single_triangle_free : singleExpansion.CliqueFree 3 := by
  intro s hs
  obtain ⟨u,v,x,uv,ux,vx,_⟩ := is3Clique_iff.mp hs
  exact OMA.R_Erdos23_erdos_23_R2.tri triangle_free (a := u.1) (b := v.1) (c := x.1) uv ux vx

theorem single_diameter_two (u v : IntegralBlowup.Clone singleMultiplicity)
    (miss : ¬singleExpansion.Adj u v) : ∃ x, singleExpansion.Adj u x ∧ singleExpansion.Adj v x :=
  twins_diameter_two single_pos u v miss

set_option maxHeartbeats 0 in
theorem single_counts : Fintype.card (IntegralBlowup.Clone singleMultiplicity) = 3010 ∧
    singleExpansion.edgeFinset.card = 426577 := by
  have counts : (∑ v : U, singleMultiplicity v) = 3010 ∧
      (∑ u : U, ∑ v : U, if edge u v then singleMultiplicity u * singleMultiplicity v else 0) =
        853154 := by decide +kernel
  refine ⟨by simpa [IntegralBlowup.Clone] using counts.1, ?_⟩
  have e := (twice_card singleMultiplicity).trans counts.2
  change 2 * singleExpansion.edgeFinset.card = 853154 at e
  omega

theorem single_loss (c : IntegralBlowup.Clone singleMultiplicity → Bool) :
    213600 ≤ Blowup.loss singleExpansion c := by
  apply core_lower
  intro i u
  have h : 50*i.val+u.val < 150 := by omega
  unfold singleMultiplicity
  split <;> simp [idx,h]

theorem single_quarter_fails (c : IntegralBlowup.Clone singleMultiplicity → Bool) :
    2 * singleExpansion.edgeFinset.card < 4 * Blowup.loss singleExpansion c := by
  rw [single_counts.2]
  have h := single_loss c
  omega

#print axioms expansion_separator_size
#print axioms expansion_edges
#print axioms expansion_triangle_free
#print axioms expansion_diameter_two
#print axioms relative_quarter_fails
#print axioms blowup_loss_ge
end Erdos23.SeparatorSix
