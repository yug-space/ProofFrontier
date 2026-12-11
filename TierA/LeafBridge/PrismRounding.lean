import FractionalPrism

/-! Rounding the split vertices at fixed shore mass and fixed fragment labels. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PrismRounding
open FractionalPrism IndependentFace
variable {V : Type} [Fintype V]

def feasible (w : V → ℝ) (m : ℝ) (x : V → ℝ) : Prop := x ∈ Set.Icc 0 w ∧ ∑ i, x i = m

noncomputable def splitSet (w x : V → ℝ) : Finset V := univ.filter (fun i ↦ 0 < x i ∧ x i < w i)

noncomputable def cost (G : SimpleGraph V) (w : V → ℝ) (l r : V → Fin 4) (x : V → ℝ) :=
  defect G x (fun i ↦ w i-x i) l r

noncomputable def movement (p q : V) (i : V) : ℝ :=
  (if i=p then 1 else 0) - (if i=q then 1 else 0)

/-- The signed second-order coefficient of a transfer is the same defect evaluated
on the transferred mass and its opposite. -/
theorem quadratic (G : SimpleGraph V) (w x h : V → ℝ) (l r : V → Fin 4) :
    ∃ slope : ℝ, ∀ t : ℝ, cost G w l r (shift x h t) =
      cost G w l r x + t*slope + t^2*defect G h (fun i ↦ -h i) l r := by
  let a := Sum.elim x (fun i ↦ w i-x i)
  let d := Sum.elim h (fun i ↦ -h i)
  let fail (i j : V ⊕ V) := (doubled G).Adj i j ∧
    ((Sum.isLeft i = Sum.isLeft j) ↔ (Sum.elim l r i = Sum.elim l r j))
  refine ⟨∑ i, ∑ j, if fail i j then a i*d j+d i*a j else 0, fun t ↦ ?_⟩
  have weights (i : V ⊕ V) :
      Sum.elim (shift x h t) (fun j ↦ w j-shift x h t j) i = a i + t*d i := by
    cases i <;> simp [a,d,shift]
    ring
  unfold cost defect PrismCuts.errorMass
  simp only [weights,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (if fail i j then (a i+t*d i)*(a j+t*d j) else 0) = _
  by_cases hit : fail i j
  · simp only [hit,if_true,← show Sum.elim x (fun i ↦ w i-x i) = a from rfl]
    change _ = (if fail i j then a i*a j else 0) + t*(a i*d j+d i*a j) +
      t^2*(if fail i j then d i*d j else 0)
    simp [hit]
    ring
  · change _ = (if fail i j then a i*a j else 0) +
      t*(if fail i j then a i*d j+d i*a j else 0) + t^2*(if fail i j then d i*d j else 0)
    simp [hit]

private theorem independent_zero (G : SimpleGraph V) (h : V → ℝ) (l r : V → Fin 4)
    (indep : ∀ i j, G.Adj i j → h i = 0 ∨ h j = 0) :
    defect G h (fun i ↦ -h i) l r = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  let f := (Sum.elim id id : V ⊕ V → V)
  have zero (i : V ⊕ V) (e : h (f i) = 0) : Sum.elim h (fun i ↦ -h i) i = 0 := by
    cases i <;> simpa [f] using e
  by_cases adj : (doubled G).Adj i j
  · rcases indep (f i) (f j) adj with ei|ej <;> simp [zero _ (by assumption)]
  · exact if_neg (fun e ↦ adj e.1)

/-- Nonadjacent vertices do not interact quadratically, independently of all four labels. -/
theorem affine (G : SimpleGraph V) (w x : V → ℝ) (l r : V → Fin 4) {p q : V} (miss : ¬G.Adj p q) :
    ∃ slope : ℝ, ∀ t : ℝ, cost G w l r (shift x (movement p q) t) = cost G w l r x + t*slope := by
  obtain ⟨s,h⟩ := quadratic G w x (movement p q) l r
  have indep (i j : V) (e : G.Adj i j) : movement p q i = 0 ∨ movement p q j = 0 := by
    by_cases ip : i=p <;> by_cases iq : i=q <;> by_cases jp : j=p <;> by_cases jq : j=q <;>
      simp_all [movement,G.adj_comm q p]
  have zero := independent_zero G _ l r indep
  exact ⟨s,fun t ↦ by simpa [zero] using h t⟩

theorem forward_endpoint (w x : V → ℝ) {m : ℝ} (feas : feasible w m x)
    {p q : V} (ne : p ≠ q) (hp : p ∈ splitSet w x) (hq : q ∈ splitSet w x) :
    ∃ t : ℝ, 0 < t ∧ feasible w m (shift x (movement p q) t) ∧
      (splitSet w (shift x (movement p q) t)).card < (splitSet w x).card := by
  obtain ⟨p₀,p₁⟩ : 0 < x p ∧ x p < w p := by simpa [splitSet] using hp
  obtain ⟨q₀,q₁⟩ : 0 < x q ∧ x q < w q := by simpa [splitSet] using hq
  let t := min (w p-x p) (x q)
  let z := shift x (movement p q) t
  have pos : 0 < t := lt_min (sub_pos.mpr p₁) q₀
  have lp : t ≤ w p-x p := min_le_left _ _
  have lq : t ≤ x q := min_le_right _ _
  have atp : z p = x p+t := by simp [z,shift,movement,ne]
  have atq : z q = x q-t := by simp [z,shift,movement,ne.symm,sub_eq_add_neg]
  have same {i : V} (ip : i ≠ p) (iq : i ≠ q) : z i=x i := by simp [z,shift,movement,ip,iq]
  have zd : ∑ i, movement p q i = 0 := by simp [movement,sum_sub_distrib]
  refine ⟨t,pos,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    change 0 ≤ z i
    by_cases ip : i=p
    · simpa only [ip,atp] using add_nonneg p₀.le pos.le
    by_cases iq : i=q
    · simpa only [iq,atq] using sub_nonneg.mpr lq
    rw [same ip iq]
    exact feas.1.1 i
  · intro i
    change z i ≤ w i
    by_cases ip : i=p
    · rw [ip,atp]; linarith
    by_cases iq : i=q
    · rw [iq,atq]; linarith
    rw [same ip iq]
    exact feas.1.2 i
  · simp only [shift,sum_add_distrib,← mul_sum,zd,mul_zero,add_zero,feas.2]
  · apply card_lt_card
    constructor
    · intro i mem
      by_cases ip : i=p
      · exact ip ▸ hp
      by_cases iq : i=q
      · exact iq ▸ hq
      simpa only [splitSet,mem_filter,mem_univ,true_and,← same ip iq] using mem
    · intro reverse
      rcases le_total (w p-x p) (x q) with small|small
      · have sp := reverse hp
        change p ∈ splitSet w z at sp
        have high := (mem_filter.mp sp).2.2
        rw [atp,show t = w p-x p from min_eq_left small] at high
        linarith
      · have sq := reverse hq
        change q ∈ splitSet w z at sq
        have low := (mem_filter.mp sq).2.1
        rw [atq,show t = x q from min_eq_right small] at low
        linarith

private theorem improve (G : SimpleGraph V) (w x : V → ℝ) (l r : V → Fin 4) {m : ℝ}
    (feas : feasible w m x) {p q : V} (ne : p ≠ q) (miss : ¬G.Adj p q)
    (hp : p ∈ splitSet w x) (hq : q ∈ splitSet w x) :
    ∃ z, feasible w m z ∧ cost G w l r z ≤ cost G w l r x ∧
      (splitSet w z).card < (splitSet w x).card := by
  obtain ⟨s,aff⟩ := affine G w x l r miss
  by_cases slope : s ≤ 0
  · obtain ⟨t,pos,ok,less⟩ := forward_endpoint w x feas ne hp hq
    exact ⟨_,ok,(aff t).le.trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos pos.le slope]),less⟩
  · obtain ⟨t,pos,ok,less⟩ := forward_endpoint w x feas ne.symm hq hp
    refine ⟨_,ok,?_,less⟩
    have flip : shift x (movement q p) t = shift x (movement p q) (-t) := by
      funext i
      simp only [shift,movement]
      ring
    rw [flip,aff]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) (le_of_not_ge slope)]

/-- Endpoint rounding of any feasible allocation preserves its mass, never raises its
defect, and leaves only pairwise adjacent vertices split. -/
theorem round_clique (G : SimpleGraph V) (w : V → ℝ) (l r : V → Fin 4) {m : ℝ}
    (x : V → ℝ) (feas : feasible w m x) :
    ∃ z, feasible w m z ∧ cost G w l r z ≤ cost G w l r x ∧ G.IsClique (splitSet w z) := by
  by_cases clique : G.IsClique (splitSet w x)
  · exact ⟨x,feas,le_rfl,clique⟩
  · obtain ⟨p,q,ne,miss⟩ := G.not_isClique_iff.mp clique
    obtain ⟨y,ok,cheap,less⟩ := improve G w x l r feas (fun e ↦ ne (Subtype.ext e)) miss
      p.property q.property
    obtain ⟨z,hz,better,done⟩ := round_clique G w l r y ok
    exact ⟨z,hz,better.trans cheap,done⟩
termination_by (splitSet w x).card

theorem continuous_cost (G : SimpleGraph V) (w : V → ℝ) (l r : V → Fin 4) :
    Continuous (cost G w l r) := by
  unfold cost defect PrismCuts.errorMass
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  split
  · cases i <;> cases j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  · exact continuous_const

/-- For any nonempty fixed-mass slice, the minimum defect is attained with all split
vertices forming a clique, including when the initial weights contain zeros. -/
theorem exists_min_clique (G : SimpleGraph V) (w : V → ℝ) (l r : V → Fin 4) {m : ℝ}
    (x : V → ℝ) (feas : feasible w m x) :
    ∃ z, feasible w m z ∧ (∀ y, feasible w m y → cost G w l r z ≤ cost G w l r y) ∧
      G.IsClique (splitSet w z) := by
  have compact : IsCompact {y | feasible w m y} := by
    change IsCompact (Set.Icc (0 : V → ℝ) w ∩ {y : V → ℝ | (∑ i, y i) = m})
    exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨a,ha,minimum⟩ := compact.exists_isMinOn ⟨x,feas⟩ (continuous_cost G w l r).continuousOn
  obtain ⟨z,hz,low,clique⟩ := round_clique G w l r a ha
  exact ⟨z,hz,fun y hy ↦ low.trans (minimum hy),clique⟩

/-- In triangle-free graphs a global optimizer needs at most two split vertices, and a
two-vertex split occurs on an edge. -/
theorem exists_min_two (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (l r : V → Fin 4)
    {m : ℝ} (x : V → ℝ) (feas : feasible w m x) :
    ∃ z, feasible w m z ∧ (∀ y, feasible w m y → cost G w l r z ≤ cost G w l r y) ∧
      G.IsClique (splitSet w z) ∧ (splitSet w z).card ≤ 2 := by
  obtain ⟨z,hz,low,clique⟩ := exists_min_clique G w l r x feas
  refine ⟨z,hz,low,clique,?_⟩
  by_contra! big
  exact tf.mono big _ ⟨clique,rfl⟩

#print axioms quadratic
#print axioms round_clique
#print axioms exists_min_clique
#print axioms exists_min_two
end Erdos23.PrismRounding
