import PrismCuts
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-! Balanced prefix splits for a proper three-colouring whose cyclic edge orientation
follows a total order. For a related written bound on Andrásfai homomorphic preimages,
see Cinna Davis, https://itsdavis.com/solved-conjectures/results/heinig-andrasfai-bipartification/proof/. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.OrderedPrism

variable {V : Type} [LinearOrder V]

/-- Along every edge, the later endpoint has the next label in the cyclic order on three labels. -/
def Forward (G : SimpleGraph V) (color : V → Fin 3) : Prop :=
  ∀ ⦃i j⦄, G.Adj i j → i < j → color j = color i + 1

/-- A prefix of size exactly half rounded down comes before its complement. -/
private theorem median [Fintype V] (hn : 1 < Fintype.card V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ∀ ⦃i j⦄, i ∈ S → j ∉ S → i < j := by
  let e := Fintype.orderIsoFinOfCardEq V rfl
  let m : Fin (Fintype.card V) := ⟨Fintype.card V / 2, by omega⟩
  let S := (Iio m).map e.toOrderEmbedding.toEmbedding
  have mem (i : V) : i ∈ S ↔ e.symm i < m := by
    simp only [S, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    · intro hi
      exact ⟨e.symm i,hi,e.apply_symm_apply i⟩
  exact ⟨S, by simp [S,m], fun _ _ hi hj ↦
    e.symm.lt_iff_lt.mp (((mem _).mp hi).trans_le (le_of_not_gt (mt (mem _).mpr hj)))⟩

private theorem forward_ne {G : SimpleGraph V} {color : V → Fin 3} (h : Forward G color)
    {i j : V} (adj : G.Adj i j) : color i ≠ color j := by
  have ne (x : Fin 3) : x + 1 ≠ x := by fin_cases x <;> decide
  rcases lt_or_gt_of_ne adj.ne with lt | gt
  · exact fun eq ↦ ne _ ((h adj lt).symm.trans eq.symm)
  · exact fun eq ↦ ne _ ((h adj.symm gt).symm.trans eq)

private theorem prefix_labels {G : SimpleGraph V} {color : V → Fin 3} (h : Forward G color)
    (S : Finset V) (before : ∀ ⦃i j⦄, i ∈ S → j ∉ S → i < j) :
    ∃ label : V → Fin 3, ∀ i j, G.Adj i j → ((i ∈ S ↔ j ∈ S) ↔ label i ≠ label j) := by
  let label (i : V) := if i ∈ S then color i + 1 else color i
  refine ⟨label, fun i j adj ↦ ?_⟩
  by_cases a : i ∈ S <;> by_cases b : j ∈ S
  · simpa [label,a,b] using forward_ne h adj
  · simp [label,a,b,h adj (before a b)]
  · simp [label,a,b,h adj.symm (before b a)]
  · simpa [label,a,b] using forward_ne h adj

private theorem tree_aux (n : ℕ) : ∀ {U : Type} [LinearOrder U] [Fintype U],
    Fintype.card U = n → ∀ (G : SimpleGraph U) (c : U → Fin 3),
    Forward G c → PrismCuts.Tree U G := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U order ft count G c h
    let : DecidableEq U := fun a b ↦ Classical.propDecidable (a = b)
    by_cases small : Fintype.card U ≤ 1
    · let : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp small
      exact .empty G (by ext i j; simp [Subsingleton.elim i j])
    · obtain ⟨S,half,before⟩ := median (V := U) (by omega)
      obtain ⟨label,ok⟩ := prefix_labels h S before
      refine .split G S label (by simp only [card_compl]; omega) ok ?_ ?_
      · exact ih (Fintype.card S) (by simp only [Fintype.card_coe]; omega) rfl
          (G.comap (fun i : S ↦ i.val)) (fun i ↦ c i.val) (fun _ _ adj lt ↦ h adj lt)
      · exact ih (Fintype.card ↥(Sᶜ)) (by simp only [Fintype.card_coe,card_compl]; omega) rfl
          (G.comap (fun i : ↥(Sᶜ) ↦ i.val)) (fun i ↦ c i.val) (fun _ _ adj lt ↦ h adj lt)

/-- Every ordered cyclic three-colouring admits a recursive balanced prism decomposition. -/
theorem tree [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (h : Forward G c) :
    PrismCuts.Tree V G := tree_aux (Fintype.card V) rfl G c h

/-- Such a colouring forbids triangles because no ordered triangle can advance by one on
each of its three edges. -/
theorem triangle_free {G : SimpleGraph V} {c : V → Fin 3} (h : Forward G c) :
    G.CliqueFree 3 := by
  have chain {i j k : V} (ij : G.Adj i j) (jk : G.Adj j k) (ik : G.Adj i k)
      (lt : i < j) (lt' : j < k) : False := by
    have a := h ij lt
    have b := h jk lt'
    have d := h ik (lt.trans lt')
    rw [a,d] at b
    have no (x : Fin 3) : x+1 ≠ x+1+1 := by fin_cases x <;> decide
    exact no _ b
  intro s clique
  obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp clique
  rcases lt_or_gt_of_ne ij.ne with a|a <;> rcases lt_or_gt_of_ne ik.ne with b|b <;>
    rcases lt_or_gt_of_ne jk.ne with d|d <;>
    first | exact chain ij jk ik a d | exact chain ik jk.symm ij b d
          | exact chain ij.symm ik jk a b | exact chain jk ik.symm ij.symm d b
          | exact chain ik.symm ij jk.symm b a | exact chain jk.symm ij.symm ik.symm d a

/-- A stable order of cloned vertices first compares their originals, then their clone indices. -/
private abbrev cloneOrder [Fintype V] (k : V → ℕ) : LinearOrder (IntegralBlowup.Clone k) :=
  LinearOrder.lift' (fun x ↦ toLex (x.1,x.2.val)) (by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change (i,a.val) = (j,b.val) at eq
    obtain rfl := congrArg Prod.fst eq
    congr
    exact Fin.ext (congrArg Prod.snd eq))

private theorem clone_forward [Fintype V] (G : SimpleGraph V) (c : V → Fin 3)
    (h : Forward G c) (k : V → ℕ) :
    letI := cloneOrder k
    Forward (IntegralBlowup.graph G k) (fun x ↦ c x.1) := by
  intro i j adj lt
  change toLex (i.1,i.2.val) < toLex (j.1,j.2.val) at lt
  apply h adj
  rcases Prod.Lex.toLex_lt_toLex.mp lt with less | ⟨eq,_⟩
  · exact less
  · exact False.elim ((show G.Adj i.1 j.1 from adj).ne eq)

open IndependentFace WeightedExtremum WeightApproximation IntegralBlowup WeightedTransfer

private theorem unit_minimum {X : Type} [Fintype X] (K : SimpleGraph X) :
    (Blowup.minimum K : ℝ) ≤ value K (fun _ ↦ 1) := by
  obtain ⟨a,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (X → Bool))) univ_nonempty
    (fun a ↦ form K a (fun _ ↦ 1) (fun _ ↦ 1))
  have raw : (Blowup.loss K a : ℝ) = form K a (fun _ ↦ 1) (fun _ ↦ 1) := by
    unfold Blowup.loss form kernel
    push_cast
    simp
  have low : (Blowup.minimum K : ℝ) ≤ Blowup.loss K a := by exact_mod_cast Blowup.minimum_le K a
  exact low.trans_eq (raw.trans eq.symm)

/-- The sharp bound holds for all nonnegative real vertex weights on an ordered cyclic
three-colourable graph, conditional on the published density tails. -/
theorem weighted_bound [Fintype V] (paper : LeafBridge.PublishedTails) (G : SimpleGraph V)
    (c : V → Fin 3) (h : Forward G c) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : Bounded G w := by
  apply of_integral {z | Bounded G z} (isClosed_le (by fun_prop) (by fun_prop)) _ _ w nn
  · intro x hx s _
    change 25*value G (fun i ↦ s*x i) ≤ 2*(∑ i, s*x i)^2
    rw [value_scale,← mul_sum]
    unfold Bounded at hx
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg s)]
  · intro k
    let m (i : V) := 5*k i
    let := cloneOrder m
    let K := graph G m
    have fc := clone_forward G c h m
    have base := PrismCuts.tree_bound paper K (tree K _ fc) (triangle_free fc)
    have low := unit_minimum K
    rw [IntegralBlowup.minimum] at low
    have weight : (fun i ↦ ((m i : ℕ) : ℝ)) = fun i ↦ (5:ℝ)*k i := by funext i; simp [m]
    rw [weight] at low
    change 25*value K (fun _ ↦ 1) ≤ 2*(∑ _ : Clone m, (1:ℝ))^2 at base
    have mass : (∑ _ : Clone m, (1:ℝ)) = ∑ i, (5:ℝ)*k i := by simp [Clone,m]
    rw [mass] at base
    exact (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 25)).trans base

/-- Heinig's Andrásfai graph on indices from zero through (3k-2). An edge has
absolute index difference congruent to one modulo three. -/
def andrasfai (k : ℕ) : SimpleGraph (Fin (3*k-1)) where
  Adj i j := (i < j ∧ (j.val-i.val)%3 = 1) ∨ (j < i ∧ (i.val-j.val)%3 = 1)
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun _ ↦ by simp⟩

private def residue {n : ℕ} (i : Fin n) : Fin 3 := ⟨i.val%3, Nat.mod_lt _ (by decide)⟩

private theorem andrasfai_forward (k : ℕ) : Forward (andrasfai k) residue := by
  intro i j adj lt
  have ij : i.val < j.val := lt
  rcases adj with ⟨_,gap⟩ | ⟨bad,_⟩
  · apply Fin.ext
    change j.val%3 = (i.val%3+1)%3
    omega
  · exact False.elim (lt_asymm lt bad)

/-- Embed the ordered colour classes into a single Andrásfai graph by sending a vertex
of rank (r) and colour (c) to index (3r+c). -/
theorem to_andrasfai [Fintype V] {G : SimpleGraph V} {c : V → Fin 3} (h : Forward G c) :
    Nonempty (G →g andrasfai (Fintype.card V + 2)) := by
  let rank := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let f (i : V) : Fin (3*(Fintype.card V+2)-1) :=
    ⟨3*(rank i).val + (c i).val, by have := (rank i).isLt; have := (c i).isLt; omega⟩
  have side {i j : V} (e : G.Adj i j) (lt : i < j) :
      f i < f j ∧ ((f j).val-(f i).val)%3 = 1 := by
    have ranks : (rank i).val < (rank j).val := rank.strictMono lt
    have ci := (c i).isLt
    have cj := (c j).isLt
    have step := congrArg Fin.val (h e lt)
    change (c j).val = ((c i).val+1)%3 at step
    change 3*(rank i).val+(c i).val < 3*(rank j).val+(c j).val ∧ _
    dsimp only [f]
    omega
  refine ⟨⟨f,fun {i j} e ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne e.ne with lt|gt
  · exact Or.inl (side e lt)
  · exact Or.inr (side e.symm gt)

private theorem pull_order {U : Type} [Fintype U] {G : SimpleGraph U} {k : ℕ}
    (f : G →g andrasfai k) :
    ∃ order : LinearOrder U, @Forward U order G (fun i ↦ residue (f i)) := by
  let idx := Fintype.equivFin U
  let key (i : U) := toLex (f i,idx i)
  let order := LinearOrder.lift' key (show Function.Injective key by
    intro i j eq
    exact idx.injective (congrArg (fun x ↦ (ofLex x).2) eq))
  refine ⟨order,?_⟩
  intro i j adj lt
  change toLex (f i,idx i) < toLex (f j,idx j) at lt
  rcases Prod.Lex.toLex_lt_toLex.mp lt with less | ⟨eq,_⟩
  · exact andrasfai_forward k (f.map_rel adj) less
  · exact False.elim ((f.map_rel adj).ne eq)

/-- The total-order condition characterizes exactly the finite graphs admitting a
homomorphism to an Andrásfai graph. -/
theorem forward_iff_andrasfai {U : Type} [Fintype U] (G : SimpleGraph U) :
    (∃ (order : LinearOrder U) (c : U → Fin 3), @Forward U order G c) ↔
    ∃ k ≥ 2, Nonempty (G →g andrasfai k) := by
  constructor
  · rintro ⟨o,c,h⟩
    let := o
    exact ⟨_,by omega,to_andrasfai h⟩
  · rintro ⟨_,_,⟨f⟩⟩
    obtain ⟨o,h⟩ := pull_order f
    exact ⟨o,_,h⟩

/-- The weighted Erdős bound for every homomorphic preimage of an Andrásfai graph,
with Heinig's adjacency convention and the published density-tail input. -/
theorem andrasfai_bound {U : Type} [Fintype U] (paper : LeafBridge.PublishedTails)
    (G : SimpleGraph U) {k : ℕ} (f : G →g andrasfai k) (w : U → ℝ) (nn : ∀ i, 0 ≤ w i) :
    Bounded G w := by
  obtain ⟨o,h⟩ := pull_order f
  let := o
  exact weighted_bound paper G _ h w nn

#print axioms forward_iff_andrasfai
#print axioms andrasfai_bound
#print axioms tree
#print axioms triangle_free
#print axioms weighted_bound
end Erdos23.OrderedPrism
