import WeightedObstruction
import MinimalExpansion

/-! Three cuts from a map to the triangular prism, including the cost of failed edges. -/
open Finset
open scoped Classical
namespace Erdos23.PrismCuts
open IndependentFace WeightedExtremum WeightedNeighborhood
variable {V : Type} [Fintype V]

/-- Each side of the partition receives three labels. An internal edge needs different labels
and a crossing edge needs equal labels to give an edge of the triangular prism. -/
noncomputable def errorMass {L : Type} [DecidableEq L] (G : SimpleGraph V) (w : V → ℝ) (part : V → Bool)
    (label : V → L) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ ((part i = part j) ↔ (label i = label j))
    then w i*w j else 0

noncomputable def crossMass (G : SimpleGraph V) (w : V → ℝ) (part : V → Bool) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ part i ≠ part j then w i*w j else 0

private def bit (l : Fin 4) (h : Fin 3) : Bool := decide (l.val = h.val ∨ l.val = 3)

private def cut (part : V → Bool) (label : V → Fin 4) (h : Fin 3) (i : V) : Bool :=
  xor (part i) (bit (label i) h)

private theorem count (p q : Bool) (l k : Fin 4) :
    (∑ h : Fin 3, if xor p (bit l h) = xor q (bit k h) then 1 else 0 : ℕ) =
    (if p = q then 1 else 0) + (if (p = q ↔ l = k) then 2 else 0) := by
  cases p <;> cases q <;> fin_cases l <;> fin_cases k <;> decide

/-- Summing the three cuts is exact, including when the input is only approximately
a homomorphism. Every weight here counts both edge orientations. -/
theorem four_labels (G : SimpleGraph V) (w : V → ℝ) (part : V → Bool) (label : V → Fin 4) :
    3 * value G w + crossMass G w part ≤ density G w + 2 * errorMass G w part label := by
  classical
  have cell (i j : V) :
      (∑ h, kernel G (cut part label h) i j * w i*w j) +
        (if G.Adj i j ∧ part i ≠ part j then w i*w j else 0) =
      w i*(adj G i j*w j) +
        2*(if G.Adj i j ∧ ((part i = part j) ↔ (label i = label j)) then w i*w j else 0) := by
    by_cases e : G.Adj i j
    · have ct := congrArg (fun n : ℕ ↦ (n : ℝ)) (count (part i) (part j) (label i) (label j))
      push_cast at ct
      simp only [kernel,e,true_and,cut,← sum_mul,adj,if_true,one_mul]
      by_cases p : part i = part j <;> by_cases l : label i = label j <;>
        simp [p,l] at ct ⊢ <;> rw [ct] <;> first | simp | ring
    · simp [kernel,adj,e]
  have low := sum_le_sum (s := (univ : Finset (Fin 3))) (fun h _ ↦ value_le G w (cut part label h))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at low
  apply (add_le_add low (le_refl _)).trans_eq
  unfold form crossMass density deg errorMass
  rw [sum_comm (f := fun h i ↦ ∑ j, kernel G (cut part label h) i j * w i * w j)]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f := fun h j ↦ kernel G (cut part label h) i j * w i * w j)]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ cell i j

private theorem cast_error (G : SimpleGraph V) (w : V → ℝ) (part : V → Bool) (l : V → Fin 3) :
    errorMass G w part (fun i ↦ (l i).castSucc) = errorMass G w part l := by
  simp [errorMass]

theorem three_cuts (G : SimpleGraph V) (w : V → ℝ) (part : V → Bool) (label : V → Fin 3) :
    3 * value G w + crossMass G w part ≤ density G w + 2 * errorMass G w part label := by
  simpa only [cast_error] using four_labels G w part (fun i ↦ (label i).castSucc)

private theorem total_cross (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) :
    crossMass G w (fun i ↦ decide (i ∈ S)) = 2*MinimalExpansion.cross G S Sᶜ w := by
  classical
  let f (i j : V) := if G.Adj i j ∧ decide (i ∈ S) ≠ decide (j ∈ S) then w i*w j else 0
  have split (g : V → ℝ) : ∑ i, g i = (∑ i : S, g i.val) + ∑ j : ↥(Sᶜ), g j.val := by
    rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl),← Finset.sum_subtype Sᶜ (fun _ ↦ Iff.rfl)]
    exact (S.sum_add_sum_compl g).symm
  have no (j : ↥(Sᶜ)) : j.val ∉ S := mem_compl.mp j.property
  have ll (i j : S) : f i j = 0 := by simp [f,i.property,j.property]
  have rr (i j : ↥(Sᶜ)) : f i j = 0 := by simp [f,no i,no j]
  have lr (i : S) (j : ↥(Sᶜ)) : f i j = if G.Adj i j then w i*w j else 0 := by
    simp [f,i.property,no j]
  have rl (j : ↥(Sᶜ)) (i : S) : f j i = f i j := by
    simp [f,i.property,no j,G.adj_comm (j:V) (i:V),mul_comm (w j) (w i)]
  have rev : (∑ j : ↥(Sᶜ), ∑ i : S, f j i) = MinimalExpansion.cross G S Sᶜ w := by
    rw [sum_comm]
    simp only [rl,lr,MinimalExpansion.cross]
  change (∑ i, ∑ j, f i j) = _
  rw [split (fun i ↦ ∑ j, f i j)]
  simp only [split (f _),ll,rr,sum_const_zero,zero_add,add_zero,rev,lr,
    MinimalExpansion.cross,two_mul]

/-- Five cut bounds together control the whole graph by the optimal losses in its
parts, the density, and the error of any prism labelling. -/
theorem decompose_four (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) (label : V → Fin 4) :
    5*value G w ≤ density G w + 2*errorMass G w (fun i ↦ decide (i ∈ S)) label +
      2*(value (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i) +
        value (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ w j)) := by
  classical
  have attained {X : Type} [Fintype X] (K : SimpleGraph X) (z : X → ℝ) :
      ∃ c, form K c z z = value K z := by
    obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (X → Bool))) univ_nonempty
      (fun c ↦ form K c z z)
    exact ⟨c,eq.symm⟩
  obtain ⟨a,ha⟩ := attained (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i)
  obtain ⟨b,hb⟩ := attained (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ w j)
  have two := MinimalExpansion.two_cuts G S w a b
  have three := four_labels G w (fun i ↦ decide (i ∈ S)) label
  rw [total_cross] at three
  rw [ha,hb] at two
  linarith only [two,three,abs_nonneg (2*MinimalExpansion.same G S Sᶜ w a b -
    MinimalExpansion.cross G S Sᶜ w)]

theorem decompose (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) (label : V → Fin 3) :
    5*value G w ≤ density G w + 2*errorMass G w (fun i ↦ decide (i ∈ S)) label +
      2*(value (G.comap (fun i : S ↦ i.val)) (fun i ↦ w i) +
        value (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun j ↦ w j)) := by
  simpa only [cast_error] using decompose_four G w S (fun i ↦ (label i).castSucc)

/-- An independent half of the total mass is not required. Any two parts of equal
mass in a minimum-order obstruction must have this much failed prism edge mass. -/
theorem balanced_error_four (paper : LeafBridge.PublishedTails) {N : ℕ}
    (H : SaturatedPeak.Witness (2/25) N) (small : SaturatedPeak.SmallerSafe H)
    (S : Finset H.V) (label : H.V → Fin 4) : letI := H.fintype
    (∑ i : S, H.w i.val) = 1/2 → (∑ j : ↥(Sᶜ), H.w j.val) = 1/2 →
    3/20000 < errorMass H.graph H.w (fun i ↦ decide (i ∈ S)) label := by
  let := H.fintype
  intro left right
  have nonempty {A : Finset H.V} (h : (∑ i : A, H.w i.val) = 1/2) : A.Nonempty := by
    by_contra! empty
    subst A
    simp at h
  have exp := MinimalExpansion.cut_expansion H small S (nonempty left) (nonempty right)
  rw [left,right] at exp
  have h := four_labels H.graph H.w (fun i ↦ decide (i ∈ S)) label
  rw [total_cross,H.peak.2.1] at h
  linarith only [h,exp,H.above,(WeightedObstruction.strict_density paper H).2]

theorem balanced_error (paper : LeafBridge.PublishedTails) {N : ℕ}
    (H : SaturatedPeak.Witness (2/25) N) (small : SaturatedPeak.SmallerSafe H)
    (S : Finset H.V) (label : H.V → Fin 3) : letI := H.fintype
    (∑ i : S, H.w i.val) = 1/2 → (∑ j : ↥(Sᶜ), H.w j.val) = 1/2 →
    3/20000 < errorMass H.graph H.w (fun i ↦ decide (i ∈ S)) label := by
  let := H.fintype
  intro left right
  simpa only [cast_error] using
    balanced_error_four paper H small S (fun i ↦ (label i).castSucc) left right

#print axioms balanced_error_four

/-- A recursive certificate splits the vertex set into nearly equal parts. At each split
its map to the triangular prism can be chosen independently of every earlier map. -/
inductive Tree : (V : Type) → [Fintype V] → SimpleGraph V → Prop where
  | empty {V : Type} [Fintype V] (G : SimpleGraph V) (h : G = ⊥) : Tree V G
  | split {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (label : V → Fin 3)
      (balance : S.card ≤ Sᶜ.card+1 ∧ Sᶜ.card ≤ S.card+1)
      (ok : ∀ i j, G.Adj i j → ((i ∈ S ↔ j ∈ S) ↔ label i ≠ label j))
      (left : Tree S (G.comap (fun i : S ↦ i.val)))
      (right : Tree ↥(Sᶜ) (G.comap (fun j : ↥(Sᶜ) ↦ j.val))) : Tree V G

/-- Four labels give four three-bit codewords whose pairwise distances are all two. -/
inductive TreeFour : (V : Type) → [Fintype V] → SimpleGraph V → Prop where
  | empty {V : Type} [Fintype V] (G : SimpleGraph V) (h : G = ⊥) : TreeFour V G
  | split {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (label : V → Fin 4)
      (balance : S.card ≤ Sᶜ.card+1 ∧ Sᶜ.card ≤ S.card+1)
      (ok : ∀ i j, G.Adj i j → ((i ∈ S ↔ j ∈ S) ↔ label i ≠ label j))
      (left : TreeFour S (G.comap (fun i : S ↦ i.val)))
      (right : TreeFour ↥(Sᶜ) (G.comap (fun j : ↥(Sᶜ) ↦ j.val))) : TreeFour V G

theorem Tree.toFour {G : SimpleGraph V} (tree : Tree V G) : TreeFour V G := by
  induction tree with
  | empty K h => exact .empty K h
  | split K S l bal ok _ _ left right =>
    exact .split K S (fun i ↦ (l i).castSucc) bal (by simpa using ok) left right

private theorem integer_loss (G : SimpleGraph V) :
    ∃ k : ℕ, value G (fun _ ↦ 1) = (k : ℝ) := by
  obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c (fun _ ↦ 1) (fun _ ↦ 1))
  refine ⟨Blowup.loss G c,eq.trans ?_⟩
  unfold form kernel Blowup.loss
  push_cast
  simp

/-- A triangle-free graph with a recursive prism partition satisfies the conjectured bound
at every order. Integrality absorbs the one-vertex imbalance when splitting an odd order. -/
theorem tree_four_bound (paper : LeafBridge.PublishedTails) (G : SimpleGraph V) (tree : TreeFour V G) :
    G.CliqueFree 3 → WeightedTransfer.Bounded G (fun _ ↦ 1) := by
  classical
  induction tree with
  | @empty U inst K h =>
    intro _
    subst K
    have h := value_le (⊥ : SimpleGraph U) (fun _ ↦ 1) (fun _ ↦ false)
    simp [form,kernel] at h
    unfold WeightedTransfer.Bounded
    nlinarith [sq_nonneg (∑ _ : U, (1:ℝ))]
  | @split U inst K S label balance ok _ _ ih₁ ih₂ =>
    intro tf
    have sub (A : Finset U) : (K.comap (fun i : A ↦ i.val)).CliqueFree 3 :=
      tf.comap (SimpleGraph.Embedding.induce (G := K) (A : Set U)).isContained
    have left := ih₁ (sub S)
    have right := ih₂ (sub Sᶜ)
    have zero : errorMass K (fun _ ↦ 1) (fun i ↦ decide (i ∈ S)) label = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      by_cases e : K.Adj i j
      · have hh := ok i j e
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all
      · simp [e]
    have glued := decompose_four K (fun _ ↦ 1) S label
    rw [zero] at glued
    rcases WeightedTransfer.closed_band paper K tf (fun _ ↦ 1) (fun _ ↦ zero_le_one) with done|band
    · exact done
    have hi := band.2
    obtain ⟨k,hk⟩ := integer_loss K
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hi
    simp only [WeightedTransfer.Bounded,sum_const,card_univ,nsmul_eq_mul,mul_one,
      Fintype.card_coe] at left right ⊢
    rw [hk] at glued ⊢
    by_contra! bad
    have gap : 2*(Fintype.card U)^2+1 ≤ 25*k := by
      have lt : 2*(Fintype.card U)^2 < 25*k := by exact_mod_cast bad
      omega
    have gap' : 2*(Fintype.card U : ℝ)^2+1 ≤ 25*(k : ℝ) := by exact_mod_cast gap
    have card : S.card + Sᶜ.card = Fintype.card U := by simp
    have card' : (S.card : ℝ) + (Sᶜ.card : ℝ) = Fintype.card U := by exact_mod_cast card
    have l : (S.card : ℝ) ≤ (Sᶜ.card : ℝ) + 1 := by exact_mod_cast balance.1
    have r : (Sᶜ.card : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast balance.2
    have near := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
    have sq := congrArg (fun z : ℝ ↦ z^2) card'
    nlinarith only [gap',hi,left,right,glued,near,sq,sq_nonneg (Fintype.card U : ℝ)]

theorem tree_bound (paper : LeafBridge.PublishedTails) (G : SimpleGraph V) (tree : Tree V G) :
    G.CliqueFree 3 → WeightedTransfer.Bounded G (fun _ ↦ 1) :=
  tree_four_bound paper G tree.toFour

#print axioms four_labels
#print axioms decompose_four
#print axioms tree_four_bound

/-- A maximal triangle-free graph with distinct open neighbourhoods injects into
every triangle-free target of a homomorphism. Nonadjacent vertices distinguished by a
neighbour are the ends of a three-edge walk, so identifying them would create a triangle. -/
theorem injective_to_triangle_free {V U : Type} (G : SimpleGraph V) (K : SimpleGraph U)
    (tf : K.CliqueFree 3) (f : G →g K)
    (common : ∀ i j, i ≠ j → ¬G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (distinct : ∀ i j, i ≠ j → ∃ k, ¬(G.Adj i k ↔ G.Adj j k)) : Function.Injective f := by
  have path {x y k : V} (eq : f x = f y) (edge : G.Adj x k) (miss : ¬G.Adj y k) : False := by
    have ne : y ≠ k := by
      intro same
      have loop := f.map_rel edge
      rw [← same,eq] at loop
      exact loop.ne rfl
    obtain ⟨z,yz,kz⟩ := common y k ne miss
    have xy := f.map_rel edge
    rw [eq] at xy
    exact OMA.R_Erdos23_erdos_23_R2.tri tf xy (f.map_rel yz) (f.map_rel kz)
  intro i j eq
  by_contra ne
  obtain ⟨k,diff⟩ := distinct i j ne
  by_cases e : G.Adj i k
  · exact path eq e (fun jEdge ↦ diff ⟨fun _ ↦ jEdge,fun _ ↦ e⟩)
  · exact path eq.symm (by by_contra miss; exact diff ⟨fun h ↦ (e h).elim,fun h ↦ (miss h).elim⟩) e

#print axioms injective_to_triangle_free
#print axioms tree_bound
#print axioms balanced_error
#print axioms decompose
#print axioms three_cuts
end Erdos23.PrismCuts
