import OddTransversal

/-! A vertex set whose complement is bipartite gives a cut bound at every order.
A large degree gives a second cut on its independent neighborhood. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.TransversalMass
open WeightedNeighborhood WeightedExtremum WeightedTransfer IndependentFace
variable {V : Type} [Fintype V]

private theorem den_bound (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (S : Finset V) :
    density G w - density G (fun i ↦ if i ∈ S then 0 else w i) ≤
      2 * ∑ i ∈ S, w i * deg G w i := by
  let z (i : V) := if i ∈ S then 0 else w i
  let g (i j : V) := if i ∈ S then w i*(adj G i j*w j) else 0
  have cell (i j : V) : w i*(adj G i j*w j) - z i*(adj G i j*z j) ≤ g i j + g j i := by
    by_cases e : G.Adj i j <;> by_cases a : i ∈ S <;> by_cases b : j ∈ S <;>
      simp [adj,z,g,e,G.adj_comm j i,a,b,mul_comm (w j) (w i),mul_nonneg (nn i) (nn j)]
  have row : (∑ i, ∑ j, g i j) = ∑ i ∈ S, w i*deg G w i := by
    simp [g,deg,←mul_sum,sum_ite_irrel]
  have rev : (∑ i, ∑ j, g j i) = ∑ i ∈ S, w i*deg G w i := sum_comm.trans row
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ cell i j))
  simp only [sum_add_distrib,sum_sub_distrib,row,rev,← mul_sum] at h
  exact h.trans_eq (by ring)

/-- Half the degree sum on a vertex transversal bounds the number of unordered
edge deletions; value counts both orientations. -/
theorem incidence (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (S : Finset V) (c : V → Bool) (bip : ∀ i ∉ S, ∀ j ∉ S, G.Adj i j → c i ≠ c j) :
    value G w ≤ ∑ i ∈ S, w i*deg G w i := by
  let z (i : V) := if i ∈ S then 0 else w i
  have cell (i j : V) : kernel G c i j * z i * z j = 0 := by
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [z,a,b]
    by_cases e : G.Adj i j <;> simp [kernel,e,bip i a j b]
  have zero : value G z ≤ 0 := (value_le G z c).trans_eq (by simp [form,cell])
  have ext := SeparatorProfiles.fair_extension G w nn Sᶜ
  have eq : (fun i ↦ if i ∈ Sᶜ then w i else 0) = z := by ext i; simp [z,ite_not]
  simp only [eq] at ext
  have h := den_bound G w nn S
  change density G w - density G z ≤ _ at h
  linarith only [zero,ext,h]

/-- Cutting at a neighborhood leaves a triangle-free complement of mass W minus the degree. -/
theorem neighborhood (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (r : V) :
    2*value G w ≤ ((∑ i, w i) - deg G w r)^2 := by
  let z (i : V) := if G.Adj r i then 0 else w i
  let c (i : V) := decide (G.Adj r i)
  have cell (i j : V) : kernel G c i j * w i * w j = z i * (adj G i j * z j) := by
    by_cases a : G.Adj r i <;> by_cases b : G.Adj r j <;> by_cases e : G.Adj i j
    all_goals first | exact False.elim (OMA.R_Erdos23_erdos_23_R2.tri tf a b e) |
      simp [z,c,kernel,adj,a,b,e]
  have eq : form G c w w = density G z := by simp [form,cell,density,deg,mul_sum]
  have sumZ : (∑ i, z i) = (∑ i, w i) - deg G w r := by
    unfold deg
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases a : G.Adj r i <;> simp [z,adj,a]
  have h := EdgePivot.mantel G tf z (fun i ↦ by by_cases e : G.Adj r i <;> simp [z,e,nn])
  rw [sumZ] at h
  linarith only [value_le G w c,eq,h]

/-- The Erdős bound holds for any weighting admitting a vertex transversal of mass at most 2/15. -/
theorem light (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (S : Finset V) (c : V → Bool) (bip : ∀ i ∉ S, ∀ j ∉ S, G.Adj i j → c i ≠ c j)
    (small : 15*(∑ i ∈ S, w i) ≤ 2*(∑ i, w i)) : Bounded G w := by
  let W := ∑ i, w i
  have pos : 0 ≤ W := sum_nonneg (fun i _ ↦ nn i)
  by_cases low : ∀ i ∈ S, deg G w i ≤ 3*W/5
  · have h := (incidence G w nn S c bip).trans
      (sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (low i hi) (nn i)))
    rw [←sum_mul] at h
    change 15*(∑ i ∈ S, w i) ≤ 2*W at small
    change 25*value G w ≤ 2*W^2
    nlinarith only [h,mul_le_mul_of_nonneg_right small pos]
  push Not at low
  obtain ⟨r,_,high⟩ := low
  have le : deg G w r ≤ W := by
    apply sum_le_sum
    intro j _
    by_cases a : G.Adj r j <;> simp [adj,a,nn]
  have h := neighborhood G tf w nn r
  change 2*value G w ≤ (W-deg G w r)^2 at h
  have sq := sq_le_sq' (a := W-deg G w r) (b := 2*W/5) (by linarith) (by linarith)
  change 25*value G w ≤ 2*W^2
  nlinarith only [h,sq]

private theorem unit_form (G : SimpleGraph V) (c : V → Bool) :
    form G c (fun _ ↦ 1) (fun _ ↦ 1) = (Blowup.loss G c : ℝ) := by
  unfold form Blowup.loss
  push_cast
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j ∧ c i = c j <;> simp [kernel,e]

private theorem best (G : SimpleGraph V) :
    ∃ c, (Blowup.loss G c : ℝ) = value G (fun _ ↦ 1) := by
  obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c (fun _ ↦ 1) (fun _ ↦ 1))
  exact ⟨c,(unit_form G c).symm.trans eq.symm⟩

theorem finite_light (G : SimpleGraph V) (tf : G.CliqueFree 3) (n : ℕ)
    (order : Fintype.card V = 5*n) (S : Finset V) (c : V → Bool)
    (bip : ∀ i ∉ S, ∀ j ∉ S, G.Adj i j → c i ≠ c j) (small : 3*S.card ≤ 2*n) :
    LeafBridge.Good G n := by
  have h := light G tf (fun _ ↦ 1) (fun _ ↦ zero_le_one) S c bip (by
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ]
    exact_mod_cast (show 15*S.card ≤ 2*Fintype.card V by omega))
  obtain ⟨cut,cost⟩ := best G
  unfold Bounded at h
  rw [←cost] at h
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,order,Nat.cast_mul,Nat.cast_ofNat] at h
  apply (LeafBridge.good_iff G n).2
  refine ⟨cut,?_⟩
  exact_mod_cast (show (Blowup.loss G cut : ℝ) ≤ 2*(n : ℝ)^2 by linarith only [h])

/-- Four actual vertices meeting every odd cycle suffice at all orders. Large orders use
the degree bound; at the remaining orders integrality closes the gap in the profile rate. -/
theorem four_vertices (G : SimpleGraph V) (tf : G.CliqueFree 3) (paper : LeafBridge.PublishedTails)
    (p : Fin 4 → V) (c : V → Bool) (bip : OddTransversal.BipartiteOff G p c)
    (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  have good : LeafBridge.Good G n := by
    by_cases large : 6 ≤ n
    · let S := univ.image p
      have count : S.card ≤ 4 := (Finset.card_image_le).trans_eq (by simp)
      apply finite_light G tf n order S c _ (by omega)
      intro i hi j hj
      exact bip i j (by simpa [S] using hi) (by simpa [S] using hj)
    by_cases band : LeafBridge.Band n G.edgeFinset.card
    swap
    · exact LeafBridge.tails_of_published paper n V G order tf band
    have q := OddTransversal.rate4 G tf p c bip (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    have e := Blowup.twice_edges G (fun _ ↦ false)
    simp at e
    have d : density G (fun _ ↦ 1) = 2*(G.edgeFinset.card : ℝ) := by
      rw [WeightApproximation.density_eq,unit_form,e]
      push_cast
      rfl
    obtain ⟨cut,att⟩ := best G
    rw [←att,d] at q
    rw [Blowup.twice_edges] at q
    rw [LeafBridge.good_iff]
    refine ⟨cut,?_⟩
    rw [Blowup.twice_edges]
    have eq : 97*(G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, cut x = cut y)).card ≤
        25*G.edgeFinset.card := by
      push_cast at q
      exact_mod_cast (show 97*((G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, ∀ y ∈ e, cut x = cut y)).card : ℝ)
        ≤ 25*(G.edgeFinset.card : ℝ) by linarith only [q])
    obtain ⟨_,hi⟩ := band
    have ns : n^2 ≤ 25 := Nat.pow_le_pow_left (by omega : n ≤ 5) 2
    omega
  obtain ⟨T,h⟩ := good
  obtain ⟨K,sub,bipartite,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bipartite,removed.trans_le h⟩

end Erdos23.TransversalMass
