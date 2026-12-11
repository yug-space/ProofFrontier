import PentagonTransport
import MinimalExpansion

/-! Removing each pentagon increases ordered cut loss by at most twice the remaining
order plus two. A pentagon-free terminal part then controls the packing density. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PentagonPackingDensity
open WeightedExtremum IndependentFace PentagonTransversal
variable {V : Type} [Fintype V]

abbrev around (i j : Fin 5) : Prop := i+1=j ∨ j+1=i


private theorem nonedge : ∀ i j : Fin 5, ¬ around i j →
    i=j ∨ ∃ k, around i k ∧ around j k := by decide +kernel

omit [Fintype V] in
private theorem joined {G : SimpleGraph V} (p : Fin 5 → V)
    (cycle : ∀ i, G.Adj (p i) (p (i+1))) {i j} (h : around i j) : G.Adj (p i) (p j) := by
  rcases h with h|h
  · rw [←h]; exact cycle i
  · rw [←h]; exact (cycle j).symm

omit [Fintype V] in
theorem induced {G : SimpleGraph V} (tf : G.CliqueFree 3) (p : Fin 5 → V)
    (cycle : ∀ i, G.Adj (p i) (p (i+1))) (i j : Fin 5) : G.Adj (p i) (p j) ↔ around i j := by
  refine ⟨fun edge ↦ ?_,joined p cycle⟩
  by_contra no
  rcases nonedge i j no with eq|⟨k,ik,jk⟩
  · exact edge.ne (congrArg p eq)
  · exact OMA.R_Erdos23_erdos_23_R2.tri tf edge (joined p cycle ik) (joined p cycle jk)

private theorem two_neighbors : ∀ b : Fin 5 → Bool, (∀ i, ¬(b i=true ∧ b (i+1)=true)) →
    (∑ i, if b i=true then 1 else 0 : ℕ) ≤ 2 := by decide +kernel

def color (i : Fin 5) : Bool := decide (i.val % 2 = 1)

theorem internal : (∑ i : Fin 5, ∑ j : Fin 5,
    if around i j ∧ color i=color j then 1 else 0 : ℕ) = 2 := by decide +kernel

private theorem attained {X : Type} [Fintype X] (G : SimpleGraph X) (w : X → ℝ) :
    ∃ c, form G c w w=value G w := by
  obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (X → Bool))) univ_nonempty
    (fun c ↦ form G c w w)
  exact ⟨c,eq.symm⟩

/-- Reinserting a pentagon adds at most two ordered internal losses and twice the
number of vertices outside it. A relative flip optimizes the joining edges. -/
theorem insert_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (S : Finset V)
    (p : Fin 5 ≃ S) (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val) :
    value G (fun _ ↦ 1) ≤ value (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun _ ↦ 1) +
      2*(Sᶜ.card:ℝ)+2 := by
  let P (i : Fin 5) : V := p i
  let c (i : S) := color (p.symm i)
  have inn : form (G.comap (fun i : S ↦ i.val)) c (fun _ ↦ 1) (fun _ ↦ 1) = 2 := by
    simp only [form,mul_one]
    let K := G.comap (fun i : S ↦ i.val)
    change (∑ i : S, ∑ j : S, kernel K c i j)=2
    have cell (i j : Fin 5) : kernel K c (p i) (p j) =
        if around i j ∧ color i=color j then 1 else 0 := by
      have eq := induced tf P cycle i j
      change G.Adj (p i).val (p j).val ↔ around i j at eq
      by_cases g : around i j <;> simp_all [K,kernel,c]
    calc
      _ = ∑ i : Fin 5, ∑ j : S, kernel K c (p i) j :=
        (p.sum_comp (fun i : S ↦ ∑ j : S, kernel K c i j)).symm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, kernel K c (p i) (p j) :=
        sum_congr rfl fun i _ ↦ (p.sum_comp (fun j : S ↦ kernel K c (p i) j)).symm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, (if around i j ∧ color i=color j then (1:ℝ) else 0) := by
        simp only [cell]
      _ = 2 := by exact_mod_cast internal
  have row (j : ↥(Sᶜ)) : (∑ i : S, if G.Adj i.val j.val then (1:ℝ) else 0) ≤ 2 := by
    rw [←p.sum_comp (fun i : S ↦ if G.Adj i.val j.val then (1:ℝ) else 0)]
    let b (i : Fin 5) : Bool := decide (G.Adj (P i) j.val)
    have ok (i) : ¬(b i=true ∧ b (i+1)=true) := by
      simp only [b,decide_eq_true_eq]
      rintro ⟨h,t⟩
      exact OMA.R_Erdos23_erdos_23_R2.tri tf (cycle i) h t
    have n := two_neighbors b ok
    simp only [b,decide_eq_true_eq] at n
    exact_mod_cast n
  have cross : MinimalExpansion.cross G S Sᶜ (fun _ ↦ 1) ≤ 2*(Sᶜ.card:ℝ) := by
    unfold MinimalExpansion.cross
    simp only [mul_one]
    rw [sum_comm]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ ↦ row j)
  obtain ⟨d,eq⟩ := attained (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) (fun _ ↦ 1)
  have cuts := MinimalExpansion.two_cuts G S (fun _ ↦ 1) c d
  rw [inn,eq] at cuts
  linarith only [cuts,cross,abs_nonneg (2*MinimalExpansion.same G S Sᶜ (fun _ ↦ 1) c d -
    MinimalExpansion.cross G S Sᶜ (fun _ ↦ 1))]

/-- If deleting one pentagon leaves a bipartite graph, the ordered loss is at
most twice the number of outside vertices plus two. -/
theorem bipartite_remainder (G : SimpleGraph V) (tf : G.CliqueFree 3) (S : Finset V)
    (p : Fin 5 ≃ S) (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (d : ↥(Sᶜ) → Bool) (proper : ∀ i j : ↥(Sᶜ), G.Adj i.val j.val → d i≠d j) :
    value G (fun _ ↦ 1) ≤ 2*(Fintype.card V:ℝ)-8 := by
  have h := insert_bound G tf S p cycle
  let J := G.comap (fun j : ↥(Sᶜ) ↦ j.val)
  have cell (i j : ↥(Sᶜ)) : kernel J d i j = 0 := by
    by_cases g : G.Adj i.val j.val <;> simp [kernel,J,g,proper i j]
  have cut := value_le J (fun _ ↦ 1) d
  simp only [form,cell,zero_mul,sum_const_zero] at cut
  have five : S.card=5 := by simpa using (Fintype.card_congr p).symm
  have sc := card_compl_add_card S
  rw [five] at sc
  have size : (Sᶜ.card:ℝ)+5=Fintype.card V := by exact_mod_cast sc
  linarith only [h,cut,size]

/-- An ordered maximal packing removes an embedded pentagon at each step and ends
precisely when the residual graph has no pentagon. The last indices count cycles and
uncovered vertices. -/
inductive Packing : (V : Type) → [Fintype V] → SimpleGraph V → ℕ → ℕ → Prop where
  | stop {V : Type} [Fintype V] (G : SimpleGraph V) (free : NoPentagon G) :
      Packing V G 0 (Fintype.card V)
  | step {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (p : Fin 5 ≃ S)
      (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val) {k r : ℕ}
      (rest : Packing ↥(Sᶜ) (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) k r) : Packing V G (k+1) r

theorem Packing.order {G : SimpleGraph V} {k r : ℕ} (h : Packing V G k r) :
    Fintype.card V=5*k+r := by
  induction h with
  | stop => simp
  | @step U inst K S p cyc k r rest ih =>
    have a : S.card=5 := by simpa using (Fintype.card_congr p).symm
    simp only [Fintype.card_coe] at ih
    have total := card_compl_add_card S
    omega

private theorem free_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (free : NoPentagon G) :
    value G (fun _ ↦ 1) ≤ 51/1000*(Fintype.card V:ℝ)^2 := by
  let N : ℝ := Fintype.card V
  by_cases emp : Fintype.card V=0
  · let := Fintype.card_eq_zero_iff.mp emp
    have h := value_le G (fun _ ↦ 1) (fun _ ↦ false)
    simpa [form,emp] using h
  have np : 0<N := by dsimp [N]; exact_mod_cast Nat.pos_of_ne_zero emp
  let w (_ : V) := N⁻¹
  have hw : w ∈ stdSimplex ℝ V := ⟨fun _ ↦ (inv_pos.mpr np).le, by
    simp [w,N,ne_of_gt (show (0:ℝ)<Fintype.card V from np)]⟩
  have h := PentagonTransport.uniform_bound G tf free w hw
  have scaled := WeightApproximation.value_scale G w N
  have one : (fun i ↦ N*w i) = (fun _ : V ↦ 1) := funext fun _ ↦ by simp [w,np.ne']
  rw [one] at scaled
  rw [scaled]
  exact (mul_le_mul_of_nonneg_left h.le (sq_nonneg N)).trans_eq (mul_comm _ _)

/-- The 51/1000 terminal estimate bounds the ordered loss of any maximal pentagon packing. -/
theorem loss_bound_transport (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r) :
    value G (fun _ ↦ 1) ≤ 51/1000*(r:ℝ)^2+2*(k:ℝ)*r+5*(k:ℝ)^2-3*k := by
  induction h with
  | stop K free => simpa using free_bound K tf free
  | @step U inst K S p cyc k r rest ih =>
    have tc : (K.comap (fun j : ↥(Sᶜ) ↦ j.val)).CliqueFree 3 :=
      tf.comap (SimpleGraph.Embedding.induce (G := K) ((Sᶜ : Finset U) : Set U)).isContained
    have bound := ih tc
    have size := rest.order
    simp only [Fintype.card_coe] at size
    have sc : (Sᶜ.card:ℝ) = 5*(k:ℝ)+r := by exact_mod_cast size
    have up := insert_bound K tf S p cyc
    push_cast
    linarith only [up,sc,bound]

/-- The 7/128 residual estimate follows from the transport estimate. -/
theorem loss_bound_refined (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r) :
    value G (fun _ ↦ 1) ≤ 7/128*(r:ℝ)^2+2*(k:ℝ)*r+5*(k:ℝ)^2-3*k := by
  nlinarith only [loss_bound_transport G tf h,sq_nonneg (r:ℝ)]

/-- Earlier 3/50 residual estimate as a consequence of the refined packing bound. -/
theorem loss_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r) :
    value G (fun _ ↦ 1) ≤ 3/50*(r:ℝ)^2+2*(k:ℝ)*r+5*(k:ℝ)^2-3*k := by
  nlinarith only [loss_bound_refined G tf h,sq_nonneg (r:ℝ)]

/-- Every counterexample has more than one vertex-disjoint pentagon per 49 vertices
in every maximal packing. -/
theorem bounded49 (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r)
    (few : 49*k≤Fintype.card V) : WeightedTransfer.Bounded G (fun _ ↦ 1) := by
  have n := h.order
  have gap : (44:ℝ)*k ≤ r := by exact_mod_cast (show 44*k≤r by omega)
  have k0 : 0≤(k:ℝ) := by positivity
  have prod := mul_nonneg (sub_nonneg.mpr gap) (show 0≤ (r:ℝ)+3*k by positivity)
  have kk := sq_nonneg (k:ℝ)
  have up := loss_bound_transport G tf h
  simp only [WeightedTransfer.Bounded,sum_const,card_univ,nsmul_eq_mul,mul_one,n]
  push_cast
  nlinarith only [up,prod,kk,k0,gap,mul_nonneg k0 (sub_nonneg.mpr gap)]

/-- The denominator 55 follows by weakening the packing hypothesis. -/
theorem bounded55 (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r)
    (few : 55*k≤Fintype.card V) : WeightedTransfer.Bounded G (fun _ ↦ 1) :=
  bounded49 G tf h (by omega)

/-- The former denominator 68 follows by weakening the packing hypothesis. -/
theorem bounded (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r)
    (few : 68*k≤Fintype.card V) : WeightedTransfer.Bounded G (fun _ ↦ 1) :=
  bounded55 G tf h (by omega)

private theorem paths : ∀ i j : Fin 5, i≠j → around i j ∨
    ∃ a b, around i a ∧ around a b ∧ around b j := by decide +kernel

omit [Fintype V] in
private theorem injective {G : SimpleGraph V} (tf : G.CliqueFree 3) (f : Fin 5 → V)
    (cycle : ∀ i, G.Adj (f i) (f (i+1))) : Function.Injective f := by
  intro i j eq
  by_contra ne
  rcases paths i j ne with adj|⟨a,b,ia,ab,bj⟩
  · exact (joined f cycle adj).ne eq
  · have last := (joined f cycle bj).symm
    rw [←eq] at last
    exact OMA.R_Erdos23_erdos_23_R2.tri tf (joined f cycle ia) last (joined f cycle ab)

omit [Fintype V] in
/-- Realize a pentagon witness by distinct vertices in cyclic order. -/
theorem find_cycle (G : SimpleGraph V) (tf : G.CliqueFree 3) (bad : ¬NoPentagon G) :
    ∃ (S : Finset V) (p : Fin 5 ≃ S), ∀ i, G.Adj (p i).val (p (i+1)).val := by
  unfold NoPentagon at bad
  push Not at bad
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,ea⟩ := bad
  let f : Fin 5 → V := ![a,b,c,d,e]
  have cycle (i : Fin 5) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ea.1
  let S := (Set.range f).toFinset
  let g (i : Fin 5) : S := ⟨f i, by simp [S]⟩
  have inj : Function.Injective g := fun _ _ eq ↦ injective tf f cycle (congrArg Subtype.val eq)
  have sur : Function.Surjective g := by
    intro j
    obtain ⟨i,hi⟩ : j.val ∈ Set.range f := by simpa [S] using j.property
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨S,Equiv.ofBijective g ⟨inj,sur⟩,cycle⟩

/-- Every finite triangle-free graph has a maximal packing. An arbitrary present
pentagon may be chosen before continuing on its complement. -/
theorem exists_packing (G : SimpleGraph V) (tf : G.CliqueFree 3) : ∃ k r, Packing V G k r := by
  let P (n : ℕ) := ∀ (U : Type) [Fintype U] (K : SimpleGraph U), Fintype.card U=n →
    K.CliqueFree 3 → ∃ k r, Packing U K k r
  suffices all : ∀ n, P n from all _ V G rfl tf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U inst K size tri
    by_cases free : NoPentagon K
    · exact ⟨_,_,Packing.stop K free⟩
    obtain ⟨S,p,cyc⟩ := find_cycle K tri free
    have five : S.card=5 := by simpa using (Fintype.card_congr p).symm
    have total := card_compl_add_card S
    have small : Fintype.card ↥(Sᶜ)<n := by simp only [Fintype.card_coe]; omega
    have sub := tri.comap (SimpleGraph.Embedding.induce (G := K) ((Sᶜ : Finset U) : Set U)).isContained
    obtain ⟨k,r,h⟩ := ih _ small ↥(Sᶜ) (K.comap (fun j : ↥(Sᶜ) ↦ j.val)) rfl sub
    exact ⟨k+1,r,Packing.step K S p cyc h⟩

/-- Read an ordered unit-weight loss bound as a binary cut at the integer target. -/
theorem good_of_unit_bound (G : SimpleGraph V) {n : ℕ} (order : Fintype.card V=5*n)
    (up : WeightedTransfer.Bounded G (fun _ ↦ 1)) : LeafBridge.Good G n := by
  obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c (fun _ ↦ 1) (fun _ ↦ 1))
  change value G (fun _ ↦ 1) = _ at eq
  have full : form G c (fun _ ↦ 1) (fun _ ↦ 1) = (Blowup.loss G c:ℝ) := by
    unfold form kernel Blowup.loss
    push_cast
    simp
  simp only [WeightedTransfer.Bounded,sum_const,card_univ,nsmul_eq_mul,mul_one,order,eq,full] at up
  push_cast at up
  have cut : (Blowup.loss G c:ℝ) ≤ 2*(n:ℝ)^2 := by nlinarith only [up]
  exact (LeafBridge.good_iff G n).2 ⟨c,by exact_mod_cast cut⟩

/-- Read an upper bound for ordered unit-weight loss as an ordinary deletion certificate. -/
theorem finite_of_unit_bound (G : SimpleGraph V) {n : ℕ} (order : Fintype.card V=5*n)
    (up : WeightedTransfer.Bounded G (fun _ ↦ 1)) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  obtain ⟨T,ht⟩ := good_of_unit_bound G order up
  obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bip,removed.trans_le ht⟩

/-- Original finite edge-deletion conclusion when the order is a multiple of five. -/
theorem finite49 (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r n : ℕ} (h : Packing V G k r)
    (few : 49*k≤Fintype.card V) (order : Fintype.card V=5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 :=
  finite_of_unit_bound G order (bounded49 G tf h few)

/-- Finite deletion conclusion under the denominator 55 threshold. -/
theorem finite55 (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r n : ℕ} (h : Packing V G k r)
    (few : 55*k≤Fintype.card V) (order : Fintype.card V=5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 :=
  finite_of_unit_bound G order (bounded55 G tf h few)

/-- Finite deletion conclusion under the original packing threshold. -/
theorem finite (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r n : ℕ} (h : Packing V G k r)
    (few : 68*k≤Fintype.card V) (order : Fintype.card V=5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 :=
  finite55 G tf h (by omega) order

#print axioms loss_bound_transport
#print axioms bounded49
#print axioms finite49
#print axioms loss_bound_refined
#print axioms bounded55
#print axioms finite55
#print axioms find_cycle
#print axioms exists_packing
#print axioms finite

#print axioms bipartite_remainder
#print axioms insert_bound
#print axioms loss_bound
#print axioms bounded
end Erdos23.PentagonPackingDensity
