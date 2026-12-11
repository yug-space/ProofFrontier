import OddTransversal
import PentagonPackingDensity
import SmallPentagonMap
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! A triangle-free graph with an odd-cycle transversal inducing a pentagon
admits a distribution of cuts losing at most one quarter of the weight of each edge. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PentagonPacking
open TripartiteProfiles OddTransversal CounterRamseyCover WeightedNeighborhood WeightedExtremum

private def cuts : Certificate := [
  (137438953445,2), (137438953449,2), (137438953450,2),
  (137438953458,2), (137438953460,2), (4535485464568,3),
  (70506183131110,3), (74904221253618,4), (112287614500722,15),
  (140874927308785,3), (211243637932020,4), (212068269555188,15),
  (36028934457917420,3), (36169671946271717,4), (45212055573100965,15),
  (144115325514809315,3), (144119723561287658,4), (153127197693927274,15),
  (180144122533756905,4), (180146871312818089,15), (590142685634912895188,15),
  (590151695033190891540,4), (590250773675237205522,15), (590259781424247751698,4),
  (590295633749686092874,15), (590295669483811898378,4), (590295704393314468489,15),
  (590295739852564463625,4), (590295803349329551365,15), (590295805823228608517,4),
  (590295810221266698245,2), (590295810221266698249,2), (590295810221266698250,2),
  (590295810221266698258,2), (590295810221266698260,2), (590295810221266699288,3),
  (590295810221266714630,3), (590295810221266731025,3), (590295810221275086860,3),
  (590295810221300252675,3)]

private abbrev signature : ℕ := 613

set_option maxHeartbeats 0 in
private theorem covers : ∀ x y : Label 5, valid signature x = true → valid signature y = true →
    linked signature x y = true → score (code x) (code y) cuts ≤ 60 := by decide +kernel

private theorem adjacent_iff : ∀ i j : Fin 5,
    adjacent signature i j = true ↔ i+1=j ∨ j+1=i := by decide +kernel

private theorem common_or_equal : ∀ i j : Fin 5, adjacent signature i j = false →
    i=j ∨ ∃ k : Fin 5, adjacent signature i k = true ∧ adjacent signature j k = true := by
  decide +kernel

theorem quarter {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (p : Fin 5 → V) (cycle : ∀ i, G.Adj (p i) (p (i+1))) (s : V → Bool)
    (outside : BipartiteOff G p s) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    4*value G w ≤ density G w := by
  have yes (i j : Fin 5) (a : adjacent signature i j = true) : G.Adj (p i) (p j) := by
    obtain h|h := (adjacent_iff i j).mp a
    · rw [←h]; exact cycle i
    · rw [←h]; exact (cycle j).symm
  have sig (i j : Fin 5) : adjacent signature i j = decide (G.Adj (p i) (p j)) := by
    cases a : adjacent signature i j with
    | true => simp [yes i j a]
    | false =>
      suffices h : ¬G.Adj (p i) (p j) by simp [h]
      rcases common_or_equal i j a with eq|⟨k,ik,jk⟩
      · simp [eq]
      · intro ij
        exact OMA.R_Erdos23_erdos_23_R2.tri tf ij (yes _ _ ik) (yes _ _ jk)
  have h := certificate_bound G tf p s outside signature sig w nn cuts 60 covers
  have size : mass cuts = 240 := by decide +kernel
  rw [size] at h
  norm_num at h
  linarith

/-- The quarter estimate tolerates omitted edges. In particular, one may omit
the monochromatic edges of a coloring outside the pentagon. -/
theorem repair_cost {V : Type} [Fintype V] {G J : SimpleGraph V} (sub : J ≤ G)
    (tf : J.CliqueFree 3) (p : Fin 5 → V) (cycle : ∀ i, J.Adj (p i) (p (i+1))) (s : V → Bool)
    (outside : BipartiteOff J p s) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    4*value G w ≤ density G w + 3*ApproxRamsey.omitted G J w := by
  have a := ApproxRamsey.subgraph_loss sub w nn
  have b := quarter J tf p cycle s outside w nn
  unfold ApproxRamsey.omitted at *
  linarith

/-- Bipartiteness on a vertex subset, expressed by a proper binary coloring there. -/
def TwoColorOn {V : Type} (G : SimpleGraph V) (X : Set V) :=
  ∃ c : V → Bool, ∀ i ∈ X, ∀ j ∈ X, G.Adj i j → c i ≠ c j

/-- Equivalently, the graph contains no two vertex-disjoint odd cycles. -/
def OddPackingAtMostOne {V : Type} (G : SimpleGraph V) :=
  ∀ X : Set V, TwoColorOn G X ∨ TwoColorOn G Xᶜ

/-- Mathlib's even-closed-walk characterization gives a direct parity formulation of
the packing hypothesis on the two complementary induced subgraphs. -/
theorem twoColorOn_iff {V : Type} (G : SimpleGraph V) (X : Set V) :
    TwoColorOn G X ↔ ∀ v : X, ∀ p : (G.induce X).Walk v v, Even p.length := by
  rw [←two_colorable_iff_forall_loop_even]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨⟨fun i ↦ finTwoEquiv.symm (c i),fun {i j} e ↦ fun eq ↦
      h _ i.property _ j.property e (finTwoEquiv.symm.injective eq)⟩⟩
  · rintro ⟨c⟩
    classical
    refine ⟨fun i ↦ if h : i ∈ X then finTwoEquiv (c ⟨i,h⟩) else false,?_⟩
    intro i hi j hj e
    simp only [dif_pos hi,dif_pos hj,ne_eq,Equiv.apply_eq_iff_eq]
    exact c.valid (show (G.induce X).Adj ⟨i,hi⟩ ⟨j,hj⟩ from e)

private theorem odd : ∀ c : Fin 5 → Bool, ¬(∀ i, c i ≠ c (i+1)) := by decide +kernel

/-- A violation requires two disjoint nonbipartite induced subgraphs, even when
the conjecture is tested with arbitrary vertex weights. -/
theorem packing_bound {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (packing : OddPackingAtMostOne G) (paper : LeafBridge.PublishedTails)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w ≤ 2/25 := by
  classical
  by_cases free : PentagonTransversal.NoPentagon G
  · linarith only [PentagonBias.uniform_bound G tf free w hw]
  unfold PentagonTransversal.NoPentagon at free
  push Not at free
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,ea⟩ := free
  let p : Fin 5 → V := ![a,b,c,d,e]
  have cycle (i : Fin 5) : G.Adj (p i) (p (i+1)) := by
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ea.1
  rcases packing (Set.range p) with ⟨col,h⟩|⟨col,h⟩
  · exact False.elim (odd (col ∘ p) (fun i ↦
      h _ ⟨i,rfl⟩ _ ⟨i+1,rfl⟩ (cycle i)))
  · have outside : BipartiteOff G p col := by
      intro i j hi hj edge
      exact h _ (fun ⟨k,hk⟩ ↦ hi k hk) _ (fun ⟨k,hk⟩ ↦ hj k hk) edge
    have q := quarter G tf p cycle col outside w hw.1
    rcases WeightedTransfer.closed_band paper G tf w hw.1 with done|⟨_,hi⟩
    · unfold WeightedTransfer.Bounded at done
      rw [hw.2] at done
      linarith
    · rw [hw.2] at hi
      linarith

private theorem cases_of_packing {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (packing : OddPackingAtMostOne G) : PentagonTransversal.NoPentagon G ∨
    ∃ (S : Finset V) (p : Fin 5 ≃ S), (∀ i, G.Adj (p i).val (p (i+1)).val) ∧
      ∃ col : ↥(Sᶜ) → Bool, ∀ i j : ↥(Sᶜ), G.Adj i.val j.val → col i ≠ col j := by
  classical
  by_cases free : PentagonTransversal.NoPentagon G
  · exact .inl free
  obtain ⟨S,p,cyc⟩ := PentagonPackingDensity.find_cycle G tf free
  rcases packing (S : Set V) with ⟨col,h⟩|⟨col,h⟩
  · exact False.elim (odd (fun i ↦ col (p i)) (fun i ↦
      h _ (p i).property _ (p (i+1)).property (cyc i)))
  · exact .inr ⟨S,p,cyc,fun i ↦ col i.val,
      fun i j e ↦ h _ (Finset.mem_compl.mp i.property) _ (Finset.mem_compl.mp j.property) e⟩

private theorem finite_linear {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (S : Finset V) (p : Fin 5 ≃ S) (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (col : ↥(Sᶜ) → Bool) (proper : ∀ i j : ↥(Sᶜ), G.Adj i.val j.val → col i ≠ col j)
    (n : ℕ) (outer : n≤1 ∨ 4≤n) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  have cut := PentagonPackingDensity.bipartite_remainder G tf S p cyc col proper
  apply PentagonPackingDensity.finite_of_unit_bound G order
  simp only [WeightedTransfer.Bounded,sum_const,card_univ,nsmul_eq_mul,mul_one,order] at cut ⊢
  push_cast at cut ⊢
  rcases outer with little|large
  · have hn : (n:ℝ)≤1 := by exact_mod_cast little
    nlinarith only [cut,mul_nonneg (show 0≤1-(n:ℝ) by linarith) (show 0≤4-(n:ℝ) by linarith)]
  · have hn : 4≤(n:ℝ) := by exact_mod_cast large
    nlinarith only [cut,mul_nonneg (sub_nonneg.mpr hn) (show 0≤(n:ℝ)-1 by linarith)]

/-- If deleting a pentagon leaves a bipartite graph, all orders satisfy the bound. -/
theorem finite_complement {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (S : Finset V) (p : Fin 5 ≃ S) (cyc : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (col : ↥(Sᶜ) → Bool) (proper : ∀ i j : ↥(Sᶜ), G.Adj i.val j.val → col i ≠ col j)
    (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  by_cases small : n=2 ∨ n=3
  · obtain ⟨T,ht⟩ := SmallPentagonMap.small G tf S p cyc col proper n small order
    obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
    exact ⟨K,sub,bip,removed.trans_le ht⟩
  · exact finite_linear G tf S p cyc col proper n (by omega) order

/-- The linear insertion estimate suffices from twenty vertices onwards. -/
theorem finite_large {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (packing : OddPackingAtMostOne G) (n : ℕ) (large : 4 ≤ n) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  rcases cases_of_packing G tf packing with free|⟨S,p,cyc,col,proper⟩
  · exact PentagonPackingDensity.finite49 G tf (.stop G free) (by simp) order
  · exact finite_linear G tf S p cyc col proper n (.inr large) order

/-- Orders ten and fifteen use explicit exceptional-neighbor certificates. The other
orders use the linear insertion estimate. No published density theorem is required. -/
theorem finite_unconditional {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (packing : OddPackingAtMostOne G) (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  rcases cases_of_packing G tf packing with free|⟨S,p,cyc,col,proper⟩
  · exact PentagonPackingDensity.finite49 G tf (.stop G free) (by simp) order
  · exact finite_complement G tf S p cyc col proper n order

/-- The source may contain many disjoint odd cycles: only its homomorphic image
needs to have packing number at most one. -/
theorem hom_weight {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V) (F : SimpleGraph U)
    (tf : F.CliqueFree 3) (f : G →g F) (packing : OddPackingAtMostOne F)
    (paper : LeafBridge.PublishedTails) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) :
    value G w ≤ 2/25 := by
  have load : HomDefect.load f w ∈ stdSimplex ℝ U := by
    constructor
    · intro j
      apply sum_nonneg
      intro i _
      split <;> simp [hw.1]
    · unfold HomDefect.load
      rw [sum_comm]
      simpa using hw.2
  have zero : HomDefect.defect G F f w = 0 := by
    unfold HomDefect.defect
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases e : G.Adj i j <;> simp [e,f.map_rel]
  have cost := HomDefect.pullback G F f w hw.1
  rw [zero,add_zero] at cost
  exact cost.trans (packing_bound F tf packing paper _ load)

/-- The finite deletion statement also covers every subgraph of a blowup of a
triangle-free graph with no two vertex-disjoint odd cycles. -/
theorem finite_hom {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V) (F : SimpleGraph U)
    (tf : F.CliqueFree 3) (f : G →g F) (packing : OddPackingAtMostOne F) (paper : LeafBridge.PublishedTails)
    (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  have good : LeafBridge.Good G n := by
    by_cases zero : n = 0
    · let : IsEmpty V := Fintype.card_eq_zero_iff.mp (show Fintype.card V = 0 by omega)
      exact (LeafBridge.good_iff G n).2 ⟨fun _ ↦ false,by simp [Blowup.loss]⟩
    by_contra bad
    obtain ⟨b,w,above,peak⟩ := WeightedExtremum.from_bad G n (by omega) order bad
    have le := hom_weight G F tf f packing paper w peak.1.1
    linarith only [le,peak.2.1,above]
  obtain ⟨T,h⟩ := good
  obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bip,removed.trans_le h⟩

theorem finite {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (packing : OddPackingAtMostOne G) (paper : LeafBridge.PublishedTails)
    (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 :=
  finite_hom G G tf (SimpleGraph.Hom.id : G →g G) packing paper n order

#print axioms finite_complement
#print axioms finite_unconditional
#print axioms finite_hom
#print axioms finite
#print axioms repair_cost
#print axioms quarter
#print axioms packing_bound
end Erdos23.PentagonPacking
