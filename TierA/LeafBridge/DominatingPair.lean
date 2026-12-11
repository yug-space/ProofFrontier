import HomDefect
import ChallengerPentagonWeights
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Two dominating vertices force a pentagon homomorphism in a triangle-free graph. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.DominatingPair
open IndependentFace WeightedExtremum SaturatedPeak
variable {V : Type}

private def cut (i x : Fin 5) : Bool := decide ((x-i).val = 2 ∨ (x-i).val = 4)

private theorem marked : ∀ i a b : Fin 5,
    ((cycleGraph 5).Adj a b ∧ cut i a = cut i b) ↔
      (a = i ∧ b = i+1) ∨ (a = i+1 ∧ b = i) := by decide +kernel

private theorem cut_cost (w : Fin 5 → ℝ) (i : Fin 5) :
    form (cycleGraph 5) (cut i) w w = 2*w i*w (i+1) := by
  let p := w i*w (i+1)
  have diff : i ≠ i+1 := by fin_cases i <;> decide
  have cell (a b : Fin 5) : kernel (cycleGraph 5) (cut i) a b*w a*w b =
      (if a=i then if b=i+1 then p else 0 else 0) +
      (if a=i+1 then if b=i then p else 0 else 0) := by
    unfold kernel
    simp only [marked]
    split_ifs <;> simp_all [p,mul_comm]
  unfold form
  simp only [cell,sum_add_distrib,Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, if_true]
  dsimp [p]
  ring

/-- The conjectured weighted bound holds for every graph mapping to a pentagon. -/
theorem five_bound [Fintype V] (G : SimpleGraph V) (f : V → Fin 5)
    (hom : ∀ x y, G.Adj x y → (cycleGraph 5).Adj (f x) (f y))
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w ≤ 2/25 := by
  let y := HomDefect.load f w
  have nn (j : Fin 5) : 0 ≤ y j := sum_nonneg fun i _ ↦ by
    split <;> simp [hw.1 i]
  have mass : ∑ i, y i = 1 := by
    unfold y HomDefect.load
    rw [sum_comm]
    rw [← hw.2]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single (f j)]
    · simp
    · intro k _ ne
      exact if_neg ne.symm
    · simp
  obtain ⟨i,small⟩ := ChallengerPentagonWeights.small_pair y
  rw [mass] at small
  have diff := sq_nonneg (y i-y (i+1))
  have product := mul_nonneg (sub_nonneg.mpr small)
    (by linarith only [nn i,nn (i+1)] : 0 ≤ 2*1+5*(y i+y (i+1)))
  have target := value_le (cycleGraph 5) y (cut i)
  rw [cut_cost] at target
  have defect : HomDefect.defect G (cycleGraph 5) f w = 0 := by
    unfold HomDefect.defect
    exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ if_neg fun h ↦ h.2 (hom i j h.1)
  have pull := HomDefect.pullback G (cycleGraph 5) f w hw.1
  rw [defect,add_zero] at pull
  change value G w ≤ value (cycleGraph 5) y at pull
  nlinarith only [target,product,diff,pull]

/-- A closed dominating pair may have adjacent or nonadjacent members. -/
def Dominates (G : SimpleGraph V) (a b : V) :=
  ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x

private theorem tri {G : SimpleGraph V} (tf : G.CliqueFree 3) {a x y : V}
    (ax : G.Adj a x) (ay : G.Adj a y) (xy : G.Adj x y) : False :=
  OMA.R_Erdos23_erdos_23_R2.tri tf ax ay xy

theorem to_five (G : SimpleGraph V) (tf : G.CliqueFree 3) (a b : V) (dom : Dominates G a b) :
    ∃ f : V → Fin 5, ∀ x y, G.Adj x y → (cycleGraph 5).Adj (f x) (f y) := by
  classical
  by_cases ab : G.Adj a b
  · have covers (x : V) : G.Adj a x ∨ G.Adj b x := by
      rcases dom x with rfl|rfl|ax|bx
      · exact Or.inr ab.symm
      · exact Or.inl ab
      · exact Or.inl ax
      · exact Or.inr bx
    let f (x : V) : Fin 5 := if G.Adj a x then 0 else 1
    refine ⟨f,fun x y edge ↦ ?_⟩
    by_cases ax : G.Adj a x <;> by_cases ay : G.Adj a y
    · exact (tri tf ax ay edge).elim
    · simp only [f,if_pos ax,if_neg ay]; decide
    · simp only [f,if_neg ax,if_pos ay]; decide
    · exact (tri tf ((covers x).resolve_left ax) ((covers y).resolve_left ay) edge).elim
  let f (x : V) : Fin 5 := if x=a then 0 else if x=b then 3 else
    if G.Adj a x then (if G.Adj b x then 4 else 1) else 2
  have tags (x : V) : (f x=0 ∧ x=a) ∨ (f x=3 ∧ x=b) ∨
      (f x=4 ∧ G.Adj a x ∧ G.Adj b x) ∨ (f x=1 ∧ G.Adj a x ∧ ¬G.Adj b x) ∨
      (f x=2 ∧ ¬G.Adj a x ∧ G.Adj b x) := by
    have := dom x
    unfold f
    split_ifs <;> simp_all
  refine ⟨f,fun x y edge ↦ ?_⟩
  have ba : ¬G.Adj b a := fun h ↦ ab h.symm
  have noA : ¬ (G.Adj a x ∧ G.Adj a y) := fun h ↦ tri tf h.1 h.2 edge
  have noB : ¬ (G.Adj b x ∧ G.Adj b y) := fun h ↦ tri tf h.1 h.2 edge
  have yx := edge.symm
  have ne := edge.ne
  rcases tags x with ⟨cx,_⟩|⟨cx,_⟩|⟨cx,_,_⟩|⟨cx,_,_⟩|⟨cx,_,_⟩ <;>
    rcases tags y with ⟨cy,_⟩|⟨cy,_⟩|⟨cy,_,_⟩|⟨cy,_,_⟩|⟨cy,_,_⟩ <;>
    rw [cx,cy] <;> first | decide | grind

/-- A weighted obstruction cannot contain a dominating set of size at most two. -/
theorem no_pair {N : ℕ} (H : Witness (2/25) N) (a b : H.V) : ¬ Dominates H.graph a b := by
  let := H.fintype
  intro dom
  obtain ⟨f,hom⟩ := to_five H.graph H.triangleFree a b dom
  exact H.above.not_ge (H.peak.2.1 ▸ five_bound H.graph f hom H.w H.peak.1.1)

/-- A saturated weighted obstruction has ordinary minimum degree at least three. -/
theorem degree_three {N : ℕ} (H : Witness (2/25) N) (r : H.V) :
    letI := H.fintype
    3 ≤ H.graph.degree r := by
  classical
  let := H.fintype
  let S := H.graph.neighborFinset r
  by_contra! few
  change S.card < 3 at few
  have member (x : H.V) : x ∈ S ↔ H.graph.Adj r x := H.graph.mem_neighborFinset r x
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · apply no_pair H r r
    intro x
    by_cases eq : x = r
    · exact Or.inl eq
    have no (j : H.V) : ¬H.graph.Adj r j := fun edge ↦ by
      have h := (member j).mpr edge
      simp [empty] at h
    obtain ⟨j,hj,_⟩ := H.common (Ne.symm eq) (no x)
    exact (no j hj).elim
  obtain ⟨a,ha⟩ := nonempty
  have existsPair : ∃ b, ∀ j ∈ S, j = a ∨ j = b := by
    have count : (S.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
    rcases (S.erase a).eq_empty_or_nonempty with clear|rest
    · exact ⟨a,fun j hj ↦ Or.inl (by by_contra ne; have h := mem_erase.mpr ⟨ne,hj⟩; simp [clear] at h)⟩
    · obtain ⟨b,hb⟩ := rest
      exact ⟨b,fun j hj ↦ or_iff_not_imp_left.mpr fun ne ↦
        card_le_one.mp count j (mem_erase.mpr ⟨ne,hj⟩) b hb⟩
  obtain ⟨b,cover⟩ := existsPair
  apply no_pair H a b
  intro x
  by_cases eq : x = r
  · exact Or.inr (Or.inr (Or.inl (eq ▸ ((member a).mp ha).symm)))
  by_cases rx : H.graph.Adj r x
  · rcases cover x ((member x).mpr rx) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨j,rj,xj⟩ := H.common (Ne.symm eq) rx
  rcases cover j ((member j).mpr rj) with rfl|rfl
  · exact Or.inr (Or.inr (Or.inl xj.symm))
  · exact Or.inr (Or.inr (Or.inr xj.symm))

private theorem induced_five {G : SimpleGraph V} (tf : G.CliqueFree 3) (f : Fin 5 → V)
    (step : ∀ i, G.Adj (f i) (f (i+1))) : ∃ e : cycleGraph 5 ↪g G, ∀ i, e i = f i := by
  have cyclic : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → i+1=j ∨ j+1=i := by decide +kernel
  have hom (i j : Fin 5) (edge : (cycleGraph 5).Adj i j) : G.Adj (f i) (f j) := by
    rcases cyclic i j edge with h|h
    · exact h ▸ step i
    · exact h ▸ (step j).symm
  have common : ∀ i j : Fin 5, i ≠ j → ¬(cycleGraph 5).Adj i j →
      ∃ k, (cycleGraph 5).Adj k i ∧ (cycleGraph 5).Adj k j := by decide +kernel
  have reflect (i j : Fin 5) (edge : G.Adj (f i) (f j)) : (cycleGraph 5).Adj i j := by
    by_contra no
    have diff : i ≠ j := fun eq ↦ edge.ne (congrArg f eq)
    obtain ⟨k,ki,kj⟩ := common i j diff no
    exact tri tf (hom _ _ ki) (hom _ _ kj) edge
  have separates : ∀ i j : Fin 5, i ≠ j →
      ∃ k, (cycleGraph 5).Adj k i ∧ ¬(cycleGraph 5).Adj k j := by decide +kernel
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    obtain ⟨k,ki,no⟩ := separates i j ne
    exact no (reflect _ _ (eq ▸ hom _ _ ki))
  exact ⟨⟨⟨f,inj⟩,⟨reflect _ _,hom _ _⟩⟩,fun _ ↦ rfl⟩

/-- Every edge of a weighted obstruction lies in an induced pentagon. Its
specified common nonneighbor may be chosen as the opposite pentagon vertex. -/
theorem edge_pentagon_at {N : ℕ} (H : Witness (2/25) N) {u v x : H.V}
    (uv : H.graph.Adj u v) (ux : u ≠ x) (vx : v ≠ x)
    (nu : ¬H.graph.Adj u x) (nv : ¬H.graph.Adj v x) :
    ∃ e : cycleGraph 5 ↪g H.graph, e 0=u ∧ e 1=v ∧ e 3=x := by
  obtain ⟨p,up,xp⟩ := H.common ux nu
  obtain ⟨q,vq,xq⟩ := H.common vx nv
  let f : Fin 5 → H.V := ![u,v,q,x,p]
  have step (i : Fin 5) : H.graph.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact uv | exact vq | exact xq.symm | exact xp | exact up.symm
  obtain ⟨e,eq⟩ := induced_five H.triangleFree f step
  exact ⟨e,eq 0,eq 1,eq 3⟩

theorem edge_pentagon {N : ℕ} (H : Witness (2/25) N) {u v : H.V} (uv : H.graph.Adj u v) :
    ∃ e : cycleGraph 5 ↪g H.graph, e 0=u ∧ e 1=v := by
  have outside := no_pair H u v
  unfold Dominates at outside
  push Not at outside
  obtain ⟨x,xu,xv,nu,nv⟩ := outside
  obtain ⟨e,hu,hv,_⟩ := edge_pentagon_at H uv xu.symm xv.symm nu nv
  exact ⟨e,hu,hv⟩

/-- Every vertex has a neighbor that distinguishes it from each distinct vertex.
Otherwise the inclusion of neighborhoods gives a noninjective endomorphism. -/
theorem private_neighbor {t : ℝ} {N : ℕ} (H : Witness t N) {u v : H.V} (uv : u ≠ v) :
    ∃ p, H.graph.Adj u p ∧ ¬H.graph.Adj v p := by
  classical
  by_contra! incl
  let f (x : H.V) := if x=u then v else x
  have maps (x y : H.V) (edge : H.graph.Adj x y) : H.graph.Adj (f x) (f y) := by
    by_cases hx : x = u <;> by_cases hy : y = u
    · exact (edge.ne (hx.trans hy.symm)).elim
    · simpa [f,hx,hy] using incl y (hx ▸ edge)
    · simpa [f,hx,hy] using (incl x (hy ▸ edge.symm)).symm
    · simpa [f,hx,hy] using edge
  let φ : H.graph →g H.graph := ⟨f,maps _ _⟩
  exact uv (H.core φ (show φ u = φ v by change f u = f v; simp [f]))

/-- Every two-edge path with distinct endpoints extends to an induced pentagon
in the selected positive obstruction. In particular every vertex pair lies on one. -/
theorem path_pentagon {t : ℝ} {N : ℕ} (H : Witness t N) {u r v : H.V}
    (ur : H.graph.Adj u r) (rv : H.graph.Adj r v) (ne : u ≠ v) :
    ∃ e : cycleGraph 5 ↪g H.graph, e 0 = u ∧ e 1 = r ∧ e 2 = v := by
  obtain ⟨p,up,vp⟩ := private_neighbor H ne
  have uv : ¬H.graph.Adj u v := fun e ↦ tri H.triangleFree ur e rv
  have pv : v ≠ p := fun eq ↦ uv (eq ▸ up)
  obtain ⟨q,vq,pq⟩ := H.common pv vp
  let f : Fin 5 → H.V := ![u,r,v,q,p]
  have step (i : Fin 5) : H.graph.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact ur | exact rv | exact vq | exact pq.symm | exact up.symm
  obtain ⟨e,eq⟩ := induced_five H.triangleFree f step
  exact ⟨e,eq 0,eq 1,eq 2⟩

#print axioms path_pentagon
#print axioms edge_pentagon
#print axioms degree_three
#print axioms five_bound
#print axioms no_pair
end Erdos23.DominatingPair
