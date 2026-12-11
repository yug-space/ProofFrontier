import SeparatorProfiles

/-! Cut certificates for a three-coloring whose first class has few mutually
incompatible vertices. Incompatible endpoints are joined by a walk of length three. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.TripartiteProfiles
open WeightedExtremum WeightedNeighborhood WeightedTransfer CounterRamseyCover

/-- Identifying the endpoints of a three-edge walk would create a triangle. -/
def Conflict {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ u v, G.Adj a u ∧ G.Adj u v ∧ G.Adj v b

/-- None is the class to compress. The other two classes form the bipartite remainder. -/
structure Coloring {V : Type} (G : SimpleGraph V) (k : ℕ) where
  shore : V → Option Bool
  proper : ∀ u v, G.Adj u v → shore u ≠ shore v
  block : V → Fin k
  separate : ∀ a b, shore a = none → shore b = none → Conflict G a b → block a ≠ block b

/-- With an injective labeling on the first class the conflict condition follows
just from triangle-freeness. Thus this covers ordinary small color classes too. -/
def of_injective {V : Type} (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (s : V → Option Bool) (p : ∀ u v, G.Adj u v → s u ≠ s v)
    {k : ℕ} (b : V → Fin k) (inj : ∀ u v, s u = none → s v = none → b u = b v → u = v) :
    Coloring G k where
  shore := s
  proper := p
  block := b
  separate a z ha hz := by
    rintro ⟨u,v,au,uv,vz⟩ eq
    obtain rfl := inj a z ha hz eq
    exact OMA.R_Erdos23_erdos_23_R2.tri tf au vz.symm uv

abbrev Mask (k : ℕ) := Fin (2^k)
abbrev Label (k : ℕ) := Fin k ⊕ (Bool × Mask k)

def code {k : ℕ} : Label k → ℕ
  | .inl i => i.val
  | .inr (s,m) => k + (if s then 2^k else 0) + m.val

def touches {k : ℕ} (x : Mask k) (i : Fin k) := x.val.testBit i.val

def allowed {k : ℕ} : Label k → Label k → Bool
  | .inl _, .inl _ => false
  | .inl i, .inr (_,x) => touches x i
  | .inr (_,x), .inl i => touches x i
  | .inr (s,x), .inr (t,y) =>
    decide (s ≠ t) && (List.finRange k).all (fun i ↦ !(touches x i && touches y i))

theorem disjoint_iff {k : ℕ} (x y : Mask k) :
    (List.finRange k).all (fun i ↦ !(touches x i && touches y i)) = true ↔
      ∀ i, ¬ (touches x i = true ∧ touches y i = true) := by
  simp only [List.all_eq_true,List.mem_finRange,forall_const]
  apply forall_congr'
  intro i
  cases touches x i <;> cases touches y i <;> decide

/-- The universal finite graph has k anchor vertices and two vertices per subset
of anchors, one on each side of the bipartite remainder. -/
def template (k : ℕ) : SimpleGraph (Label k) where
  Adj x y := allowed x y = true
  symm := by
    constructor
    rintro (i|⟨s,x⟩) (j|⟨t,y⟩) <;> simp only [allowed]
    · exact id
    · exact id
    · exact id
    · simp only [Bool.and_eq_true,decide_eq_true_eq,disjoint_iff]
      exact fun ⟨st,h⟩ ↦ ⟨Ne.symm st,fun j e ↦ h j e.symm⟩
  loopless := ⟨by rintro (i|⟨s,x⟩) <;> simp [allowed]⟩

def colors {k : ℕ} : Label k → Option Bool
  | .inl _ => none
  | .inr (s,_) => some s

theorem proper_template {k : ℕ} (i j : Label k) (h : (template k).Adj i j) :
    colors i ≠ colors j := by
  rcases i with a|⟨s,x⟩ <;> rcases j with b|⟨t,y⟩ <;> simp_all [colors,template,allowed]

theorem free_template (k : ℕ) : (template k).CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
  change allowed a b = true at ab
  change allowed a c = true at ac
  change allowed b c = true at bc
  rcases a with i|⟨s,x⟩ <;> rcases b with j|⟨t,y⟩ <;> rcases c with l|⟨r,z⟩ <;>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,disjoint_iff] at ab ac bc
  all_goals first | contradiction | exact bc.2 _ ⟨ab,ac⟩ | exact ac.2 _ ⟨ab,bc⟩ |
    exact ab.2 _ ⟨ac,bc⟩ | (cases s <;> cases t <;> cases r <;> simp_all)

def encode {k : ℕ} (f : Fin k → Bool) : Mask k :=
  let b := BitVec.ofBoolListLE (List.ofFn f)
  ⟨b.toNat,by simpa [b] using b.isLt⟩

theorem bit {k : ℕ} (f : Fin k → Bool) (i : Fin k) : touches (encode f) i = f i := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD]

private theorem labels {V : Type} {G : SimpleGraph V} {k : ℕ} (C : Coloring G k) :
    ∃ f : V → Label k, ∀ u v, G.Adj u v → allowed (f u) (f v) = true := by
  classical
  let P (v : V) (i : Fin k) := ∃ a, C.shore a = none ∧ C.block a = i ∧ G.Adj a v
  let m (v : V) := encode (fun i ↦ decide (P v i))
  let f (v : V) : Label k := match C.shore v with
    | none => .inl (C.block v)
    | some s => .inr (s,m v)
  refine ⟨f,?_⟩
  intro u v uv
  have different := C.proper u v uv
  cases hu : C.shore u with
  | none =>
    cases hv : C.shore v with
    | none => simp_all
    | some t =>
      have hit : P v (C.block u) := ⟨u,hu,rfl,uv⟩
      simp [f,hu,hv,allowed,m,bit,hit]
  | some s =>
    cases hv : C.shore v with
    | none =>
      have hit : P u (C.block v) := ⟨v,hv,rfl,uv.symm⟩
      simp [f,hu,hv,allowed,m,bit,hit]
    | some t =>
      have ne : s ≠ t := by simpa [hu,hv] using different
      have disjoint (i : Fin k) : ¬(P u i ∧ P v i) := by
        rintro ⟨⟨a,ha,ia,au⟩,⟨b,hb,ib,bv⟩⟩
        exact C.separate a b ha hb ⟨u,v,au,uv,bv.symm⟩ (ia.trans ib.symm)
      simpa [f,hu,hv,allowed,ne,m,bit,Bool.not_eq_true'] using
        (fun i ↦ not_and_or.mp (disjoint i))

/-- The weighted three-colorable problem is equivalent to testing a single
explicit triangle-free graph for each k, with all nonnegative weights. -/
theorem universal_iff :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ s : V → Option Bool, (∀ i j, G.Adj i j → s i ≠ s j) →
      ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → Bounded G w) ↔
    (∀ k, ∀ w : Label k → ℝ, (∀ i, 0 ≤ w i) → Bounded (template k) w) := by
  constructor
  · exact fun h k ↦ h _ _ (free_template k) colors proper_template
  · intro h V inst G tf s proper w nn
    let b := Fintype.equivFin V
    let C := of_injective G tf s proper b (fun _ _ _ _ eq ↦ b.injective eq)
    obtain ⟨f,map⟩ := labels C
    exact WeightedCover.hom_bound G (template _) f map (h _) w nn

private theorem transfer {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (C : Coloring G k) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (cuts : Certificate) (z : ℕ)
    (bound : ∀ x y : Label k, allowed x y = true → score (code x) (code y) cuts ≤ z) :
    (mass cuts : ℝ) * value G w ≤ z * density G w := by
  obtain ⟨f,h⟩ := labels C
  exact ApproxRamsey.cover G (fun i ↦ code (f i)) w nn cuts z (fun u v e ↦ bound _ _ (h u v e))

private def cuts2 : Certificate := [
  (31,2), (71,2), (174,1), (309,1), (451,2),
  (714,1), (849,1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cert2 : ∀ x y : Label 2, allowed x y = true →
    score (code x) (code y) cuts2 ≤ 2 := by decide +kernel

theorem rate2 {V : Type} [Fintype V] (G : SimpleGraph V) (C : Coloring G 2)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : 5 * value G w ≤ 1 * density G w := by
  have h := transfer G C w nn cuts2 2 cert2
  have hm : mass cuts2 = 10 := by decide +kernel
  rw [hm] at h
  norm_num at h
  linarith only [h]

private def cuts3 : Certificate := [
  (191,1), (1023,2), (2063,2), (3263,1), (47111,1),
  (87390,1), (157293,1), (231307,1), (260103,2), (309263,1),
  (350550,1), (420453,1), (494467,1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cert3 : ∀ x y : Label 3, allowed x y = true →
    score (code x) (code y) cuts3 ≤ 4 := by decide +kernel

theorem rate3 {V : Type} [Fintype V] (G : SimpleGraph V) (C : Coloring G 3)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : 4 * value G w ≤ 1 * density G w := by
  have h := transfer G C w nn cuts3 4 cert3
  have hm : mass cuts3 = 16 := by decide +kernel
  rw [hm] at h
  norm_num at h
  linarith only [h]

private def cuts4 : Certificate := [
  (4479,21), (96255,30), (1053055,27), (2276350,12), (4513277,12),
  (9371644,4), (17244027,12), (34586618,4), (68149241,4), (268956023,12),
  (291508607,3), (292552719,21), (292552735,27), (292557167,3), (537918454,4),
  (581090302,2), (581968574,24), (1074789877,4), (1153752573,2), (1154499805,24),
  (2296966908,11), (4296015731,4), (4412874619,2), (4413523739,24), (6174536055,2),
  (6175158295,24), (6307184655,30), (8777314234,11), (11452721854,4), (11453770414,4),
  (11545604790,11), (11743002670,12), (11743011502,2), (17403039705,11), (20615318749,4),
  (20616367309,4), (20674639061,11), (20903362637,12), (20903380173,2), (30316891931,4),
  (30317940491,4), (30350997267,11), (30592205067,12), (30592272139,2), (34091823127,4),
  (34092871687,4), (34115424263,12), (34115514375,2), (38368479468,11), (48044837674,11),
  (51316437030,11), (57173871945,11), (59942162501,11), (64423461004,4), (66422509827,11),
  (67644686858,4), (68181558281,4), (68651327494,4), (68684890117,4), (68710105091,4)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cert4 : ∀ x y : Label 4, allowed x y = true →
    score (code x) (code y) cuts4 ≤ 150 := by decide +kernel

theorem rate4 {V : Type} [Fintype V] (G : SimpleGraph V) (C : Coloring G 4)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : 97 * value G w ≤ 25 * density G w := by
  have h := transfer G C w nn cuts4 150 cert4
  have hm : mass cuts4 = 582 := by decide +kernel
  rw [hm] at h
  norm_num at h
  linarith only [h]

theorem two_bound {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (C : Coloring G 2) (w : V → ℝ) (unit : w ∈ stdSimplex ℝ V) : value G w ≤ 2/25 :=
  one_fifth G tf w unit (by simpa using rate2 G C w unit.1)

theorem three_bound {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (paper : LeafBridge.PublishedTails) (C : Coloring G 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    Bounded G w := by
  rcases closed_band paper G tf w nn with done | ⟨_,hi⟩
  · exact done
  have h := rate3 G C w nn
  unfold Bounded
  linarith

/-- The four-block certificate proves the target at every density up to 0.3104. -/
theorem four_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : Coloring G 4) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (low : 625*density G w ≤ 194*(∑ i, w i)^2) : Bounded G w := by
  have h := rate4 G C w nn
  unfold Bounded
  linarith

/-- Original bipartite-subgraph formulation for a graph with three compatible blocks. -/
theorem finite_three {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (paper : LeafBridge.PublishedTails) (C : Coloring G 3) (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  have good : LeafBridge.Good G n := by
    by_cases hn : n = 0
    · have empty := Fintype.card_eq_zero_iff.mp (show Fintype.card V = 0 by omega)
      let : IsEmpty V := empty
      exact (LeafBridge.good_iff G n).2 ⟨fun _ ↦ false, by simp [Blowup.loss]⟩
    by_contra bad
    obtain ⟨b,w,above,peak⟩ := from_bad G n (by omega) order bad
    have h := three_bound G tf paper C w peak.1.1.1
    unfold Bounded at h
    rw [peak.2.1, peak.1.1.2] at h
    linarith
  obtain ⟨T,h⟩ := good
  obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bip,removed.trans_le h⟩

end Erdos23.TripartiteProfiles
