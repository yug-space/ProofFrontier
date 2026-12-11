import TripartiteProfiles

/-! Triangle-free graphs which become bipartite on removing a few vertices,
and arbitrary graphs mapping to them. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.OddTransversal
open TripartiteProfiles CounterRamseyCover WeightedExtremum WeightedNeighborhood WeightedTransfer

/-- A binary encoding of unordered anchor edges; the diagonal is always zero. -/
def adjacent {k : ℕ} (d : ℕ) (i j : Fin k) : Bool :=
  decide (i ≠ j) && d.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)

def valid {k : ℕ} (d : ℕ) : Label k → Bool
  | .inl _ => true
  | .inr (_,m) => (List.finRange k).all fun i ↦ (List.finRange k).all fun j ↦
    !(touches m i && touches m j && adjacent d i j)

def linked {k : ℕ} (d : ℕ) (x y : Label k) : Bool :=
  match x, y with
  | .inl i, .inl j => adjacent d i j
  | _, _ => allowed x y

/-- The listed vertices hit every odd cycle whenever the remainder admits this coloring. -/
def BipartiteOff {V : Type} (G : SimpleGraph V) {k : ℕ} (p : Fin k → V) (s : V → Bool) :=
  ∀ u v, (∀ i, p i ≠ u) → (∀ j, p j ≠ v) → G.Adj u v → s u ≠ s v

private theorem representation {V : Type} (G : SimpleGraph V) (tf : G.CliqueFree 3)
    {k : ℕ} (p : Fin k → V) (s : V → Bool) (outside : BipartiteOff G p s)
    {d : ℕ} (sig : ∀ i j, adjacent d i j = decide (G.Adj (p i) (p j))) :
    ∃ f : V → Label k, (∀ u, valid d (f u) = true) ∧
      ∀ u v, G.Adj u v → linked d (f u) (f v) = true := by
  classical
  let m (u : V) := encode (fun i ↦ decide (G.Adj u (p i)))
  let f (u : V) : Label k := if h : ∃ i, p i = u then .inl h.choose else .inr (s u,m u)
  refine ⟨f,?_,?_⟩
  · intro u
    by_cases h : ∃ i, p i = u
    · simp [f,h,valid]
    simp only [f,dif_neg h,valid,List.all_eq_true,List.mem_finRange,forall_const,m,bit,sig]
    intro i j
    by_cases a : G.Adj u (p i) <;> by_cases b : G.Adj u (p j) <;> simp [a,b]
    exact OMA.R_Erdos23_erdos_23_R2.tri tf a b
  · intro u v uv
    by_cases hu : ∃ i, p i = u <;> by_cases hv : ∃ i, p i = v
    · simp [f,hu,hv,linked,sig,hu.choose_spec,hv.choose_spec,uv]
    · simp [f,hu,hv,linked,allowed,m,bit,hu.choose_spec,uv.symm]
    · simp [f,hu,hv,linked,allowed,m,bit,hv.choose_spec,uv]
    · have ne := outside u v (not_exists.mp hu) (not_exists.mp hv) uv
      have no (i : Fin k) : ¬(G.Adj u (p i) ∧ G.Adj v (p i)) := fun h ↦
        OMA.R_Erdos23_erdos_23_R2.tri tf uv h.1 h.2
      simpa [f,hu,hv,linked,allowed,ne,m,bit] using (fun i ↦ not_and_or.mp (no i))

/-- Apply a checked distribution of cuts on the valid anchor and neighborhood types. -/
theorem certificate_bound {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    {k : ℕ} (p : Fin k → V) (s : V → Bool) (outside : BipartiteOff G p s)
    (d : ℕ) (sig : ∀ i j, adjacent d i j = decide (G.Adj (p i) (p j)))
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (C : Certificate) (cap : ℕ)
    (cert : ∀ x y : Label k, valid d x = true → valid d y = true → linked d x y = true →
      score (code x) (code y) C ≤ cap) :
    (mass C : ℝ) * value G w ≤ cap * density G w := by
  obtain ⟨f,ok,edge⟩ := representation G tf p s outside sig
  exact ApproxRamsey.cover G (fun i ↦ code (f i)) w nn C cap
    (fun i j e ↦ cert _ _ (ok i) (ok j) (edge i j e))

/-- Pair coordinates are indexed by the higher endpoint, starting at zero. -/
private theorem signature {V : Type} (G : SimpleGraph V) {k l : ℕ} (p : Fin k → V)
    (pairs : Fin l → Fin k × Fin k)
    (table : ∀ i j : Fin k, i ≠ j → ∃ t, t.val =
      max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val ∧
      (pairs t = (i,j) ∨ pairs t = (j,i))) :
    ∃ d : Fin (2^l), ∀ i j, adjacent d.val i j = decide (G.Adj (p i) (p j)) := by
  classical
  let a (t : Fin l) := decide (G.Adj (p (pairs t).1) (p (pairs t).2))
  refine ⟨encode a,?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [adjacent]
  obtain ⟨t,ht,orient⟩ := table i j h
  have read : (encode a).val.testBit t.val = a t := bit a t
  rcases orient with f|f <;> simp [adjacent,h,←ht,read,a,f,G.adj_comm (p j) (p i)]

private def free {k : ℕ} (d : ℕ) : Bool :=
  (List.finRange k).all fun i ↦ (List.finRange k).all fun j ↦ (List.finRange k).all
    fun z ↦ !(adjacent d i j && adjacent d j z && adjacent d i z)

private theorem free_of_signature {V : Type} (G : SimpleGraph V) (tf : G.CliqueFree 3)
    {k : ℕ} (p : Fin k → V) {d : ℕ} (sig : ∀ i j, adjacent d i j = decide (G.Adj (p i) (p j))) :
    free (k := k) d = true := by
  simp only [free,List.all_eq_true,List.mem_finRange,forall_const,sig]
  intro i j z
  by_cases a : G.Adj (p i) (p j) <;> by_cases b : G.Adj (p j) (p z) <;> simp [a,b]
  exact fun c ↦ OMA.R_Erdos23_erdos_23_R2.tri tf a c b

private theorem compare_rate {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) {m z a b : ℕ} (bound : (m : ℝ)*value G w ≤ z*density G w)
    (pos : 0 < m) (ratio : a*z ≤ b*m) : (a : ℝ)*value G w ≤ b*density G w := by
  have den : 0 ≤ density G w := by
    unfold density deg
    exact sum_nonneg fun i _ ↦ mul_nonneg (nn i) (sum_nonneg fun j _ ↦
      mul_nonneg (by unfold adj; split <;> norm_num) (nn j))
  have ratio' : (a : ℝ)*z ≤ b*m := by exact_mod_cast ratio
  have pos' : (0:ℝ) < m := by exact_mod_cast pos
  apply le_of_mul_le_mul_left (a := (m:ℝ)) _ pos'
  nlinarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right ratio' den]

private def cuts3_0 : Certificate := [
  (191,1), (1023,2), (2063,2), (3263,1), (47111,1),
  (87390,1), (157293,1), (231307,1), (260103,2), (309263,1),
  (350550,1), (420453,1), (494467,1)]
private def cuts3_1 : Certificate := [
  (2041,2), (2042,2), (36043,1), (71130,2), (100314,6),
  (141033,2), (165865,6), (198648,6), (210800,1), (235474,3),
  (239585,3), (313483,1), (383250,2), (453153,2), (488240,1),
  (512914,3), (514434,6), (517025,3), (518785,6), (522241,2),
  (522242,2), (523008,6)]
private def cuts3_3 : Certificate := [
  (2042,1), (2044,1), (10108,1), (34778,1), (133097,2),
  (133113,2), (145268,1), (169938,1), (174049,1), (174057,2),
  (487988,1), (489508,1), (512658,1), (514178,1), (516769,1),
  (518657,2), (518817,2), (522242,1), (522244,1), (522753,2)]
private def cuts3 (d : ℕ) : Certificate := match d with
  | 1 => cuts3_1
  | 3 => cuts3_3
  | _ => cuts3_0
private def canon3 (d : Fin 8) : ℕ := (#[0,1,1,3,1,3,3,0] : Array ℕ)[d.val]!
private def perm3 (d : Fin 8) : ℕ := (#[0,0,1,0,4,2,3,0] : Array ℕ)[d.val]!
private def maps3 : Array (Array ℕ) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
  #[0,2,1,3,4,7,8,5,6,9,10,11,12,15,16,13,14,17,18],
  #[1,0,2,3,5,4,6,7,9,8,10,11,13,12,14,15,17,16,18],
  #[1,2,0,3,5,7,9,4,6,8,10,11,13,15,17,12,14,16,18],
  #[2,0,1,3,7,4,8,5,9,6,10,11,15,12,16,13,17,14,18],
  #[2,1,0,3,7,5,9,4,8,6,10,11,15,13,17,12,16,14,18]]
private def map3 (d : Fin 8) (x : Label 3) : ℕ := (maps3[(perm3 d)]!)[code x]!
private def loc3 : Fin 3 → Fin 3 × Fin 3 :=
  ![(0,1),(0,2),(1,2)]

private theorem edge3_0 : ∀ x y : Label 3, valid 0 x = true → valid 0 y = true →
    linked 0 x y = true → score (code x) (code y) cuts3_0 ≤ 4 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge3_1 : ∀ x y : Label 3, valid 1 x = true → valid 1 y = true →
    linked 1 x y = true → score (code x) (code y) cuts3_1 ≤ 16 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge3_3 : ∀ x y : Label 3, valid 3 x = true → valid 3 y = true →
    linked 3 x y = true → score (code x) (code y) cuts3_3 ≤ 6 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private def index3 (x : ℕ) : Label 3 :=
  if h : x < 3 then .inl ⟨x,h⟩ else .inr (decide (11 ≤ x),⟨(x-3)%8,by omega⟩)
private def relabel3 (d : Fin 8) (x : Label 3) := index3 (map3 d x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem permuted3 : ∀ d : Fin 8, free (k := 3) d.val = true → ∀ x y : Label 3,
    valid d.val x = true → valid d.val y = true → linked d.val x y = true →
    valid (canon3 d) (relabel3 d x) = true ∧ valid (canon3 d) (relabel3 d y) = true ∧
    linked (canon3 d) (relabel3 d x) (relabel3 d y) = true := by decide +kernel

private def cap3 (c : ℕ) : ℕ := match c with
  | 1 => 16
  | 3 => 6
  | _ => 4

private theorem cover3 (d : Fin 8) (x y : Label 3)
    (a : valid (canon3 d) x = true) (b : valid (canon3 d) y = true)
    (e : linked (canon3 d) x y = true) :
    score (code x) (code y) (cuts3 (canon3 d)) ≤ cap3 (canon3 d) := by
  have options : ∀ i : Fin 8, canon3 i = 0 ∨ canon3 i = 1 ∨ canon3 i = 3 := by decide +kernel
  rcases options d with h|h|h
  all_goals simp only [h] at a b e ⊢
  · exact edge3_0 _ _ a b e
  · exact edge3_1 _ _ a b e
  · exact edge3_3 _ _ a b e

private theorem cost3 {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (p : Fin 3 → V) (s : V → Bool) (h : BipartiteOff G p s) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    ∃ d : Fin 8, (∀ i j, adjacent d.val i j = decide (G.Adj (p i) (p j))) ∧
      (mass (cuts3 (canon3 d)) : ℝ) * value G w ≤ cap3 (canon3 d) * density G w := by
  obtain ⟨d,sig⟩ := signature G p loc3 (by decide +kernel)
  obtain ⟨f,ok,edge⟩ := representation G tf p s h sig
  have no := free_of_signature G tf p sig
  have mapped (u v : V) (uv : G.Adj u v) := permuted3 d no _ _ (ok u) (ok v) (edge u v uv)
  exact ⟨d,sig,ApproxRamsey.cover G (fun i ↦ code (relabel3 d (f i))) w nn _ _
    (fun u v e ↦ cover3 d _ _ (mapped u v e).1 (mapped u v e).2.1 (mapped u v e).2.2)⟩

theorem rate3 {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (p : Fin 3 → V) (s : V → Bool) (h : BipartiteOff G p s) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    4 * value G w ≤ 1 * density G w := by
  obtain ⟨d,_,le⟩ := cost3 G tf p s h w nn
  have check : ∀ i : Fin 8, 0 < mass (cuts3 (canon3 i)) ∧
      4 * cap3 (canon3 i) ≤ 1 * mass (cuts3 (canon3 i)) := by decide +kernel
  convert compare_rate G w nn le (check d).1 (check d).2 using 1 <;> norm_num

private def cuts4_0 : Certificate := [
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
private def cuts4_1 : Certificate := [
  (34586618,9), (51359738,13), (68149241,9), (84922361,13), (107933688,6),
  (537918454,9), (806353654,13), (1074789877,9), (1343225077,13), (1617886964,6),
  (8643129274,31), (8710229946,10), (9161408498,18), (9398123190,31), (10471864502,10),
  (13456375730,82), (13741570994,22), (17268854745,31), (17302392793,10), (18321768433,18),
  (18527157461,31), (19064027349,10), (22616735697,82), (22901939665,22), (25770852336,18),
  (25770852337,32), (25770852338,32), (25894490088,38), (27482128368,4), (27656124644,38),
  (30351032211,26), (30352054675,6), (30636244978,26), (30923537314,30), (31206670321,26),
  (31496068545,30), (31777095648,82), (32062308224,7), (49655449386,10), (50192319274,31),
  (51417083942,10), (51450621990,31), (58247612233,10), (59321353545,31), (60009246789,10),
  (60076347461,31), (62543759208,38), (64155027048,6), (64305393764,38), (64406708324,6),
  (67001323795,6), (67376251658,13), (67572806434,30), (67573592834,22), (67644686858,9),
  (67913123081,13), (68145337665,30), (68146255105,22), (68181558281,9), (68634554374,13),
  (68651327494,9), (68668116997,13), (68684890117,9), (68711577344,7), (68712599811,26),
  (68714439170,82), (68716676097,82), (68717864448,82), (68718567938,18), (68718707713,18),
  (68718821376,18), (68718821377,32), (68718821378,32), (68718847488,4), (68718895618,26),
  (68718904321,26)]
private def cuts4_3 : Certificate := [
  (537918454,12), (806091446,1), (806353590,18), (806353910,16), (808188598,3),
  (1347419861,15), (1611661044,14), (1615855348,3), (4581228435,15), (4832886706,14),
  (4849663922,3), (6175849111,1), (6176897718,20), (17180917745,19), (17248026609,13),
  (18527223509,1), (18528262869,3), (18791530228,4), (18797756148,1), (19065141973,5),
  (19066190564,11), (21761081235,1), (21762120595,3), (22012755890,4), (22031613874,1),
  (22298999699,5), (22300048290,11), (22549626833,10), (22549626865,17), (22616735697,21),
  (22637694913,1), (22885171153,12), (22906134465,11), (23153606624,22), (23443013569,7),
  (51448475671,1), (51450490886,1), (51450490918,3), (51450572838,20), (63800889429,3),
  (64337768533,5), (64338817124,11), (64404869189,1), (64406970468,1), (67034747155,3),
  (67571626259,5), (67572674850,11), (67638726915,1), (67640828194,1), (67910321473,1),
  (68178761025,11), (68630360070,18), (68651327494,12), (68651331590,16), (68699574341,15),
  (68701675524,14), (68701675588,3), (68701937668,4), (68712206595,15), (68714307586,14),
  (68714307842,3), (68714569730,4), (68715640129,7), (68716675073,10), (68716676097,21),
  (68716680193,12), (68717732864,22), (68718690305,19), (68718691329,13), (68718772225,17)]
private def cuts4_11 : Certificate := [
  (68153336,4), (89042937,2), (89829337,2), (1074790132,4), (1347353333,2),
  (1348139733,2), (4296015794,4), (4581211059,2), (4581997459,2), (17180917745,10),
  (17268994009,4), (17271009256,1), (18527289045,4), (18529319652,1), (21761097619,4),
  (21763177378,1), (22616735697,10), (22616735713,4), (22616735729,4), (22906142657,5),
  (45899318617,2), (47157629013,2), (50391486739,2), (63080498536,1), (63081284937,2),
  (64338808932,1), (64339595333,2), (67572666658,1), (67573453059,2), (68448159049,4),
  (68449993736,4), (68699836485,4), (68701667332,4), (68712468739,4), (68714299394,4),
  (68715631937,5), (68716676097,10), (68717724673,4), (68718690305,10), (68718773249,4)]
private def cuts4_12 : Certificate := [
  (9371644,1), (15658748,1), (34586618,1), (53456826,1), (1074789877,1),
  (1347419349,1), (4296015731,1), (4581228307,1), (64138248428,1), (64423461004,1),
  (67372057386,1), (67644686858,1), (68666019909,1), (68684890117,1), (68703817987,1),
  (68710105091,1)]
private def cuts4_13 : Certificate := [
  (1048561,1), (1048562,1), (1048565,1), (1048570,1), (34586618,3),
  (40824824,2), (51359738,3), (53456826,4), (1074789877,3), (1081016052,2),
  (1131343848,1), (1343225077,3), (1347419349,4), (1383005924,1), (4296015857,3),
  (4296015858,3), (4296015859,4), (4581228435,4), (4598005682,4), (4600102818,4),
  (5386534865,4), (5390729153,4), (5688524675,1), (64153994088,1), (64155026024,2),
  (64405656164,1), (64406700132,2), (67372057386,4), (67376251658,3), (67644686858,3),
  (68666019909,4), (68668116997,3), (68684890117,3), (68711174915,1), (68712206595,4),
  (68713255458,4), (68714304002,4), (68715364673,4), (68716413185,4), (68718428161,1),
  (68718428162,1), (68718428165,1), (68718428170,1), (68718493697,3), (68718493698,3),
  (68718493699,4)]
private def cuts4_30 : Certificate := [
  (1048563,5), (1048572,5), (9371644,3), (15658748,5), (19918778,1),
  (22015961,1), (26210296,4), (271580854,1), (273678037,1), (277872372,4),
  (4296015731,3), (4298112946,4), (4300210129,4), (4327469032,1), (4579131108,1),
  (4581228307,5), (4591714210,1), (4593811393,1), (64138248428,5), (64423461004,3),
  (68445798698,1), (68447895881,1), (68449010152,1), (68449993096,4), (68697460774,1),
  (68699557957,1), (68700672228,1), (68701655172,4), (68703817987,5), (68710105091,3),
  (68713255330,1), (68714299426,4), (68715352513,1), (68716396609,4), (68718428163,5),
  (68718428172,5)]
private def cuts4 (d : ℕ) : Certificate := match d with
  | 1 => cuts4_1
  | 3 => cuts4_3
  | 11 => cuts4_11
  | 12 => cuts4_12
  | 13 => cuts4_13
  | 30 => cuts4_30
  | _ => cuts4_0
private def canon4 (d : Fin 64) : ℕ := (#[0,1,1,3,1,3,3,0,1,3,3,11,12,13,13,0,1,3,12,13,3,11,13,0,3,0,13,0,13,0,30,0,1,12,3,13,3,13,11,0,3,13,0,0,13,30,0,0,3,13,13,30,0,0,0,0,11,0,0,0,0,0,0,0] : Array ℕ)[d.val]!
private def perm4 (d : Fin 64) : ℕ := (#[0,0,2,0,12,6,8,0,3,1,4,0,0,0,2,0,13,7,1,1,18,6,12,6,9,1,3,1,13,7,0,0,16,4,10,4,20,14,8,8,11,5,4,4,16,2,10,2,21,15,17,3,18,18,20,12,9,9,11,3,21,13,16,0] : Array ℕ)[d.val]!
private def maps4 : Array (Array ℕ) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],
  #[0,1,3,2,4,5,6,7,12,13,14,15,8,9,10,11,16,17,18,19,20,21,22,23,28,29,30,31,24,25,26,27,32,33,34,35],
  #[0,2,1,3,4,5,8,9,6,7,10,11,12,13,16,17,14,15,18,19,20,21,24,25,22,23,26,27,28,29,32,33,30,31,34,35],
  #[0,2,3,1,4,5,8,9,12,13,16,17,6,7,10,11,14,15,18,19,20,21,24,25,28,29,32,33,22,23,26,27,30,31,34,35],
  #[0,3,1,2,4,5,12,13,6,7,14,15,8,9,16,17,10,11,18,19,20,21,28,29,22,23,30,31,24,25,32,33,26,27,34,35],
  #[0,3,2,1,4,5,12,13,8,9,16,17,6,7,14,15,10,11,18,19,20,21,28,29,24,25,32,33,22,23,30,31,26,27,34,35],
  #[1,0,2,3,4,6,5,7,8,10,9,11,12,14,13,15,16,18,17,19,20,22,21,23,24,26,25,27,28,30,29,31,32,34,33,35],
  #[1,0,3,2,4,6,5,7,12,14,13,15,8,10,9,11,16,18,17,19,20,22,21,23,28,30,29,31,24,26,25,27,32,34,33,35],
  #[1,2,0,3,4,6,8,10,5,7,9,11,12,14,16,18,13,15,17,19,20,22,24,26,21,23,25,27,28,30,32,34,29,31,33,35],
  #[1,2,3,0,4,6,8,10,12,14,16,18,5,7,9,11,13,15,17,19,20,22,24,26,28,30,32,34,21,23,25,27,29,31,33,35],
  #[1,3,0,2,4,6,12,14,5,7,13,15,8,10,16,18,9,11,17,19,20,22,28,30,21,23,29,31,24,26,32,34,25,27,33,35],
  #[1,3,2,0,4,6,12,14,8,10,16,18,5,7,13,15,9,11,17,19,20,22,28,30,24,26,32,34,21,23,29,31,25,27,33,35],
  #[2,0,1,3,4,8,5,9,6,10,7,11,12,16,13,17,14,18,15,19,20,24,21,25,22,26,23,27,28,32,29,33,30,34,31,35],
  #[2,0,3,1,4,8,5,9,12,16,13,17,6,10,7,11,14,18,15,19,20,24,21,25,28,32,29,33,22,26,23,27,30,34,31,35],
  #[2,1,0,3,4,8,6,10,5,9,7,11,12,16,14,18,13,17,15,19,20,24,22,26,21,25,23,27,28,32,30,34,29,33,31,35],
  #[2,1,3,0,4,8,6,10,12,16,14,18,5,9,7,11,13,17,15,19,20,24,22,26,28,32,30,34,21,25,23,27,29,33,31,35],
  #[2,3,0,1,4,8,12,16,5,9,13,17,6,10,14,18,7,11,15,19,20,24,28,32,21,25,29,33,22,26,30,34,23,27,31,35],
  #[2,3,1,0,4,8,12,16,6,10,14,18,5,9,13,17,7,11,15,19,20,24,28,32,22,26,30,34,21,25,29,33,23,27,31,35],
  #[3,0,1,2,4,12,5,13,6,14,7,15,8,16,9,17,10,18,11,19,20,28,21,29,22,30,23,31,24,32,25,33,26,34,27,35],
  #[3,0,2,1,4,12,5,13,8,16,9,17,6,14,7,15,10,18,11,19,20,28,21,29,24,32,25,33,22,30,23,31,26,34,27,35],
  #[3,1,0,2,4,12,6,14,5,13,7,15,8,16,10,18,9,17,11,19,20,28,22,30,21,29,23,31,24,32,26,34,25,33,27,35],
  #[3,1,2,0,4,12,6,14,8,16,10,18,5,13,7,15,9,17,11,19,20,28,22,30,24,32,26,34,21,29,23,31,25,33,27,35],
  #[3,2,0,1,4,12,8,16,5,13,9,17,6,14,10,18,7,15,11,19,20,28,24,32,21,29,25,33,22,30,26,34,23,31,27,35],
  #[3,2,1,0,4,12,8,16,6,14,10,18,5,13,9,17,7,15,11,19,20,28,24,32,22,30,26,34,21,29,25,33,23,31,27,35]]
private def map4 (d : Fin 64) (x : Label 4) : ℕ := (maps4[(perm4 d)]!)[code x]!
private def loc4 : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]

private theorem edge4_0 : ∀ x y : Label 4, valid 0 x = true → valid 0 y = true →
    linked 0 x y = true → score (code x) (code y) cuts4_0 ≤ 150 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge4_1 : ∀ x y : Label 4, valid 1 x = true → valid 1 y = true →
    linked 1 x y = true → score (code x) (code y) cuts4_1 ≤ 462 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge4_3 : ∀ x y : Label 4, valid 3 x = true → valid 3 y = true →
    linked 3 x y = true → score (code x) (code y) cuts4_3 ≤ 160 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge4_11 : ∀ x y : Label 4, valid 11 x = true → valid 11 y = true →
    linked 11 x y = true → score (code x) (code y) cuts4_11 ≤ 36 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge4_12 : ∀ x y : Label 4, valid 12 x = true → valid 12 y = true →
    linked 12 x y = true → score (code x) (code y) cuts4_12 ≤ 4 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge4_13 : ∀ x y : Label 4, valid 13 x = true → valid 13 y = true →
    linked 13 x y = true → score (code x) (code y) cuts4_13 ≤ 30 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private theorem edge4_30 : ∀ x y : Label 4, valid 30 x = true → valid 30 y = true →
    linked 30 x y = true → score (code x) (code y) cuts4_30 ≤ 24 := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in decide +kernel
private def index4 (x : ℕ) : Label 4 :=
  if h : x < 4 then .inl ⟨x,h⟩ else .inr (decide (20 ≤ x),⟨(x-4)%16,by omega⟩)
private def relabel4 (d : Fin 64) (x : Label 4) := index4 (map4 d x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem permuted4 : ∀ d : Fin 64, free (k := 4) d.val = true → ∀ x y : Label 4,
    valid d.val x = true → valid d.val y = true → linked d.val x y = true →
    valid (canon4 d) (relabel4 d x) = true ∧ valid (canon4 d) (relabel4 d y) = true ∧
    linked (canon4 d) (relabel4 d x) (relabel4 d y) = true := by decide +kernel

private def cap4 (c : ℕ) : ℕ := match c with
  | 1 => 462
  | 3 => 160
  | 11 => 36
  | 12 => 4
  | 13 => 30
  | 30 => 24
  | _ => 150

private theorem cover4 (d : Fin 64) (x y : Label 4)
    (a : valid (canon4 d) x = true) (b : valid (canon4 d) y = true)
    (e : linked (canon4 d) x y = true) :
    score (code x) (code y) (cuts4 (canon4 d)) ≤ cap4 (canon4 d) := by
  have options : ∀ i : Fin 64, canon4 i = 0 ∨ canon4 i = 1 ∨ canon4 i = 3 ∨ canon4 i = 11 ∨ canon4 i = 12 ∨ canon4 i = 13 ∨ canon4 i = 30 := by decide +kernel
  rcases options d with h|h|h|h|h|h|h
  all_goals simp only [h] at a b e ⊢
  · exact edge4_0 _ _ a b e
  · exact edge4_1 _ _ a b e
  · exact edge4_3 _ _ a b e
  · exact edge4_11 _ _ a b e
  · exact edge4_12 _ _ a b e
  · exact edge4_13 _ _ a b e
  · exact edge4_30 _ _ a b e

private theorem cost4 {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (p : Fin 4 → V) (s : V → Bool) (h : BipartiteOff G p s) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    ∃ d : Fin 64, (∀ i j, adjacent d.val i j = decide (G.Adj (p i) (p j))) ∧
      (mass (cuts4 (canon4 d)) : ℝ) * value G w ≤ cap4 (canon4 d) * density G w := by
  obtain ⟨d,sig⟩ := signature G p loc4 (by decide +kernel)
  obtain ⟨f,ok,edge⟩ := representation G tf p s h sig
  have no := free_of_signature G tf p sig
  have mapped (u v : V) (uv : G.Adj u v) := permuted4 d no _ _ (ok u) (ok v) (edge u v uv)
  exact ⟨d,sig,ApproxRamsey.cover G (fun i ↦ code (relabel4 d (f i))) w nn _ _
    (fun u v e ↦ cover4 d _ _ (mapped u v e).1 (mapped u v e).2.1 (mapped u v e).2.2)⟩

theorem rate4 {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (p : Fin 4 → V) (s : V → Bool) (h : BipartiteOff G p s) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) :
    97 * value G w ≤ 25 * density G w := by
  obtain ⟨d,_,le⟩ := cost4 G tf p s h w nn
  have check : ∀ i : Fin 64, 0 < mass (cuts4 (canon4 i)) ∧
      97 * cap4 (canon4 i) ≤ 25 * mass (cuts4 (canon4 i)) := by decide +kernel
  convert compare_rate G w nn le (check d).1 (check d).2 using 1 <;> norm_num

/-- With four exceptional vertices, a neighbor inside that set for each vertex
restores the quarter bound. This includes the endpoints of two disjoint edges. -/
theorem four_no_isolates {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (p : Fin 4 → V) (s : V → Bool) (h : BipartiteOff G p s) (inside : ∀ i, ∃ j, G.Adj (p i) (p j))
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : 4*value G w ≤ density G w := by
  obtain ⟨d,sig,le⟩ := cost4 G tf p s h w nn
  have check : ∀ i : Fin 64, free (k := 4) i.val = true → (∀ x : Fin 4, ∃ y : Fin 4, adjacent i.val x y = true) →
      0 < mass (cuts4 (canon4 i)) ∧ 4*cap4 (canon4 i) ≤ 1*mass (cuts4 (canon4 i)) := by
    decide +kernel
  have h' := check d (free_of_signature G tf p sig) (fun i ↦ by obtain ⟨j,e⟩ := inside i; exact ⟨j,by simp [sig,e]⟩)
  simpa using compare_rate G w nn le h'.1 h'.2

/-- Any graph mapping into one of the certified templates satisfies the original
finite conjecture. The quarter premise concerns every vertex weighting on the target. -/
theorem finite_pullback {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V)
    (F : SimpleGraph U) (tf : F.CliqueFree 3) (paper : LeafBridge.PublishedTails)
    (f : G →g F) (quarter : ∀ w : U → ℝ, (∀ i, 0 ≤ w i) → 4*value F w ≤ density F w)
    (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  have safe (w : U → ℝ) (nn : ∀ i, 0 ≤ w i) : Bounded F w := by
    rcases closed_band paper F tf w nn with done | ⟨_,hi⟩
    · exact done
    have q := quarter w nn
    unfold Bounded
    linarith
  have good : LeafBridge.Good G n := by
    by_cases hn : n = 0
    · let : IsEmpty V := Fintype.card_eq_zero_iff.mp (show Fintype.card V = 0 by omega)
      exact (LeafBridge.good_iff G n).2 ⟨fun _ ↦ false,by simp [Blowup.loss]⟩
    by_contra bad
    obtain ⟨b,w,above,peak⟩ := from_bad G n (by omega) order bad
    have h := WeightedCover.hom_bound G F f (fun _ _ e ↦ f.map_rel e) safe w peak.1.1.1
    unfold Bounded at h
    rw [peak.2.1,peak.1.1.2] at h
    linarith
  obtain ⟨T,h⟩ := good
  obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bip,removed.trans_le h⟩

/-- Blowups and arbitrary subgraphs also satisfy the conjecture when the target
has a three-vertex transversal, or a four-vertex one without isolated anchor vertices. -/
theorem finite_hom {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V)
    (F : SimpleGraph U) (tf : F.CliqueFree 3) (paper : LeafBridge.PublishedTails) (f : G →g F)
    (family : (∃ (p : Fin 3 → U) (s : U → Bool), BipartiteOff F p s) ∨
      ∃ (p : Fin 4 → U) (s : U → Bool), BipartiteOff F p s ∧ ∀ i, ∃ j, F.Adj (p i) (p j))
    (n : ℕ) (order : Fintype.card V = 5*n) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card ≤ n^2 := by
  apply finite_pullback G F tf paper f _ n order
  intro w nn
  rcases family with ⟨p,s,bip⟩ | ⟨p,s,bip,inside⟩
  · simpa using rate3 F tf p s bip w nn
  · exact four_no_isolates F tf p s bip inside w nn

end Erdos23.OddTransversal
