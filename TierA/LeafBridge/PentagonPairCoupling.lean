import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! A coupling of the five optimal cuts on two pentagons, with uniform marginals
and an edgewise loss bound on their joining edges. -/
open Finset SimpleGraph
namespace Erdos23.PentagonPairCoupling

abbrev Pos := Fin 5
private abbrev Row := Fin 11
private abbrev Id := Fin 220

/-- The alternating pentagon cut rotated by state s. Exactly the edge from
s−1 to s is monochromatic. -/
def state (s i : Pos) : Bool := decide (((i-s).val % 2) = 1)

theorem internal : ∀ s i : Pos, (state s i = state s (i+1)) ↔ i+1=s := by decide +kernel

private def rowMasks : Array Nat := #[
  0, 1, 2, 4, 5, 8, 9, 10, 16, 18,
  20]
private def row (a : Row) : Nat := rowMasks[a.val]!
private def joined (a : Row) (j : Pos) : Bool := (row a).testBit j.val
private def templates : Array Nat := #[
  8470657, 10668161, 4720897, 21285121, 21304641, 4789569, 21287233, 21320001, 8988289, 11150977,
  10660481, 11152001, 16909570, 21304578, 16959778, 21285154, 21287202, 21319970, 8425986, 10032642,
  10036866, 10102402, 8563330, 10103426, 16850980, 19048484, 19056932, 19188004, 19190052, 17125668,
  1313284, 10103300, 1381956, 10032708, 10036804, 10102340, 11143429, 10668293, 19056901, 19187973,
  19006789, 11142469, 19141957, 17110341, 11015493, 8983877, 10666309, 19054917, 10539333, 8474949,
  19190085, 17125701, 19171845, 10660357, 19048965, 11151877, 10523205, 19173957, 19142213, 17110597,
  11015749, 8984133, 10658373, 19046981, 16852549, 19015237, 8988229, 11150917, 2625576, 19189800,
  1196104, 5591112, 19048616, 2762920, 19056808, 19187880, 5576264, 5838408, 5842504, 1713736,
  19054665, 19189833, 21286985, 21319753, 21315721, 19056777, 19187849, 21285001, 19173961, 21271113,
  19142217, 21304905, 2627145, 4789833, 21013065, 19046985, 21046857, 19015241, 4793929, 2762313,
  19138185, 21300873, 19171977, 21269129, 21046921, 19015305, 4793993, 2762377, 21015177, 19049097,
  4729481, 2763401, 5836842, 21286954, 5591082, 21319722, 21045418, 5841066, 21014698, 16951466,
  5777578, 1714346, 5587114, 21315754, 1198250, 16959658, 5523626, 21285034, 21271050, 5576202,
  21304842, 5838346, 5572234, 21300874, 5507722, 21269130, 21046922, 16918154, 5842570, 1713802,
  21015178, 16951946, 5778058, 1714826, 4235344, 5842000, 2360464, 11150480, 10660016, 11151536,
  10668208, 2410672, 5576016, 5838160, 4510032, 5591376, 5571730, 5842066, 10036370, 10101906,
  5841074, 10035378, 4237490, 8562866, 5777586, 10102962, 9519282, 5587122, 9586866, 8571058,
  5523634, 4507826, 10093842, 5575954, 5838098, 10032402, 5769522, 10094898, 5837106, 10031410,
  9586994, 8571186, 5523762, 4507954, 8442162, 9523506, 4510002, 5591346, 10035252, 10659892,
  10102836, 11151412, 10657876, 10036308, 10101844, 11150420, 10094900, 11143476, 11014452, 10031412,
  9586996, 10668340, 1329460, 2410804, 10539316, 9523508, 2412852, 1397044, 10093908, 11142484,
  2364756, 1381716, 11015508, 10032468, 9584980, 10666324, 10539348, 9523540, 2412884, 1397076]
private def partners : Array Nat := #[
  1634, 12449, 5652, 13072, 17608, 8396, 14472, 18056, 17090, 10433,
  13569, 9985, 6275, 17090, 1291, 12554, 14346, 17930, 10328, 17433,
  16593, 2257, 13072, 1809, 12449, 1634, 794, 4378, 6170, 17433,
  8396, 1291, 5652, 16915, 16467, 2131, 17433, 8473, 4378, 794,
  10328, 16474, 18000, 18056, 16467, 16523, 4378, 8473, 4371, 1291,
  6352, 17608, 17090, 9985, 5890, 13569, 6275, 18049, 18056, 18000,
  16523, 16467, 5890, 9985, 13072, 9992, 16915, 17937, 13072, 5652,
  17090, 6275, 1116, 10328, 668, 4252, 5155, 8739, 8291, 1634,
  8396, 1676, 18056, 14472, 10328, 4252, 668, 17048, 18056, 1676,
  18049, 13408, 12449, 8291, 1291, 9992, 8963, 9985, 8739, 9761,
  17433, 8732, 17048, 668, 8739, 9761, 8963, 9985, 675, 8984,
  6275, 10433, 1291, 17930, 10251, 14346, 8396, 2250, 724, 668,
  2257, 2201, 14346, 10251, 17433, 1116, 14353, 16922, 1634, 8739,
  12834, 5155, 12834, 8739, 12449, 675, 8732, 5652, 10265, 1809,
  668, 724, 2201, 2257, 17433, 10328, 1291, 8396, 13380, 9796,
  12932, 6275, 5344, 8928, 12449, 5792, 13072, 6352, 2257, 16593,
  2257, 6352, 17090, 12932, 2250, 18056, 5652, 14353, 13324, 13380,
  14346, 14402, 12449, 8928, 5344, 1249, 1634, 13408, 1249, 5344,
  13380, 13324, 14402, 14346, 8396, 5316, 12554, 10440, 6275, 9796,
  17475, 13380, 5652, 2131, 16467, 12372, 13380, 17475, 17090, 5316,
  13408, 13058, 10328, 6170, 4322, 5344, 4378, 5400, 12372, 16467,
  1634, 5792, 16474, 17104, 13072, 4371, 4378, 5400, 4322, 5344]
private def signs : Array Nat := #[
  0, 29, 0, 29, 23, 30, 23, 23, 30, 23,
  23, 23, 0, 29, 30, 23, 23, 23, 0, 29,
  23, 23, 30, 23, 0, 29, 23, 23, 23, 30,
  0, 29, 30, 23, 23, 23, 27, 15, 15, 15,
  23, 30, 29, 27, 29, 27, 30, 30, 29, 15,
  17, 27, 27, 15, 15, 15, 23, 30, 29, 27,
  29, 27, 30, 30, 15, 29, 27, 27, 0, 29,
  0, 29, 23, 30, 23, 23, 23, 23, 23, 30,
  27, 15, 15, 15, 27, 15, 15, 15, 30, 30,
  29, 3, 15, 27, 23, 30, 29, 29, 27, 27,
  23, 30, 30, 30, 29, 29, 27, 27, 29, 30,
  15, 27, 27, 15, 15, 15, 23, 30, 29, 27,
  29, 27, 30, 30, 15, 27, 29, 15, 27, 15,
  15, 15, 30, 30, 23, 30, 29, 15, 29, 27,
  29, 27, 29, 27, 0, 29, 0, 29, 23, 23,
  23, 30, 23, 23, 30, 23, 27, 15, 15, 15,
  30, 30, 15, 27, 29, 0, 23, 30, 29, 27,
  29, 27, 27, 15, 15, 15, 23, 30, 30, 30,
  29, 27, 29, 27, 15, 29, 27, 15, 27, 15,
  15, 15, 27, 15, 15, 15, 30, 30, 23, 30,
  29, 23, 15, 27, 29, 29, 27, 27, 30, 30,
  15, 27, 29, 23, 23, 30, 29, 29, 27, 27]
private def containMasks : Array Nat := #[
  1684996666696914987166688442938726917102321526408785780068975640575, 5192296857326196956820977787867135,
  392318858370345996151748744889031849852273644415699906560, 1684996666304596128705020895198990078151842375697536469969309532160,
  295147905110633349120, 22300745198530623141535423124743182153154560,
  5192296857325901808915867154513920, 22300745193338326283000890644117865176760320,
  1684996666696914987166666142193528386479179990690513131707469660160, 392318858370323695406555406562748848961629526550506373120,
  1684996666304596128705020895198990078151842375402388564789973483520, 1684996666696914987166688442938726917102321526408785780068975640575,
  411281982714474593580215940525161089491094028188690134614654976, 1684585384714110716542062921977882113591354235610010082213678285040,
  5986225004738476086388025837679012389141060672032515, 5984854557049235296683814560522621216460340377681920,
  1684996566655600093216392123489837615300560372049221584938609144060, 411276097925612814009950609098008564865283011142327626157506560,
  1684585290557584685741784562205445172339573000609351595786219028720, 22300404921355998753255735804516719581204224,
  1267342248881439792792569118720, 22295300685850917334054903678058452856344320,
  1684996666696914987166688442938726917102321526408785780068975640575, 25916784657323086625667364526393097617538427605848220746294768432,
  24410887291677766814890917781194355731774745872201379706096654, 1604753814091363352908920392980532377294175750890182340093252935920,
  24682568359901898999342618111726385162195567905816696919637368880, 100041309001079979715749182746756494211033570768963465383680,
  87879424296692568940501866566395236510061030181541411554048, 5492464106154535250933633402660285306370963445275454082048,
  1659078363371853988780665146096343095694914477082934532980202520779, 24104093656930137690556371098823627875624783236959715830317066,
  1580070040526778888011221701413180416770940105828575000641612742848, 1684996666696914987166688442938726917102321526408785780068975640575,
  579362235800715645961006044827941125188346054264014368578197636170, 1069835889007842576814136468770462377678363301403428942755617448369,
  80223556384007665079430726550712122659803534072242916441102245378, 52659366775172314703895994119749984682677572640117098380437505026,
  1269011829368324432449490115810779046673937723941446576310199754968, 421364866323758066214898886031591954011593943448159882406824869960,
  845995030728936645490104685626302550393330056944678761221020852368, 20981782591345937692584181721325110045179371217517094057018919716,
  13164852875335319395565065232241146667702185393599940727282336032, 1234509752118925025494463732607229388004700063308435337594800640,
  1684996666696914987166688442938726917102321526408785780068975640575, 1096583499873801360064708740380204644523033264059819803058885885952,
  588413166685185269418975727297854508693387541157701159928996040194, 313148620913915616868715229115727714280131683801740058876,
  202805942947352014988936767346041322038250090435352461312, 415984837328087673732122518529512941003838163240559494342278647555,
  250582041386053324733319179265787860834659744084628034643624984576, 165402795914448669282365927743757367764359841307530516976044609026,
  4499097616339454156920711648455734262493400, 696139917102316483923676661547008,
  1537236694053602844067294182251065503883480]

private def template (t : Id) (i j : Pos) : Bool := templates[t.val]!.testBit (5*i.val+j.val)
private def partner (t : Id) (s : Pos) : Pos := ⟨((partners[t.val]! >>> (3*s.val))%8)%5,by omega⟩
private def flip (t : Id) (s : Pos) : Bool := signs[t.val]!.testBit s.val
private def containsRow (i : Pos) (a : Row) : Nat := containMasks[11*i.val+a.val]!
private def pool (a b c d e : Row) : Nat :=
  containsRow 0 a &&& containsRow 1 b &&& containsRow 2 c &&& containsRow 3 d &&& containsRow 4 e
private def compatible (a b : Row) : Bool := row a &&& row b == 0

private theorem all_rows : ∀ r : Pos → Bool, (∀ j, ¬(r j=true ∧ r (j+1)=true)) →
    ∃ a : Row, ∀ j, joined a j=r j := by decide +kernel

private theorem disjoint_rows : ∀ a b : Row,
    (∀ j, ¬(joined a j=true ∧ joined b j=true)) → compatible a b=true := by decide +kernel

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def PoolOk (a : Row) : Prop := ∀ b : Row, compatible a b=true → ∀ c : Row, compatible b c=true →
    ∀ d : Row, compatible c d=true → ∀ e : Row, compatible d e=true → compatible e a=true → pool a b c d e≠0

private instance (a : Row) : Decidable (PoolOk a) := by unfold PoolOk; infer_instance

private theorem pool0 : PoolOk 0 := by decide +kernel
private theorem pool1 : PoolOk 1 := by decide +kernel
private theorem pool2 : PoolOk 2 := by decide +kernel
private theorem pool3 : PoolOk 3 := by decide +kernel
private theorem pool4 : PoolOk 4 := by decide +kernel
private theorem pool5 : PoolOk 5 := by decide +kernel
private theorem pool6 : PoolOk 6 := by decide +kernel
private theorem pool7 : PoolOk 7 := by decide +kernel
private theorem pool8 : PoolOk 8 := by decide +kernel
private theorem pool9 : PoolOk 9 := by decide +kernel
private theorem pool10 : PoolOk 10 := by decide +kernel

private theorem pool_hit (a : Row) : PoolOk a := by
  fin_cases a
  · exact pool0
  · exact pool1
  · exact pool2
  · exact pool3
  · exact pool4
  · exact pool5
  · exact pool6
  · exact pool7
  · exact pool8
  · exact pool9
  · exact pool10

private theorem mask_limit : ∀ i : Pos, ∀ a : Row, containsRow i a<2^220 := by decide +kernel

private theorem mask_spec : ∀ t : Id, ∀ i : Pos, ∀ a : Row, (containsRow i a).testBit t.val=true →
    ∀ j, joined a j=true → template t i j=true := by decide +kernel

private theorem partner_bijective : ∀ t : Id, Function.Bijective (partner t) := by decide +kernel

private theorem costs : ∀ t : Id, ∀ i j : Pos, template t i j=true →
    (∑ s : Pos, if state s i = (state (partner t s) j ^^ flip t s) then 1 else 0 : ℕ)≤1 := by
  decide +kernel

/-- A joining matrix is legal when the neighbors of each vertex on the other
pentagon form an independent set. -/
def Legal (m : Pos → Pos → Bool) : Prop :=
  (∀ i j, ¬(m i j=true ∧ m i (j+1)=true)) ∧
  (∀ i j, ¬(m i j=true ∧ m (i+1) j=true))

private theorem covered (m : Pos → Pos → Bool) (ok : Legal m) :
    ∃ t : Id, ∀ i j, m i j=true → template t i j=true := by
  choose A exactRow using fun i ↦ all_rows (m i) (ok.1 i)
  have comp (i : Pos) : compatible (A i) (A (i+1))=true := by
    apply disjoint_rows
    intro j
    simpa only [exactRow] using ok.2 i j
  let x := pool (A 0) (A 1) (A 2) (A 3) (A 4)
  have nz : x≠0 := pool_hit (A 0) (A 1) (comp 0) (A 2) (comp 1) (A 3) (comp 2) (A 4) (comp 3) (comp 4)
  have lim : x<2^220 := Nat.and_le_right.trans_lt (mask_limit 4 (A 4))
  let t : Id := ⟨x.log2,(Nat.log2_lt nz).2 lim⟩
  have yes := Nat.testBit_log2 nz
  change (pool (A 0) (A 1) (A 2) (A 3) (A 4)).testBit t.val=true at yes
  simp only [pool,Nat.testBit_and,Bool.and_eq_true] at yes
  have inc : ∀ i, (containsRow i (A i)).testBit t.val=true := by
    intro i
    fin_cases i <;> tauto
  exact ⟨t,fun i j edge ↦ mask_spec t i (A i) (inc i) j ((exactRow i j).trans edge)⟩

/-- A signed matching of the five optimal cut states loses each joining edge
at most once across the five samples. Both pentagons use every state once. -/
theorem matrix_count (m : Pos → Pos → Bool) (ok : Legal m) :
    ∃ (π : Equiv.Perm Pos) (ε : Pos → Bool), ∀ i j, m i j=true →
      (∑ s : Pos, if state s i = (state (π s) j ^^ ε s) then 1 else 0 : ℕ)≤1 := by
  obtain ⟨t,inc⟩ := covered m ok
  exact ⟨Equiv.ofBijective (partner t) (partner_bijective t),flip t,
    fun i j ij ↦ costs t i j (inc i j ij)⟩

private theorem unique_loss : ∀ hits : Pos → Bool,
    (∑ s, if hits s=true then 1 else 0 : ℕ) ≤ 1 →
    ∀ k l, hits k=true → hits l=true → k=l := by decide +kernel

theorem matrix_pair (m : Pos → Pos → Bool) (ok : Legal m) :
    ∃ (π : Equiv.Perm Pos) (ε : Pos → Bool), ∀ i j, m i j=true →
      ∀ k l : Pos, state k i = (state (π k) j ^^ ε k) →
        state l i = (state (π l) j ^^ ε l) → k=l := by
  obtain ⟨π,ε,h⟩ := matrix_count m ok
  refine ⟨π,ε,fun i j ij ↦ ?_⟩
  simpa only [decide_eq_true_eq] using unique_loss
    (fun k ↦ decide (state k i = (state (π k) j ^^ ε k))) (by simpa using h i j ij)

private theorem triangle {V : Type*} {G : SimpleGraph V} (tf : G.CliqueFree 3)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  classical
  exact tf {a,b,c} (is3Clique_iff.mpr ⟨a,b,c,ab,ac,bc,rfl⟩)

/-- Coupling on actual pentagons in any triangle-free graph. No disjointness
assumption is needed for the assertion about their incidence matrix. -/
theorem graph_pair {V : Type*} (G : SimpleGraph V) (tf : G.CliqueFree 3) (p q : Pos → V)
    (pc : ∀ i, G.Adj (p i) (p (i+1))) (qc : ∀ i, G.Adj (q i) (q (i+1))) :
    ∃ (π : Equiv.Perm Pos) (ε : Pos → Bool), ∀ i j, G.Adj (p i) (q j) →
      ∀ k l : Pos, state k i = (state (π k) j ^^ ε k) →
        state l i = (state (π l) j ^^ ε l) → k=l := by
  classical
  let m (i j : Pos) : Bool := decide (G.Adj (p i) (q j))
  have legal : Legal m := by
    constructor
    · intro i j
      simp only [m,decide_eq_true_eq]
      rintro ⟨h₁,h₂⟩
      exact triangle tf h₁ h₂ (qc j)
    · intro i j
      simp only [m,decide_eq_true_eq]
      rintro ⟨h₁,h₂⟩
      exact triangle tf h₁.symm h₂.symm (pc i)
  simpa only [m,decide_eq_true_eq] using matrix_pair m legal

/-- Five losses summed over the samples are at most ten, so the mean joining
loss is at most two. -/
theorem matrix_total (m : Pos → Pos → Bool) (ok : Legal m) :
    ∃ (π : Equiv.Perm Pos) (ε : Pos → Bool),
      (∑ s : Pos, ∑ i : Pos, ∑ j : Pos,
        if m i j=true ∧ state s i=(state (π s) j ^^ ε s) then 1 else 0 : ℕ) ≤ 10 := by
  obtain ⟨π,ε,bound⟩ := matrix_count m ok
  refine ⟨π,ε,?_⟩
  let f (s i j : Pos) : ℕ := if m i j=true ∧ state s i=(state (π s) j ^^ ε s) then 1 else 0
  have entry (i j : Pos) : (∑ s, f s i j) ≤ if m i j=true then 1 else 0 := by
    cases h : m i j with
    | false => simp [f,h]
    | true => simpa [f,h] using bound i j h
  have rowBound : ∀ a : Row, (∑ j : Pos, if joined a j=true then 1 else 0 : ℕ)≤2 := by decide +kernel
  have byRow (i : Pos) : (∑ j, ∑ s, f s i j)≤2 := by
    obtain ⟨a,ha⟩ := all_rows (m i) (ok.1 i)
    apply (sum_le_sum (s := univ) (fun j _ ↦ entry i j)).trans
    simpa only [ha] using rowBound a
  change (∑ s, ∑ i, ∑ j, f s i j)≤10
  rw [sum_comm (f := fun s i ↦ ∑ j, f s i j)]
  have swap (i : Pos) : (∑ s, ∑ j, f s i j) = ∑ j, ∑ s, f s i j := sum_comm
  simp only [swap]
  simpa using sum_le_sum (s := univ) (fun i _ ↦ byRow i)

/-- Joining each left vertex i to right vertices i and i+2 produces a legal
pattern that loses at least two joining edges for every signed state pair. -/
theorem sharp : let m := fun i j : Pos ↦ decide (j=i ∨ j=i+2)
    Legal m ∧ ∀ (k l : Pos) (ε : Bool),
      2 ≤ (∑ i : Pos, ∑ j : Pos, if m i j=true ∧ state k i=(state l j ^^ ε) then 1 else 0 : ℕ) := by
  dsimp only
  constructor
  · unfold Legal
    decide +kernel
  · decide +kernel

#print axioms matrix_total
#print axioms sharp

#print axioms internal
#print axioms matrix_count
#print axioms matrix_pair
#print axioms graph_pair
end Erdos23.PentagonPairCoupling
