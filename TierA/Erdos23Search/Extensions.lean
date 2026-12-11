import Std

/-! # Two-vertex extensions of six graphs from McKay's catalogue

Each bit mask has one bit per vertex of an induced order-23 core.  For each
core, two cuts suffice for every triangle-free extension by two vertices.
The graph6 records are the six lines in `minbip23_20x.g6`, from
https://users.cecs.anu.edu.au/~bdm/data/minbip.tar .
-/

namespace Erdos23Extensions

abbrev Mask := BitVec 23

def record (k : Fin 6) : String := match k.val with
  | 0 => "V???CA?_C?GNO]O]GND{Nn`y}Fd{NB~o@~w?^}?B~o??"
  | 1 => "V???G?@@OI?g?n?n?VfyF~Oz|BfyFFtwBy{?}n?Ftw??"
  | 2 => "V???GG??gB?b@E?x_[vwr~EZ{XfwrFvKBze?}x_FvK??"
  | 3 => "V???GGC??E_U?[@B_]Nw\\~Bj{Mfw\\FvaBzp?}{OFva??"
  | 4 => "V???GGC@?G?^?}?}?^FwN~@z{FfwNFvoBzw?}}?Fvo??"
  | _ => "Vs_BjX[N??????????CF~_~yB~cF~Bw^@{N_^BwBw^??"

private def word (k : Fin 6) : Nat :=
  (record k).toList.tail.foldl (fun acc c => 64 * acc + (c.toNat - 63)) 0

def adjacency (k : Fin 6) (i j : Fin 23) : Bool :=
  let hi := max i.val j.val
  let pos := hi * (hi - 1) / 2 + min i.val j.val
  decide (i ≠ j) && (word k).testBit (257 - pos)

/-- Each mask is an adjacency row, checked against the graph6 input below. -/
def neighborRows (k : Fin 6) : List Mask := match k.val with
  | 0 => [493440, 7895040, 8355840, 8355840, 8355840, 8355840, 8355840, 7895041, 7895041, 7895041, 7895041, 493442, 493442, 493442, 493442, 30845, 30845, 30845, 30845, 2046, 2046, 2046, 2046]
  | 1 => [8355840, 8355840, 8355840, 8355840, 8355840, 495168, 7893024, 495360, 7893120, 7893152, 7893152, 7893152, 495424, 495424, 495424, 28863, 28863, 28863, 28863, 3935, 3935, 3935, 3935]
  | 2 => [8355840, 8355840, 8355840, 8355840, 8355840, 497856, 7889440, 7889952, 7890432, 497984, 498048, 7890464, 7890464, 498112, 498112, 26175, 26175, 26175, 26175, 6623, 6623, 6623, 6623]
  | 3 => [8355840, 8355840, 8355840, 8355840, 8355840, 500160, 7883808, 7885856, 7886880, 7887872, 500416, 500544, 500608, 7887904, 500672, 23615, 23615, 23615, 23615, 9183, 9183, 9183, 9183]
  | 4 => [8355840, 8355840, 8355840, 8355840, 8355840, 493504, 7895072, 7895072, 7895072, 7895072, 7895072, 493504, 493504, 493504, 493504, 30783, 30783, 30783, 30783, 2015, 2015, 2015, 2015]
  | _ => [491550, 7864769, 7865025, 7865153, 7865217, 7865280, 491566, 491574, 491578, 491580, 8355840, 8355840, 8355840, 8355840, 8355840, 32705, 32705, 32705, 32705, 31806, 31806, 31806, 31806]

def rowMask (k : Fin 6) (i : Nat) : Mask := (neighborRows k)[i]?.getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rowMask_matches_graph6 : ∀ (k : Fin 6) (i j : Fin 23),
    (rowMask k i.val).getLsbD j.val = adjacency k i j := by decide +kernel

/-- A neighborhood is legal when it contains no edge of the core. -/
def independent (k : Fin 6) (a : Mask) : Prop :=
  ∀ i j : Fin 23, a.getLsbD i → a.getLsbD j → adjacency k i j = false

def coreCost (k : Fin 6) (c : Mask) : Nat :=
  ((List.range 23).flatMap (fun j => (List.range j).map (fun i => (i, j)))).countP
    (fun (i, j) => (rowMask k i).getLsbD j && (c.getLsbD i == c.getLsbD j))

def incidentCost (a c : Mask) (u : Bool) : Nat :=
  (List.range 23).countP (fun i => a.getLsbD i && (c.getLsbD i == u))

def cutCost (k : Fin 6) (a b : Mask) (link : Bool) (c : Mask) (u v : Bool) : Nat :=
  coreCost k c + incidentCost a c u + incidentCost b c v + (if link && (u == v) then 1 else 0)

/-- Maximal independent masks of the six cores. -/
def maximal (k : Fin 6) : List Mask := match k.val with
  | 0 => [127, 2046, 30845, 493442, 7895041, 8355840]
  | 1 => [223, 319, 3935, 28863, 495424, 7893152, 8355840]
  | 2 => [319, 671, 1119, 6623, 26175, 498112, 7890464, 8355840]
  | 3 => [575, 1311, 2207, 4191, 9183, 23615, 500672, 7887904, 8355840]
  | 4 => [2015, 30783, 493504, 7895072, 8355840]
  | _ => [31777, 31806, 31824, 31880, 32004, 32258, 32705, 491582, 7865281, 8355840]

def palette (k : Fin 6) : List Mask := match k.val with
  | 0 => [2047, 30845]
  | 1 => [28927, 3935]
  | 2 => [6655, 26175]
  | 3 => [9215, 23615]
  | 4 => [2015, 30783]
  | _ => [31807, 32705]

def submask (a m : Mask) : Bool := (a &&& m) == a

private def Included (a m : Mask) : Prop :=
  ∀ i : Fin 23, a.getLsbD i → m.getLsbD i

private theorem included_of_submask {a m : Mask} (h : submask a m = true) : Included a m := by
  have e : a &&& m = a := beq_iff_eq.mp h
  intro i hi
  have bits := congrArg (fun x : Mask => x.getLsbD i) e
  simpa [BitVec.getLsbD_and, hi] using bits

/- At vertex i, either no neighbor of i can be retained, or i can be removed.
A successful leaf supplies a listed mask containing all retained vertices. -/
private def covers (k : Fin 6) (s : Mask) : List (Fin 23) → Bool
  | [] => (maximal k).any (submask s)
  | i :: tail =>
    if (maximal k).any (submask s) then true
    else if s.getLsbD i then
      covers k (s &&& ~~~(rowMask k i)) tail &&
      covers k (s &&& ~~~(BitVec.twoPow 23 i)) tail
    else covers k s tail

private theorem leaf {k : Fin 6} {a s : Mask} (hs : Included a s)
    (checked : (maximal k).any (submask s) = true) :
    ∃ m ∈ maximal k, Included a m := by
  obtain ⟨m, hm, sub⟩ := List.any_eq_true.mp checked
  exact ⟨m, hm, fun i hi => included_of_submask sub i (hs i hi)⟩

private theorem covers_sound (k : Fin 6) (a : Mask) (ha : independent k a)
    (vs : List (Fin 23)) (s : Mask) (hs : Included a s) (h : covers k s vs = true) :
    ∃ m ∈ maximal k, Included a m := by
  induction vs generalizing s with
  | nil => exact leaf hs h
  | cons i tail ih =>
    simp only [covers] at h
    split at h
    next hit => exact leaf hs hit
    next =>
      split at h
      next =>
        obtain ⟨hin, hout⟩ := Bool.and_eq_true_iff.mp h
        by_cases picked : a.getLsbD i = true
        · apply ih _ _ hin
          intro j hj
          have hrow : (rowMask k i).getLsbD j = false :=
            (rowMask_matches_graph6 k i j).trans (ha i j picked hj)
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hs j hj, hrow]
          simp [j.isLt]
        · apply ih _ _ hout
          intro j hj
          have hne : i.val ≠ j.val := by
            intro he
            have eq := Fin.ext he
            exact picked (eq ▸ hj)
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow, hs j hj]
          simp [j.isLt, hne]
      next => exact ih _ hs h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem covers_checked : ∀ k : Fin 6,
    covers k (BitVec.allOnes 23) (List.finRange 23) = true := by decide +kernel

theorem independent_covered (k : Fin 6) (a : Mask) (ha : independent k a) :
    ∃ m ∈ maximal k, ∀ i : Fin 23, a.getLsbD i → m.getLsbD i :=
  covers_sound k a ha _ _ (fun i _ => by rw [BitVec.getLsbD_allOnes]; exact decide_eq_true i.isLt) (covers_checked k)

private def colors : List Bool := [false, true]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem palette_core_checked : ∀ k : Fin 6,
    (palette k).all (fun c => coreCost k c == 20) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem palette_pairs_checked : ∀ k : Fin 6,
    (maximal k).all (fun m => (maximal k).all (fun n => (palette k).any (fun c =>
      colors.any (fun u => colors.any (fun v => decide (
        incidentCost m c u + incidentCost n c v + (if u == v then 1 else 0) ≤ 5)))))) = true := by
  decide +kernel

private theorem incident_mono {a m : Mask} (hm : Included a m) (c : Mask) (u : Bool) :
    incidentCost a c u ≤ incidentCost m c u := by
  apply List.countP_mono_left
  intro i hi h
  obtain ⟨picked, color⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨hm ⟨i, List.mem_range.mp hi⟩ picked, color⟩

/-- Any two independently legal neighborhoods, and either choice of the new
edge, admit a listed core cut whose extension leaves at most 25 uncut edges. -/
theorem two_vertex_extensions (k : Fin 6) (a b : Mask) (link : Bool)
    (ha : independent k a) (hb : independent k b) :
    ∃ c ∈ palette k, ∃ u v : Bool, cutCost k a b link c u v ≤ 25 := by
  obtain ⟨m, hm, ham⟩ := independent_covered k a ha
  obtain ⟨n, hn, hbn⟩ := independent_covered k b hb
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (palette_pairs_checked k) m hm) n hn)
  obtain ⟨u, _, h⟩ := List.any_eq_true.mp h
  obtain ⟨v, _, h⟩ := List.any_eq_true.mp h
  have old := beq_iff_eq.mp (List.all_eq_true.mp (palette_core_checked k) c hc)
  have extra := of_decide_eq_true h
  have ha' := incident_mono ham c u
  have hb' := incident_mono hbn c v
  refine ⟨c, hc, u, v, ?_⟩
  unfold cutCost
  cases link <;> cases u <;> cases v <;> simp_all <;> omega

#print axioms rowMask_matches_graph6
#print axioms independent_covered
#print axioms two_vertex_extensions
end Erdos23Extensions
