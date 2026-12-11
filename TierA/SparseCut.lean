import Std

/-! A finite averaging certificate for cuts on 25 labelled vertices. -/
namespace SparseCut

/-- Fifty balanced cuts, stored as 25-bit characteristic functions.
For each point v of the five-by-five grid, take all other points having the
same row, column or coordinate sum modulo five. The second cut consists of
the other twelve points besides v. -/
def cuts : List Nat :=
  [0x32a63e, 0x1cd59c0, 0x65487d, 0x19ab780, 0xca14db, 0x135eb20,
   0x184a997, 0x7b5660, 0x119530f, 0xe6ace0, 0x54c7c3, 0x1ab381c,
   0xa90fa6, 0x156f019, 0x1429b6c, 0xbd6413, 0x9532f8, 0x16acc07,
   0x12a61f1, 0xd59c0e, 0x98f865, 0x167039a, 0x121f4ca, 0xde0335,
   0x536d94, 0x1ac826b, 0xa65f09, 0x15980f6, 0x14c3e32, 0xb381cd,
   0x11f0ca9, 0xe07356, 0x3e9952, 0x1c066ad, 0x6db285, 0x1904d7a,
   0xcbe12a, 0x1301ed5, 0x187c654, 0x7039ab, 0x1e19531, 0xe6ace,
   0x1d32a43, 0xcd5bc, 0x1b650a6, 0x9af59, 0x17c254c, 0x3dab3,
   0xf8ca98, 0x73567]

abbrev Vertex := Fin 25
structure Edge where
  src : Vertex
  dst : Vertex
  distinct : src ≠ dst

def missed (mask : Nat) (a b : Vertex) : Nat :=
  if mask.testBit a.val = mask.testBit b.val then 1 else 0

def losses (mask : Nat) (edges : List Edge) : Nat :=
  (edges.map (fun e => missed mask e.src e.dst)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pair_coverage :
    ∀ a b : Vertex, a ≠ b → (cuts.map (fun m => missed m a b)).sum = 24 := by
  decide

private theorem sum_add (masks : List Nat) (f g : Nat → Nat) :
    (masks.map (fun m => f m + g m)).sum =
    (masks.map f).sum + (masks.map g).sum := by
  induction masks with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem total_losses (edges : List Edge) :
    (cuts.map (fun m => losses m edges)).sum = 24 * edges.length := by
  induction edges with
  | nil => decide
  | cons e rest ih =>
    have h (m : Nat) : losses m (e :: rest) = missed m e.src e.dst + losses m rest := rfl
    simp only [h, sum_add, pair_coverage _ _ e.distinct, ih, List.length_cons]
    omega

private theorem lower_bound (ms : List Nat) (f : Nat → Nat) (d : Nat)
    (h : ∀ m ∈ ms, d ≤ f m) : ms.length * d ≤ (ms.map f).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have head := h m (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Some cut deletes at most floor(12 times the edge count divided by 25). -/
theorem balanced_cut (edges : List Edge) :
    ∃ m ∈ cuts, losses m edges ≤ 12 * edges.length / 25 := by
  apply Classical.byContradiction
  intro h
  have hall (m : Nat) (hm : m ∈ cuts) :
      12 * edges.length / 25 + 1 ≤ losses m edges := by
    exact Nat.lt_of_not_ge (fun hle => h ⟨m, hm, hle⟩)
  have count := lower_bound cuts (fun m => losses m edges) _ hall
  have len : cuts.length = 50 := by decide
  rw [len, total_losses] at count
  omega

/-- Special case of the 25-vertex Erdős bound for all graphs with ≤54 edges.
The subgraph consists exactly of the edges whose endpoints have different bits. -/
theorem at_most_54_edges (edges : List Edge) (h : edges.length ≤ 54) :
    ∃ m ∈ cuts, losses m edges ≤ 25 := by
  obtain ⟨m, hm, bound⟩ := balanced_cut edges
  exact ⟨m, hm, by omega⟩

#print axioms SparseCut.at_most_54_edges
end SparseCut
