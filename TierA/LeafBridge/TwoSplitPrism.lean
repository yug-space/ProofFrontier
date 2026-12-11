import Mathlib.Tactic

/-! A uniform 14-vertex triangle-free graph whose balanced bisections have strictly
larger optimum prism defect than an explicit half-vertex fractional split. -/
namespace Erdos23.TwoSplitPrism

set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev V := Fin 14
abbrev Shore := Fin 16384
abbrev Pentagon := V × V × V × V × V

def edges : List (V × V) := [
  (0,2), (1,3), (1,4), (2,4), (0,5), (3,5), (1,6), (5,6), (0,7), (3,7), (4,7),
  (6,7), (0,8), (1,8), (2,9), (3,9), (8,9), (4,10), (5,10), (9,10), (2,11),
  (3,11), (8,11), (10,11), (2,12), (5,12), (7,12), (8,12), (4,13), (5,13), (8,13)]

def pentagons : List Pentagon := [
  (0,2,9,10,5),
  (0,7,3,9,8),
  (1,3,5,12,8),
  (2,4,13,8,11),
  (1,3,11,10,4),
  (4,7,6,5,13),
  (1,4,2,12,8),
  (3,5,13,8,11),
  (4,7,12,5,10),
  (0,5,6,1,8),
  (2,11,10,5,12),
  (3,5,10,4,7),
  (0,2,4,13,5),
  (1,4,10,9,8),
  (4,7,12,8,13),
  (2,4,7,3,11),
  (2,9,3,7,12),
  (0,2,4,1,8),
  (0,5,10,4,7),
  (1,3,5,10,4),
  (1,4,2,9,8)]

def bit (s : Shore) (i : V) : Bool := s.val.testBit i.val

def size (s : Shore) : ℕ := (List.finRange 14).countP (bit s)

def cycleEdges (c : Pentagon) : List (V × V) :=
  let (a,b,c,d,e) := c
  [(a,b),(b,c),(c,d),(d,e),(e,a)]

def uniqueSame (s : Shore) (p : Pentagon) : Bool :=
  (cycleEdges p).countP (fun (u,v) ↦ bit s u == bit s v) == 1

-- Each block has 128 possible low bits. Separating the small Boolean checks
-- bounds the amount of reduction retained in a single kernel computation.
private def mask (s : ℕ) : Shore := ⟨s % 16384, Nat.mod_lt _ (by decide)⟩

private def covered (s : ℕ) : Bool :=
  size (mask s) != 7 || pentagons.any (uniqueSame (mask s))

private def block (hi : ℕ) : Bool :=
  (List.range 128).all (fun lo ↦ covered (128 * hi + lo))

private theorem block_0 : (List.range 8).all (fun r ↦ block (0 + r)) = true := by decide +kernel
private theorem block_1 : (List.range 8).all (fun r ↦ block (8 + r)) = true := by decide +kernel
private theorem block_2 : (List.range 8).all (fun r ↦ block (16 + r)) = true := by decide +kernel
private theorem block_3 : (List.range 8).all (fun r ↦ block (24 + r)) = true := by decide +kernel
private theorem block_4 : (List.range 8).all (fun r ↦ block (32 + r)) = true := by decide +kernel
private theorem block_5 : (List.range 8).all (fun r ↦ block (40 + r)) = true := by decide +kernel
private theorem block_6 : (List.range 8).all (fun r ↦ block (48 + r)) = true := by decide +kernel
private theorem block_7 : (List.range 8).all (fun r ↦ block (56 + r)) = true := by decide +kernel
private theorem block_8 : (List.range 8).all (fun r ↦ block (64 + r)) = true := by decide +kernel
private theorem block_9 : (List.range 8).all (fun r ↦ block (72 + r)) = true := by decide +kernel
private theorem block_10 : (List.range 8).all (fun r ↦ block (80 + r)) = true := by decide +kernel
private theorem block_11 : (List.range 8).all (fun r ↦ block (88 + r)) = true := by decide +kernel
private theorem block_12 : (List.range 8).all (fun r ↦ block (96 + r)) = true := by decide +kernel
private theorem block_13 : (List.range 8).all (fun r ↦ block (104 + r)) = true := by decide +kernel
private theorem block_14 : (List.range 8).all (fun r ↦ block (112 + r)) = true := by decide +kernel
private theorem block_15 : (List.range 8).all (fun r ↦ block (120 + r)) = true := by decide +kernel

private theorem all_blocks (hi : Fin 128) : block hi.val = true := by
  have inBlock (i : ℕ) (h : (List.range 8).all (fun r ↦ block (i+r)) = true)
      (j : ℕ) (hj : j < 8) := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  by_cases h0 : hi.val < 8
  · simpa only [show 0 + (hi.val - 0) = hi.val by omega] using
      inBlock 0 block_0 (hi.val - 0) (by omega)
  by_cases h1 : hi.val < 16
  · simpa only [show 8 + (hi.val - 8) = hi.val by omega] using
      inBlock 8 block_1 (hi.val - 8) (by omega)
  by_cases h2 : hi.val < 24
  · simpa only [show 16 + (hi.val - 16) = hi.val by omega] using
      inBlock 16 block_2 (hi.val - 16) (by omega)
  by_cases h3 : hi.val < 32
  · simpa only [show 24 + (hi.val - 24) = hi.val by omega] using
      inBlock 24 block_3 (hi.val - 24) (by omega)
  by_cases h4 : hi.val < 40
  · simpa only [show 32 + (hi.val - 32) = hi.val by omega] using
      inBlock 32 block_4 (hi.val - 32) (by omega)
  by_cases h5 : hi.val < 48
  · simpa only [show 40 + (hi.val - 40) = hi.val by omega] using
      inBlock 40 block_5 (hi.val - 40) (by omega)
  by_cases h6 : hi.val < 56
  · simpa only [show 48 + (hi.val - 48) = hi.val by omega] using
      inBlock 48 block_6 (hi.val - 48) (by omega)
  by_cases h7 : hi.val < 64
  · simpa only [show 56 + (hi.val - 56) = hi.val by omega] using
      inBlock 56 block_7 (hi.val - 56) (by omega)
  by_cases h8 : hi.val < 72
  · simpa only [show 64 + (hi.val - 64) = hi.val by omega] using
      inBlock 64 block_8 (hi.val - 64) (by omega)
  by_cases h9 : hi.val < 80
  · simpa only [show 72 + (hi.val - 72) = hi.val by omega] using
      inBlock 72 block_9 (hi.val - 72) (by omega)
  by_cases h10 : hi.val < 88
  · simpa only [show 80 + (hi.val - 80) = hi.val by omega] using
      inBlock 80 block_10 (hi.val - 80) (by omega)
  by_cases h11 : hi.val < 96
  · simpa only [show 88 + (hi.val - 88) = hi.val by omega] using
      inBlock 88 block_11 (hi.val - 88) (by omega)
  by_cases h12 : hi.val < 104
  · simpa only [show 96 + (hi.val - 96) = hi.val by omega] using
      inBlock 96 block_12 (hi.val - 96) (by omega)
  by_cases h13 : hi.val < 112
  · simpa only [show 104 + (hi.val - 104) = hi.val by omega] using
      inBlock 104 block_13 (hi.val - 104) (by omega)
  by_cases h14 : hi.val < 120
  · simpa only [show 112 + (hi.val - 112) = hi.val by omega] using
      inBlock 112 block_14 (hi.val - 112) (by omega)
  have h15 : hi.val < 128 := hi.isLt
  simpa only [show 120 + (hi.val - 120) = hi.val by omega] using
      inBlock 120 block_15 (hi.val - 120) (by omega)

private theorem cover (s : Shore) (hs : size s = 7) : pentagons.any (uniqueSame s) = true := by
  let hi : Fin 128 := ⟨s.val / 128, by have := s.isLt; omega⟩
  have c := List.all_eq_true.mp (all_blocks hi) (s.val % 128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 128)))
  have eq : mask (128 * hi.val + s.val % 128) = s := by
    apply Fin.ext
    change (128 * (s.val / 128) + s.val % 128) % 16384 = s.val
    have := s.isLt
    omega
  simpa only [covered,eq,hs,show ((7:ℕ) != 7) = false by decide,Bool.false_or] using c

abbrev adj (u v : V) : Prop := (u,v) ∈ edges ∨ (v,u) ∈ edges

private theorem valid_edges : ∀ p ∈ pentagons, ∀ uv ∈ cycleEdges p, adj uv.1 uv.2 := by
  decide +kernel

private theorem pentagon_conflict {L : Type*} (x : V → Bool) (f : V → L) (a b c d e : V)
    (u : ([(a,b),(b,c),(c,d),(d,e),(e,a)] : List (V × V)).countP
        (fun (i,j) ↦ x i == x j) = 1)
    (h : ∀ z ∈ ([(a,b),(b,c),(c,d),(d,e),(e,a)] : List (V × V)),
      (x z.1 = x z.2) ↔ f z.1 ≠ f z.2) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ :
      ((x a = x b) ↔ f a ≠ f b) ∧ ((x b = x c) ↔ f b ≠ f c) ∧
      ((x c = x d) ↔ f c ≠ f d) ∧ ((x d = x e) ↔ f d ≠ f e) ∧
      ((x e = x a) ↔ f e ≠ f a) := ⟨h (a,b) (by simp), h (b,c) (by simp),
        h (c,d) (by simp), h (d,e) (by simp), h (e,a) (by simp)⟩
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> cases hd : x d <;> cases he : x e <;>
    simp [ha,hb,hc,hd,he] at u h₁ h₂ h₃ h₄ h₅ <;> grind

theorem bisection_has_defect {L : Type*} (s : Shore) (hs : size s = 7) (f : V → L) :
    ∃ u v, adj u v ∧ ¬ ((bit s u = bit s v) ↔ f u ≠ f v) := by
  obtain ⟨p, hp, hsame⟩ := List.any_eq_true.mp (cover s hs)
  by_contra! perfect
  obtain ⟨a,b,c,d,e⟩ := p
  apply pentagon_conflict (bit s) f a b c d e
  · exact of_decide_eq_true hsame
  · intro uv huv
    exact perfect uv.1 uv.2 (valid_edges _ hp _ huv)

/-- Every vertex has two twins. Entries are the numbers put on the first shore. -/
def left : V → ℕ := ![2,1,2,1,0,0,0,0,2,2,0,2,2,0]
def upperLabel : V → Fin 4 := ![2,1,1,2,0,0,0,0,0,3,0,3,2,0]
def lowerLabel : V → Fin 4 := ![0,0,0,3,1,2,1,2,0,0,3,0,0,0]

def blockCost (i j : V) : ℕ :=
  (if upperLabel i = upperLabel j then left i * left j else 0) +
  (if lowerLabel i = lowerLabel j then (2-left i) * (2-left j) else 0) +
  (if upperLabel i ≠ lowerLabel j then left i * (2-left j) else 0) +
  (if lowerLabel i ≠ upperLabel j then (2-left i) * left j else 0)

theorem split_witness :
    (List.ofFn left).sum = 14 ∧
    (∀ i, left i ≤ 2 ∧ (left i = 1 ↔ i = 1 ∨ i = 3)) ∧
    adj 1 3 ∧ (edges.map (fun (i,j) ↦ blockCost i j)).sum = 2 := by decide +kernel

/-- On six vertices, the same template has a zero-defect four-label assignment. -/
def sixLabels : V → Fin 4 := ![0,2,0,2,2,0,0,2,1,1,3,1,0,1]
theorem unbalanced_witness :
    size 4547 = 6 ∧ ∀ e ∈ edges, (bit 4547 e.1 = bit 4547 e.2) ↔ sixLabels e.1 ≠ sixLabels e.2 := by
  decide +kernel

#print axioms unbalanced_witness
#print axioms bisection_has_defect
#print axioms split_witness
end Erdos23.TwoSplitPrism
