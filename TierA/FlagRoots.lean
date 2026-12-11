import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Ordered roots and adjacency categories for the finite flag tables. -/
namespace FlagRoots
open Finset SimpleGraph
open scoped Classical

abbrev Tuple (r : ℕ) (V : Type*) := Fin r ↪ V

/-- Vertex set of the ordered injection, used in seven-set sampling. -/
def rootSet {V : Type*} {r : ℕ} (ρ : Tuple r V) : Finset V := univ.map ρ

@[simp] theorem rootSet_card {V : Type*} {r : ℕ} (ρ : Tuple r V) :
    (rootSet ρ).card = r := by simp [rootSet]

/-- Root masks use the lexicographic order of itertools.combinations(range(r),2);
the atlas encodes its unrooted graphs in the triangular order instead. -/
def lexBit (r i j : ℕ) : ℕ := i * (2 * r - i - 1) / 2 + j - i - 1

def rootCode {V : Type*} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Tuple r V) : ℕ :=
  ∑ i : Fin r, ∑ j : Fin r, if i < j ∧ G.Adj (ρ i) (ρ j) then 2 ^ lexBit r i j else 0

noncomputable def validRoots {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r mask : ℕ) : Finset (Tuple r V) :=
  univ.filter (fun ρ => rootCode G ρ = mask)

/-- The bit mask of the root neighbours of v. -/
def neighborMask {V : Type*} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Tuple r V) (v : V) : ℕ :=
  ∑ i : Fin r, if G.Adj v (ρ i) then 2 ^ i.val else 0

/-- Root vertices are categories 0 through r-1. All other categories are r
plus the root-adjacency mask. Compressed sign arrays are expanded before lookup. -/
noncomputable def category {V : Type*} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Tuple r V) (v : V) : ℕ :=
  if h : ∃ i, ρ i = v then (Classical.choose h).val else r + neighborMask G ρ v

@[simp] theorem category_root {V : Type*} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Tuple r V) (i : Fin r) : category G ρ (ρ i) = i := by
  have h : ∃ j, ρ j = ρ i := ⟨i, rfl⟩
  rw [category, dif_pos h, ρ.injective (Classical.choose_spec h)]

theorem category_outside {V : Type*} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Tuple r V) {v : V} (hv : v ∉ rootSet ρ) :
    category G ρ v = r + neighborMask G ρ v := by
  apply dif_neg
  rintro ⟨i,rfl⟩
  exact hv (mem_map.mpr ⟨i, mem_univ _, rfl⟩)

end FlagRoots
