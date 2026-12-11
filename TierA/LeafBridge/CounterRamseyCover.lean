import ChallengerHom

/-! Fractional cut covers of the maximal Ramsey(3,6) templates on 17 vertices. -/
open Finset
namespace Erdos23.CounterRamseyCover

abbrev Certificate := List (ℕ × ℕ)

def mass : Certificate → ℕ
  | [] => 0
  | (_, w) :: rest => w + mass rest

def score (u v : ℕ) : Certificate → ℕ
  | [] => 0
  | (c,w) :: rest => (if c.testBit u = c.testBit v then w else 0) + score u v rest

section
open scoped Classical

/-- A multiset of cuts may be given by its integer-valued multiplicities. -/
theorem count {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (cuts : Certificate) :
    mass cuts * Blowup.minimum G ≤ ∑ u, ∑ v, if G.Adj u v then score (f u) (f v) cuts else 0 := by
  classical
  induction cuts with
  | nil => simp [mass, score]
  | cons p cs ih =>
    obtain ⟨c,w⟩ := p
    have h := Nat.mul_le_mul_left w (Blowup.minimum_le G (fun u ↦ c.testBit (f u)))
    simp only [mass, add_mul]
    apply (Nat.add_le_add h ih).trans
    apply le_of_eq
    simp only [Blowup.loss, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases he : G.Adj u v <;> by_cases same : c.testBit (f u) = c.testBit (f v) <;>
      simp [score, he, same]

theorem pullback {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
    (cuts : Certificate) (k : ℕ)
    (bound : ∀ u v, G.Adj u v → score (f u) (f v) cuts ≤ k) :
    mass cuts * Blowup.minimum G ≤ k * (2*G.edgeFinset.card) := by
  classical
  apply (count G f cuts).trans
  have h := Blowup.twice_edges G (fun _ ↦ false)
  simp only [implies_true, filter_true] at h
  rw [← h]
  simp only [Blowup.loss, mul_sum]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases e : G.Adj u v
  · simpa [e] using bound u v e
  · simp [e]

end

def firstRows : Array ℕ := #[
  220, 49744, 29697, 11009, 70659, 11456, 4387, 98849, 99400, 5258, 820, 53288, 2644, 98348, 67590, 10626, 24976]

def firstCuts : Certificate := [
  (2494, 4), (10710, 2), (11063, 1), (11158, 2), (11220, 4),
  (11222, 1), (15747, 5), (27600, 3), (27604, 5), (27864, 1),
  (28051, 1), (28625, 2), (29114, 4), (29473, 3), (29896, 2),
  (29898, 1), (30083, 1), (30091, 2), (30115, 2), (32131, 4),
  (35796, 1), (49788, 1), (49916, 2), (50044, 2), (50392, 2),
  (50396, 1), (53692, 4), (54065, 3), (58161, 3), (61009, 4),
  (62257, 3), (62680, 6)]

private theorem firstBound : ∀ u v : Fin 17, (firstRows[u.val]!).testBit v.val = true →
    score u.val v.val firstCuts ≤ 20 := by decide +kernel

private theorem firstMass : mass firstCuts = 82 := by decide +kernel

def secondRows : Array ℕ := #[
  38160, 5220, 16538, 12612, 8773, 25346, 34842, 35332, 67625, 69808, 75779, 17856, 16907, 33848, 71716, 73921, 50944]

def secondCuts : Certificate := [
  (18153, 3), (36397, 6), (38324, 2), (38756, 5), (39996, 1),
  (40244, 2), (50362, 3), (50586, 3), (50797, 1), (50970, 6),
  (51012, 3), (51098, 5), (51739, 3), (52845, 1), (53018, 4),
  (54712, 2), (54768, 6), (67771, 5), (70904, 4), (71156, 3),
  (71160, 1), (82107, 2), (83177, 3), (83193, 2), (84155, 1),
  (100911, 2), (100923, 3), (104500, 3), (104506, 3), (104634, 2),
  (105532, 7), (105656, 1)]

private theorem secondBound : ∀ u v : Fin 17, (secondRows[u.val]!).testBit v.val = true →
    score u.val v.val secondCuts ≤ 24 := by decide +kernel

private theorem secondMass : mass secondCuts = 98 := by decide +kernel

def rows (t : Bool) : Array ℕ := if t then secondRows else firstRows

def maps {V : Type} (G : SimpleGraph V) (t : Bool) (f : V → Fin 17) : Prop :=
  ∀ u v, G.Adj u v → (rows t)[(f u).val]!.testBit (f v).val = true

open scoped Classical

/-- The worse of the two loss fractions is 12/49 in unordered-edge units. -/
theorem minimum {V : Type} [Fintype V] (G : SimpleGraph V) (t : Bool) (f : V → Fin 17)
    (h : maps G t f) : 49 * Blowup.minimum G ≤ 24 * G.edgeFinset.card := by
  cases t
  · have b := pullback G (fun v ↦ (f v).val) firstCuts 20
      (fun u v e ↦ firstBound _ _ (h u v e))
    rw [firstMass] at b
    omega
  · have b := pullback G (fun v ↦ (f v).val) secondCuts 24
      (fun u v e ↦ secondBound _ _ (h u v e))
    rw [secondMass] at b
    omega

theorem good {V : Type} [Fintype V] (G : SimpleGraph V) (t : Bool) (f : V → Fin 17)
    (h : maps G t f) (n : ℕ) (card : Fintype.card V = 5*n) (tf : G.CliqueFree 3)
    (tails : LeafBridge.PublishedTails) : LeafBridge.Good G n := by
  by_cases enough : 12 * G.edgeFinset.card ≤ 49*n^2
  · apply (LeafBridge.good_iff G n).2
    have bound := minimum G t f h
    exact ⟨_, show Blowup.minimum G ≤ 2*n^2 by omega⟩
  · apply LeafBridge.tails_of_published tails n V G card tf
    intro band
    have high := band.2
    omega

#print axioms minimum
#print axioms good
end Erdos23.CounterRamseyCover
