import DensityTransfer
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Fractional cut covers for non-Clebsch Cayley targets -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23.ChallengerHom

/-- A family of cuts in which each edge is monochromatic at most K times
transfers its uniform edge bound to arbitrary graphs mapping to the target. -/
theorem minimum_of_cover {V T I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (f : V → T) (family : I → T → Bool) (K : ℕ)
    (cover : ∀ u v, G.Adj u v →
      (∑ i, if family i (f u) = family i (f v) then 1 else 0) ≤ K) :
    Fintype.card I * Blowup.minimum G ≤ K * (2 * G.edgeFinset.card) := by
  classical
  have h := sum_le_sum (s := (univ : Finset I))
    (fun i _ ↦ Blowup.minimum_le G (fun u ↦ family i (f u)))
  simp only [sum_const, card_univ, smul_eq_mul] at h
  refine h.trans ?_
  have count := Blowup.twice_edges G (fun _ ↦ false)
  simp only [implies_true, filter_true] at count
  rw [← count]
  unfold Blowup.loss
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  by_cases adj : G.Adj u v
  · simpa [adj] using cover u v adj
  · simp [adj]

private def same {T : Type} (c : T → Bool) (x y : T) : ℕ := if c x = c y then 1 else 0

/-- Only the loss on each generator needs to be certified. Left translations of
the target send every edge of that generator to every other such edge. -/
theorem cayley_cover {V Γ J : Type} [Fintype V] [Fintype Γ] [Group Γ] [Fintype J]
    (G : SimpleGraph V) (f : V → Γ) (c : J → Γ → Bool) (allowed : Γ → Prop) (K : ℕ)
    (hmap : ∀ u v, G.Adj u v → ∃ s, allowed s ∧ f v = f u * s)
    (cert : ∀ s, allowed s → ∑ j, ∑ g, (if c j g = c j (g * s) then 1 else 0) ≤ K) :
    (Fintype.card J * Fintype.card Γ) * Blowup.minimum G ≤ K * (2 * G.edgeFinset.card) := by
  classical
  let family (i : J × Γ) (x : Γ) := c i.1 (i.2 * x)
  rw [← Fintype.card_prod]
  apply minimum_of_cover G f family
  intro u v adj
  obtain ⟨s,hs,eqv⟩ := hmap u v adj
  rw [Fintype.sum_prod_type]
  change ∑ j, ∑ g, same (c j) (g * f u) (g * f v) ≤ K
  rw [eqv]
  simp_rw [← mul_assoc]
  have shift (j : J) : (∑ g, same (c j) (g * f u) (g * f u * s)) =
      ∑ g, same (c j) g (g*s) := Equiv.sum_comp (Equiv.mulRight (f u))
        (fun g ↦ same (c j) g (g*s))
  exact (sum_congr rfl (fun j _ ↦ shift j)).le.trans (cert s hs)

abbrev C13 := Multiplicative (ZMod 13)

def rot13 (s : C13) : Prop := [4, 6, 7, 9].contains s.toAdd.val = true

def cuts13 (j : Fin 2) (v : C13) : Bool := (if j = 0 then 63 else 1325 : ℕ).testBit v.toAdd.val

private theorem C13_counts : ∀ s : C13, rot13 s →
    ∑ j : Fin 2, ∑ g : C13, (if cuts13 j g = cuts13 j (g*s) then 1 else 0) ≤ 6 := by
  unfold rot13
  decide +kernel

/-- On C13 every edge is retained by twenty of the twenty-six template cuts. -/
theorem c13_minimum {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → C13)
    (h : ∀ u v, G.Adj u v → ∃ s, rot13 s ∧ f v = f u * s) :
    13 * Blowup.minimum G ≤ 6 * G.edgeFinset.card := by
  have h' := cayley_cover G f cuts13 rot13 6 h C13_counts
  have card : Fintype.card C13 = 13 := by decide
  simp only [Fintype.card_fin, card] at h'
  omega

/-- The full deletion bound for graphs homomorphic to C13, using only the
published large-order density theorem outside the middle band. -/
theorem c13_good {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → C13) (n : ℕ)
    (hc : Fintype.card V = 5*n) (tf : G.CliqueFree 3) (published : LeafBridge.PublishedTails)
    (h : ∀ u v, G.Adj u v → ∃ s, rot13 s ∧ f v = f u * s) : LeafBridge.Good G n := by
  classical
  by_cases enough : 3 * G.edgeFinset.card ≤ 13 * n^2
  · have bound := c13_minimum G f h
    apply (LeafBridge.good_iff G n).2
    exact ⟨_, show Blowup.minimum G ≤ 2*n^2 by omega⟩
  · apply LeafBridge.tails_of_published published n V G hc tf
    intro band
    have high := band.2
    omega

abbrev D17 := DihedralGroup 17

def index17 : D17 → ℕ
  | .r i => i.val
  | .sr i => 17 + (-i).val

def offsets17 (s : D17) : Prop := [6, 7, 10, 11, 17, 20, 21, 22, 25].contains (index17 s) = true

/-- Twelve base cuts, repeated according to the integer certificate weights. -/
def cuts17 (j : Fin 12) (v : D17) : Bool :=
  let mask : ℕ := if j < 1 then 8581672967 else if j < 4 then 8522952719
    else if j < 6 then 3729502362 else if j < 8 then 15588820335
    else if j < 11 then 3437599113 else 6938260273
  mask.testBit (index17 v)

private theorem D17_counts : ∀ s : D17, offsets17 s →
    ∑ j : Fin 12, ∑ g : D17, (if cuts17 j g = cuts17 j (g*s) then 1 else 0) ≤ 112 := by
  unfold offsets17
  decide +kernel

/-- The fractional target bound D(G) ≤ 14m/51 for every map to D17. -/
theorem d17_minimum {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → D17)
    (h : ∀ u v, G.Adj u v → ∃ s, offsets17 s ∧ f v = f u * s) :
    51 * Blowup.minimum G ≤ 28 * G.edgeFinset.card := by
  have h' := cayley_cover G f cuts17 offsets17 112 h D17_counts
  have card : Fintype.card D17 = 34 := DihedralGroup.card
  simp only [Fintype.card_fin, card] at h'
  omega

#print axioms c13_good
#print axioms d17_minimum
end Erdos23.ChallengerHom
