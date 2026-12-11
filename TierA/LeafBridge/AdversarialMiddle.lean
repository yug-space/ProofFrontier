import DefenderClebsch
import ChallengerHom
import MatchingCut
import BinaryFibres

open SimpleGraph Finset
open scoped Classical
namespace Erdos23.AdversarialMiddle
open LeafBridge

/-- Additional restrictions on a maximal middle-density counterexample. -/
structure Conditions {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop where
  noC13 : ¬ ∃ f : V → ChallengerHom.C13,
    ∀ u v, G.Adj u v → ∃ s, ChallengerHom.rot13 s ∧ f v = f u * s
  dihedral : ∀ f : V → ChallengerHom.D17,
    (∀ u v, G.Adj u v → ∃ s, ChallengerHom.offsets17 s ∧ f v = f u * s) →
    51 * (2*n^2+1) ≤ 28 * G.edgeFinset.card
  labelDistance : ∀ f : V → Fin 16,
    803 * n^2 < 1600 * ∑ e ∈ G.edgeFinset, DefenderClebsch.edgePenalty f e
  probes : ∀ (probe : Fin 16 → V) (f : V → Fin 16),
    5*n^2 < G.edgeFinset.card + ∑ u, G.degree u * DefenderClebsch.deficit G probe f u
  matching : (MatchingCut.placements G).card * (2*n^2+1) ≤
    ∑ r ∈ MatchingCut.placements G, Blowup.loss G (MatchingCut.side G r)

/-- This open case retains all previous restrictions and the new cut tests. -/
abbrev Remaining : Prop := ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
  5 ≤ n → Fintype.card V = 5*n → G.CliqueFree 3 →
  (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
  Band n G.edgeFinset.card → Residual G n → Conditions G n → Good G n

theorem general_of_remaining (paper : PublishedTails) (step : Remaining) :
    Erdos23.Statements.general := by
  apply general_of_published_middle paper
  intro n V _ G hn card tf maximal band residual
  by_contra bad
  have fails : 2*n^2 < Blowup.minimum G := by
    by_contra! small
    exact bad ((good_iff G n).2 ⟨_, small⟩)
  apply bad (step n V G hn card tf maximal band residual ?_)
  constructor
  · rintro ⟨f,h⟩
    exact bad (ChallengerHom.c13_good G f n card tf paper h)
  · intro f h
    exact (Nat.mul_le_mul_left 51 fails).trans (ChallengerHom.d17_minimum G f h)
  · exact fun f ↦ DefenderClebsch.residual_distance G f n band bad
  · intro probe f
    exact Nat.lt_of_not_ge (fun h ↦ bad (DefenderClebsch.good_of_probes G tf probe f n h))
  · exact (Nat.mul_le_mul_left _ fails).trans (MatchingCut.rooted_bound G)

/-- A balanced-enough bit labelling would supply a cut via the binary character theorem. -/
def BinaryLabel {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (f : V → BinaryWalsh.Cube r) (s : Finset (BinaryWalsh.Cube r)),
    (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ≠ 0) ∧
    125*Fintype.card (BinaryWalsh.Cube r)*(∑ x, (BinaryFibres.load f x)^2) +
      1600*BinaryFibres.exceptions G f s ≤
      128*(Fintype.card V)^2

/-- A counterexample must also exclude binary labels with a sufficiently small second moment. -/
abbrev RemainingWithoutBinary : Prop := ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
  5 ≤ n → Fintype.card V = 5*n → G.CliqueFree 3 →
  (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
  Band n G.edgeFinset.card → Residual G n → Conditions G n → ¬ BinaryLabel G → Good G n

theorem general_of_remaining_without_binary (paper : PublishedTails) (step : RemainingWithoutBinary) :
    Erdos23.Statements.general := by
  apply general_of_remaining paper
  intro n V _ G hn hc tf maximal band residual cond
  by_cases label : BinaryLabel G
  · obtain ⟨r,f,s,free,budget⟩ := label
    have bound := BinaryFibres.approximate_bound G f s free budget
    rw [hc] at bound
    exact (good_iff G n).2 ⟨_, show Blowup.minimum G ≤ 2*n^2 by nlinarith only [bound]⟩
  · exact step n V G hn hc tf maximal band residual cond label

#print axioms general_of_remaining_without_binary
#print axioms general_of_remaining
end Erdos23.AdversarialMiddle
