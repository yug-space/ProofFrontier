import TauCeti.InformationTheory.Coding.Krawtchouk
import WeightEnumerator

/-! Lam, Thiel and Swiercz pair the binary weight counts at w and 111-w.
Here the 19 equations of the weight calculation follow from the MacWilliams
identity for an actual binary linear code. The hypotheses specify the size
of the code, its paired weight distribution and the even weights of its dual.
The general MacWilliams identity is imported from the Tau Ceti contributors.
See https://doi.org/10.4153/CJM-1989-049-4 . -/

namespace SmallPlanes.WeightEnumerator
open Finset

def pairedCount (A : Fin 28 → ℤ) (n : ℕ) : ℤ :=
  ∑ i, ((if n = weight i then A i else 0) +
        (if n = 111 - weight i then A i else 0))

def evenCount (A : Fin 28 → ℤ) (j : Fin 19) : ℤ :=
  ∑ i, if 2 * j.val = weight i ∧ weight i % 4 = 0 then A i else 0

private theorem weight_lt : ∀ i : Fin 28, weight i < 112 := by decide


private abbrev BinaryWord := Fin 111 → ZMod 2

/-- Adding the all-one word pairs the weight fibres at complementary weights. -/
theorem complementary_distribution (C : Submodule (ZMod 2) BinaryWord)
    (ones : (1 : BinaryWord) ∈ C) {n : ℕ} (hn : n ≤ 111) :
    (C : Set BinaryWord).weightDistribution n =
      (C : Set BinaryWord).weightDistribution (111 - n) := by
  classical
  have bit : ∀ a : ZMod 2, (1 - a ≠ 0 ↔ ¬ a ≠ 0) := by decide
  have total (x : BinaryWord) : hammingNorm x + hammingNorm (1 - x) = 111 := by
    simp only [hammingNorm, Pi.sub_apply, Pi.one_apply, bit]
    simpa using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i ≠ 0))
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨1 - x.val, C.sub_mem ones x.property.1, by
          have := total x.val
          have := x.property.2
          omega⟩
      invFun := fun x => ⟨1 - x.val, C.sub_mem ones x.property.1, by
          have := total x.val
          have := x.property.2
          omega⟩
      left_inv := fun x => Subtype.ext (sub_sub_cancel 1 x.val)
      right_inv := fun x => Subtype.ext (sub_sub_cancel 1 x.val) }

private theorem low_pair (A : Fin 28 → ℤ) {n : ℕ} (hn : n ≤ 55) :
    pairedCount A n = ∑ i, if n = weight i then A i else 0 := by
  have bound : ∀ i : Fin 28, weight i ≤ 55 := by decide
  unfold pairedCount
  apply Finset.sum_congr rfl
  intro i _
  have := bound i
  simp [show n ≠ 111 - weight i by omega]

private theorem reverse_pair (A : Fin 28 → ℤ) {n : ℕ} (hn : n ≤ 111) :
    pairedCount A (111 - n) = pairedCount A n := by
  unfold pairedCount
  apply Finset.sum_congr rfl
  intro i _
  have := weight_lt i
  rw [show (111 - n = weight i) ↔ (n = 111 - weight i) by omega,
      show (111 - n = 111 - weight i) ↔ (n = weight i) by omega, add_comm]

private theorem paired_of_support (D : ℕ → ℤ)
    (large : ∀ n, 111 < n → D n = 0)
    (symmetry : ∀ n, n ≤ 111 → D n = D (111 - n))
    (support : ∀ n, n % 4 ≠ 0 → n % 4 ≠ 3 → D n = 0) (n : ℕ) :
    D n = pairedCount (fun i => D (weight i)) n := by
  have low (k : ℕ) (hk : k ≤ 55) :
      D k = pairedCount (fun i => D (weight i)) k := by
    rw [low_pair _ hk]
    by_cases exists_i : ∃ i : Fin 28, k = weight i
    · obtain ⟨i, rfl⟩ := exists_i
      have inj : Function.Injective weight := by
        have h : ∀ i j : Fin 28, weight i = weight j → i = j := by decide
        exact fun _ _ => h _ _
      simp [inj.eq_iff]
    · have h0 : ∀ i : Fin 28, k ≠ weight i := fun i h => exists_i ⟨i, h⟩
      have coverage : ∀ t : Fin 56, t.val % 4 = 0 ∨ t.val % 4 = 3 →
          ∃ i : Fin 28, t.val = weight i := by decide
      have off := mt (coverage ⟨k, by omega⟩) exists_i
      rw [support k (fun h => off (.inl h)) (fun h => off (.inr h))]
      simp [h0]
  by_cases large_n : 111 < n
  · rw [large n large_n]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have := weight_lt i
    simp [show n ≠ weight i by omega, show n ≠ 111 - weight i by omega]
  · by_cases small_n : n ≤ 55
    · exact low n small_n
    · exact (symmetry n (by omega)).trans ((low (111 - n) (by omega)).trans
        (reverse_pair _ (by omega)))

private theorem even_eq_paired (A : Fin 28 → ℤ) (j : Fin 19) :
    evenCount A j = pairedCount A (2*j.val) := by
  rw [low_pair _ (by omega)]
  unfold evenCount
  apply Finset.sum_congr rfl
  intro i _
  have table : ∀ (a : Fin 19) (b : Fin 28), 2*a.val = weight b → weight b % 4 = 0 := by decide
  rw [show (2*j.val = weight i ∧ weight i % 4 = 0) ↔ 2*j.val = weight i from
    ⟨And.left, fun h => ⟨h, table j i h⟩⟩]

private theorem sum_pairs (A : Fin 28 → ℤ) (K : ℕ → ℤ) :
    ∑ n ∈ range 112, pairedCount A n * K n =
      ∑ i, A i * (K (weight i) + K (111 - weight i)) := by
  simp only [pairedCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h₂ : 111 - weight i < 112 := by omega
  simp [add_mul, Finset.sum_add_distrib, ite_mul, weight_lt i, h₂, mul_add]

private def pairValue (j : Fin 19) (i : Fin 28) :=
  TauCeti.krawtchouk 2 111 (2*j.val) (weight i) +
  TauCeti.krawtchouk 2 111 (2*j.val) (111 - weight i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 16000000 in
private theorem coefficient_check : ∀ (j : Fin 19) (i : Fin 28),
    pairValue j i = 2 * (krawtchoukPair (weight i) (2*j.val)).1 := by
  simp only [pairValue, TauCeti.krawtchouk, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- The paired moment equations for the ordinary and dual distributions of a
binary linear code of length 111 and size 2^56. -/
theorem moments_of_binary_code (C : Submodule (ZMod 2) (Fin 111 → ZMod 2))
    (A : Fin 28 → ℤ) (size : Nat.card C = 2^56)
    (ordinary : ∀ n, ((C : Set (Fin 111 → ZMod 2)).weightDistribution n : ℤ) = pairedCount A n)
    (dual : ∀ j : Fin 19, ((Submodule.euclideanDual C : Set (Fin 111 → ZMod 2)).weightDistribution
      (2*j.val) : ℤ) = evenCount A j) : satisfiesMoments A := by
  intro j
  have eq := TauCeti.natCard_mul_weightDistribution_euclideanDual (2*j.val) C
  have cardTwo : Nat.card (ZMod 2) = 2 := by simp
  rw [size, dual j] at eq
  simp only [cardTwo, Fintype.card_fin, Nat.reduceAdd, Nat.cast_pow, Nat.cast_ofNat, ordinary] at eq
  rw [sum_pairs] at eq
  change (2:ℤ)^56 * evenCount A j = ∑ i, A i * pairValue j i at eq
  simp_rw [coefficient_check] at eq
  rw [← sub_eq_zero] at eq
  unfold evenCount at eq
  rw [Finset.mul_sum] at eq
  rw [← neg_zero, ← eq, neg_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold momentEntry
  split_ifs <;> ring

theorem weight_nineteen_of_binary_code (C : Submodule (ZMod 2) (Fin 111 → ZMod 2))
    (A : Fin 28 → ℤ) (size : Nat.card C = 2^56)
    (ordinary : ∀ n, ((C : Set (Fin 111 → ZMod 2)).weightDistribution n : ℤ) = pairedCount A n)
    (dual : ∀ j : Fin 19, ((Submodule.euclideanDual C : Set (Fin 111 → ZMod 2)).weightDistribution
      (2*j.val) : ℤ) = evenCount A j)
    (h0 : A 0 = 1) (h3 : A 1 = 0) (h4 : A 2 = 0) (h7 : A 3 = 0)
    (h8 : A 4 = 0) (h11 : A 5 = 111) :
    A 9 = 24675 + 141 * A 6 - 27 * A 7 + 7 * A 8 :=
  weight_nineteen A (moments_of_binary_code C A size ordinary dual) h0 h3 h4 h7 h8 h11


/-- Intrinsic form of the weight-19 identity of Lam, Thiel and Swiercz.
The twenty-eight representative counts are evaluated on the code itself. -/
theorem weight_nineteen_of_even_dual (C : Submodule (ZMod 2) BinaryWord)
    (size : Nat.card C = 2^56) (ones : (1 : BinaryWord) ∈ C)
    (residues : ∀ x ∈ C, hammingNorm x % 4 = 0 ∨ hammingNorm x % 4 = 3)
    (dual_even : ∀ x : BinaryWord, x ∈ Submodule.euclideanDual C ↔ x ∈ C ∧ Even (hammingNorm x))
    (small : ∀ w, 0 < w → w < 11 → (C : Set BinaryWord).weightDistribution w = 0)
    (lines : (C : Set BinaryWord).weightDistribution 11 = 111) :
    ((C : Set BinaryWord).weightDistribution 19 : ℤ) =
      24675 + 141 * ((C : Set BinaryWord).weightDistribution 12 : ℤ) -
        27 * ((C : Set BinaryWord).weightDistribution 15 : ℤ) +
        7 * ((C : Set BinaryWord).weightDistribution 16 : ℤ) := by
  classical
  let D (n : ℕ) : ℤ := (C : Set BinaryWord).weightDistribution n
  have ordinary (n : ℕ) : D n = pairedCount (fun i => D (weight i)) n := by
    apply paired_of_support D
    · intro k hk
      dsimp [D]
      rw [Set.weightDistribution_eq_zero_of_card_lt (by simpa using hk), Nat.cast_zero]
    · exact fun k hk => congrArg (fun t : ℕ => (t : ℤ)) (complementary_distribution C ones hk)
    · intro k h0 h3
      have h : (C : Set BinaryWord).weightDistribution k = 0 := by
        by_contra hn
        obtain ⟨x, hx, hk⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hn
        have hr := residues x hx
        rw [hk] at hr
        exact hr.elim h0 h3
      simp [D, h]
  have evenCounts (j : Fin 19) :
      ((Submodule.euclideanDual C : Set BinaryWord).weightDistribution (2*j.val) : ℤ) =
        evenCount (fun i => D (weight i)) j := by
    rw [even_eq_paired, ← ordinary]
    apply congrArg (fun t : ℕ => (t : ℤ))
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro v
    change (v ∈ Submodule.euclideanDual C ∧ hammingNorm v = 2 * j.val) ↔
      (v ∈ C ∧ hammingNorm v = 2 * j.val)
    rw [dual_even]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨j.val, by omega⟩⟩, h.2⟩⟩
  have hsmall (k : ℕ) (h₁ : 0 < k) (h₂ : k < 11) : D k = 0 := by simp [D, small k h₁ h₂]
  apply weight_nineteen_of_binary_code C (fun i => D (weight i)) size ordinary evenCounts
  · change ((C : Set BinaryWord).weightDistribution 0 : ℤ) = 1
    simp [Set.weightDistribution_zero C.zero_mem]
  · exact hsmall 3 (by decide) (by decide)
  · exact hsmall 4 (by decide) (by decide)
  · exact hsmall 7 (by decide) (by decide)
  · exact hsmall 8 (by decide) (by decide)
  · change ((C : Set BinaryWord).weightDistribution 11 : ℤ) = 111
    simp [lines]

#print axioms complementary_distribution
#print axioms weight_nineteen_of_even_dual

#print axioms weight_nineteen_of_binary_code
end SmallPlanes.WeightEnumerator
