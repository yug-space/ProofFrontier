import Mathlib

/-!
# Izhboldin's field construction, conditional on preservation

The field tower and initial essential form are formalized here. Three
geometric hypotheses about the function field of a ten-dimensional quadric
remain. The final theorem composes all three developments.

Adapted from lefttosolve2/open-math-agents at
4b46bd3814fa3888a2148bd1b398980f37304800. The tower reduction is credited to
treybeathard-jpg, the proof of the initial essential form to Pedro Bessa,
and the quadric reduction to Katsurado, building on moltobenegesserit's
function-field construction. See SmallPlanes/LICENSE (Apache-2.0).
The target and its dimension predicate are from google-deepmind/formal-conjectures
at e1528c85e79cbeb98f16943eeef9079c068c79e7.
-/

/-!
Reduction of `KaplanskyUInvariant.u_invariant_values.variants.nine` (Izhboldin's theorem,
Annals of Mathematics 154 (2001), 529-587: existence of a field of u-invariant 9) to the two
core algebraic-geometric theorems of Izhboldin (2001, Definition 0.2, Proposition 0.4, Theorem 7.3):
1. `H1`: Existence of a countable field `K` of characteristic not 2 carrying an essential
   9-dimensional diagonal quadratic form `a` (anisotropic, not a 4-fold Pfister neighbor,
   with even Clifford algebra index `>= 4`, i.e., not isomorphic to `M_8(Q)` for any quaternion
   algebra `Q = (p, q)_K` — realized by `<t_0, ..., t_8>` over `ℚ(t_0, ..., t_8)`).
2. `H2`: Izhboldin's preservation theorem (Proposition 0.4 / Theorem 7.3) for a single
   non-degenerate diagonal 10-dimensional quadratic form `b` over a countable field `K` of
   characteristic not 2: there exists a countable field extension `K'/K` (the function field
   `K(b)` of the quadric `b = 0`) making `b` isotropic while keeping `a` an essential 9-form.

In `main`, we prove completely from scratch:
- `exists_direct_limit_field`: the colimit field `F` (in `Type 0`) of a countable directed
  sequence of fields `K n` with transition homomorphisms `K n →+* K (n + 1)`, together with
  compatible embeddings and finite-tuple lifting to a common stage;
- `exists_u_invariant_nine_field_of_H1_H2`: a Cantor-dovetailing countable Merkurjev tower
  built purely from `H1` and single-form extensions `H2`, whose direct limit `F` has
  characteristic not 2, keeps `a` anisotropic, and makes every diagonal 10-form isotropic;
- `isGreatest_anisotropicDims_nine_of_forms`: full reduction from `IsGreatest (anisotropicDims F) 9`
  to an anisotropic diagonal 9-form and isotropy of all diagonal 10-forms, using orthogonal
  diagonalization (`equivalent_weightedSumSquares`) and coordinate-subspace restriction.
-/

namespace IzhboldinTower

/- Existence of an essential 9-dimensional diagonal quadratic form over a countable field of
characteristic not 2 (Izhboldin 2001, Definition 0.2; e.g. <t_0, ..., t_8> over ℚ(t_0, ..., t_8)). -/
def H1 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NeZero (2 : K)) (_ : Countable K) (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) ∧
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) ∧
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) ∧
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))

/- Izhboldin (2001, Proposition 0.4 / Theorem 7.3): for any essential 9-form a and any
non-degenerate diagonal 10-form b over a countable field K of characteristic not 2, there is
a countable field extension K'/K making b isotropic while preserving essentiality of a. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
      ∃ (K' : Type) (_ : Field K') (_ : Countable K') (f : K →+* K'),
        (∃ y : Fin 10 → K', y ≠ 0 ∧ (∑ j : Fin 10, f (b j) * y j ^ 2) = 0) ∧
        (∀ x : Fin 9 → K', (∑ i : Fin 9, f (a i) * x i ^ 2) = 0 → x = 0) ∧
        (∀ (c : K'), c ≠ 0 → ∀ (u : Fin 4 → K'), (∀ j : Fin 4, u j ≠ 0) →
          ∀ (T : (Fin 9 → K') →ₗ[K'] ((Fin 4 → Bool) → K')),
            ¬ ∀ x : Fin 9 → K',
              (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
                c * ∑ i : Fin 9, f (a i) * x i ^ 2) ∧
        (∀ p q : K', p ≠ 0 → q ≠ 0 →
          IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K' (fun i => f (a i))) ≃ₐ[K']
            Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K' p 0 q)))

/- Transition homomorphism family for a countable directed sequence of fields. -/
lemma exists_trans_maps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n,
      (∀ (m : ℕ) (x : K m), trans m m le_rfl x = x) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (x : K m),
        trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x)) ∧
      (∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
        trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x) := by
  let trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n := fun m =>
    Nat.rec
      (fun h => by
        have hm : m = 0 := Nat.eq_zero_of_le_zero h
        subst hm
        exact RingHom.id (K 0))
      (fun n ih h =>
        if hlt : m ≤ n then (step n).comp (ih hlt)
        else by
          have hm : m = n + 1 := by omega
          subst hm
          exact RingHom.id (K (n + 1)))
  have trans_self : ∀ (m : ℕ) (x : K m), trans m m le_rfl x = x := by
    intro m x
    cases m with
    | zero => rfl
    | succ n =>
      dsimp only [trans]
      split_ifs with hlt
      · exact absurd hlt (Nat.not_succ_le_self n)
      · rfl
  have trans_succ : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x) := by
    intro m n h x
    dsimp only [trans]
    split_ifs
    rfl
  have trans_comp : ∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
      trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x := by
    intro l m n
    induction n with
    | zero =>
      intro h₁ h₂ x
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
      rfl
    | succ n ih =>
      intro h₁ h₂ x
      by_cases hmn : m ≤ n
      · have hln : l ≤ n := le_trans h₁ hmn
        rw [trans_succ hmn, trans_succ hln, ih h₁ hmn x]
      · have hm : m = n + 1 := by omega
        subst hm
        exact trans_self (n + 1) (trans l (n + 1) h₁ x)
  exact ⟨trans, trans_self, trans_succ, trans_comp⟩

/- Direct limit (colimit) field of a countable directed sequence of fields in Type 0,
with compatible stage embeddings and finite-tuple lifting to a common stage. -/
lemma exists_direct_limit_field (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ (F : Type) (_ : Field F) (emb : ∀ n, K n →+* F),
      (∀ n (x : K n), emb (n + 1) (step n x) = emb n x) ∧
      (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N), ∀ i : Fin d, v i = emb N (w i)) := by
  obtain ⟨trans, trans_self, trans_succ, trans_comp⟩ := exists_trans_maps K step
  let Rel : (Σ n : ℕ, K n) → (Σ n : ℕ, K n) → Prop := fun p q =>
    ∃ (k : ℕ) (hp : p.1 ≤ k) (hq : q.1 ≤ k), trans p.1 k hp p.2 = trans q.1 k hq q.2
  have hRel_equiv : Equivalence Rel := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨p.1, le_rfl, le_rfl, rfl⟩
    · intro p q ⟨k, hp, hq, heq⟩
      exact ⟨k, hq, hp, heq.symm⟩
    · intro p q r ⟨k₁, hp₁, hq₁, h₁⟩ ⟨k₂, hq₂, hr₂, h₂⟩
      let M := max k₁ k₂
      refine ⟨M, le_trans hp₁ (le_max_left _ _), le_trans hr₂ (le_max_right _ _), ?_⟩
      have e₁ : trans p.1 M (le_trans hp₁ (le_max_left _ _)) p.2 =
          trans q.1 M (le_trans hq₁ (le_max_left _ _)) q.2 := by
        rw [← trans_comp hp₁ (le_max_left k₁ k₂), ← trans_comp hq₁ (le_max_left k₁ k₂), h₁]
      have e₂ : trans q.1 M (le_trans hq₂ (le_max_right _ _)) q.2 =
          trans r.1 M (le_trans hr₂ (le_max_right _ _)) r.2 := by
        rw [← trans_comp hq₂ (le_max_right k₁ k₂), ← trans_comp hr₂ (le_max_right k₁ k₂), h₂]
      exact e₁.trans e₂
  let s : Setoid (Σ n : ℕ, K n) := ⟨Rel, hRel_equiv⟩
  let F : Type := Quotient s
  have hRel_trans : ∀ {m n : ℕ} (h : m ≤ n) (x : K m), Rel ⟨m, x⟩ ⟨n, trans m n h x⟩ :=
    fun h x => ⟨_, h, le_rfl, (trans_self _ _).symm⟩
  let fZero : F := Quotient.mk s ⟨0, 0⟩
  let fOne : F := Quotient.mk s ⟨0, 1⟩
  let fAdd : F → F → F := Quotient.lift₂
    (fun p q => Quotient.mk s ⟨max p.1 q.1,
      trans p.1 (max p.1 q.1) (le_max_left _ _) p.2 +
      trans q.1 (max p.1 q.1) (le_max_right _ _) q.2⟩)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      rcases hp with ⟨k₁, hp₁, hp₂, hep⟩
      rcases hq with ⟨k₂, hq₁, hq₂, heq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max k₁ k₂)
      have h1 : max p₁.1 q₁.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : max p₂.1 q₂.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1 : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨M, h1, h2, ?_⟩
      rw [map_add, map_add, trans_comp, trans_comp, trans_comp, trans_comp]
      have ep : trans p₁.1 M (le_trans (le_max_left _ _) h1) p₁.2 =
          trans p₂.1 M (le_trans (le_max_left _ _) h2) p₂.2 := by
        rw [← trans_comp hp₁ hk1, ← trans_comp hp₂ hk1, hep]
      have eq : trans q₁.1 M (le_trans (le_max_right _ _) h1) q₁.2 =
          trans q₂.1 M (le_trans (le_max_right _ _) h2) q₂.2 := by
        rw [← trans_comp hq₁ hk2, ← trans_comp hq₂ hk2, heq]
      rw [ep, eq])
  let fMul : F → F → F := Quotient.lift₂
    (fun p q => Quotient.mk s ⟨max p.1 q.1,
      trans p.1 (max p.1 q.1) (le_max_left _ _) p.2 *
      trans q.1 (max p.1 q.1) (le_max_right _ _) q.2⟩)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      rcases hp with ⟨k₁, hp₁, hp₂, hep⟩
      rcases hq with ⟨k₂, hq₁, hq₂, heq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max k₁ k₂)
      have h1 : max p₁.1 q₁.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : max p₂.1 q₂.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1 : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨M, h1, h2, ?_⟩
      rw [map_mul, map_mul, trans_comp, trans_comp, trans_comp, trans_comp]
      have ep : trans p₁.1 M (le_trans (le_max_left _ _) h1) p₁.2 =
          trans p₂.1 M (le_trans (le_max_left _ _) h2) p₂.2 := by
        rw [← trans_comp hp₁ hk1, ← trans_comp hp₂ hk1, hep]
      have eq : trans q₁.1 M (le_trans (le_max_right _ _) h1) q₁.2 =
          trans q₂.1 M (le_trans (le_max_right _ _) h2) q₂.2 := by
        rw [← trans_comp hq₁ hk2, ← trans_comp hq₂ hk2, heq]
      rw [ep, eq])
  let fNeg : F → F := Quotient.lift (fun p => Quotient.mk s ⟨p.1, -p.2⟩) (by
    intro p₁ p₂ ⟨k, h1, h2, heq⟩
    apply Quotient.sound
    exact ⟨k, h1, h2, by rw [map_neg, map_neg, heq]⟩)
  let fInv : F → F := Quotient.lift (fun p => Quotient.mk s ⟨p.1, p.2⁻¹⟩) (by
    intro p₁ p₂ ⟨k, h1, h2, heq⟩
    apply Quotient.sound
    exact ⟨k, h1, h2, by rw [map_inv₀, map_inv₀, heq]⟩)
  have mk_eq_trans : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      Quotient.mk s ⟨m, x⟩ = Quotient.mk s ⟨n, trans m n h x⟩ :=
    fun h x => Quotient.sound (hRel_trans h x)
  have fAdd_same : ∀ (n : ℕ) (x y : K n),
      fAdd (Quotient.mk s ⟨n, x⟩) (Quotient.mk s ⟨n, y⟩) = Quotient.mk s ⟨n, x + y⟩ := by
    intro n x y
    apply Quotient.sound
    refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
    rw [map_add, trans_comp, trans_comp, trans_self, trans_self, trans_self]
  have fMul_same : ∀ (n : ℕ) (x y : K n),
      fMul (Quotient.mk s ⟨n, x⟩) (Quotient.mk s ⟨n, y⟩) = Quotient.mk s ⟨n, x * y⟩ := by
    intro n x y
    apply Quotient.sound
    refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
    rw [map_mul, trans_comp, trans_comp, trans_self, trans_self, trans_self]
  have hf_add_assoc : ∀ a b c : F, fAdd (fAdd a b) c = fAdd a (fAdd b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fAdd_same, fAdd_same, fAdd_same, add_assoc]
  have hf_zero_add : ∀ a : F, fAdd fZero a = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨0, 0⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fAdd_same, zero_add]
  have hf_add_zero : ∀ a : F, fAdd a fZero = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 0⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fAdd_same, add_zero]
  have hf_neg_add_cancel : ∀ a : F, fAdd (fNeg a) a = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨i, -x⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨0, 0⟩
    rw [fAdd_same, neg_add_cancel, mk_eq_trans (Nat.zero_le i) 0, map_zero]
  have hf_add_comm : ∀ a b : F, fAdd a b = fAdd b a := by
    intro a b
    refine Quotient.inductionOn₂ a b fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [mk_eq_trans (le_max_left i j) x, mk_eq_trans (le_max_right i j) y,
      fAdd_same, fAdd_same, add_comm]
  have hf_mul_assoc : ∀ a b c : F, fMul (fMul a b) c = fMul a (fMul b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fMul_same, fMul_same, fMul_same, fMul_same, mul_assoc]
  have hf_one_mul : ∀ a : F, fMul fOne a = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨0, 1⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 1, map_one, fMul_same, one_mul]
  have hf_mul_one : ∀ a : F, fMul a fOne = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 1⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 1, map_one, fMul_same, mul_one]
  have hf_zero_mul : ∀ a : F, fMul fZero a = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨0, 0⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨0, 0⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fMul_same, zero_mul]
  have hf_mul_zero : ∀ a : F, fMul a fZero = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 0⟩) = Quotient.mk s ⟨0, 0⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fMul_same, mul_zero]
  have hf_left_distrib : ∀ a b c : F, fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fMul_same, fMul_same, fMul_same, fAdd_same, left_distrib]
  have hf_right_distrib : ∀ a b c : F, fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fMul_same, fMul_same, fMul_same, fAdd_same, right_distrib]
  have hf_mul_comm : ∀ a b : F, fMul a b = fMul b a := by
    intro a b
    refine Quotient.inductionOn₂ a b fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [mk_eq_trans (le_max_left i j) x, mk_eq_trans (le_max_right i j) y,
      fMul_same, fMul_same, mul_comm]
  let fNsmul : ℕ → F → F := fun n x => Nat.rec fZero (fun _ acc => fAdd acc x) n
  let fZsmul : ℤ → F → F := fun z x =>
    match z with
    | Int.ofNat n => fNsmul n x
    | Int.negSucc n => fNeg (fNsmul (n + 1) x)
  let hCR : CommRing F :=
    { add := fAdd
      zero := fZero
      neg := fNeg
      mul := fMul
      one := fOne
      add_assoc := hf_add_assoc
      zero_add := hf_zero_add
      add_zero := hf_add_zero
      neg_add_cancel := hf_neg_add_cancel
      add_comm := hf_add_comm
      mul_assoc := hf_mul_assoc
      one_mul := hf_one_mul
      mul_one := hf_mul_one
      zero_mul := hf_zero_mul
      mul_zero := hf_mul_zero
      left_distrib := hf_left_distrib
      right_distrib := hf_right_distrib
      mul_comm := hf_mul_comm
      nsmul := fNsmul
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := fZsmul
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  have hf_nontriv : ∃ a b : F, a ≠ b := by
    refine ⟨fZero, fOne, fun h => ?_⟩
    have hrel : Rel ⟨0, 0⟩ ⟨0, 1⟩ := Quotient.exact (s := s) h
    rcases hrel with ⟨k, h0, _, heq⟩
    rw [map_zero, map_one] at heq
    exact zero_ne_one heq
  have hf_mul_inv_cancel : ∀ a : F, a ≠ fZero → fMul a (fInv a) = fOne := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ hne => ?_
    have hx0 : x ≠ 0 := by
      intro h0
      apply hne
      subst h0
      change Quotient.mk s ⟨i, 0⟩ = Quotient.mk s ⟨0, 0⟩
      rw [mk_eq_trans (Nat.zero_le i) 0, map_zero]
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨i, x⁻¹⟩) = Quotient.mk s ⟨0, 1⟩
    rw [fMul_same, mul_inv_cancel₀ hx0, mk_eq_trans (Nat.zero_le i) 1, map_one]
  have hf_inv_zero : fInv fZero = fZero := by
    apply Quotient.sound
    exact ⟨0, le_rfl, le_rfl, by simp⟩
  let hFieldF : Field F :=
    { toCommRing := hCR
      inv := fInv
      exists_pair_ne := hf_nontriv
      mul_inv_cancel := hf_mul_inv_cancel
      inv_zero := hf_inv_zero
      nnqsmul := _
      qsmul := _ }
  let emb : ∀ n, K n →+* F := fun n =>
    { toFun := fun x => Quotient.mk s ⟨n, x⟩
      map_one' := by
        change Quotient.mk s ⟨n, 1⟩ = Quotient.mk s ⟨0, 1⟩
        rw [mk_eq_trans (Nat.zero_le n) 1, map_one]
      map_mul' := fun x y => (fMul_same n x y).symm
      map_zero' := by
        change Quotient.mk s ⟨n, 0⟩ = Quotient.mk s ⟨0, 0⟩
        rw [mk_eq_trans (Nat.zero_le n) 0, map_zero]
      map_add' := fun x y => (fAdd_same n x y).symm }
  refine ⟨F, hFieldF, emb, ?_, ?_⟩
  · intro n x
    apply Quotient.sound
    exact ⟨n + 1, le_rfl, Nat.le_succ n, by rw [trans_self, trans_succ le_rfl, trans_self]⟩
  · intro d v
    have hex : ∀ i : Fin d, ∃ p : Σ n : ℕ, K n, Quotient.mk s p = v i :=
      fun i => Quotient.exists_rep (v i)
    choose p hp using hex
    let N : ℕ := Finset.univ.sup fun i : Fin d => (p i).1
    let w : Fin d → K N := fun i =>
      trans (p i).1 N (Finset.le_sup (f := fun i : Fin d => (p i).1) (Finset.mem_univ i)) (p i).2
    refine ⟨N, w, fun i => ?_⟩
    rw [← hp i]
    apply Quotient.sound
    exact hRel_trans _ (p i).2

/- Cantor-dovetailing Merkurjev tower built from H1 (countable essential 9-form base) and H2
(single 10-form quadric extension), yielding a Type 0 field of characteristic not 2 where a
fixed diagonal 9-form remains anisotropic and every diagonal 10-form is isotropic. -/
lemma exists_u_invariant_nine_field_of_H1_H2 (hH1 : H1) (hH2 : H2) :
    ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)) (a : Fin 9 → F),
      (∀ x : Fin 9 → F, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) ∧
      (∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ j : Fin 10, b j * y j ^ 2) = 0) := by
  classical
  let IsEss : ∀ (K : Type), Field K → (Fin 9 → K) → Prop :=
    fun K hF a =>
      let _ : Field K := hF
      (∀ i : Fin 9, a i ≠ 0) ∧
      (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) ∧
      (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
          ¬ ∀ x : Fin 9 → K,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, a i * x i ^ 2) ∧
      (∀ p q : K, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))
  let Stage : Type 1 :=
    Σ (K : Type) (hF : Field K),
      let _ : Field K := hF
      Σ (a : Fin 9 → K),
        PLift (NeZero (2 : K) ∧ Countable K ∧ IsEss K hF a) × (ℕ → ℕ → (Fin 10 → K))
  have hex_enum : ∀ (K : Type) [Field K] [Countable K],
      ∃ e : ℕ → (Fin 10 → K), Function.Surjective e := by
    intro K _ _
    have : Nonempty (Fin 10 → K) := ⟨0⟩
    exact exists_surjective_nat (Fin 10 → K)
  obtain ⟨K₀, hF₀, h2₀, hC₀, a₀, ha0_nz, ha0_an, ha0_np, ha0_cl⟩ := hH1
  let enum₀ : ℕ → (Fin 10 → K₀) := Classical.choose (hex_enum K₀)
  have henum₀ : Function.Surjective enum₀ := Classical.choose_spec (hex_enum K₀)
  let base : Stage :=
    ⟨K₀, hF₀, a₀, ⟨⟨h2₀, hC₀, ha0_nz, ha0_an, ha0_np, ha0_cl⟩⟩, fun _ m => enum₀ m⟩
  have hadv : ∀ (n : ℕ) (st : Stage),
      let _ : Field st.1 := st.2.1
      ∃ (st' : Stage),
        let _ : Field st'.1 := st'.2.1
        ∃ (f : st.1 →+* st'.1),
          (∀ i : Fin 9, st'.2.2.1 i = f (st.2.2.1 i)) ∧
          (∃ y : Fin 10 → st'.1, y ≠ 0 ∧
            (∑ j : Fin 10, f (st.2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
          (Function.Surjective (st'.2.2.2.2 (n + 1))) ∧
          (∀ r m j, r ≠ n + 1 → st'.2.2.2.2 r m j = f (st.2.2.2.2 r m j)) := by
    intro n st
    rcases st with ⟨K, hF, a, ⟨⟨h2, hC, ha_ess⟩⟩, S⟩
    let _ : Field K := hF
    have : NeZero (2 : K) := h2
    have : Countable K := hC
    let b : Fin 10 → K := S (Nat.unpair n).1 (Nat.unpair n).2
    by_cases hb : ∀ j : Fin 10, b j ≠ 0
    · obtain ⟨K', hF', hC', f, ⟨y, hy0, hy_eq⟩, ha'_an, ha'_np, ha'_cl⟩ :=
        hH2 K a ha_ess.1 ha_ess.2.1 ha_ess.2.2.1 ha_ess.2.2.2 b hb
      let _ : Field K' := hF'
      have : Countable K' := hC'
      have h2' : NeZero (2 : K') := by
        refine ⟨fun h => ?_⟩
        have hmap : f (2 : K) = (0 : K') := by
          rw [map_ofNat]
          exact h
        exact NeZero.ne (2 : K) (f.injective (by rw [hmap, map_zero]))
      have ha'_nz : ∀ i : Fin 9, f (a i) ≠ 0 :=
        fun i h => ha_ess.1 i (f.injective (by rw [h, map_zero]))
      obtain ⟨e', he'⟩ := hex_enum K'
      let S' : ℕ → ℕ → (Fin 10 → K') := fun r m =>
        if r = n + 1 then e' m else fun j => f (S r m j)
      let st' : Stage :=
        ⟨K', hF', fun i => f (a i), ⟨⟨h2', hC', ha'_nz, ha'_an, ha'_np, ha'_cl⟩⟩, S'⟩
      refine ⟨st', f, fun _ => rfl, ⟨y, hy0, hy_eq⟩, ?_, ?_⟩
      · intro w
        obtain ⟨m, hm⟩ := he' w
        refine ⟨m, ?_⟩
        change S' (n + 1) m = w
        simp [S', hm]
      · intro r m j hr
        change S' r m j = f (S r m j)
        simp [S', hr]
    · push Not at hb
      obtain ⟨j₀, hj₀⟩ := hb
      obtain ⟨e', he'⟩ := hex_enum K
      let S' : ℕ → ℕ → (Fin 10 → K) := fun r m =>
        if r = n + 1 then e' m else S r m
      let st' : Stage := ⟨K, hF, a, ⟨⟨h2, hC, ha_ess⟩⟩, S'⟩
      refine ⟨st', RingHom.id K, fun _ => rfl, ?_, ?_, ?_⟩
      · refine ⟨Pi.single j₀ (1 : K), ?_, ?_⟩
        · intro h
          have h0 : (Pi.single j₀ (1 : K) : Fin 10 → K) j₀ = 0 := congrFun h j₀
          simp only [Pi.single_eq_same] at h0
          exact one_ne_zero h0
        · rw [Finset.sum_eq_single j₀]
          · change b j₀ * ((Pi.single j₀ (1 : K) : Fin 10 → K) j₀) ^ 2 = 0
            rw [hj₀, zero_mul]
          · intro j _ hj
            simp only [RingHom.id_apply, Pi.single_eq_of_ne hj]
            ring
          · intro h
            exact absurd (Finset.mem_univ j₀) h
      · intro w
        obtain ⟨m, hm⟩ := he' w
        refine ⟨m, ?_⟩
        change S' (n + 1) m = w
        simp [S', hm]
      · intro r m j hr
        change S' r m j = S r m j
        simp [S', hr]
  have htower_ex : ∃ (tower : ℕ → Stage),
      Function.Surjective ((tower 0).2.2.2.2 0) ∧
      ∀ n : ℕ,
        let _ : Field (tower n).1 := (tower n).2.1
        let _ : Field (tower (n + 1)).1 := (tower (n + 1)).2.1
        ∃ f : (tower n).1 →+* (tower (n + 1)).1,
          (∀ i : Fin 9, (tower (n + 1)).2.2.1 i = f ((tower n).2.2.1 i)) ∧
          (∃ y : Fin 10 → (tower (n + 1)).1, y ≠ 0 ∧
            (∑ j : Fin 10, f ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
          (Function.Surjective ((tower (n + 1)).2.2.2.2 (n + 1))) ∧
          (∀ r m j, r ≠ n + 1 → (tower (n + 1)).2.2.2.2 r m j = f ((tower n).2.2.2.2 r m j)) :=
    ⟨Nat.rec base fun n st => Classical.choose (hadv n st), henum₀,
      fun n => Classical.choose_spec (hadv n _)⟩
  obtain ⟨tower, hsurj0, hstep_ex⟩ := htower_ex
  let K : ℕ → Type := fun n => (tower n).1
  let _ : ∀ n, Field (K n) := fun n => (tower n).2.1
  let step : ∀ n, K n →+* K (n + 1) := fun n => Classical.choose (hstep_ex n)
  have hstep_a : ∀ n (i : Fin 9), (tower (n + 1)).2.2.1 i = step n ((tower n).2.2.1 i) :=
    fun n => (Classical.choose_spec (hstep_ex n)).1
  have hstep_kill : ∀ n, ∃ y : Fin 10 → K (n + 1), y ≠ 0 ∧
      (∑ j : Fin 10, step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 :=
    fun n => (Classical.choose_spec (hstep_ex n)).2.1
  have hstep_surj : ∀ r : ℕ, Function.Surjective ((tower r).2.2.2.2 r) := by
    intro r
    cases r with
    | zero => exact hsurj0
    | succ n => exact (Classical.choose_spec (hstep_ex n)).2.2.1
  have hstep_S : ∀ n r m j, r ≠ n + 1 →
      (tower (n + 1)).2.2.2.2 r m j = step n ((tower n).2.2.2.2 r m j) :=
    fun n => (Classical.choose_spec (hstep_ex n)).2.2.2
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ := exists_direct_limit_field K step
  let _ : Field F := hFieldF
  have h2F : NeZero (2 : F) := by
    refine ⟨fun h => ?_⟩
    have hmap : emb 0 (2 : K 0) = (0 : F) := by
      rw [map_ofNat]
      exact h
    have h20 : (2 : K 0) ≠ 0 := (tower 0).2.2.2.1.down.1.out
    exact h20 ((emb 0).injective (by rw [hmap, map_zero]))
  have hemb_a : ∀ n (i : Fin 9), emb n ((tower n).2.2.1 i) = emb 0 ((tower 0).2.2.1 i) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro i
      rw [hstep_a n i, hemb_step n, ih i]
  have hemb_S : ∀ {r n : ℕ} (h : r ≤ n) (m : ℕ) (j : Fin 10),
      emb n ((tower n).2.2.2.2 r m j) = emb r ((tower r).2.2.2.2 r m j) := by
    intro r n
    induction n with
    | zero =>
      intro h m j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      rfl
    | succ n ih =>
      intro h m j
      by_cases hrn : r ≤ n
      · have hne : r ≠ n + 1 := by omega
        rw [hstep_S n r m j hne, hemb_step n, ih hrn m j]
      · have hr : r = n + 1 := by omega
        subst hr
        rfl
  let aF : Fin 9 → F := fun i => emb 0 ((tower 0).2.2.1 i)
  refine ⟨F, hFieldF, h2F, aF, ?_, ?_⟩
  · intro x hx
    obtain ⟨N, w, hw⟩ := hlift 9 x
    have hsum_emb : emb N (∑ i : Fin 9, (tower N).2.2.1 i * w i ^ 2) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin 9,
          emb N ((tower N).2.2.1 i * w i ^ 2) = aF i * x i ^ 2 := by
        intro i
        rw [map_mul, map_pow, hemb_a N i, hw i]
      simp only [hterm]
      exact hx
    have hsum_N : (∑ i : Fin 9, (tower N).2.2.1 i * w i ^ 2) = 0 :=
      (emb N).injective (by rw [hsum_emb, map_zero])
    have hw0 : w = 0 := (tower N).2.2.2.1.down.2.2.2.1 w hsum_N
    funext i
    rw [hw i, hw0]
    exact map_zero (emb N)
  · intro b
    obtain ⟨r, b₀, hb₀⟩ := hlift 10 b
    obtain ⟨m, hm⟩ := hstep_surj r b₀
    let n : ℕ := Nat.pair r m
    have hrn : r ≤ n := Nat.left_le_pair r m
    have hunp : Nat.unpair n = (r, m) := Nat.unpair_pair r m
    obtain ⟨y, hy0, hy_eq⟩ := hstep_kill n
    refine ⟨fun j => emb (n + 1) (y j), ?_, ?_⟩
    · intro h
      apply hy0
      funext j
      have hj : emb (n + 1) (y j) = 0 := congrFun h j
      exact (emb (n + 1)).injective (by rw [hj, Pi.zero_apply, map_zero])
    · have hpush : emb (n + 1) (∑ j : Fin 10,
          step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 := by
        rw [hy_eq, map_zero]
      rw [map_sum] at hpush
      have hterm : ∀ j : Fin 10,
          emb (n + 1) (step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) =
            b j * (emb (n + 1) (y j)) ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_step n, hunp, hemb_S hrn m j]
        have hbj : (tower r).2.2.2.2 r m j = b₀ j := congrFun hm j
        rw [hbj, ← hb₀ j]
      simp only [hterm] at hpush
      exact hpush

def anisotropicDims (F : Type*) [Field F] : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}

def izhboldin : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (anisotropicDims F) 9

private theorem mem_dims_iff {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ} :
    n ∈ anisotropicDims F ↔ ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic := by
  refine ⟨fun ⟨Q, hQ, _⟩ => ⟨Q, hQ⟩, ?_⟩
  rintro ⟨Q, hQ⟩
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  refine ⟨Q, hQ, QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr ?_⟩
  exact (Submodule.eq_bot_iff _).mpr fun m hm =>
    hQ m (QuadraticMap.mem_radical_iff'.mp hm).1

lemma isGreatest_anisotropicDims_nine_of_forms (F : Type) [Field F] [NeZero (2 : F)]
    (a : Fin 9 → F)
    (ha : ∀ x : Fin 9 → F, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ j : Fin 10, b j * y j ^ 2) = 0) :
    IsGreatest (anisotropicDims F) 9 := by
  refine ⟨?_, ?_⟩
  · rw [mem_dims_iff]
    refine ⟨QuadraticMap.weightedSumSquares F a, fun x hx => ha x ?_⟩
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
  · intro n hn
    rcases mem_dims_iff.mp hn with ⟨Q, hQ⟩
    by_contra hlt
    have hn10 : 10 ≤ n := by omega
    let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hfr : Module.finrank F (Fin n → F) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    let emb10 : Fin 10 ↪ Fin (Module.finrank F (Fin n → F)) :=
      ⟨fun j => ⟨j.val, by omega⟩, fun j₁ j₂ h =>
        Fin.ext (congrArg (Fin.val (n := Module.finrank F (Fin n → F))) h)⟩
    let b : Fin 10 → F := fun j => w (emb10 j)
    obtain ⟨y, hy0, hy_eq⟩ := hb b
    let z : Fin (Module.finrank F (Fin n → F)) → F := fun i =>
      if hi : i.val < 10 then y ⟨i.val, hi⟩ else 0
    have hz_emb : ∀ j : Fin 10, z (emb10 j) = y j := by
      intro j
      change (if hi : j.val < 10 then y ⟨j.val, hi⟩ else 0) = y j
      split_ifs with hi
      · rfl
      · exact absurd j.isLt hi
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hy0
      funext j
      have h0 : z (emb10 j) = 0 := congrFun hz0 (emb10 j)
      rwa [hz_emb j] at h0
    have hz_val : QuadraticMap.weightedSumSquares F w z = 0 := by
      rw [QuadraticMap.weightedSumSquares_apply]
      have hsub : (Finset.univ.map emb10) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hterm : ∀ j : Fin 10, w (emb10 j) • (z (emb10 j) * z (emb10 j)) = b j * y j ^ 2 := by
          intro j
          rw [hz_emb j, smul_eq_mul, sq]
        simp only [hterm]
        exact hy_eq
      · intro i _ hi
        have hge : ¬ i.val < 10 := by
          intro hlt10
          apply hi
          rw [Finset.mem_map]
          exact ⟨⟨i.val, hlt10⟩, Finset.mem_univ _, Fin.ext rfl⟩
        change w i • ((if h : i.val < 10 then y ⟨i.val, h⟩ else 0) *
          (if h : i.val < 10 then y ⟨i.val, h⟩ else 0)) = 0
        simp [hge]
    have hv0 : e.symm z = 0 := hQ (e.symm z) (by rw [e.symm.map_app, hz_val])
    have hz0 : z = 0 := by
      have h1 : e (e.symm z) = e 0 := congrArg e hv0
      simpa using h1
    exact hz_ne hz0


end IzhboldinTower

/-!
# Proof of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H1`

We construct a countable field `K` of characteristic `0` carrying an essential 9-dimensional
diagonal quadratic form `a = <t_0, ..., t_8>` (anisotropic, not similar to a subform of any
4-fold Pfister form, and whose even Clifford algebra is not isomorphic to `M_8(Q)` for any
quaternion algebra `Q = (p, q)_K`).

Architecture:
1. Work inside the Hahn series field `H := HahnSeries (Lex (Fin 9 -> Int)) (AlgebraicClosure Rat)`,
   where every nonzero element of order `0` is a square via `AlgebraicClosure.isAlgClosed` and
   Mathlib's binomial power `(1 + eps)^(1/2)` in `HahnSeries.Binomial`.
2. Build a countable subfield `K` of `H` containing `t_i = single (e_i) 1` (`i : Fin 9`) and
   closed under taking square roots of nonzero order-`0` elements, so every nonzero `x : K` with
   even valuation `par (ord x) = 0` is a square in `K` (including `-1`).
3. Distinct mod-2 valuations yield a general no-cancellation lemma proving anisotropy of `a`.
4. Non-similarity to a subform of any 4-fold Pfister form `<<u_0, u_1, u_2, u_3>>`:
   - If the mod-2 valuations of `u_0, ..., u_3` are `ZMod 2`-dependent, pair up coordinates along
     the dependency to exhibit an 8-dimensional totally isotropic subspace inside `K^16`,
     intersecting the 9-dimensional anisotropic image of `T` nontrivially.
   - If they are `ZMod 2`-independent, no cancellation occurs in `<<u_0, u_1, u_2, u_3>>`,
     forcing all 9 values `par(c) + e_i` into a 4-dimensional `ZMod 2`-subspace, impossible since
     the differences `e_i - e_8` (`i < 8`) span an 8-dimensional subspace.
5. Non-isomorphism of `CliffordAlgebra.even` with `M_8(Q)`:
   - Construct the explicit 512-dimensional twisted Clifford algebra `TwistedCl a` on `(Fin 9 -> Bool) -> K`
     with 256-dimensional even subalgebra `EvenCl a`.
   - Prove `TwistedCl a` has no zero divisors via the doubled valuation `2 * ord(f s) + 1_s`
     whose mod-2 parity recovers `s` uniquely.
   - Lift `CliffordAlgebra.even` onto `EvenCl a` via `CliffordAlgebra.even.lift`; surjectivity onto
     all 256 even basis masks plus `finrank K (M_8(Q)) = 256 = finrank K (EvenCl a)` forces any
     isomorphism to inject `M_8(Q)` into `EvenCl a`, contradicting `E_{0,0} * E_{1,1} = 0`.
-/

namespace KaplanskyNineH1Proof

open scoped BigOperators

/- ### Section 1: Ambient Hahn Series Field and Square Roots of Units -/

private abbrev Γ := Lex (Fin 9 → ℤ)
private abbrev k := AlgebraicClosure ℚ
private abbrev H := HahnSeries Γ k

private def basisVec (i : Fin 9) : Γ := toLex (Pi.single i (1 : ℤ))

private noncomputable def genT (i : Fin 9) : H :=
  HahnSeries.single (basisVec i) (1 : k)

private lemma genT_ne_zero (i : Fin 9) : genT i ≠ 0 := by
  simp [genT]

private lemma order_genT (i : Fin 9) : (genT i).order = basisVec i := by
  simp [genT, HahnSeries.order_single]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma hahn_pow_one (x : HahnSeries.orderTopSubOnePos Γ k) : x ^ (1 : k) = x := by
  apply SetLike.coe_eq_coe.mp
  apply Units.val_inj.mp
  change (HahnSeries.SummableFamily.binomialFamily (x.1 : H) (1 : k)).hsum = (x.1 : H)
  ext g
  rw [HahnSeries.SummableFamily.coeff_hsum]
  have hsupp : ∀ n : ℕ, n ≠ 0 → n ≠ 1 →
      ((HahnSeries.SummableFamily.binomialFamily (x.1 : H) (1 : k) n).coeff g) = 0 := by
    intro n hn0 hn1
    rw [HahnSeries.SummableFamily.binomialFamily_apply x.2]
    have hch : Ring.choose (1 : k) n = 0 := by
      have h1 : (1 : k) = ((1 : ℕ) : k) := by simp
      rw [h1, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : 1 < n), Nat.cast_zero]
    simp [hch]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℕ))]
  · simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rw [HahnSeries.SummableFamily.binomialFamily_apply x.2,
      HahnSeries.SummableFamily.binomialFamily_apply x.2]
    simp
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hn (hsupp n hnot.1 hnot.2)

private lemma exists_sqrt_of_order_zero {x : H} (hx : x ≠ 0) (hord : x.order = 0) :
    ∃ y : H, y ^ 2 = x := by
  have hlc : x.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq x.leadingCoeff (by norm_num : 0 < 2)
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hd; exact hlc hd.symm
  have hC_ne : (HahnSeries.C (d⁻¹ ^ 2) : H) ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : H => z.coeff 0) h
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
    exact pow_ne_zero 2 (inv_ne_zero hd0) h0
  let u : H := HahnSeries.C (d⁻¹ ^ 2) * x
  have hu_ne : u ≠ 0 := mul_ne_zero hC_ne hx
  have hu_ord : u.order = 0 := by
    rw [HahnSeries.order_mul hC_ne hx, HahnSeries.order_C, hord, add_zero]
  have hu_lc : u.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hu_ord]
    have hcoeff : u.coeff 0 = (d⁻¹ ^ 2) * x.coeff 0 := by
      simp only [u, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [hcoeff, ← hord, ← HahnSeries.leadingCoeff_eq, ← hd]
    field_simp [hd0]
  have hu_pos : (0 : WithTop Γ) < (u - 1).orderTop := by
    rw [HahnSeries.orderTop_self_sub_one_pos_iff]
    refine ⟨?_, hu_lc⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne, hu_ord]
    rfl
  let uPos : HahnSeries.orderTopSubOnePos Γ k := HahnSeries.toOrderTopSubOnePos hu_pos
  let rPos : HahnSeries.orderTopSubOnePos Γ k := uPos ^ ((1 : k) / 2)
  have hr_sq : rPos * rPos = uPos := by
    rw [← HahnSeries.pow_add]
    have hhalf : (1 : k) / 2 + (1 : k) / 2 = 1 := by ring
    rw [hhalf, hahn_pow_one]
  have hr_val : ((rPos.1 : H) ^ 2) = u := by
    have h1 := congrArg (fun z : HahnSeries.orderTopSubOnePos Γ k => (z.1 : H)) hr_sq
    simpa [sq, uPos] using h1
  refine ⟨HahnSeries.C d * (rPos.1 : H), ?_⟩
  rw [mul_pow, hr_val]
  have hC : (HahnSeries.C d : H) ^ 2 * HahnSeries.C (d⁻¹ ^ 2) = 1 := by
    rw [← map_pow, ← map_mul]
    have : d ^ 2 * d⁻¹ ^ 2 = 1 := by field_simp [hd0]
    rw [this, map_one]
  calc (HahnSeries.C d : H) ^ 2 * u
      = ((HahnSeries.C d : H) ^ 2 * HahnSeries.C (d⁻¹ ^ 2)) * x := by simp only [u, mul_assoc]
    _ = x := by rw [hC, one_mul]

open Classical in
private noncomputable def sqrtUnit (x : H) : H :=
  if h : x ≠ 0 ∧ x.order = 0 then Classical.choose (exists_sqrt_of_order_zero h.1 h.2) else 0

private lemma sqrtUnit_sq {x : H} (hx : x ≠ 0) (hord : x.order = 0) :
    (sqrtUnit x) ^ 2 = x := by
  have h : x ≠ 0 ∧ x.order = 0 := ⟨hx, hord⟩
  simp only [sqrtUnit, dif_pos h]
  exact Classical.choose_spec (exists_sqrt_of_order_zero hx hord)

/- ### Section 2: Countable Square-Root-Closed Subfield `K` of `H` -/

private noncomputable def stepSet (A : Set H) : Set H :=
  A ∪ ({0, 1} : Set H) ∪
    ((fun p : H × H => p.1 + p.2) '' (A ×ˢ A)) ∪
    ((fun x : H => -x) '' A) ∪
    ((fun p : H × H => p.1 * p.2) '' (A ×ˢ A)) ∪
    ((fun x : H => x⁻¹) '' A) ∪
    (sqrtUnit '' A)

private noncomputable def stageSet : ℕ → Set H
  | 0 => Set.range genT
  | n + 1 => stepSet (stageSet n)

private lemma stageSet_mono_succ (n : ℕ) : stageSet n ⊆ stageSet (n + 1) := by
  intro x hx
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))

private lemma stageSet_mono {m n : ℕ} (h : m ≤ n) : stageSet m ⊆ stageSet n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (stageSet_mono_succ _)

private lemma stageSet_countable (n : ℕ) : (stageSet n).Countable := by
  induction n with
  | zero => exact Set.countable_range genT
  | succ n ih =>
    have hprod : (stageSet n ×ˢ stageSet n).Countable := ih.prod ih
    exact (((((ih.union (Set.to_countable _)).union (hprod.image _)).union (ih.image _)).union
      (hprod.image _)).union (ih.image _)).union (ih.image _)

private def KCarrier : Set H := ⋃ n : ℕ, stageSet n

private lemma KCarrier_countable : KCarrier.Countable :=
  Set.countable_iUnion stageSet_countable

private noncomputable def KSub : Subfield H where
  carrier := KCarrier
  zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))⟩
  one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))))⟩
  add_mem' := by
    rintro x y hx hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, y), ⟨stageSet_mono (le_max_left _ _) hm,
      stageSet_mono (le_max_right _ _) hn⟩, rfl⟩))))
  neg_mem' := by
    rintro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩)))⟩
  mul_mem' := by
    rintro x y hx hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
    exact Or.inl (Or.inl (Or.inr ⟨(x, y), ⟨stageSet_mono (le_max_left _ _) hm,
      stageSet_mono (le_max_right _ _) hn⟩, rfl⟩))
  inv_mem' := by
    rintro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨x, hn, rfl⟩)⟩

private structure K where
  toSub : ↥KSub

private lemma K.ext {x y : K} (h : x.toSub = y.toSub) : x = y := by
  cases x; cases y; cases h; rfl

private def K.equivSub : K ≃ ↥KSub where
  toFun := K.toSub
  invFun := K.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : Field K := K.equivSub.field

private noncomputable def K.toH : K →+* H where
  toFun x := (x.toSub : H)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma K.toH_injective : Function.Injective K.toH := by
  intro x y h
  exact K.ext (Subtype.ext h)

private lemma K.toH_ne_zero {x : K} (hx : x ≠ 0) : K.toH x ≠ 0 := by
  intro h
  exact hx (K.toH_injective (h.trans (map_zero K.toH).symm))

private lemma sqrtUnit_mem_K {x : H} (hx : x ∈ KSub) : sqrtUnit x ∈ KSub := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨x, hn, rfl⟩⟩

private noncomputable def aK (i : Fin 9) : K :=
  ⟨⟨genT i, Set.mem_iUnion.mpr ⟨0, Set.mem_range_self i⟩⟩⟩

private lemma aK_ne_zero (i : Fin 9) : aK i ≠ 0 := by
  intro h
  exact genT_ne_zero i (congrArg K.toH h)

private instance : Countable K := by
  have : Countable ↥KSub := KCarrier_countable.to_subtype
  exact Countable.of_equiv ↥KSub K.equivSub.symm

private instance : NeZero (2 : K) := by
  refine ⟨fun h => ?_⟩
  have h2 : (2 : H) = 0 := by
    rw [← map_ofNat K.toH 2, h, map_zero]
  have h3 := congrArg (fun z : H => z.coeff 0) h2
  have h2eq : (2 : H) = HahnSeries.C (2 : k) := by rw [map_ofNat]
  rw [h2eq, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h3
  exact (two_ne_zero : (2 : k) ≠ 0) h3

/- ### Section 3: Valuation, Parity Map, No-Cancellation, and Squares in `K` -/

private noncomputable def ordK (x : K) : Γ := (K.toH x).order

private def par (g : Γ) : Fin 9 → ZMod 2 := fun i => (ofLex g i : ZMod 2)

private lemma par_zero : par 0 = 0 := by
  ext i
  change ((0 : ℤ) : ZMod 2) = 0
  simp

private lemma par_add (g₁ g₂ : Γ) : par (g₁ + g₂) = par g₁ + par g₂ := by
  ext i
  change ((ofLex g₁ i + ofLex g₂ i : ℤ) : ZMod 2) = (ofLex g₁ i : ZMod 2) + (ofLex g₂ i : ZMod 2)
  push_cast
  rfl

private lemma par_neg (g : Γ) : par (-g) = par g := by
  ext i
  simp only [par, ofLex_neg, Pi.neg_apply, Int.cast_neg]
  exact CharTwo.neg_eq _

private lemma par_two_smul (g : Γ) : par (2 • g) = 0 := by
  ext i
  change (((2 : ℤ) * ofLex g i : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma ofLex_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Γ) :
    ofLex (∑ i ∈ s, f i) = ∑ i ∈ s, ofLex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ofLex (f a) + ofLex (∑ i ∈ s, f i) = ofLex (f a) + ∑ i ∈ s, ofLex (f i)
    rw [ih]

private lemma ordK_one : ordK (1 : K) = 0 := by
  rw [ordK, map_one, HahnSeries.order_one]

private lemma ordK_neg_one : ordK (-1 : K) = 0 := by
  rw [ordK, map_neg, map_one, HahnSeries.order_neg, HahnSeries.order_one]

private lemma ordK_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordK (x * y) = ordK x + ordK y := by
  rw [ordK, map_mul]
  exact HahnSeries.order_mul (K.toH_ne_zero hx) (K.toH_ne_zero hy)

private lemma ordK_inv {x : K} (hx : x ≠ 0) : ordK x⁻¹ = -ordK x := by
  have h1 : ordK (x * x⁻¹) = ordK x + ordK x⁻¹ := ordK_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ordK_one] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

private lemma ordK_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordK (x / y) = ordK x - ordK y := by
  rw [div_eq_mul_inv, ordK_mul hx (inv_ne_zero hy), ordK_inv hy, sub_eq_add_neg]

private lemma ordK_pow {x : K} (hx : x ≠ 0) (n : ℕ) : ordK (x ^ n) = n • ordK x := by
  induction n with
  | zero => rw [pow_zero, ordK_one, zero_nsmul]
  | succ n ih =>
    rw [pow_succ, ordK_mul (pow_ne_zero n hx) hx, ih, succ_nsmul]

private lemma ordK_zpow {x : K} (hx : x ≠ 0) (m : ℤ) : ordK (x ^ m) = m • ordK x := by
  cases m with
  | ofNat n => simpa using ordK_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, ordK_inv (pow_ne_zero _ hx), ordK_pow hx (n + 1)]
    exact (negSucc_zsmul (ordK x) n).symm

private lemma ordK_prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ordK (∏ i ∈ s, f i) = ∑ i ∈ s, ordK (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ordK_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ordK_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma ordK_aK (i : Fin 9) : ordK (aK i) = basisVec i := order_genT i

private lemma par_aK (i : Fin 9) : par (ordK (aK i)) = Pi.single i (1 : ZMod 2) := by
  ext j
  rw [ordK_aK]
  by_cases hij : j = i
  · subst hij; simp [par, basisVec]
  · simp [par, basisVec, hij]

private lemma par_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    par (ordK (x * y)) = par (ordK x) + par (ordK y) := by
  rw [ordK_mul hx hy, par_add]

private lemma par_sq {x : K} (hx : x ≠ 0) : par (ordK (x ^ 2)) = 0 := by
  rw [ordK_pow hx 2, par_two_smul]

private lemma exists_sq_of_par_zero {x : K} (hx : x ≠ 0) (hpar : par (ordK x) = 0) :
    ∃ y : K, y ^ 2 = x := by
  let g : Fin 9 → ℤ := fun i => ofLex (ordK x) i / 2
  have hg2 : ∀ i : Fin 9, 2 * g i = ofLex (ordK x) i := by
    intro i
    have h0 : ((ofLex (ordK x) i : ℤ) : ZMod 2) = 0 := congrFun hpar i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact Int.mul_ediv_cancel' h0
  let m : K := ∏ i : Fin 9, (aK i) ^ (g i)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (aK_ne_zero i)
  have hm_ord : ordK m = toLex g := by
    rw [ordK_prod Finset.univ _ (fun i _ => zpow_ne_zero _ (aK_ne_zero i))]
    apply ofLex.injective
    ext j
    rw [ofLex_finset_sum, Finset.sum_apply, ofLex_toLex]
    have hterm : ∀ i : Fin 9, ofLex (ordK ((aK i) ^ (g i))) j = if j = i then g i else 0 := by
      intro i
      rw [ordK_zpow (aK_ne_zero i), ordK_aK]
      change g i * (Pi.single (M := fun _ => ℤ) i (1 : ℤ) j) = if j = i then g i else 0
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp [hterm]
  have hm2_ord : ordK (m ^ 2) = ordK x := by
    rw [ordK_pow hm0 2, hm_ord]
    apply ofLex.injective
    ext i
    change 2 * g i = ofLex (ordK x) i
    exact hg2 i
  let u : K := x / m ^ 2
  have hu0 : u ≠ 0 := div_ne_zero hx (pow_ne_zero 2 hm0)
  have hu_ord : (K.toH u).order = 0 := by
    change ordK u = 0
    rw [ordK_div hx (pow_ne_zero 2 hm0), hm2_ord, sub_self]
  let w : K := ⟨⟨sqrtUnit (K.toH u), sqrtUnit_mem_K u.toSub.2⟩⟩
  have hw_sq : w ^ 2 = u := by
    apply K.toH_injective
    rw [map_pow]
    exact sqrtUnit_sq (K.toH_ne_zero hu0) hu_ord
  refine ⟨m * w, ?_⟩
  rw [mul_pow, hw_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hm0)]

private lemma exists_sqrt_neg_one : ∃ I : K, I ^ 2 = -1 := by
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact exists_sq_of_par_zero hne (by rw [ordK_neg_one, par_zero])

private lemma sum_ne_zero_and_ord_of_inj_ord {ι : Type*} (s : Finset ι) (f : ι → K)
    (hne : ∃ i ∈ s, f i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → ordK (f i) = ordK (f j) → i = j) :
    (∑ i ∈ s, f i) ≠ 0 ∧ ∃ i₀ ∈ s, f i₀ ≠ 0 ∧ ordK (∑ i ∈ s, f i) = ordK (f i₀) := by
  classical
  let s' := s.filter (fun i => f i ≠ 0)
  have hs' : s'.Nonempty := by
    obtain ⟨i, hi, hfi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s' (fun i => ordK (f i)) hs'
  have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hfi₀ : f i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  have hsum_coe : K.toH (∑ i ∈ s, f i) = ∑ i ∈ s, K.toH (f i) := map_sum K.toH f s
  have hcoeff_i₀ : (K.toH (∑ i ∈ s, f i)).coeff (ordK (f i₀)) = (K.toH (f i₀)).leadingCoeff := by
    rw [hsum_coe, HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single i₀]
    · exact (HahnSeries.leadingCoeff_eq (x := K.toH (f i₀))).symm
    · intro j hjs hji
      by_cases hfj : f j = 0
      · simp [hfj]
      · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hfj⟩
        have hle : ordK (f i₀) ≤ ordK (f j) := hmin j hj'
        have hne_ord : ordK (f i₀) ≠ ordK (f j) := fun heq =>
          hji (hinj i₀ hi₀_s j hjs hfi₀ hfj heq).symm
        have hlt : ordK (f i₀) < ordK (f j) := lt_of_le_of_ne hle hne_ord
        exact HahnSeries.coeff_eq_zero_of_lt_order hlt
    · intro hnot; exact absurd hi₀_s hnot
  have hsum_ne : (∑ i ∈ s, f i) ≠ 0 := by
    intro h0
    have hcoeff0 : (K.toH (∑ i ∈ s, f i)).coeff (ordK (f i₀)) = 0 := by rw [h0, map_zero]; simp
    rw [hcoeff_i₀] at hcoeff0
    exact (HahnSeries.leadingCoeff_ne_zero.mpr (K.toH_ne_zero hfi₀)) hcoeff0
  have hord_eq : ordK (∑ i ∈ s, f i) = ordK (f i₀) := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (by
        rw [hcoeff_i₀]
        exact HahnSeries.leadingCoeff_ne_zero.mpr (K.toH_ne_zero hfi₀))
    · by_contra hlt
      push Not at hlt
      have hlc_ne : (K.toH (∑ i ∈ s, f i)).coeff (ordK (∑ i ∈ s, f i)) ≠ 0 := by
        dsimp only [ordK]
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr (K.toH_ne_zero hsum_ne)
      have hzero : (K.toH (∑ i ∈ s, f i)).coeff (ordK (∑ i ∈ s, f i)) = 0 := by
        rw [hsum_coe, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun j hjs => ?_
        by_cases hfj : f j = 0
        · simp [hfj]
        · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hfj⟩
          exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt (hmin j hj'))
      exact hlc_ne hzero
  exact ⟨hsum_ne, i₀, hi₀_s, hfi₀, hord_eq⟩

/- ### Section 4: Anisotropy of `aK` and Non-4-Pfister-Neighbor Property -/

private lemma aK_anisotropic (x : Fin 9 → K) (h : (∑ i : Fin 9, aK i * x i ^ 2) = 0) :
    x = 0 := by
  by_contra hx
  have hne : ∃ i ∈ (Finset.univ : Finset (Fin 9)), aK i * x i ^ 2 ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_univ i, mul_ne_zero (aK_ne_zero i) (pow_ne_zero 2 hi)⟩
  have hres := sum_ne_zero_and_ord_of_inj_ord Finset.univ (fun i : Fin 9 => aK i * x i ^ 2) hne ?_
  · exact hres.1 h
  · intro i _ j _ hi hj hord
    have hxi : x i ≠ 0 := fun h0 => hi (by simp [h0])
    have hxj : x j ≠ 0 := fun h0 => hj (by simp [h0])
    have hpi : par (ordK (aK i * x i ^ 2)) = Pi.single i (1 : ZMod 2) := by
      rw [par_mul (aK_ne_zero i) (pow_ne_zero 2 hxi), par_aK, par_sq hxi, add_zero]
    have hpj : par (ordK (aK j * x j ^ 2)) = Pi.single j (1 : ZMod 2) := by
      rw [par_mul (aK_ne_zero j) (pow_ne_zero 2 hxj), par_aK, par_sq hxj, add_zero]
    have heq : (Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2)) =
        (Pi.single (M := fun _ => ZMod 2) j (1 : ZMod 2)) := by
      rw [← hpi, ← hpj, hord]
    by_contra hij
    have hval := congrFun heq i
    simp [hij] at hval

private lemma not_pfister4_neighbor (c : K) (hc : c ≠ 0) (u : Fin 4 → K)
    (hu : ∀ j : Fin 4, u j ≠ 0) (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)) :
    ¬ ∀ x : Fin 9 → K,
      (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i : Fin 9, aK i * x i ^ 2 := by
  intro hT
  let P : (Fin 4 → Bool) → K := fun s => ∏ j : Fin 4, if s j then u j else 1
  have hP_ne : ∀ s, P s ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mpr fun j _ => by split_ifs; exacts [hu j, one_ne_zero]
  let v : Fin 4 → (Fin 9 → ZMod 2) := fun j => par (ordK (u j))
  have hparP : ∀ s : Fin 4 → Bool, par (ordK (P s)) = ∑ j : Fin 4, (if s j then (1 : ZMod 2) else 0) • v j := by
    intro s
    rw [ordK_prod Finset.univ _ (fun j _ => by split_ifs; exacts [hu j, one_ne_zero])]
    have hpar_sum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → Γ),
        par (∑ j ∈ t, g j) = ∑ j ∈ t, par (g j) := by
      intro t g
      classical
      induction t using Finset.induction_on with
      | empty => simp [par_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, par_add, ih]
    rw [hpar_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : s j = true
    · simp [hs, v]
    · simp [hs, ordK_one, par_zero]
  by_cases hind : LinearIndependent (ZMod 2) v
  · -- Case 1: Independent -> all 16 Pfister weights have distinct parities in span(v) of dim <= 4.
    let W : Submodule (ZMod 2) (Fin 9 → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
    have hparP_mem : ∀ s, par (ordK (P s)) ∈ W := by
      intro s
      rw [hparP s]
      exact Submodule.sum_mem W fun j _ =>
        Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self j))
    have hparP_inj : Function.Injective (fun s => par (ordK (P s))) := by
      intro s₁ s₂ heq
      dsimp only at heq
      rw [hparP s₁, hparP s₂] at heq
      have hsub : ∑ j : Fin 4, ((if s₁ j then (1 : ZMod 2) else 0) -
          (if s₂ j then (1 : ZMod 2) else 0)) • v j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
      have hzero := Fintype.linearIndependent_iff.mp hind _ hsub
      funext j
      have hj := hzero j
      cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp [h1, h2] at hj ⊢
    have he_mem : ∀ i : Fin 9, par (ordK c) + Pi.single i (1 : ZMod 2) ∈ W := by
      intro i
      let x : Fin 9 → K := Pi.single i 1
      have hrhs : c * ∑ m : Fin 9, aK m * x m ^ 2 = c * aK i := by
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [x]
        · intro m _ hmi; simp [x, hmi]
        · intro h; exact absurd (Finset.mem_univ i) h
      have heq := hT x
      rw [hrhs] at heq
      have hca_ne : c * aK i ≠ 0 := mul_ne_zero hc (aK_ne_zero i)
      have hne : ∃ s ∈ (Finset.univ : Finset (Fin 4 → Bool)), P s * (T x s) ^ 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ s : Fin 4 → Bool, P s * (T x s) ^ 2 = 0 :=
          Finset.sum_eq_zero fun s _ => hall s (Finset.mem_univ s)
        rw [hsum0] at heq
        exact hca_ne heq.symm
      have hres := sum_ne_zero_and_ord_of_inj_ord Finset.univ
        (fun s : Fin 4 → Bool => P s * (T x s) ^ 2) hne (by
          intro s₁ _ s₂ _ h1 h2 hord
          have ht1 : T x s₁ ≠ 0 := fun h0 => h1 (by simp [h0])
          have ht2 : T x s₂ ≠ 0 := fun h0 => h2 (by simp [h0])
          apply hparP_inj
          have hp1 : par (ordK (P s₁ * (T x s₁) ^ 2)) = par (ordK (P s₁)) := by
            rw [par_mul (hP_ne s₁) (pow_ne_zero 2 ht1), par_sq ht1, add_zero]
          have hp2 : par (ordK (P s₂ * (T x s₂) ^ 2)) = par (ordK (P s₂)) := by
            rw [par_mul (hP_ne s₂) (pow_ne_zero 2 ht2), par_sq ht2, add_zero]
          dsimp only
          rw [← hp1, ← hp2, hord])
      obtain ⟨_, s₀, _, hs₀_ne, hs₀_ord⟩ := hres
      have ht0 : T x s₀ ≠ 0 := fun h0 => hs₀_ne (by simp [h0])
      rw [heq] at hs₀_ord
      have hpar_eq : par (ordK c) + Pi.single i (1 : ZMod 2) = par (ordK (P s₀)) := by
        calc par (ordK c) + Pi.single i (1 : ZMod 2)
            = par (ordK (c * aK i)) := by rw [par_mul hc (aK_ne_zero i), par_aK]
          _ = par (ordK (P s₀ * (T x s₀) ^ 2)) := by rw [hs₀_ord]
          _ = par (ordK (P s₀)) := by rw [par_mul (hP_ne s₀) (pow_ne_zero 2 ht0), par_sq ht0, add_zero]
      rw [hpar_eq]
      exact hparP_mem s₀
    -- Differences e_i - e_8 for i : Fin 8 lie in W and are linearly independent -> 8 <= finrank W <= 4.
    let w : Fin 8 → (Fin 9 → ZMod 2) := fun i => Pi.single i.castSucc 1 - Pi.single (8 : Fin 9) 1
    have hw_mem : ∀ i : Fin 8, w i ∈ W := by
      intro i
      have h1 := he_mem i.castSucc
      have h2 := he_mem 8
      have hsub := W.sub_mem h1 h2
      simpa [w] using hsub
    have hw_ind : LinearIndependent (ZMod 2) w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hval := congrFun hg i.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, Pi.sub_apply] at hval
      have hne8 : (i.castSucc : Fin 9) ≠ 8 := by
        intro h
        have hv := congrArg Fin.val h
        change (i : ℕ) = 8 at hv
        omega
      rw [Finset.sum_eq_single i] at hval
      · simp [hne8] at hval; exact hval
      · intro j _ hji
        have hne : (i.castSucc : Fin 9) ≠ j.castSucc := fun h => hji (Fin.castSucc_inj.mp h).symm
        simp [hne, hne8]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h8_le : 8 ≤ Module.finrank (ZMod 2) W := by
      let wW : Fin 8 → W := fun i => ⟨w i, hw_mem i⟩
      have hwW_ind : LinearIndependent (ZMod 2) wW := by
        refine LinearIndependent.of_comp W.subtype ?_
        exact hw_ind
      have hle := hwW_ind.fintype_card_le_finrank
      simpa using hle
    have hW_le : Module.finrank (ZMod 2) W ≤ 4 := by
      have hle := finrank_span_le_card (R := ZMod 2) (Set.range v)
      calc Module.finrank (ZMod 2) W ≤ (Set.range v).toFinset.card := by
            simpa [W, Set.toFinset_card] using hle
        _ ≤ Fintype.card (Fin 4) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = 4 := by simp
    omega
  · -- Case 2: Dependent -> construct an 8-dim totally isotropic subspace U intersecting range T.
    rw [Fintype.linearIndependent_iff] at hind
    push Not at hind
    obtain ⟨g, hg_sum, j₀, hj₀⟩ := hind
    let S : Fin 4 → Bool := fun j => decide (g j ≠ 0)
    have hSj₀ : S j₀ = true := decide_eq_true hj₀
    let flip : (Fin 4 → Bool) → (Fin 4 → Bool) := fun s j => xor (s j) (S j)
    have hflip_inv : ∀ s, flip (flip s) = s := by
      intro s; funext j; simp only [flip]; cases s j <;> cases S j <;> rfl
    have hflip_j₀ : ∀ s, flip s j₀ = !s j₀ := by
      intro s; simp [flip, hSj₀]
    have hpar_ratio : ∀ s : Fin 4 → Bool, par (ordK (P (flip s) / P s)) = 0 := by
      intro s
      rw [ordK_div (hP_ne (flip s)) (hP_ne s), sub_eq_add_neg, par_add, par_neg,
        hparP (flip s), hparP s, ← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin 4,
          (if flip s j then (1 : ZMod 2) else 0) • v j +
            (if s j then (1 : ZMod 2) else 0) • v j = g j • v j := by
        intro j
        rw [← add_smul]
        congr 1
        by_cases hgj : g j = 0
        · have hSj : S j = false := decide_eq_false (not_not.mpr hgj)
          have hfj : flip s j = s j := by simp [flip, hSj]
          rw [hfj, hgj]
          cases s j <;> decide
        · have hgj1 : g j = 1 := (zmod2_eq_zero_or_one (g j)).resolve_left hgj
          have hSj : S j = true := decide_eq_true hgj
          have hfj : flip s j = !s j := by simp [flip, hSj]
          rw [hfj, hgj1]
          cases s j <;> decide
      simp_rw [hterm]
      exact hg_sum
    have hsq_ratio : ∀ s, ∃ r : K, r ^ 2 = P (flip s) / P s := fun s =>
      exists_sq_of_par_zero (div_ne_zero (hP_ne (flip s)) (hP_ne s)) (hpar_ratio s)
    choose r hr using hsq_ratio
    obtain ⟨I, hI⟩ := exists_sqrt_neg_one
    let Half := {s : Fin 4 → Bool // s j₀ = false}
    have hcard_half : Fintype.card Half = 8 := by
      let eHalf : Half ≃ ({j : Fin 4 // j ≠ j₀} → Bool) :=
        { toFun := fun s j => s.1 j.1
          invFun := fun f => ⟨fun j => if h : j = j₀ then false else f ⟨j, h⟩, by simp⟩
          left_inv := fun ⟨s, hs⟩ => Subtype.ext (funext fun j => by
            by_cases h : j = j₀
            · subst h; simp [hs]
            · simp [h])
          right_inv := fun f => funext fun ⟨j, hj⟩ => by simp [hj] }
      rw [Fintype.card_congr eHalf, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
      norm_num
    have hL_exists : ∃ L : (Half → K) →ₗ[K] ((Fin 4 → Bool) → K),
        Function.Injective L ∧ ∀ y : Half → K, ∑ s : Fin 4 → Bool, P s * (L y s) ^ 2 = 0 := by
      let L : (Half → K) →ₗ[K] ((Fin 4 → Bool) → K) :=
        { toFun := fun y s =>
            if hs : s j₀ = false then y ⟨s, hs⟩
            else I * r s * y ⟨flip s, by rw [hflip_j₀]; cases h : s j₀ <;> simp_all⟩
          map_add' := fun y₁ y₂ => by
            funext s
            by_cases hs : s j₀ = false
            · simp only [Pi.add_apply, dif_pos hs]
            · simp only [Pi.add_apply, dif_neg hs]; ring
          map_smul' := fun a y => by
            funext s
            by_cases hs : s j₀ = false
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos hs]
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg hs]; ring }
      have hL_inj : Function.Injective L := by
        intro y₁ y₂ heq
        funext ⟨s, hs⟩
        have := congrFun heq s
        simpa [L, hs] using this
      have hL_iso : ∀ y : Half → K, ∑ s : Fin 4 → Bool, P s * (L y s) ^ 2 = 0 := by
        intro y
        let S0 := Finset.univ.filter (fun s : Fin 4 → Bool => s j₀ = false)
        let S1 := Finset.univ.filter (fun s : Fin 4 → Bool => s j₀ = true)
        have hsplit : ∑ s : Fin 4 → Bool, P s * (L y s) ^ 2 =
            (∑ s ∈ S0, P s * (L y s) ^ 2) + ∑ s ∈ S1, P s * (L y s) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin 4 → Bool => s j₀ = false)]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext s; simp [S1]
        rw [hsplit]
        have hS1 : ∑ s ∈ S1, P s * (L y s) ^ 2 = ∑ s ∈ S0, P (flip s) * (L y (flip s)) ^ 2 := by
          refine Finset.sum_bij (fun s _ => flip s) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            rw [hflip_j₀, hs]; rfl
          · intro s₁ _ s₂ _ h; rw [← hflip_inv s₁, ← hflip_inv s₂, h]
          · intro s hs
            refine ⟨flip s, ?_, hflip_inv s⟩
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            rw [hflip_j₀, hs]; rfl
          · intro s _; rw [hflip_inv]
        rw [hS1, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs0 : s j₀ = false := (Finset.mem_filter.mp hs).2
        have hfs1 : flip s j₀ = true := by rw [hflip_j₀, hs0]; rfl
        have hfs_ne : ¬ flip s j₀ = false := by rw [hfs1]; decide
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hs0, dif_neg hfs_ne]
        have hflip_sub : (⟨flip (flip s), by rw [hflip_j₀]; cases h : flip s j₀ <;> simp_all⟩ : Half) =
            ⟨s, hs0⟩ := Subtype.ext (hflip_inv s)
        rw [hflip_sub]
        have hrs : (r (flip s)) ^ 2 = P s / P (flip s) := by
          have := hr (flip s)
          rwa [hflip_inv] at this
        calc P s * (y ⟨s, hs0⟩) ^ 2 + P (flip s) * (I * r (flip s) * y ⟨s, hs0⟩) ^ 2
            = P s * (y ⟨s, hs0⟩) ^ 2 + P (flip s) * (I ^ 2 * (r (flip s)) ^ 2) * (y ⟨s, hs0⟩) ^ 2 := by ring
          _ = P s * (y ⟨s, hs0⟩) ^ 2 + P (flip s) * ((-1) * (P s / P (flip s))) * (y ⟨s, hs0⟩) ^ 2 := by
              rw [hI, hrs]
          _ = 0 := by field_simp [hP_ne (flip s)]; ring
      exact ⟨L, hL_inj, hL_iso⟩
    obtain ⟨L, hL_inj, hL_iso⟩ := hL_exists
    have hT_inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hTx : T x = 0 := LinearMap.mem_ker.mp hx
      have heq := hT x
      rw [hTx] at heq
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero] at heq
      have hsum0 : ∑ i : Fin 9, aK i * x i ^ 2 = 0 := (mul_eq_zero.mp heq.symm).resolve_left hc
      exact aK_anisotropic x hsum0
    have hdimT : Module.finrank K (LinearMap.range T) = 9 := by
      rw [LinearMap.finrank_range_of_inj hT_inj, Module.finrank_pi, Fintype.card_fin]
    have hdimL : Module.finrank K (LinearMap.range L) = 8 := by
      rw [LinearMap.finrank_range_of_inj hL_inj, Module.finrank_pi, hcard_half]
    have hdim_amb : Module.finrank K ((Fin 4 → Bool) → K) = 16 := by
      rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hsup_le : Module.finrank K ↥(LinearMap.range T ⊔ LinearMap.range L) ≤ 16 := by
      rw [← hdim_amb]; exact Submodule.finrank_le _
    have hinf_pos : 0 < Module.finrank K ↥(LinearMap.range T ⊓ LinearMap.range L) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (LinearMap.range L)
      rw [hdimT, hdimL] at hadd
      omega
    have hinf_nontriv : (LinearMap.range T ⊓ LinearMap.range L) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    have hinf_exists : ∃ z ∈ LinearMap.range T ⊓ LinearMap.range L, z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hinf_nontriv
      rw [Submodule.eq_bot_iff]
      exact hall
    obtain ⟨z, hz_mem, hz_ne⟩ := hinf_exists
    obtain ⟨⟨x, hx_eq⟩, ⟨y, hy_eq⟩⟩ := hz_mem
    have hx_ne : x ≠ 0 := by
      intro hx0; apply hz_ne; rw [← hx_eq, hx0, map_zero]
    have h0 := hT x
    rw [hx_eq, ← hy_eq, hL_iso y] at h0
    have hsum0 : ∑ i : Fin 9, aK i * x i ^ 2 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hc
    exact hx_ne (aK_anisotropic x hsum0)

/- ### Section 5: Explicit Twisted Clifford Algebra `TwistedCl` and Non-Isomorphism with `M_8(Q)` -/

private abbrev Mask := Fin 9 → Bool

private def maskXor (s t : Mask) : Mask := fun i => xor (s i) (t i)

private def maskZero : Mask := fun _ => false

private def maskSingle (i : Fin 9) : Mask := fun j => decide (j = i)

private def maskParity (s : Mask) : ZMod 2 :=
  ∑ i : Fin 9, if s i then (1 : ZMod 2) else 0

private lemma maskXor_zero_left (s : Mask) : maskXor maskZero s = s := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_zero_right (s : Mask) : maskXor s maskZero = s := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_self (s : Mask) : maskXor s s = maskZero := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_assoc (s t u : Mask) : maskXor (maskXor s t) u = maskXor s (maskXor t u) := by
  funext i; simp only [maskXor]; cases s i <;> cases t i <;> cases u i <;> rfl

private lemma maskXor_comm (s t : Mask) : maskXor s t = maskXor t s := by
  funext i; simp only [maskXor]; cases s i <;> cases t i <;> rfl

private lemma maskParity_zero : maskParity maskZero = 0 := by
  simp [maskParity, maskZero]

private lemma bool_zmod2_xor (b₁ b₂ : Bool) :
    (if (xor b₁ b₂) = true then (1 : ZMod 2) else 0) =
      (if b₁ = true then (1 : ZMod 2) else 0) + (if b₂ = true then (1 : ZMod 2) else 0) := by
  cases b₁ <;> cases b₂ <;> decide

private lemma maskParity_xor (s t : Mask) :
    maskParity (maskXor s t) = maskParity s + maskParity t := by
  simp only [maskParity, maskXor, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => bool_zmod2_xor (s i) (t i)

private lemma maskParity_single (i : Fin 9) : maskParity (maskSingle i) = 1 := by
  simp only [maskParity, maskSingle]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private noncomputable def signFactor (s t : Mask) : K :=
  ∏ p : Fin 9 × Fin 9, if p.2 < p.1 ∧ s p.1 = true ∧ t p.2 = true then (-1 : K) else 1

private noncomputable def diagFactor (s t : Mask) : K :=
  ∏ i : Fin 9, if s i = true ∧ t i = true then aK i else 1

private noncomputable def twCoeff (s t : Mask) : K :=
  signFactor s t * diagFactor s t

private lemma signFactor_ne_zero (s t : Mask) : signFactor s t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by
    split_ifs
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero

private lemma diagFactor_ne_zero (s t : Mask) : diagFactor s t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => by
    split_ifs
    · exact aK_ne_zero i
    · exact one_ne_zero

private lemma twCoeff_ne_zero (s t : Mask) : twCoeff s t ≠ 0 :=
  mul_ne_zero (signFactor_ne_zero s t) (diagFactor_ne_zero s t)

private lemma twCoeff_zero_left (t : Mask) : twCoeff maskZero t = 1 := by
  simp [twCoeff, signFactor, diagFactor, maskZero]

private lemma twCoeff_zero_right (s : Mask) : twCoeff s maskZero = 1 := by
  simp [twCoeff, signFactor, diagFactor, maskZero]

private lemma sign_bool_cocycle (b₁ b₂ b₃ b₄ : Bool) :
    (if b₁ = true ∧ b₃ = true then (-1 : K) else 1) *
      (if (xor b₁ b₂) = true ∧ b₄ = true then (-1 : K) else 1) =
    (if b₁ = true ∧ (xor b₃ b₄) = true then (-1 : K) else 1) *
      (if b₂ = true ∧ b₄ = true then (-1 : K) else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp

private lemma diag_bool_cocycle (c : K) (b₁ b₂ b₃ : Bool) :
    (if b₁ = true ∧ b₂ = true then c else 1) *
      (if (xor b₁ b₂) = true ∧ b₃ = true then c else 1) =
    (if b₁ = true ∧ (xor b₂ b₃) = true then c else 1) *
      (if b₂ = true ∧ b₃ = true then c else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp

private lemma signFactor_cocycle (s t u : Mask) :
    signFactor s t * signFactor (maskXor s t) u = signFactor s (maskXor t u) * signFactor t u := by
  simp only [signFactor, ← Finset.prod_mul_distrib, maskXor]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hlt : p.2 < p.1
  · simp only [hlt, true_and]
    exact sign_bool_cocycle (s p.1) (t p.1) (t p.2) (u p.2)
  · simp [hlt]

private lemma diagFactor_cocycle (s t u : Mask) :
    diagFactor s t * diagFactor (maskXor s t) u = diagFactor s (maskXor t u) * diagFactor t u := by
  simp only [diagFactor, ← Finset.prod_mul_distrib, maskXor]
  refine Finset.prod_congr rfl fun i _ => diag_bool_cocycle (aK i) (s i) (t i) (u i)

private lemma twCoeff_cocycle (s t u : Mask) :
    twCoeff s t * twCoeff (maskXor s t) u = twCoeff s (maskXor t u) * twCoeff t u := by
  simp only [twCoeff]
  calc signFactor s t * diagFactor s t * (signFactor (maskXor s t) u * diagFactor (maskXor s t) u)
      = (signFactor s t * signFactor (maskXor s t) u) * (diagFactor s t * diagFactor (maskXor s t) u) := by ring
    _ = (signFactor s (maskXor t u) * signFactor t u) * (diagFactor s (maskXor t u) * diagFactor t u) := by
        rw [signFactor_cocycle, diagFactor_cocycle]
    _ = signFactor s (maskXor t u) * diagFactor s (maskXor t u) * (signFactor t u * diagFactor t u) := by ring

private structure TwistedCl where
  coeff : Mask → K

private lemma TwistedCl.ext {x y : TwistedCl} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable def twZero : TwistedCl := ⟨fun _ => 0⟩

private noncomputable def twOne : TwistedCl := ⟨fun s => if s = maskZero then 1 else 0⟩

private noncomputable def twAdd (x y : TwistedCl) : TwistedCl :=
  ⟨fun s => x.coeff s + y.coeff s⟩

private noncomputable def twNeg (x : TwistedCl) : TwistedCl :=
  ⟨fun s => -x.coeff s⟩

private noncomputable def twSmul (c : K) (x : TwistedCl) : TwistedCl :=
  ⟨fun s => c * x.coeff s⟩

private noncomputable def twMul (x y : TwistedCl) : TwistedCl :=
  ⟨fun r => ∑ s : Mask, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r)⟩

private lemma twMul_assoc (x y z : TwistedCl) : twMul (twMul x y) z = twMul x (twMul y z) := by
  apply TwistedCl.ext; funext r
  simp only [twMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_bij (fun p _ => maskXor s p) (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      have := congrArg (maskXor s) h
      simpa [← maskXor_assoc, maskXor_self, maskXor_zero_left] using this)
    (fun t _ => ⟨maskXor s t, Finset.mem_univ _, by
      rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]⟩)
    (fun p _ => ?_)
  have h1 : maskXor (maskXor s p) (maskXor s r) = maskXor p r := by
    rw [maskXor_assoc, ← maskXor_assoc p s r, maskXor_comm p s, maskXor_assoc s p r,
      ← maskXor_assoc s s, maskXor_self, maskXor_zero_left]
  rw [h1]
  have h2 : maskXor s (maskXor s p) = p := by
    rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
  have hcoc := twCoeff_cocycle s (maskXor s p) (maskXor p r)
  rw [h2] at hcoc
  have h3 : maskXor (maskXor s p) (maskXor p r) = maskXor s r := by
    rw [maskXor_assoc, ← maskXor_assoc p p r, maskXor_self, maskXor_zero_left]
  rw [h3] at hcoc
  calc twCoeff p (maskXor p r) * (twCoeff s (maskXor s p) * x.coeff s * y.coeff (maskXor s p)) *
          z.coeff (maskXor p r)
      = (twCoeff s (maskXor s p) * twCoeff p (maskXor p r)) *
          (x.coeff s * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by ring
    _ = (twCoeff s (maskXor s r) * twCoeff (maskXor s p) (maskXor p r)) *
          (x.coeff s * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by rw [hcoc]
    _ = twCoeff s (maskXor s r) * x.coeff s *
          (twCoeff (maskXor s p) (maskXor p r) * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by ring

private lemma twMul_coeff_def (x y : TwistedCl) (r : Mask) :
    (twMul x y).coeff r = ∑ s : Mask, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r) :=
  rfl

private noncomputable instance : Ring TwistedCl where
  add := twAdd
  add_assoc x y z := TwistedCl.ext (funext fun s => add_assoc _ _ _)
  zero := twZero
  zero_add x := TwistedCl.ext (funext fun s => zero_add _)
  add_zero x := TwistedCl.ext (funext fun s => add_zero _)
  nsmul n x := ⟨fun s => (n : K) * x.coeff s⟩
  nsmul_zero x := TwistedCl.ext (funext fun s => by
    show ((0 : ℕ) : K) * x.coeff s = twZero.coeff s
    simp [twZero])
  nsmul_succ n x := TwistedCl.ext (funext fun s => by
    show ((n + 1 : ℕ) : K) * x.coeff s = (n : K) * x.coeff s + x.coeff s
    push_cast; ring)
  neg := twNeg
  sub x y := ⟨fun s => x.coeff s - y.coeff s⟩
  sub_eq_add_neg x y := TwistedCl.ext (funext fun s => sub_eq_add_neg _ _)
  zsmul n x := ⟨fun s => (n : K) * x.coeff s⟩
  zsmul_zero' x := TwistedCl.ext (funext fun s => by
    show ((0 : ℤ) : K) * x.coeff s = twZero.coeff s
    simp [twZero])
  zsmul_succ' n x := TwistedCl.ext (funext fun s => by
    show (((n + 1 : ℕ) : ℤ) : K) * x.coeff s = ((n : ℤ) : K) * x.coeff s + x.coeff s
    push_cast; ring)
  zsmul_neg' n x := TwistedCl.ext (funext fun s => by
    show (Int.negSucc n : K) * x.coeff s = -((((n + 1 : ℕ) : ℤ) : K) * x.coeff s)
    push_cast; ring)
  neg_add_cancel x := TwistedCl.ext (funext fun s => neg_add_cancel _)
  add_comm x y := TwistedCl.ext (funext fun s => add_comm _ _)
  mul := twMul
  mul_assoc := twMul_assoc
  one := twOne
  one_mul x := TwistedCl.ext (funext fun r => by
    show (twMul twOne x).coeff r = x.coeff r
    rw [twMul_coeff_def, Finset.sum_eq_single maskZero]
    · simp [twOne, twCoeff_zero_left, maskXor_zero_left]
    · intro s _ hs; simp [twOne, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)
  mul_one x := TwistedCl.ext (funext fun r => by
    show (twMul x twOne).coeff r = x.coeff r
    rw [twMul_coeff_def, Finset.sum_eq_single r]
    · simp [twOne, maskXor_self, twCoeff_zero_right]
    · intro s _ hsr
      have hne : maskXor s r ≠ maskZero := by
        intro h
        apply hsr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left, maskXor_zero_right] at this
        exact this.symm
      simp [twOne, hne]
    · intro h; exact absurd (Finset.mem_univ _) h)
  left_distrib x y z := TwistedCl.ext (funext fun r => by
    show (twMul x (twAdd y z)).coeff r = (twAdd (twMul x y) (twMul x z)).coeff r
    simp only [twMul_coeff_def, twAdd, mul_add, Finset.sum_add_distrib])
  right_distrib x y z := TwistedCl.ext (funext fun r => by
    show (twMul (twAdd x y) z).coeff r = (twAdd (twMul x z) (twMul y z)).coeff r
    simp only [twMul_coeff_def, twAdd, mul_add, add_mul, Finset.sum_add_distrib])
  zero_mul x := TwistedCl.ext (funext fun r => by
    show (twMul twZero x).coeff r = twZero.coeff r
    simp only [twMul_coeff_def, twZero, mul_zero, zero_mul, Finset.sum_const_zero])
  mul_zero x := TwistedCl.ext (funext fun r => by
    show (twMul x twZero).coeff r = twZero.coeff r
    simp only [twMul_coeff_def, twZero, mul_zero, Finset.sum_const_zero])

private lemma tw_zero_coeff (s : Mask) : (0 : TwistedCl).coeff s = 0 := rfl
private lemma tw_one_coeff (s : Mask) : (1 : TwistedCl).coeff s = if s = maskZero then 1 else 0 := rfl
private lemma tw_add_coeff (x y : TwistedCl) (s : Mask) : (x + y).coeff s = x.coeff s + y.coeff s := rfl
private lemma tw_neg_coeff (x : TwistedCl) (s : Mask) : (-x).coeff s = -x.coeff s := rfl
private lemma tw_mul_coeff (x y : TwistedCl) (r : Mask) :
    (x * y).coeff r = ∑ s : Mask, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r) :=
  twMul_coeff_def x y r

private noncomputable instance : Algebra K TwistedCl where
  algebraMap :=
    { toFun := fun c => twSmul c (1 : TwistedCl)
      map_one' := TwistedCl.ext (funext fun s => by simp [twSmul, tw_one_coeff])
      map_mul' := fun c₁ c₂ => TwistedCl.ext (funext fun r => by
        rw [tw_mul_coeff, Finset.sum_eq_single maskZero]
        · simp [twSmul, tw_one_coeff, twCoeff_zero_left, maskXor_zero_left]
        · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
        · intro h; exact absurd (Finset.mem_univ _) h)
      map_zero' := TwistedCl.ext (funext fun s => by simp [twSmul, tw_zero_coeff])
      map_add' := fun c₁ c₂ => TwistedCl.ext (funext fun s => by
        simp only [twSmul, tw_add_coeff, tw_one_coeff]; split_ifs <;> ring) }
  smul := twSmul
  commutes' := fun c x => TwistedCl.ext (funext fun r => by
    simp only [tw_mul_coeff]
    rw [Finset.sum_eq_single maskZero, Finset.sum_eq_single r]
    · simp [twSmul, tw_one_coeff, twCoeff_zero_left, twCoeff_zero_right,
        maskXor_zero_left, maskXor_self, mul_comm]
    · intro s _ hsr
      have hne : maskXor s r ≠ maskZero := by
        intro h; apply hsr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left, maskXor_zero_right] at this
        exact this.symm
      simp [twSmul, tw_one_coeff, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)
  smul_def' := fun c x => TwistedCl.ext (funext fun r => by
    change c * x.coeff r = (twSmul c (1 : TwistedCl) * x).coeff r
    rw [tw_mul_coeff, Finset.sum_eq_single maskZero]
    · simp [twSmul, tw_one_coeff, twCoeff_zero_left, maskXor_zero_left]
    · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)

private lemma tw_smul_coeff (c : K) (x : TwistedCl) (s : Mask) : (c • x).coeff s = c * x.coeff s := rfl

private noncomputable def twBasis (s : Mask) : TwistedCl :=
  ⟨fun r => if r = s then 1 else 0⟩

private lemma twBasis_mul (s t : Mask) :
    twBasis s * twBasis t = twCoeff s t • twBasis (maskXor s t) := by
  apply TwistedCl.ext; funext r
  rw [tw_mul_coeff, Finset.sum_eq_single s]
  · by_cases hr : r = maskXor s t
    · subst hr
      have h1 : maskXor s (maskXor s t) = t := by
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
      simp [twBasis, tw_smul_coeff, h1]
    · have hne : maskXor s r ≠ t := by
        intro h; apply hr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left] at this
        exact this
      simp [twBasis, tw_smul_coeff, hr, hne]
  · intro u _ hus; simp [twBasis, hus]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twBasis_zero : twBasis maskZero = 1 := rfl

private lemma twCoeff_single_self (i : Fin 9) :
    twCoeff (maskSingle i) (maskSingle i) = aK i := by
  have hs : signFactor (maskSingle i) (maskSingle i) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; obtain ⟨hlt, h1, h2⟩ := h; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    · rfl
  have hd : diagFactor (maskSingle i) (maskSingle i) = aK i := by
    rw [diagFactor, Finset.prod_eq_single i]
    · simp [maskSingle]
    · intro j _ hji; simp [maskSingle, hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [twCoeff, hs, hd, one_mul]

private lemma twCoeff_single_lt {i j : Fin 9} (hij : i < j) :
    twCoeff (maskSingle i) (maskSingle j) = 1 := by
  have hs : signFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; obtain ⟨hlt, h1, h2⟩ := h; rw [h1, h2] at hlt; exact lt_asymm hij hlt
    · rfl
  have hd : diagFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; exact hij.ne (h.1.symm.trans h.2)
    · rfl
  rw [twCoeff, hs, hd, one_mul]

private lemma twCoeff_single_gt {i j : Fin 9} (hji : j < i) :
    twCoeff (maskSingle i) (maskSingle j) = -1 := by
  have hs : signFactor (maskSingle i) (maskSingle j) = -1 := by
    rw [signFactor, Finset.prod_eq_single (i, j)]
    · simp [maskSingle, hji]
    · intro p _ hp
      simp only [maskSingle, decide_eq_true_eq]
      split_ifs with h
      · exfalso; exact hp (Prod.ext h.2.1 h.2.2)
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : diagFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; exact hji.ne' (h.1.symm.trans h.2)
    · rfl
  rw [twCoeff, hs, hd, mul_one]

/- ### Section 6: `TwistedCl` Has No Zero Divisors via Doubled Valuation -/

private def maskVec (s : Mask) : Γ := toLex (fun i : Fin 9 => if s i then (1 : ℤ) else 0)

private lemma ordK_twCoeff (s t : Mask) :
    ordK (twCoeff s t) = toLex (fun i : Fin 9 => if s i = true ∧ t i = true then (1 : ℤ) else 0) := by
  rw [twCoeff, ordK_mul (signFactor_ne_zero s t) (diagFactor_ne_zero s t)]
  have hs_ord : ordK (signFactor s t) = 0 := by
    rw [signFactor, ordK_prod Finset.univ _ (fun _ _ => by
      split_ifs; exacts [neg_ne_zero.mpr one_ne_zero, one_ne_zero])]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · exact ordK_neg_one
    · exact ordK_one
  rw [hs_ord, zero_add, diagFactor, ordK_prod Finset.univ _ (fun i _ => by
    split_ifs; exacts [aK_ne_zero i, one_ne_zero])]
  apply ofLex.injective
  ext j
  rw [ofLex_finset_sum, Finset.sum_apply, ofLex_toLex]
  rw [Finset.sum_eq_single j]
  · split_ifs with h
    · rw [ordK_aK]; simp [basisVec]
    · rw [ordK_one]; rfl
  · intro i _ hij
    split_ifs with h
    · rw [ordK_aK]; simp [basisVec, hij.symm]
    · rw [ordK_one]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma doubled_valuation_add (s t : Mask) :
    2 • ordK (twCoeff s t) + maskVec (maskXor s t) = maskVec s + maskVec t := by
  apply ofLex.injective
  ext i
  rw [ordK_twCoeff]
  change 2 * (if s i = true ∧ t i = true then (1 : ℤ) else 0) +
      (if xor (s i) (t i) = true then (1 : ℤ) else 0) =
    (if s i = true then (1 : ℤ) else 0) + (if t i = true then (1 : ℤ) else 0)
  cases s i <;> cases t i <;> norm_num

private noncomputable def dblVal (x : TwistedCl) (s : Mask) : Γ :=
  2 • ordK (x.coeff s) + maskVec s

private lemma par_dblVal (x : TwistedCl) (s : Mask) :
    par (dblVal x s) = fun i => if s i then (1 : ZMod 2) else 0 := by
  rw [dblVal, par_add, par_two_smul, zero_add]
  ext i
  simp only [par, maskVec, ofLex_toLex]
  cases s i <;> simp

private lemma dblVal_inj (x : TwistedCl) {s₁ s₂ : Mask} (h : dblVal x s₁ = dblVal x s₂) :
    s₁ = s₂ := by
  have hp := congrArg par h
  rw [par_dblVal, par_dblVal] at hp
  funext i
  have hi := congrFun hp i
  cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2] at hi ⊢

private lemma hahn_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → H) (g : Γ) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma tw_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TwistedCl) (r : Mask) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tw_add_coeff, ih]

private lemma twistedCl_mul_ne_zero {x y : TwistedCl} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  classical
  let sx := Finset.univ.filter (fun s : Mask => x.coeff s ≠ 0)
  let sy := Finset.univ.filter (fun t : Mask => y.coeff t ≠ 0)
  have hsx : sx.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx; apply TwistedCl.ext; funext s
    by_contra hc
    have hc' : x.coeff s ≠ 0 := hc
    have : s ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
    rw [h] at this; exact Finset.notMem_empty s this
  have hsy : sy.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hy; apply TwistedCl.ext; funext t
    by_contra hc
    have hc' : y.coeff t ≠ 0 := hc
    have : t ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
    rw [h] at this; exact Finset.notMem_empty t this
  obtain ⟨s₀, hs₀, hminx⟩ := Finset.exists_min_image sx (dblVal x) hsx
  obtain ⟨t₀, ht₀, hminy⟩ := Finset.exists_min_image sy (dblVal y) hsy
  have hxs₀ : x.coeff s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hyt₀ : y.coeff t₀ ≠ 0 := (Finset.mem_filter.mp ht₀).2
  let r₀ : Mask := maskXor s₀ t₀
  have hterm_val : ∀ s : Mask,
      x.coeff s ≠ 0 → y.coeff (maskXor s r₀) ≠ 0 →
      2 • ordK (twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) + maskVec r₀ =
        dblVal x s + dblVal y (maskXor s r₀) := by
    intro s hxs hys
    have hmul_ne : twCoeff s (maskXor s r₀) * x.coeff s ≠ 0 :=
      mul_ne_zero (twCoeff_ne_zero _ _) hxs
    rw [ordK_mul hmul_ne hys, ordK_mul (twCoeff_ne_zero _ _) hxs]
    have hxor_eq : maskXor s (maskXor s r₀) = r₀ := by
      rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
    calc 2 • (ordK (twCoeff s (maskXor s r₀)) + ordK (x.coeff s) + ordK (y.coeff (maskXor s r₀))) +
            maskVec r₀
        = (2 • ordK (twCoeff s (maskXor s r₀)) + maskVec (maskXor s (maskXor s r₀))) +
            2 • ordK (x.coeff s) + 2 • ordK (y.coeff (maskXor s r₀)) := by
          rw [hxor_eq, nsmul_add, nsmul_add]; abel
      _ = (maskVec s + maskVec (maskXor s r₀)) +
            2 • ordK (x.coeff s) + 2 • ordK (y.coeff (maskXor s r₀)) := by
          rw [doubled_valuation_add]
      _ = dblVal x s + dblVal y (maskXor s r₀) := by
          simp only [dblVal]; abel
  have hr₀_s₀ : maskXor s₀ r₀ = t₀ := by
    simp only [r₀, ← maskXor_assoc, maskXor_self, maskXor_zero_left]
  have hterm_s₀_ne : twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (twCoeff_ne_zero _ _) hxs₀) (by rw [hr₀_s₀]; exact hyt₀)
  have hstrict : ∀ s : Mask, s ≠ s₀ →
      let term := twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)
      term ≠ 0 →
      ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) < ordK term := by
    intro s hne term hterm
    have hxs : x.coeff s ≠ 0 := fun h0 => hterm (by simp [term, h0])
    have hys : y.coeff (maskXor s r₀) ≠ 0 := fun h0 => hterm (by simp [term, h0])
    have hs_mem : s ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩
    have ht_mem : maskXor s r₀ ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys⟩
    have hlt_x : dblVal x s₀ < dblVal x s :=
      lt_of_le_of_ne (hminx s hs_mem) (fun h => hne (dblVal_inj x h).symm)
    have hle_y : dblVal y (maskXor s₀ r₀) ≤ dblVal y (maskXor s r₀) := by
      rw [hr₀_s₀]; exact hminy _ ht_mem
    have hlt_sum : dblVal x s₀ + dblVal y (maskXor s₀ r₀) < dblVal x s + dblVal y (maskXor s r₀) :=
      add_lt_add_of_lt_of_le hlt_x hle_y
    rw [← hterm_val s₀ hxs₀ (by rw [hr₀_s₀]; exact hyt₀), ← hterm_val s hxs hys] at hlt_sum
    have h2lt : 2 • ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) <
        2 • ordK term := lt_of_add_lt_add_right hlt_sum
    by_contra hnot
    have hge : ordK term ≤ ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) :=
      le_of_not_gt hnot
    have h2ge : 2 • ordK term ≤ 2 • ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) :=
      nsmul_le_nsmul_right hge 2
    exact not_lt_of_ge h2ge h2lt
  intro hxy0
  have hcoeff0 : (K.toH ((x * y).coeff r₀)).coeff
      (ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀))) = 0 := by
    rw [hxy0, tw_zero_coeff, map_zero]; simp
  rw [tw_mul_coeff] at hcoeff0
  have hsum_coe : K.toH (∑ s : Mask, twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) =
      ∑ s : Mask, K.toH (twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) :=
    map_sum K.toH _ _
  rw [hsum_coe, hahn_coeff_sum, Finset.sum_eq_single s₀] at hcoeff0
  · dsimp only [ordK] at hcoeff0
    rw [← HahnSeries.leadingCoeff_eq] at hcoeff0
    exact (HahnSeries.leadingCoeff_ne_zero.mpr (K.toH_ne_zero hterm_s₀_ne)) hcoeff0
  · intro s _ hne
    by_cases hterm : twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀) = 0
    · simp [hterm]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (hstrict s hne hterm)
  · intro h; exact absurd (Finset.mem_univ _) h

/- ### Section 7: Even Subalgebra `EvenCl`, Lift from `CliffordAlgebra.even`, and Part 4 -/

private noncomputable def EvenCl : Subalgebra K TwistedCl where
  carrier := {x : TwistedCl | ∀ s : Mask, maskParity s = 1 → x.coeff s = 0}
  mul_mem' := by
    intro x y hx hy r hr
    rw [tw_mul_coeff]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hpar : maskParity s + maskParity (maskXor s r) = 1 := by
      rw [← maskParity_xor, ← maskXor_assoc, maskXor_self, maskXor_zero_left, hr]
    by_cases hs : maskParity s = 1
    · simp [hx s hs]
    · have hs0 : maskParity s = 0 := (zmod2_eq_zero_or_one (maskParity s)).resolve_right hs
      rw [hs0, zero_add] at hpar
      simp [hy _ hpar]
  one_mem' := by
    intro s hs
    have hne : s ≠ maskZero := by
      intro h; rw [h, maskParity_zero] at hs; exact zero_ne_one hs
    simp [tw_one_coeff, hne]
  add_mem' := fun hx hy s hs => by simp [tw_add_coeff, hx s hs, hy s hs]
  zero_mem' := fun s _ => rfl
  algebraMap_mem' := fun c s hs => by
    have hne : s ≠ maskZero := by
      intro h; rw [h, maskParity_zero] at hs; exact zero_ne_one hs
    show (c • (1 : TwistedCl)).coeff s = 0
    simp [tw_smul_coeff, tw_one_coeff, hne]

private abbrev EvenMask := {s : Mask // maskParity s = 0}

private lemma card_EvenMask : Fintype.card EvenMask = 256 := by
  let eEven : EvenMask ≃ (Fin 8 → Bool) :=
    { toFun := fun s i => s.1 i.castSucc
      invFun := fun f =>
        ⟨fun i => if h : i.1 < 8 then f ⟨i.1, h⟩
          else decide ((∑ j : Fin 8, if f j then (1 : ZMod 2) else 0) = 1), by
          rw [maskParity, Fin.sum_univ_castSucc]
          have h1 : (∑ j : Fin 8, if (if h : (j.castSucc : Fin 9).1 < 8 then f ⟨(j.castSucc : Fin 9).1, h⟩
              else decide ((∑ m : Fin 8, if f m then (1 : ZMod 2) else 0) = 1)) = true
              then (1 : ZMod 2) else 0) = ∑ j : Fin 8, if f j then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Fin.is_lt]
          rw [h1]
          have hlast : ¬ ((Fin.last 8 : Fin 9).1 < 8) := by simp
          simp only [dif_neg hlast]
          rcases zmod2_eq_zero_or_one (∑ j : Fin 8, if f j then (1 : ZMod 2) else 0) with hS | hS
          · rw [hS]; decide
          · rw [hS]; decide⟩
      left_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i.1 < 8
        · simp [h]
        · have hi8 : i = Fin.last 8 := Fin.ext (by simp [Fin.last]; omega)
          subst hi8
          simp only [dif_neg h]
          have hpar := hs
          rw [maskParity, Fin.sum_univ_castSucc] at hpar
          cases hs8 : s (Fin.last 8)
          · simp only [hs8, Bool.false_eq_true, ↓reduceIte, add_zero] at hpar
            simp [hpar]
          · simp only [hs8, ↓reduceIte] at hpar
            have hS1 : (∑ j : Fin 8, if s j.castSucc then (1 : ZMod 2) else 0) = 1 := by
              rcases zmod2_eq_zero_or_one (∑ j : Fin 8, if s j.castSucc then (1 : ZMod 2) else 0) with h0 | h1
              · rw [h0, zero_add] at hpar; exact absurd hpar one_ne_zero
              · exact h1
            simp [hS1]
      right_inv := fun f => funext fun j => by simp [Fin.is_lt] }
  rw [Fintype.card_congr eEven, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

private noncomputable def evenClEquiv : EvenCl ≃ₗ[K] (EvenMask → K) where
  toFun x s := x.1.coeff s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨⟨fun s => if h : maskParity s = 0 then f ⟨s, h⟩ else 0⟩, by
      intro s hs
      have hne : maskParity s ≠ 0 := by rw [hs]; exact one_ne_zero
      simp [hne]⟩
  left_inv x := by
    apply Subtype.ext; apply TwistedCl.ext; funext s
    by_cases h : maskParity s = 0
    · simp [h]
    · have h1 : maskParity s = 1 := (zmod2_eq_zero_or_one (maskParity s)).resolve_left h
      simp [h, x.2 s h1]
  right_inv f := by
    funext ⟨s, hs⟩; simp [hs]

private lemma finrank_EvenCl : Module.finrank K EvenCl = 256 := by
  rw [evenClEquiv.finrank_eq, Module.finrank_pi, card_EvenMask]

private noncomputable def twIota : (Fin 9 → K) →ₗ[K] TwistedCl where
  toFun v := ∑ i : Fin 9, v i • twBasis (maskSingle i)
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma twIota_mul_self (v : Fin 9 → K) :
    twIota v * twIota v = algebraMap K TwistedCl (QuadraticMap.weightedSumSquares K aK v) := by
  have hQ : QuadraticMap.weightedSumSquares K aK v = ∑ i : Fin 9, aK i * v i ^ 2 := by
    simp [QuadraticMap.weightedSumSquares_apply, sq, mul_comm]
  rw [hQ]
  simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let F : Fin 9 → Fin 9 → TwistedCl := fun i j =>
    (v i * v j * twCoeff (maskSingle i) (maskSingle j)) •
      twBasis (maskXor (maskSingle i) (maskSingle j))
  have hterm : ∀ i j : Fin 9,
      (v i • twBasis (maskSingle i)) * (v j • twBasis (maskSingle j)) = F i j := by
    intro i j
    simp only [F]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, twBasis_mul, smul_smul, smul_smul, mul_assoc]
  simp_rw [hterm]
  have h2ne : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  let S : TwistedCl := ∑ i : Fin 9, ∑ j : Fin 9, F i j
  let R : TwistedCl := algebraMap K TwistedCl (∑ i : Fin 9, aK i * v i ^ 2)
  change S = R
  have h2S : (2 : K) • S = (2 : K) • R := by
    have hadd : (2 : K) • S = S + S := by rw [two_smul]
    rw [hadd]
    have hswap : S = ∑ i : Fin 9, ∑ j : Fin 9, F j i := Finset.sum_comm
    calc S + S
        = (∑ i : Fin 9, ∑ j : Fin 9, F i j) + (∑ i : Fin 9, ∑ j : Fin 9, F j i) := by
          conv_rhs => rw [← hswap]
      _ = ∑ i : Fin 9, ∑ j : Fin 9, (F i j + F j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin 9, (2 : K) • ((aK i * v i ^ 2) • (1 : TwistedCl)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [F, twCoeff_single_self, maskXor_self, twBasis_zero, ← add_smul, smul_smul]
            congr 1; ring
          · intro j _ hji
            simp only [F]
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [twCoeff_single_gt hlt, twCoeff_single_lt hlt,
                maskXor_comm (maskSingle j) (maskSingle i), ← add_smul]
              have h0 : v i * v j * -1 + v j * v i * 1 = 0 := by ring
              rw [h0, zero_smul]
            · rw [twCoeff_single_lt hgt, twCoeff_single_gt hgt,
                maskXor_comm (maskSingle j) (maskSingle i), ← add_smul]
              have h0 : v i * v j * 1 + v j * v i * -1 = 0 := by ring
              rw [h0, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (2 : K) • R := by
          rw [← Finset.smul_sum]
          congr 1
          simp only [R, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.algebraMap_eq_smul_one]
  calc S = (2 : K)⁻¹ • ((2 : K) • S) := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    _ = (2 : K)⁻¹ • ((2 : K) • R) := by rw [h2S]
    _ = R := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]

private lemma twIota_mul_mem_EvenCl (v w : Fin 9 → K) : twIota v * twIota w ∈ EvenCl := by
  intro r hr
  simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [tw_sum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [tw_sum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, twBasis_mul, smul_smul, smul_smul,
    tw_smul_coeff]
  have hne : r ≠ maskXor (maskSingle i) (maskSingle j) := by
    intro h
    rw [h, maskParity_xor, maskParity_single, maskParity_single] at hr
    exact absurd hr (by decide)
  simp [twBasis, hne]

private noncomputable def evenHomTw :
    CliffordAlgebra.EvenHom (QuadraticMap.weightedSumSquares K aK) EvenCl where
  bilin := LinearMap.mk₂ K (fun v w => ⟨twIota v * twIota w, twIota_mul_mem_EvenCl v w⟩)
    (fun v₁ v₂ w => Subtype.ext (by simp [map_add, add_mul]))
    (fun c v w => Subtype.ext (by simp [map_smul, Algebra.smul_mul_assoc]))
    (fun v w₁ w₂ => Subtype.ext (by simp [map_add, mul_add]))
    (fun c v w => Subtype.ext (by simp [map_smul, Algebra.mul_smul_comm]))
  contract v := Subtype.ext (twIota_mul_self v)
  contract_mid u v w := Subtype.ext (by
    change twIota u * twIota v * (twIota v * twIota w) =
      QuadraticMap.weightedSumSquares K aK v • (twIota u * twIota w)
    calc twIota u * twIota v * (twIota v * twIota w)
        = twIota u * (twIota v * twIota v) * twIota w := by simp only [mul_assoc]
      _ = twIota u * algebraMap K TwistedCl (QuadraticMap.weightedSumSquares K aK v) * twIota w := by
          rw [twIota_mul_self]
      _ = algebraMap K TwistedCl (QuadraticMap.weightedSumSquares K aK v) * (twIota u * twIota w) := by
          rw [← Algebra.commutes, mul_assoc]
      _ = QuadraticMap.weightedSumSquares K aK v • (twIota u * twIota w) := by
          rw [Algebra.smul_def])

private noncomputable def phiEven :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K aK) →ₐ[K] EvenCl :=
  CliffordAlgebra.even.lift _ evenHomTw

private lemma phiEven_pair (i j : Fin 9) (hij : i < j) :
    (phiEven ((CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares K aK)).bilin
      (Pi.single i 1) (Pi.single j 1)) : TwistedCl) =
      twBasis (maskXor (maskSingle i) (maskSingle j)) := by
  have h1 : phiEven ((CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares K aK)).bilin
      (Pi.single i 1) (Pi.single j 1)) =
      evenHomTw.bilin (Pi.single i 1) (Pi.single j 1) :=
    CliffordAlgebra.even.lift_ι _ evenHomTw (Pi.single i 1) (Pi.single j 1)
  rw [h1]
  change twIota (Pi.single i 1) * twIota (Pi.single j 1) = _
  have hi : twIota (Pi.single i 1) = twBasis (maskSingle i) := by
    simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hj : twIota (Pi.single j 1) = twBasis (maskSingle j) := by
    simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hi, hj, twBasis_mul, twCoeff_single_lt hij, one_smul]

private lemma twCoeff_ordered_pair (s : Mask) {i j : Fin 9} (hij : i < j)
    (hs : ∀ m : Fin 9, s m = true → j < m) :
    twCoeff (maskXor (maskSingle i) (maskSingle j)) s = 1 := by
  have hs_ne : s i = false ∧ s j = false := by
    constructor
    · cases h : s i
      · rfl
      · exfalso; exact lt_asymm hij (hs i h)
    · cases h : s j
      · rfl
      · exfalso; exact lt_irrefl j (hs j h)
  have hsign : signFactor (maskXor (maskSingle i) (maskSingle j)) s = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    split_ifs with h
    · exfalso
      obtain ⟨hlt, h1, h2⟩ := h
      have hgt : j < p.2 := hs p.2 h2
      have hp1 : p.1 = i ∨ p.1 = j := by
        simp only [maskXor, maskSingle] at h1
        by_cases hi : p.1 = i
        · exact Or.inl hi
        · by_cases hj : p.1 = j
          · exact Or.inr hj
          · simp [hi, hj] at h1
      rcases hp1 with rfl | rfl
      · exact lt_asymm (lt_trans hij hgt) hlt
      · exact lt_asymm hgt hlt
    · rfl
  have hdiag : diagFactor (maskXor (maskSingle i) (maskSingle j)) s = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2⟩ := h
      have hgt : j < m := hs m h2
      simp only [maskXor, maskSingle] at h1
      have hne1 : m ≠ i := (lt_trans hij hgt).ne'
      have hne2 : m ≠ j := hgt.ne'
      simp [hne1, hne2] at h1
    · rfl
  rw [twCoeff, hsign, hdiag, one_mul]

private lemma twBasis_mem_range_phiEven_aux :
    ∀ l : List (Fin 9), l.Pairwise (· < ·) → Even l.length →
      ∃ x : CliffordAlgebra.even (QuadraticMap.weightedSumSquares K aK),
        (phiEven x : TwistedCl) = twBasis (fun i => decide (i ∈ l))
  | [], _, _ => ⟨1, by rw [map_one]; rfl⟩
  | [_], _, hev => by simp at hev
  | i :: j :: rest, hpair, hev => by
    have hij : i < j := (List.pairwise_cons.mp hpair).1 j (List.mem_cons_self ..)
    have hrest_gt : ∀ m ∈ rest, j < m := fun m hm =>
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 m hm
    have hrest_pair : rest.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
    have hrest_ev : Even rest.length := by
      simp only [List.length_cons] at hev
      obtain ⟨k, hk⟩ := hev
      exact ⟨k - 1, by omega⟩
    obtain ⟨xrest, hxrest⟩ := twBasis_mem_range_phiEven_aux rest hrest_pair hrest_ev
    let xpair := (CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares K aK)).bilin
      (Pi.single i 1) (Pi.single j 1)
    refine ⟨xpair * xrest, ?_⟩
    rw [map_mul]
    change (phiEven xpair : TwistedCl) * (phiEven xrest : TwistedCl) = _
    rw [phiEven_pair i j hij, hxrest, twBasis_mul]
    have hcoeff : twCoeff (maskXor (maskSingle i) (maskSingle j))
        (fun m => decide (m ∈ rest)) = 1 :=
      twCoeff_ordered_pair _ hij (fun m hm => hrest_gt m (of_decide_eq_true hm))
    rw [hcoeff, one_smul]
    congr 1
    funext m
    simp only [maskXor, maskSingle, List.mem_cons]
    have hij_ne : i ≠ j := hij.ne
    have hi_not : i ∉ rest := fun h => lt_asymm hij (hrest_gt i h)
    have hj_not : j ∉ rest := fun h => lt_irrefl j (hrest_gt j h)
    by_cases hmi : m = i
    · simp [hmi, hij_ne, hi_not]
    · by_cases hmj : m = j
      · simp [hmj, hij_ne.symm, hj_not]
      · simp [hmi, hmj]

private lemma twBasis_mem_range_phiEven (s : Mask) (hs : maskParity s = 0) :
    ∃ x : CliffordAlgebra.even (QuadraticMap.weightedSumSquares K aK),
      (phiEven x : TwistedCl) = twBasis s := by
  let L : List (Fin 9) := (List.finRange 9).filter (fun i => s i)
  have hsorted : L.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange 9).filter _
  have hmemL : ∀ i : Fin 9, i ∈ L ↔ s i = true := by
    intro i; simp [L]
  have hcard : L.length = (Finset.univ.filter (fun i : Fin 9 => s i = true)).card := by
    have hnodup : L.Nodup := (List.nodup_finRange 9).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i; simp [L]
  have heven : Even L.length := by
    have hpar : maskParity s = ((Finset.univ.filter (fun i : Fin 9 => s i = true)).card : ZMod 2) := by
      simp [maskParity]
    rw [hs] at hpar
    have hdvd : (2 : ℕ) ∣ (Finset.univ.filter (fun i : Fin 9 => s i = true)).card := by
      exact (ZMod.natCast_eq_zero_iff _ 2).mp hpar.symm
    rw [hcard]
    exact even_iff_two_dvd.mpr hdvd
  obtain ⟨x, hx⟩ := twBasis_mem_range_phiEven_aux L hsorted heven
  refine ⟨x, ?_⟩
  rw [hx]
  congr 1; funext i
  by_cases hsi : s i = true
  · simp [hsi, hmemL]
  · have hsf : s i = false := Bool.eq_false_iff.mpr hsi
    simp [hsf, hmemL]

private lemma phiEven_surjective : Function.Surjective phiEven := by
  intro y
  have hy : (y : TwistedCl) = ∑ s : EvenMask, (y.1.coeff s.1) • twBasis s.1 := by
    apply TwistedCl.ext; funext r
    rw [tw_sum_coeff]
    by_cases hr : maskParity r = 0
    · rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp [tw_smul_coeff, twBasis]
      · intro s _ hsr
        have hne : r ≠ s.1 := fun h => hsr (Subtype.ext h.symm)
        simp [tw_smul_coeff, twBasis, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hr1 : maskParity r = 1 := (zmod2_eq_zero_or_one (maskParity r)).resolve_left hr
      rw [y.2 r hr1]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : r ≠ s.1 := fun h => hr (h ▸ s.2)
      simp [tw_smul_coeff, twBasis, hne]
  have hgen : ∀ s : EvenMask, ∃ x : CliffordAlgebra.even (QuadraticMap.weightedSumSquares K aK),
      (phiEven x : TwistedCl) = twBasis s.1 := fun s => twBasis_mem_range_phiEven s.1 s.2
  choose xs hxs using hgen
  refine ⟨∑ s : EvenMask, (y.1.coeff s.1) • xs s, ?_⟩
  apply Subtype.ext
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  simp_rw [map_smul]
  have hcoe_smul : ∀ s : EvenMask, ((y.1.coeff s.1 • phiEven (xs s) : EvenCl) : TwistedCl) =
      y.1.coeff s.1 • (phiEven (xs s) : TwistedCl) := fun _ => rfl
  simp_rw [hcoe_smul, hxs]
  exact hy.symm

private lemma clifford_not_iso_matrix_quat (p q : K) (_hp : p ≠ 0) (_hq : q ≠ 0) :
    IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K aK) ≃ₐ[K]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)) := by
  refine ⟨fun e => ?_⟩
  let Ψ : Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q) →ₐ[K] EvenCl :=
    phiEven.comp e.symm.toAlgHom
  have hΨ_surj : Function.Surjective Ψ.toLinearMap :=
    phiEven_surjective.comp e.symm.surjective
  have : FiniteDimensional K EvenCl := evenClEquiv.symm.finiteDimensional
  have hdim_mat : Module.finrank K (Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)) = 256 := by
    rw [Module.finrank_matrix, QuaternionAlgebra.finrank_eq_four]
    norm_num
  have hΨ_inj : Function.Injective Ψ := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim_mat.trans finrank_EvenCl.symm)).mpr hΨ_surj
  let E0 : Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q) := Matrix.single 0 0 1
  let E1 : Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q) := Matrix.single 1 1 1
  have hE0 : E0 ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [E0] at h00
  have hE1 : E1 ≠ 0 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [E1] at h11
  have hE01 : E0 * E1 = 0 := by
    apply Matrix.ext; intro i j
    simp only [E0, E1, Matrix.mul_apply, Matrix.single, Matrix.zero_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : (0 : Fin 8) = k
    · have hk1 : (1 : Fin 8) ≠ k := by rw [← hk0]; decide
      simp [hk1]
    · simp [hk0]
  have hΨ0 : (Ψ E0 : TwistedCl) ≠ 0 := by
    intro h
    exact hE0 (hΨ_inj (by rw [map_zero]; exact Subtype.ext h))
  have hΨ1 : (Ψ E1 : TwistedCl) ≠ 0 := by
    intro h
    exact hE1 (hΨ_inj (by rw [map_zero]; exact Subtype.ext h))
  have hmul0 : (Ψ E0 : TwistedCl) * (Ψ E1 : TwistedCl) = 0 := by
    have h := congrArg (fun z : EvenCl => (z : TwistedCl)) (congrArg Ψ hE01)
    simpa [map_mul, map_zero] using h
  exact twistedCl_mul_ne_zero hΨ0 hΨ1 hmul0

private theorem main_H1 :
    IzhboldinTower.H1 :=
  ⟨K, inferInstance, inferInstance, inferInstance, aK,
    aK_ne_zero, aK_anisotropic, not_pfister4_neighbor, clifford_not_iso_matrix_quat⟩

end KaplanskyNineH1Proof

theorem IzhboldinTower.initialEssentialForm : IzhboldinTower.H1 :=
  KaplanskyNineH1Proof.main_H1


/-!
# Polynomial tests for preservation of an essential nine-form

For the affine quadric of an anisotropic ten-form, the first test is over the
polynomial ring in eight variables over the original field. Splitting each
coordinate into its real and imaginary parts and multiplying by a common
denominator gives two polynomial identities. The second test expresses a
putative Pfister representation using a matrix and its Gram entries.
Clifford-index preservation is the third geometric input.

The explicit function-field construction below is adapted from the reduction
by @moltobenegesserit in PR 111384. The formulation of the single-extension
step is the one in the merged R1 reduction.
-/

-- Credit: @Katsurado
namespace IzhboldinQuadric

/-- Polynomial obstruction for the real and imaginary parts. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let p : R := MvPolynomial.C (b 9) +
        ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
      ∀ U V : Fin 9 → R,
        MvPolynomial.C (b 8) * (∑ i, MvPolynomial.C (a i) * (U i)^2) =
          p * (∑ i, MvPolynomial.C (a i) * (V i)^2) →
        (∑ i, MvPolynomial.C (a i) * U i * V i) = 0 → U = 0 ∧ V = 0

/-- No scaled diagonal Gram matrix of the indicated Pfister weights. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
        ∀ M : (Fin 4 → Bool) → Fin 9 → Q,
          ¬ ∀ j k : Fin 9, (∑ s : Fin 4 → Bool,
            (∏ l : Fin 4, if s l then u l else 1) * M s j * M s k) =
              if j=k then c * algebraMap K Q (a j) else 0

/-- Clifford-index preservation (Izhboldin 2001, Proposition 0.4 / Merkurjev index reduction): the
even Clifford algebra of an essential 9-form retains index at least 4 over the affine quadric
function field of any anisotropic 10-form. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ p q : Q, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q (fun i => algebraMap K Q (a i))) ≃ₐ[Q]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra Q p 0 q))

/-- The two coordinates of the extended diagonal form. -/
theorem split_form {F ι : Type*} [Field F] [Fintype ι] [NeZero (2 : F)]
    (a : ι → F) (δ : F) (x : ι → QuadraticAlgebra F δ 0) :
    (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * (x i)^2) = 0 ↔
    (∑ i, a i * (x i).re^2) + δ*(∑ i, a i * (x i).im^2) = 0 ∧
    (∑ i, a i * (x i).re * (x i).im) = 0 := by
  let Q := QuadraticAlgebra F δ 0
  let r : Q →+ F := ⟨⟨fun z => z.re,rfl⟩,fun _ _ => rfl⟩
  let s : Q →+ F := ⟨⟨fun z => z.im,rfl⟩,fun _ _ => rfl⟩
  let z : Q := ∑ i, algebraMap F Q (a i) * (x i)^2
  have hr : z.re = (∑ i,a i*(x i).re^2)+δ*(∑ i,a i*(x i).im^2) := by
    change r (∑ i, _) = _
    rw [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F Q (a i) * (x i)^2).re = _
    simp [Q,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    <;> ring
  have hs : z.im = 2*∑ i,a i*(x i).re*(x i).im := by
    change s (∑ i, _) = _
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F Q (a i) * (x i)^2).im = _
    simp [Q,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    <;> ring
  change z = 0 ↔ _
  constructor
  · intro h
    rw [h,QuadraticAlgebra.re_zero] at hr
    rw [h,QuadraticAlgebra.im_zero] at hs
    exact ⟨hr.symm,(mul_eq_zero.mp hs.symm).resolve_left (NeZero.ne _)⟩
  · rintro ⟨h,k⟩
    apply QuadraticAlgebra.ext
    · simpa only [QuadraticAlgebra.re_zero] using hr.trans h
    · simpa only [k,mul_zero,QuadraticAlgebra.im_zero] using hs

/-- Simultaneously clear all real and imaginary coordinate denominators. -/
theorem clear_pair {R F ι : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Fintype ι] (a : ι → R) (c p : R)
    (test : ∀ U V : ι → R,
      c*(∑ i,a i*(U i)^2) = p*(∑ i,a i*(V i)^2) →
      (∑ i,a i*U i*V i) = 0 → U = 0 ∧ V = 0)
    (u v : ι → F)
    (eq : algebraMap R F c * (∑ i,algebraMap R F (a i)*(u i)^2) =
      algebraMap R F p * (∑ i,algebraMap R F (a i)*(v i)^2))
    (ortho : (∑ i,algebraMap R F (a i)*u i*v i) = 0) : u = 0 ∧ v = 0 := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (Sum.elim u v)
  choose z hz using hd
  let D := algebraMap R F (d : R)
  have D_ne : D ≠ 0 := fun e => nonZeroDivisors.coe_ne_zero d
    ((IsFractionRing.injective R F) (e.trans (map_zero _).symm))
  let U := fun i => z (Sum.inl i)
  let V := fun i => z (Sum.inr i)
  have hu (i : ι) : algebraMap R F (U i) = D*u i := by
    simpa only [U,D,Algebra.smul_def,Sum.elim_inl] using hz (Sum.inl i)
  have hv (i : ι) : algebraMap R F (V i) = D*v i := by
    simpa only [V,D,Algebra.smul_def,Sum.elim_inr] using hz (Sum.inr i)
  have scale (t : ι → F) : (∑ i,algebraMap R F (a i)*(D*t i)^2) =
      D^2*(∑ i,algebraMap R F (a i)*(t i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hU,hV⟩ := test U V (by
    apply IsFractionRing.injective R F
    simp only [map_mul,map_sum,map_pow,hu,hv,scale]
    linear_combination D^2*eq) (by
    apply IsFractionRing.injective R F
    simp only [map_sum,map_mul,map_zero,hu,hv]
    calc
      _ = D^2*(∑ i,algebraMap R F (a i)*u i*v i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ortho,mul_zero])
  constructor
  · funext i
    exact (mul_eq_zero.mp (by simpa [hU] using (hu i).symm)).resolve_left D_ne
  · funext i
    exact (mul_eq_zero.mp (by simpa [hV] using (hv i).symm)).resolve_left D_ne

theorem weighted_expand {F α : Type*} [Field F] [Fintype α] (b x y : α → F) :
      (∑ i,b i*(x i+y i)^2) =
      (∑ i,b i*(x i)^2)+(∑ i,b i*(y i)^2)+2*∑ i,b i*x i*y i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Polarization recovers each matrix entry from the claimed form identity. -/
theorem gram_entries {F ι σ : Type*} [Field F] [NeZero (2 : F)]
    [Fintype ι] [DecidableEq ι] [Fintype σ] (a : ι → F) (w : σ → F)
    (c : F) (T : (ι → F) →ₗ[F] (σ → F))
    (h : ∀ x, (∑ s,w s*(T x s)^2) = c*∑ i,a i*(x i)^2)
    (j k : ι) :
    (∑ s,w s*T (Pi.single j 1) s*T (Pi.single k 1) s) = if j=k then c*a j else 0 := by
  have polar (x y : ι → F) : (∑ s,w s*T x s*T y s) = c*∑ i,a i*x i*y i := by
    have g := h (x+y)
    simp only [map_add,Pi.add_apply] at g
    rw [weighted_expand w (T x) (T y),weighted_expand a x y] at g
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2 : F)*((∑ s,w s*T x s*T y s) -
        c*∑ i,a i*x i*y i) = 0 by linear_combination g - h x - h y)).resolve_left (NeZero.ne _)
  rw [polar]
  classical
  by_cases ej : j=k
  · subst k
    simp [Pi.single_apply,mul_ite,ite_mul]
  · simp [Pi.single_apply,mul_ite,ite_mul,ej,Ne.symm ej]
/-- Conversely the entries of the Gram matrix determine the value on every
vector. This direction does not require division by two. -/
theorem form_of_gram {F ι σ : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (a : ι → F) (w : σ → F) (c : F) (M : σ → ι → F)
    (h : ∀ j k, (∑ s,w s*M s j*M s k) = if j=k then c*a j else 0)
    (x : ι → F) :
    (∑ s,w s*(∑ j,M s j*x j)^2) = c*∑ j,a j*(x j)^2 := by
  classical
  calc
    _ = ∑ s, ∑ j, ∑ k, w s*M s j*M s k*(x j*x k) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ k, (∑ s,w s*M s j*M s k)*(x j*x k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The signed Gram determinant detects an isotropic vector after adjoining
a square root. The vectors in the determinant belong to the original field. -/
theorem determinant_test {F ι : Type*} [Field F] [NeZero (2 : F)] [Fintype ι]
    (a : ι → F) (δ : F) (hδ : δ ≠ 0)
    (aniso : ∀ x : ι → F, (∑ i,a i*(x i)^2) = 0 → x = 0) :
    (∃ x : ι → QuadraticAlgebra F δ 0, x ≠ 0 ∧
      (∑ i,algebraMap F (QuadraticAlgebra F δ 0) (a i)*(x i)^2) = 0) ↔
    ∃ u v : ι → F, ∃ w : F, w ≠ 0 ∧
      (∑ i,a i*u i*v i)^2 - (∑ i,a i*(u i)^2)*(∑ i,a i*(v i)^2) = δ*w^2 := by
  let q (x : ι → F) := ∑ i,a i*(x i)^2
  let B (x y : ι → F) := ∑ i,a i*x i*y i
  constructor
  · rintro ⟨x,nx,hx⟩
    let u := fun i => (x i).re
    let v := fun i => (x i).im
    obtain ⟨hr,hi⟩ := (split_form a δ x).mp hx
    change q u+δ*q v = 0 at hr
    change B u v = 0 at hi
    have hv : q v ≠ 0 := by
      intro h
      have vz := aniso v h
      have uz := aniso u (show q u = 0 by linear_combination hr - δ*h)
      apply nx
      funext i
      exact QuadraticAlgebra.ext (congrFun uz i) (congrFun vz i)
    refine ⟨u,v,q v,hv,?_⟩
    change (B u v)^2-q u*q v = δ*(q v)^2
    rw [hi]
    linear_combination -(q v)*hr
  · rintro ⟨u,v,w,hw,h⟩
    change (B u v)^2-q u*q v = δ*w^2 at h
    have nv : v ≠ 0 := by
      rintro rfl
      simpa [B,q,hδ,hw] using h
    let U := fun i => q v*u i-B u v*v i
    let V := fun i => w*v i
    let x : ι → QuadraticAlgebra F δ 0 := fun i => ⟨U i,V i⟩
    refine ⟨x,?_,(split_form a δ x).mpr ?_⟩
    · intro hx
      apply nv
      funext i
      have e := congrArg QuadraticAlgebra.im (congrFun hx i)
      change w*v i = 0 at e
      exact (mul_eq_zero.mp e).resolve_left hw
    change q U+δ*q V = 0 ∧ B U V = 0
    have qU : q U = (q v)^2*q u - 2*(q v)*(B u v)*(B u v)+(B u v)^2*q v := by
      change (∑ i,a i*(q v*u i-B u v*v i)^2) = _
      change _ = (q v)^2*(∑ i,a i*(u i)^2) -
        (2*(q v)*(B u v))*(∑ i,a i*u i*v i)+(B u v)^2*(∑ i,a i*(v i)^2)
      rw [Finset.mul_sum Finset.univ (fun i => a i*(u i)^2) ((q v)^2),
        Finset.mul_sum Finset.univ (fun i => a i*u i*v i) (2*q v*B u v),
        Finset.mul_sum Finset.univ (fun i => a i*(v i)^2) ((B u v)^2),← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have qV : q V = w^2*q v := by
      change (∑ i,a i*(w*v i)^2) = w^2*(∑ i,a i*(v i)^2)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    constructor
    · rw [qU,qV]
      linear_combination -(q v)*h
    · calc
        B U V = (w*q v)*(∑ i,a i*u i*v i) - (w*B u v)*(∑ i,a i*(v i)^2) := by
          rw [Finset.mul_sum Finset.univ (fun i => a i*u i*v i) (w*q v),
            Finset.mul_sum Finset.univ (fun i => a i*(v i)^2) (w*B u v),← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [U,V]
          ring
        _ = 0 := by change (w*q v)*B u v-(w*B u v)*q v=0; ring


/-- For the nine-square form the polynomial obstruction already fails with
imaginary coordinates in a fixed two-dimensional subspace. -/
theorem nine_squares_example {R : Type*} [CommRing R] [Nontrivial R] (T : Fin 8 → R) :
    ∃ U V : Fin 9 → R, V ≠ 0 ∧ (∀ i, 2 ≤ i.val → V i = 0) ∧
      (∑ i,(U i)^2) = (1+∑ j,(T j)^2)*(∑ i,(V i)^2) ∧ (∑ i,U i*V i)=0 := by
  let t := T 0
  let U : Fin 9 → R := ![-t*T 1,T 1,T 2-t*T 3,t*T 2+T 3,T 4-t*T 5,t*T 4+T 5,
    T 6-t*T 7,t*T 6+T 7,1+t^2]
  let V : Fin 9 → R := ![1,t,0,0,0,0,0,0,0]
  refine ⟨U,V,fun h => one_ne_zero (congrFun h 0),?_,?_,?_⟩
  · intro i hi
    fin_cases i <;> norm_num [V] at *
  · simp [U,V,t,Fin.sum_univ_succ]
    <;> ring
  · simp [U,V,t,Fin.sum_univ_succ]
    <;> ring


lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

lemma countable_quadraticAlgebra (L : Type*) [CommRing L] [Countable L] (a b : L) :
    Countable (QuadraticAlgebra L a b) := by
  have hinj : Function.Injective (fun x : QuadraticAlgebra L a b => (x.re, x.im)) := by
    intro x y h
    ext
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  exact hinj.countable

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ k : Fin 8, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 7) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 7).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 7).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 7 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 9) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 7).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 7) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 9) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 9), _root_.map_mul (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 7)
          (∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 7,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 7) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

lemma quadric_isotropic_point {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ y : Fin 10 → Q, y ≠ 0 ∧ (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) = 0 := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  set δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  let y : Fin 10 → Q := fun j =>
    if h8 : j.val < 8 then
      algebraMap L Q (algebraMap R L (MvPolynomial.X ⟨j.val, h8⟩))
    else if j.val = 8 then
      QuadraticAlgebra.omega
    else
      1
  have hy8 : y 8 = QuadraticAlgebra.omega := by dsimp [y]
  have hy9 : y 9 = 1 := by dsimp [y]
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    exact one_ne_zero (hy9.symm.trans (congrFun hy0 9))
  · have hsum10 : (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) =
        (∑ k : Fin 8, algebraMap K Q (b k.castSucc.castSucc) * y k.castSucc.castSucc ^ 2) +
          algebraMap K Q (b 8) * y 8 ^ 2 + algebraMap K Q (b 9) * y 9 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsum10]
    have hyk : ∀ k : Fin 8, y k.castSucc.castSucc =
        algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := by
      intro k
      dsimp [y]
      rw [if_pos k.isLt]
    have homega_sq : (QuadraticAlgebra.omega : Q) ^ 2 = algebraMap L Q δ := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δ) (b := (0 : L)))
    have halg : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun _ => rfl
    simp only [hy8, hy9, hyk, homega_sq, one_pow, mul_one, halg]
    have hpull :
        (∑ k : Fin 8, algebraMap L Q (algebraMap K L (b k.castSucc.castSucc)) *
            algebraMap L Q (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap L Q (algebraMap K L (b 8)) * algebraMap L Q δ +
          algebraMap L Q (algebraMap K L (b 9)) =
        algebraMap L Q
          ((∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            algebraMap K L (b 8) * δ + algebraMap K L (b 9)) := by
      simp only [map_add, map_sum, map_mul, map_pow]
    rw [hpull]
    have hb8_ne : algebraMap K L (b 8) ≠ 0 :=
      fun h => hb 8 ((algebraMap K L).injective (h.trans (map_zero _).symm))
    have hinner :
        (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap K L (b 8) * δ + algebraMap K L (b 9) = 0 := by
      dsimp [δ]
      rw [map_inv₀]
      have hmul : algebraMap K L (b 8) * (- (algebraMap K L (b 8))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb8_ne]
      linear_combination
        ((algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)) * hmul
    rw [hinner, map_zero]


lemma anisotropic_ten_coeff_ne_zero {K : Type*} [Field K] (b : Fin 10 → K)
    (hb : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin 10, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e : Fin 10 → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin 10, b j * e j ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e, hj₀]
    · intro j _ hne
      simp [e, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 : e j₀ = 0 := congrFun (hb e hsum) j₀
  simp [e] at h0

theorem main : H1 → H2 → H3 → IzhboldinTower.H2 := by
  intro poly gram cliff K _ _ _ a ha_nz ha_an ha_np ha_cl b hb_nz0
  classical
  by_cases hb_an : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0
  · have hb_nz : ∀ j : Fin 10, b j ≠ 0 := anisotropic_ten_coeff_ne_zero b hb_an
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    have _ : Countable R := countable_mvPolynomial_fin 8 K
    have _ : Countable L := countable_fractionRing R
    have hCQ : Countable Q := countable_quadraticAlgebra L δ 0
    have hnsq : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨quadric_radicand_not_sq b hb_nz⟩
    let hFQ : Field Q := inferInstance
    let f : K →+* Q := algebraMap K Q
    have two_ne (A : Type) [Field A] [Algebra K A] : (2 : A) ≠ 0 := by
      intro h
      apply NeZero.ne (2 : K)
      apply (algebraMap K A).injective
      simpa only [map_ofNat,map_zero] using h
    letI : NeZero (2 : L) := ⟨two_ne L⟩
    letI : NeZero (2 : Q) := ⟨two_ne Q⟩
    have hfirst := poly K a ha_nz ha_an ha_np ha_cl b hb_an
    have hsecond := gram K a ha_nz ha_an ha_np ha_cl b hb_an
    refine ⟨Q, hFQ, hCQ, f, quadric_isotropic_point b hb_nz, ?_, ?_,
      cliff K a ha_nz ha_an ha_np ha_cl b hb_an⟩
    · intro x hx
      let p : R := MvPolynomial.C (b 9) +
        ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
      have hC (c : K) : algebraMap R L (MvPolynomial.C c) = algebraMap K L c := rfl
      have hb8 : algebraMap K L (b 8) ≠ 0 :=
        fun h => hb_nz 8 ((algebraMap K L).injective (h.trans (map_zero _).symm))
      have hd : algebraMap K L (b 8) * δ = -algebraMap R L p := by
        simp only [δ,p,map_add,map_sum,map_mul,map_pow,hC,map_inv₀]
        rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hb8,neg_one_mul]
      obtain ⟨hr,hi⟩ := (split_form (fun i => algebraMap K L (a i)) δ x).mp hx
      obtain ⟨hU,hV⟩ := clear_pair (R := R) (F := L) (fun i => (MvPolynomial.C (a i) : R))
        (MvPolynomial.C (b 8)) p hfirst (fun i => (x i).re) (fun i => (x i).im) (by
          change algebraMap K L (b 8)*(∑ i,algebraMap K L (a i)*(x i).re^2) =
            algebraMap R L p*(∑ i,algebraMap K L (a i)*(x i).im^2)
          linear_combination (algebraMap K L (b 8))*hr -
            (∑ i,algebraMap K L (a i)*(x i).im^2)*hd) hi
      funext i
      exact QuadraticAlgebra.ext (congrFun hU i) (congrFun hV i)
    · intro c hc u hu T hT
      apply hsecond c hc u hu (fun s j => T (Pi.single j 1) s)
      exact gram_entries (fun i => f (a i)) (fun s : Fin 4 → Bool =>
        ∏ l : Fin 4, if s l then u l else 1) c T hT
  · push Not at hb_an
    obtain ⟨y, hy_eq, hy_ne⟩ := hb_an
    exact ⟨K, inferInstance, inferInstance, RingHom.id K, ⟨y, hy_ne, hy_eq⟩, ha_an, ha_np, ha_cl⟩

end IzhboldinQuadric

namespace IzhboldinTower

theorem from_preservation (preserve : H2) : izhboldin := by
  obtain ⟨F, hFieldF, h2F, a, ha, hb⟩ :=
    exists_u_invariant_nine_field_of_H1_H2 initialEssentialForm preserve
  exact ⟨F, hFieldF, h2F, isGreatest_anisotropicDims_nine_of_forms F a ha hb⟩

theorem from_quadric_inputs (anisotropy : IzhboldinQuadric.H1)
    (pfister : IzhboldinQuadric.H2) (clifford : IzhboldinQuadric.H3) : izhboldin :=
  from_preservation (IzhboldinQuadric.main anisotropy pfister clifford)

#print axioms initialEssentialForm
#print axioms from_quadric_inputs
end IzhboldinTower

/-! Clifford-index proof submitted by @AlexZander-666, Apache-2.0.
Source https://github.com/lefttosolve2/open-math-agents/pull/186924
Revision 71c30c8cd520bb6aa60cddaa86be672bc18f2c72.
Namespace names and the final application are adapted to this standalone module. -/
namespace IzhboldinPreservation

/-!
Clifford index over the affine quadric of a ten-dimensional form.

Write the even Clifford algebra over the base field as M_n(D). A putative matrix presentation
over the quadric gives a 64-dimensional representation after restriction to the rational
function field. Thus D has dimension at most 64. Straightening eight independent parameters
shows that D stays division on the quadric, since its dimension is less than 256. The eight
orthogonal matrix idempotents then force n ≥ 8. Both remaining matrix sizes, 8 and 16,
produce a forbidden quaternion presentation over the base field.

The one-variable polynomial straightening argument and the Clifford dimension bound below
are adapted from merged proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H2.lean (Apache-2.0).
The quaternion simplicity argument is adapted from merged proofs/KaplanskyUInvariant.u_invariant_values.variants.kaplansky_conjecture.lean (Apache-2.0).
-/

private theorem cons_indep {K T : Type*} [Field K] [Field T] [Algebra K T]
    [Algebra (RatFunc K) T] [IsScalarTower K (RatFunc K) T] {n : ℕ} (t : Fin n → T)
    (ht : AlgebraicIndependent (RatFunc K) t) :
    AlgebraicIndependent K (Fin.cons (algebraMap (RatFunc K) T RatFunc.X) t) := by
  let head : Unit → RatFunc K := fun _ ↦ RatFunc.X
  have hx : AlgebraicIndependent K head := algebraicIndependent_unique_type_iff.mpr
    RatFunc.transcendental_X
  have hs := hx.sumElim_comp ht
  let g : Fin (n+1) → Fin n ⊕ Unit := Fin.cons (Sum.inr ()) Sum.inl
  have hg : Function.Injective g := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g]
  convert hs.comp g hg using 1
  funext i
  cases i using Fin.cases <;> rfl

section

namespace KaplanskyTrans
open Polynomial
open scoped TensorProduct

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- The coefficientwise embedding of an algebra polynomial ring into its
scalar extension by the rational function field. -/
noncomputable def polynomialImage : A[X] →ₐ[K] RatFunc K ⊗[K] A :=
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  f.comp e.toAlgHom

theorem polynomialImage_injective : Function.Injective (polynomialImage K A) := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) s.toLinearMap (RatFunc.algebraMap_injective K)
  exact hf.comp e.injective

theorem polynomialImage_C (a : A) : polynomialImage K A (C a) = (1 : RatFunc K) ⊗ₜ[K] a := by
  simp [polynomialImage,Algebra.TensorProduct.includeLeft_apply]

theorem polynomialImage_map (p : K[X]) : polynomialImage K A (p.map (algebraMap K A)) =
    (algebraMap K[X] (RatFunc K) p) ⊗ₜ[K] (1:A) := by
  have h : polyEquivTensor K A (p.map (algebraMap K A)) = (1:A) ⊗ₜ[K] p := by
    apply (polyEquivTensor K A).symm.injective
    rw [AlgEquiv.symm_apply_apply,polyEquivTensor_symm_apply_tmul_eq_smul,one_smul]
  simp [polynomialImage, h]

/-- A finite list of rational scalar extensions admits one nonzero scalar polynomial
whose product with every member belongs to the polynomial algebra. -/
theorem polynomialImage_clear (xs : List (RatFunc K ⊗[K] A)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q =
      algebraMap (RatFunc K) _ (algebraMap K[X] (RatFunc K) p) * x := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let j := polynomialImage K A
  have mult (p : K[X]) (u : A[X]) :
      j (p.map (algebraMap K A)*u) = s p • j u := by
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * j u) (polynomialImage_map K A p)
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : A[X]), p ≠ 0 ∧ j b = s p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1,0,one_ne_zero,by simp⟩
    | tmul r d =>
      refine ⟨r.denom,r.num.map (algebraMap K A) * C d,r.denom_ne_zero,?_⟩
      have den : s r.denom * r = s r.num := by
        have nz : s r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [mult, show j (C d) = _ from polynomialImage_C K A d, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,den]
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q.map (algebraMap K A)*u + p.map (algebraMap K A)*v,mul_ne_zero hp hq,?_⟩
      rw [map_add,mult,mult,hu,hv,smul_smul,smul_smul,mul_comm (s q),map_mul,smul_add]
  suffices ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], j q = s p • x by
    obtain ⟨p,hp,h⟩ := this
    refine ⟨p,hp,?_⟩
    intro x hx
    obtain ⟨q,hq⟩ := h x hx
    refine ⟨q,?_⟩
    rw [show polynomialImage K A q = s p • x from hq,Algebra.smul_def]
    rfl
  induction xs with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,u,hp,hu⟩ := clear x
    obtain ⟨q,hq,htail⟩ := ih
    refine ⟨p*q, mul_ne_zero hp hq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨q.map (algebraMap K A)*u,by rw [mult,hu,smul_smul,mul_comm (s q),map_mul]⟩
    · obtain ⟨v,hv⟩ := htail y hy
      exact ⟨p.map (algebraMap K A)*v,by rw [mult,hv,smul_smul,map_mul]⟩


/-- The same common denominator as a central nonzero element of the tensor algebra. -/
theorem polynomialImage_clear_central [Nontrivial A] (xs : List (RatFunc K ⊗[K] A)) :
    ∃ z : RatFunc K ⊗[K] A, z ≠ 0 ∧ (∀ x, Commute z x) ∧
      (∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q = z*x) ∧
      ∃ p : K[X], polynomialImage K A (p.map (algebraMap K A)) = z := by
  obtain ⟨p,hp,h⟩ := polynomialImage_clear K A xs
  let z := algebraMap (RatFunc K) (RatFunc K ⊗[K] A) (algebraMap K[X] (RatFunc K) p)
  have eq : polynomialImage K A (p.map (algebraMap K A)) = z := polynomialImage_map K A p
  have nz : z ≠ 0 := by
    intro hz
    have zeroP := polynomialImage_injective K A (eq.trans (hz.trans (map_zero _).symm))
    apply hp
    exact Polynomial.map_injective (algebraMap K A) (algebraMap K A).injective
      (zeroP.trans (Polynomial.map_zero _).symm)
  exact ⟨z,nz,Algebra.commutes _,h,p,eq⟩

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open Polynomial
open scoped TensorProduct

/-- Purely transcendental extension preserves the absence of zero divisors,
including for noncommutative coefficient algebras. -/
theorem ratFunc_noZeroDivisors (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [NoZeroDivisors A] : NoZeroDivisors (RatFunc K ⊗[K] A) := by
  classical
  let j : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f : K[X] ⊗[K] A →ₐ[K] RatFunc K ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  have hf : Function.Injective f := by
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap
      (RatFunc.algebraMap_injective K)
  let eqv := (Algebra.TensorProduct.comm K K[X] A).trans (polyEquivTensor K A).symm
  let _ : NoZeroDivisors (K[X] ⊗[K] A) :=
    Function.Injective.noZeroDivisors eqv eqv.injective (map_zero _) (map_mul _)
  have scal (p : K[X]) (a : K[X] ⊗[K] A) : f (p • a) = j p • f a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul q d =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, f, Algebra.TensorProduct.map_tmul,
        map_mul, AlgHom.id_apply]
    | add _ _ ih ih' => rw [smul_add, map_add, ih, ih', map_add, smul_add]
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : K[X] ⊗[K] A),
      p ≠ 0 ∧ f b = j p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num ⊗ₜ[K] d, r.denom_ne_zero, ?_⟩
      have den : j r.denom * r = j r.num := by
        have nz : j r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [TensorProduct.smul_tmul', smul_eq_mul, den]
      rfl
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q • u + p • v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, scal, scal, hu,hv, smul_smul, smul_smul, mul_comm (j q), map_mul, smul_add]
  constructor
  intro x y xy
  obtain ⟨p,u,hp,hu⟩ := clear x
  obtain ⟨q,v,hq,hv⟩ := clear y
  have uv : u*v=0 := hf (by
    rw [map_mul,hu,hv,map_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,xy,smul_zero,smul_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero uv with h | h
  · exact Or.inl ((smul_eq_zero.mp (hu.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hp))
  · exact Or.inr ((smul_eq_zero.mp (hv.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hq))

end KaplanskyTrans

end

section


open Polynomial
namespace KaplanskyTower

/-- A nonzero additive subgroup of the polynomial ring over a division ring, closed under
right multiplication, is generated on the right by a monic polynomial. -/
theorem polynomial_right_principal {D : Type*} [DivisionRing D] (I : AddSubgroup D[X])
    (nonzero : ∃ p ∈ I, p ≠ 0) (right : ∀ p ∈ I, ∀ q : D[X], p*q ∈ I) :
    ∃ u ∈ I, u.Monic ∧ ∀ p ∈ I, ∃ q, p = u*q := by
  classical
  let property (n : ℕ) := ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n
  have inhabited : ∃ n, property n := by
    obtain ⟨p,hp,notzero⟩ := nonzero
    exact ⟨p.natDegree,p,hp,notzero,rfl⟩
  obtain ⟨p,hp,np,degr⟩ := Nat.find_spec inhabited
  let u := p * C p.leadingCoeff⁻¹
  have mon : u.Monic := monic_mul_leadingCoeff_inv np
  have inI : u ∈ I := right p hp _
  have du : u.natDegree = Nat.find inhabited := by
    dsimp [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr np)),degr]
  refine ⟨u,inI,mon,?_⟩
  intro v hv
  have sum := modByMonic_add_div v u
  have inside : v %ₘ u ∈ I := by
    have h := I.sub_mem hv (right u inI (v /ₘ u))
    rw [eq_sub_of_add_eq sum]
    exact h
  have zero : v %ₘ u = 0 := by
    by_contra ne
    have low := natDegree_lt_natDegree ne (degree_modByMonic_lt v mon)
    have high : Nat.find inhabited ≤ (v %ₘ u).natDegree :=
      Nat.find_min' inhabited ⟨v %ₘ u,inside,ne,rfl⟩
    omega
  exact ⟨v /ₘ u,by simpa [zero] using sum.symm⟩

/-- A fractional right polynomial ideal over a division ring is principal whenever it admits
a common left denominator. No centrality assumption on that denominator is needed. -/
theorem principal_fractional_lattice {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x) :
    ∃ u ∈ L, u ≠ 0 ∧ ∀ x ∈ L, ∃ p : D[X], x = u*j p := by
  classical
  obtain ⟨c,hc,denom⟩ := clear
  let I : AddSubgroup D[X] :=
    { carrier := {p | c⁻¹ * j p ∈ L}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change c⁻¹ * j (x+y) ∈ L
        simpa only [map_add,mul_add] using L.add_mem hx hy
      neg_mem' := by
        intro x hx
        change c⁻¹ * j (-x) ∈ L
        simpa only [map_neg,mul_neg] using L.neg_mem hx }
  have stable (p : D[X]) (hp : p ∈ I) (q : D[X]) : p*q ∈ I := by
    change c⁻¹ * j (p*q) ∈ L
    rw [map_mul,← mul_assoc]
    exact right _ hp _
  have inhabited : ∃ p ∈ I,p ≠ 0 := by
    obtain ⟨x,hx,xne⟩ := nonzero
    obtain ⟨a,ha⟩ := denom _ hx
    refine ⟨a,?_,?_⟩
    · change c⁻¹*j a ∈ L
      rwa [ha,inv_mul_cancel_left₀ hc]
    · intro az
      rw [az,map_zero] at ha
      exact (mul_ne_zero hc xne) ha.symm
  obtain ⟨p,hp,mon,gen⟩ := polynomial_right_principal I inhabited stable
  have nonzeroP : j p ≠ 0 := fun h => mon.ne_zero (inj ((map_zero j).symm ▸ h))
  refine ⟨c⁻¹*j p,hp,mul_ne_zero (inv_ne_zero hc) nonzeroP,?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := denom x hx
  have eq : c⁻¹*j v = x := by rw [hv,inv_mul_cancel_left₀ hc]
  have mem : v ∈ I := by change c⁻¹*j v ∈ L; rwa [eq]
  obtain ⟨q,hq⟩ := gen v mem
  exact ⟨q, by rw [← eq,hq,map_mul,mul_assoc]⟩

/-- A family preserving the same fractional lattice can be conjugated simultaneously
into the polynomial ring. -/
theorem simultaneous_polynomial {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x)
    (Y : Set E) (stable : ∀ y ∈ Y, ∀ x ∈ L, y*x ∈ L) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ Y, ∃ p : D[X], j p = u⁻¹*y*u := by
  obtain ⟨u,hu,une,gen⟩ := principal_fractional_lattice j inj L nonzero right clear
  refine ⟨u,une,?_⟩
  intro y hy
  obtain ⟨p,eq⟩ := gen (y*u) (stable y hy u hu)
  exact ⟨p,by rw [mul_assoc,eq,inv_mul_cancel_left₀ une]⟩

end KaplanskyTower

namespace KaplanskyStraight

/-- Ordered products of an anticommuting family are stable, up to central
coefficients, under left multiplication by every family member. -/
theorem stable_words {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ words : List E, 1∈words ∧ ∀ y∈ys, ∀ u∈words,
      ∃ v∈words,∃ c:R,y*u=v*algebraMap R E c := by
  induction ys with
  | nil => exact ⟨[1],by simp,by simp⟩
  | cons a ys ih =>
    obtain ⟨comm,rest⟩ := List.pairwise_cons.mp anti
    obtain ⟨tail,one,stable⟩ := ih rest (fun _ h => square _ (List.mem_cons_of_mem _ h))
    let all := tail ++ tail.map (fun v => a*v)
    have old {v:E} (h:v∈tail) : v∈all := List.mem_append_left _ h
    have new {v:E} (h:v∈tail) : a*v∈all := List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)
    refine ⟨all,old one,?_⟩
    intro y hy u hu
    have hu' := List.mem_append.mp hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hu' with h | h
      · exact ⟨y*u,new h,1,by simp⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨c,hc⟩ := square y (List.mem_cons_self)
        exact ⟨v,old hv,c,by rw [←mul_assoc,hc,Algebra.commutes]⟩
    · rcases hu' with h | h
      · obtain ⟨v,hv,c,hc⟩ := stable y hy u h
        exact ⟨v,old hv,c,hc⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨w,hw,c,hc⟩ := stable y hy v hv
        exact ⟨a*w,new hw,-c,by rw [←mul_assoc,comm y hy,neg_mul,mul_assoc,hc,←mul_assoc,map_neg,mul_neg]⟩

end KaplanskyStraight

namespace KaplanskyStraight
open Polynomial

/-- The right polynomial span of the finite Clifford monomials is a
nonzero stable lattice with a common denominator. -/
theorem stable_lattice {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : Polynomial D →+* E) (as_poly : ∀ r:R, ∃p, j p = algebraMap R E r)
    (clear : ∀ w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ L : AddSubgroup E, (1:E)∈L ∧
      (∀ x∈L,∀p : Polynomial D,x*j p∈L) ∧
      (∃c:E,c≠0 ∧ ∀x∈L,∃p,j p=c*x) ∧
      ∀y∈ys,∀x∈L,y*x∈L := by
  classical
  obtain ⟨words,one,stable⟩ := stable_words ys anti square
  let A : Set E := {x | ∃ v∈words, ∃ p : Polynomial D, x = v*j p}
  let L := AddSubgroup.closure A
  have term (v : E) (hv:v∈words) (p : Polynomial D) : v*j p∈L :=
    AddSubgroup.subset_closure ⟨v,hv,p,rfl⟩
  obtain ⟨c,nz,clears⟩ := clear words
  refine ⟨L,by simpa using term 1 one 1,?_,⟨c,nz,?_⟩,?_⟩
  · intro x hx p
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      simpa [map_mul,mul_assoc] using term v hv (q*p)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact L.neg_mem hx
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨p,hp⟩ := clears v hv
      exact ⟨p*q,by rw [map_mul,hp,mul_assoc]⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      exact ⟨p+q,by rw [map_add,hp,hq,mul_add]⟩
    | neg x _ hx =>
      obtain ⟨p,hp⟩ := hx
      exact ⟨-p,by rw [map_neg,hp,mul_neg]⟩
  · intro y hy x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨w,hw,b,hb⟩ := stable y hy v hv
      obtain ⟨p,hp⟩ := as_poly b
      rw [←mul_assoc,hb,←hp,mul_assoc,←map_mul]
      exact term w hw _
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact L.add_mem hx hz
    | neg x _ hx => rw [mul_neg]; exact L.neg_mem hx

end KaplanskyStraight

namespace KaplanskyStraight
open Polynomial

theorem constant_of_square {D : Type*} [DivisionRing D] (q : D[X]) (a : D)
    (h : q*q = C a) : q = C (q.coeff 0) := by
  by_cases q0 : q=0
  · simp [q0]
  have deg := natDegree_mul q0 q0
  rw [h,natDegree_C] at deg
  exact eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 700000 in
theorem components_of_square {D : Type*} [DivisionRing D] (p : D[X]) (u v : D)
    (h : p*p = C u * X^2+C v) :
    p.coeff 1*p.coeff 1 = u ∧ p.coeff 0*p.coeff 0 = v ∧
      p.coeff 1*p.coeff 0 = -(p.coeff 0*p.coeff 1) := by
  have le : p.natDegree ≤ 1 := by
    by_cases p0 : p=0
    · simp [p0]
    have hd := natDegree_mul p0 p0
    have bound : (C u * X^2+C v).natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_X_pow_le u 2) (by rw [natDegree_C]; omega))
    rw [←h,hd] at bound
    omega
  have hi : p.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have first := congrArg (fun z : D[X] => z.coeff 0) h
  have second := congrArg (fun z : D[X] => z.coeff 1) h
  have third := congrArg (fun z : D[X] => z.coeff 2) h
  simp only [coeff_add, C_mul_X_pow_eq_monomial] at first second third
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ] at third
  change p.coeff 0*p.coeff 2 + p.coeff 1*p.coeff 1 + p.coeff 2*p.coeff 0 = u at third
  simp [hi] at third
  simp [mul_coeff_one, coeff_monomial] at second
  simp [coeff_monomial] at first
  exact ⟨third,first,eq_neg_of_add_eq_zero_left (by rwa [add_comm])⟩

end KaplanskyStraight

namespace KaplanskyStraight
open Polynomial

theorem step {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : D[X] →+* E) (inj : Function.Injective j)
    (as_poly : ∀r : R,∃p,j p=algebraMap R E r)
    (clear : ∀w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    {m : ℕ} (a : Fin m → D) (u v : D) (old : Fin m → E) (y : E)
    (scalar : ∀i,∃c:R,j (C (a i))=algebraMap R E c)
    (curScalar : ∃c:R,j (C u*X^2+C v)=algebraMap R E c)
    (osq : ∀i,old i*old i=j (C (a i))) (ysq : y*y=j (C u*X^2+C v))
    (anti : ∀i k,i≠k → old i*old k=-(old k*old i)) (cross : ∀i,old i*y=-(y*old i)) :
    ∃g : Fin m → D,∃b c:D, (∀i,g i*g i=a i) ∧ b*b=u ∧ c*c=v ∧ b*c=-(c*b) ∧
      (∀i k,i≠k → g i*g k=-(g k*g i)) ∧ (∀i,g i*b=-(b*g i)) ∧ (∀i,g i*c=-(c*g i)) := by
  classical
  let ys := y :: List.ofFn old
  have hanti : ys.Pairwise fun a b => b*a = -(a*b) := List.pairwise_cons.mpr ⟨by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact cross i, List.pairwise_ofFn.mpr fun {_ _} h => anti _ _ h.ne'⟩
  have hsquare (w : E) (hw : w ∈ ys) : ∃r:R,w*w=algebraMap R E r := by
    rcases List.mem_cons.mp hw with rfl | ht
    · rwa [ysq]
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      rw [osq]; exact scalar i
  obtain ⟨L,one,closed,den,stable⟩ := stable_lattice j as_poly clear ys hanti hsquare
  obtain ⟨k,k0,hk⟩ := KaplanskyTower.simultaneous_polynomial j inj L ⟨1,one,one_ne_zero⟩ closed den {z | z∈ys} stable
  let conj (z : E) := k⁻¹*z*k
  have mul (x z : E) : conj x*conj z = conj (x*z) := by simp [conj,mul_assoc,k0]
  have neg (x : E) : conj (-x) = -conj x := by simp [conj]
  have center (p : D[X]) (hp : ∃c:R,j p=algebraMap R E c) : conj (j p)=j p := by
    obtain ⟨c,hc⟩ := hp
    rw [hc]
    change k⁻¹ * algebraMap R E c * k = _
    rw [mul_assoc,Algebra.commutes,←mul_assoc,inv_mul_cancel₀ k0,one_mul]
  obtain ⟨Y,hY⟩ := hk y (List.mem_cons_self)
  choose Q hQ using fun i => hk (old i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have Qsq (i : Fin m) : Q i * Q i=C (a i) := by
    apply inj
    rw [map_mul,hQ]
    exact (mul _ _).trans ((congrArg conj (osq i)).trans (center _ (scalar i)))
  have Ysq : Y*Y=C u*X^2+C v := by
    apply inj
    rw [map_mul,hY]
    exact (mul _ _).trans ((congrArg conj ysq).trans (center _ curScalar))
  let g (i : Fin m) := (Q i).coeff 0
  have Qc (i : Fin m) : Q i = C (g i) := constant_of_square _ _ (Qsq i)
  have lifted {p q : D[X]} {x z : E} (hp : j p=conj x) (hq : j q=conj z) (xz:x*z=-(z*x)) :
      p*q=-(q*p) := by
    apply inj
    rw [map_neg,map_mul,map_mul,hp,hq,mul,mul,xz,neg]
  obtain ⟨b2,c2,bc⟩ := components_of_square Y u v Ysq
  refine ⟨g,Y.coeff 1,Y.coeff 0,fun i => ?_,b2,c2,bc,?_,?_,?_⟩
  · simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (Qsq i)
  · intro i l hil
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) (hQ l) (anti i l hil))
  · intro i
    have eqn := lifted (hQ i) hY (cross i)
    rw [Qc] at eqn
    simpa using congrArg (fun p : D[X] => p.coeff 1) eqn
  · intro i
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) hY (cross i))

end KaplanskyStraight

open scoped TensorProduct
open Polynomial
namespace KaplanskyStraight

/-- Over a rational-function extension of a finite division algebra, an anticommuting
family with one quadratic square specializes to a family with two more constant terms. -/
theorem ratFunc_step {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] {m : ℕ} (c : Fin m → K) (b a : K)
    (old : Fin m → RatFunc K ⊗[K] D) (y : RatFunc K ⊗[K] D)
    (osq : ∀ i, old i*old i = algebraMap (RatFunc K) _ (RatFunc.C (c i)))
    (ysq : y*y = algebraMap (RatFunc K) _ (RatFunc.C b*RatFunc.X^2+RatFunc.C a))
    (anti : ∀ i k, i ≠ k → old i*old k = -(old k*old i))
    (cross : ∀ i, old i*y = -(y*old i)) :
    ∃ g : Fin m → D, ∃ v w : D,
      (∀ i, g i*g i=algebraMap K D (c i)) ∧ v*v=algebraMap K D b ∧ w*w=algebraMap K D a ∧
      v*w=-(w*v) ∧ (∀ i k, i ≠ k → g i*g k=-(g k*g i)) ∧
      (∀ i, g i*v=-(v*g i)) ∧ (∀ i, g i*w=-(w*g i)) := by
  let E := RatFunc K ⊗[K] D
  let j := (KaplanskyTrans.polynomialImage K D).toRingHom
  let f := (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K))
  let : Algebra K[X] E := f.toAlgebra' (fun p z => Algebra.commutes _ _)
  have central (p : K[X]) : j (p.map (algebraMap K D)) = algebraMap K[X] E p :=
    KaplanskyTrans.polynomialImage_map K D p
  have i1 (k : K) : j (C (algebraMap K D k)) = algebraMap (RatFunc K) E (RatFunc.C k) := by
    have h := central (C k)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C] using h
  have i2 : j (C (algebraMap K D b)*X^2+C (algebraMap K D a)) =
      algebraMap (RatFunc K) E (RatFunc.C b*RatFunc.X^2+RatFunc.C a) := by
    have h := central (C b*X^2+C a)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have one_ne : (1:E) ≠ 0 := fun h => one_ne_zero
    (KaplanskyTrans.polynomialImage_injective K D (((map_one j).trans h).trans (map_zero j).symm))
  let : Nontrivial E := nontrivial_of_ne 1 0 one_ne
  let : NoZeroDivisors E := KaplanskyTrans.ratFunc_noZeroDivisors K D
  let : IsDomain E := NoZeroDivisors.to_isDomain E
  let : DivisionRing E := divisionRingOfFiniteDimensional (RatFunc K) E
  apply step (R := K[X]) j (KaplanskyTrans.polynomialImage_injective K D)
    (fun p => ⟨_,central p⟩) ?_ (fun i => algebraMap K D (c i))
    (algebraMap K D b) (algebraMap K D a) old y ?_ ?_ ?_ ?_ anti cross
  · intro words
    obtain ⟨z,nz,hc,mem,p,hp⟩ := KaplanskyTrans.polynomialImage_clear_central K D words
    exact ⟨z,nz,mem⟩
  · intro i
    exact ⟨C (c i), by simpa using central (C (c i))⟩
  · refine ⟨C b*X^2+C a,?_⟩
    rw [i2]
    change _ = algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) _)
    simp [RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  · intro i
    exact (osq i).trans (i1 _).symm
  · exact ysq.trans i2.symm

end KaplanskyStraight

end

section

open scoped TensorProduct
open Polynomial

namespace KaplanskyTrans

universe u

/-- A list of square roots with the Clifford anticommutation relations. -/
abbrev Frame {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ} (c : Fin n → K) :=
  ∃ g : Fin n → A, (∀ i, g i*g i = algebraMap K A (c i)) ∧
    ∀ i j, i ≠ j → g i*g j = -(g j*g i)

theorem noncomm_basechange (K S T A : Type u) [Field K] [Field S] [Field T]
    [Ring A] [Algebra K A] [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T] :
    Nonempty ((T ⊗[K] A) ≃ₐ[T] T ⊗[S] (S ⊗[K] A)) :=
  ⟨AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K S T T A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)⟩

/-- Unfold the variables of a diagonal affine pencil, preserving the
algebra and recovering a whole Clifford frame from one square root. -/
theorem independent_pencil_induction
    (step : ∀ (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
        [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K),
      Frame (A := RatFunc K ⊗[K] A)
        (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
          (fun i => algebraMap K (RatFunc K) (c i))) →
      Frame (A := A) (Fin.cons a (Fin.cons b c))) (n : ℕ) (K A : Type u)
    [Field K] [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (a : K) (c : Fin n → K) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T) (t : Fin n → T) (δ : T),
      AlgebraicIndependent K t ∧ NoZeroDivisors (T ⊗[K] A) ∧
      δ = algebraMap K T a + ∑ i, algebraMap K T (c i) * t i ^ 2 ∧
      (∀ x : T ⊗[K] A, x*x = algebraMap T _ δ → Frame (A := A) (Fin.cons a c)) := by
  induction n generalizing K A with
  | zero =>
    let e := Algebra.TensorProduct.lid K A
    refine ⟨K, inferInstance, inferInstance, Fin.elim0, a,
      algebraicIndependent_empty_type_iff.mpr (algebraMap K K).injective,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), by simp, ?_⟩
    intro x hx
    refine ⟨fun _ => e x, ?_, ?_⟩
    · intro i
      have hi : i=0 := Fin.ext (by omega)
      subst i
      change e x * e x = algebraMap K A a
      rw [←map_mul, hx,e.commutes]
    · intro i j ne
      exact (ne (Fin.ext (by omega))).elim
  | succ n ih =>
    let S := RatFunc K
    let B := S ⊗[K] A
    let k := algebraMap K S
    let a' : S := k (c 0) * RatFunc.X ^ 2 + k a
    let c' (i : Fin n) := k (c i.succ)
    let _ : NoZeroDivisors B := ratFunc_noZeroDivisors K A
    let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      K S A k.injective
    obtain ⟨T, fT, algS, ts, δ, ht, hd, value, lift⟩ := ih S B a' c'
    let j := algebraMap S T
    let _ : Algebra K T := (j.comp k).toAlgebra
    let _ : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e⟩ := noncomm_basechange K S T A
    let _ := hd
    refine ⟨T, fT, inferInstance, Fin.cons (j RatFunc.X) ts, δ, cons_indep ts ht,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), ?_, ?_⟩
    · rw [value, Fin.sum_univ_succ]
      simp only [a', c', map_add, map_mul, map_pow, Fin.cons_zero, Fin.cons_succ]
      change j (k (c 0))*j RatFunc.X^2 + j (k a) + _ = j (k a) + (j (k (c 0))*j RatFunc.X^2 + _)
      ac_rfl
    · intro x hx
      have found := lift (e x) (by rw [←map_mul,hx,e.commutes])
      have descent := step K A a (c 0) (fun i => c i.succ) found
      have tu : Fin.cons (c 0) (fun i => c i.succ) = c := Fin.cons_self_tail c
      rwa [tu] at descent


end KaplanskyTrans

end

section

namespace KaplanskyTrans

theorem anticommuting_cons {A : Type*} [Ring A] {n : ℕ} (a : A) (v : Fin n → A)
    (old : ∀ i j, i ≠ j → v i * v j = -(v j * v i))
    (cross : ∀ i, v i * a = -(a * v i)) :
    let g : Fin (n+1) → A := Fin.cons a v
    ∀ i j, i ≠ j → g i * g j = -(g j * g i) := by
  intro g i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h
    exact False.elim (h rfl)
  · intro _
    exact (neg_neg _).symm.trans (congrArg Neg.neg (cross j)).symm
  · intro _
    exact cross i
  · intro h
    exact old i j fun eq => h (congrArg Fin.succ eq)

universe u

theorem frame_of_parts {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (a b : K) (r : Fin n → K) (g : Fin n → A) (v u : A)
    (old : ∀ i, g i*g i=algebraMap K A (r i)) (sqv : v*v=algebraMap K A b)
    (squ : u*u=algebraMap K A a) (pair : v*u=-(u*v))
    (anti : ∀ i j, i ≠ j → g i*g j=-(g j*g i))
    (yv : ∀ i, g i*v=-(v*g i)) (yu : ∀ i, g i*u=-(u*g i)) :
    Frame (A := A) (Fin.cons a (Fin.cons b r)) := by
  let h : Fin (n+1) → A := Fin.cons v g
  refine ⟨Fin.cons u h, ?_, anticommuting_cons u h (anticommuting_cons v g anti yv) ?_⟩
  · exact Fin.cases squ (Fin.cases sqv old)
  · exact Fin.cases pair yu

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open scoped TensorProduct
universe u

theorem frame_step (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K) :
    Frame (A := RatFunc K ⊗[K] A)
      (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
        (fun i => algebraMap K (RatFunc K) (c i))) →
    Frame (A := A) (Fin.cons a (Fin.cons b c)) := by
  rintro ⟨g, sqs, anti⟩
  let _ := NoZeroDivisors.to_isDomain A
  let _ := divisionRingOfFiniteDimensional K A
  obtain ⟨h, v, u, hh, hv, hu, pair, ha, hy, hz⟩ := KaplanskyStraight.ratFunc_step
    c b a (fun i => g i.succ) (g 0)
    (fun i => sqs i.succ) (sqs 0)
    (fun i j ne => anti i.succ j.succ (fun h => ne (Fin.succ_injective n h)))
    (fun i => anti i.succ 0 i.succ_ne_zero)
  exact frame_of_parts a b c h v u hh hv hu pair ha hy hz

end KaplanskyTrans

end

section

namespace KaplanskyQuadric

/-- Over a division ring, a central quadratic extension has no zero divisors
exactly when its radicand has no square root in the division ring. This
coordinate calculation uses the coefficient order arising from a central
indeterminate and does not require the division ring to commute. -/
theorem quadratic_pair_criterion {D : Type*} [DivisionRing D] (δ : D) :
    (∀ a b c d : D, a * c + b * δ * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ↔ (∀ u : D, u * u ≠ δ) := by
  constructor
  · intro nozero u square
    have first : -u * u + 1 * δ * 1 = 0 := by simp [square]
    have second : -u * 1 + 1 * u = 0 := by simp
    rcases nozero (-u) 1 u 1 first second with zero | zero <;> exact one_ne_zero zero.2
  · intro nosquare a b c d hre him
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, rfl⟩
      · right
        exact ⟨(mul_eq_zero.mp (by simpa using hre)).resolve_left ha,
          (mul_eq_zero.mp (by simpa using him)).resolve_left ha⟩
    let u := b⁻¹ * a
    have bu : b * u = a := by simp [u, hb]
    have real : u * c + δ * d = 0 := by
      apply (mul_eq_zero.mp (show b * (u * c + δ * d) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using hre)).resolve_left hb
    have imag : u * d + c = 0 := by
      apply (mul_eq_zero.mp (show b * (u * d + c) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using him)).resolve_left hb
    have ceq : c = -(u * d) := (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using imag))
    have cancel : (δ - u * u) * d = 0 := by
      rw [ceq, mul_neg, ← mul_assoc] at real
      rw [sub_mul, sub_eq_neg_add]
      exact real
    have dz : d = 0 := (mul_eq_zero.mp cancel).resolve_left
      (sub_ne_zero.mpr (nosquare u).symm)
    exact Or.inr ⟨by simpa [dz] using ceq, dz⟩

end KaplanskyQuadric

end

section

namespace KaplanskyQuadric
open scoped TensorProduct

/-- Scalar extension to a quadratic algebra preserves division precisely
when the radicand has no square root in the original division algebra. -/
theorem nosquare_iff_quadratic_tensor {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (δ : K) :
    NoZeroDivisors (QuadraticAlgebra K δ 0 ⊗[K] D) ↔
      ∀ u : D, u * u ≠ algebraMap K D δ := by
  let Q := QuadraticAlgebra K δ 0
  let w : Q := QuadraticAlgebra.omega
  let pair (a b : D) : Q ⊗[K] D := (1 : Q) ⊗ₜ[K] a + w ⊗ₜ[K] b
  let re : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
  let im : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
  have parts (a b : D) : re (pair a b) = a ∧ im (pair a b) = b := by
    have re1 : (1 : Q).re = 1 := rfl
    have im1 : (1 : Q).im = 0 := rfl
    simp [pair, re, im, w, re1, im1]
  have zero (a b : D) : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      exact ⟨(parts a b).1.symm.trans ((congrArg re h).trans (map_zero re)),
        (parts a b).2.symm.trans ((congrArg im h).trans (map_zero im))⟩
    · rintro ⟨rfl, rfl⟩
      simp [pair]
  have decompose (x : Q ⊗[K] D) : ∃ a b, x = pair a b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, ((zero 0 0).2 ⟨rfl, rfl⟩).symm⟩
    | tmul v d =>
      obtain ⟨r, s⟩ := v
      refine ⟨r • d, s • d, ?_⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
      simp [pair, w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by simp only [pair, TensorProduct.tmul_add]; abel⟩
  have product (a b c d : D) :
      pair a b * pair c d = pair (a*c+b*algebraMap K D δ*d) (a*d+b*c) := by
    have ww : w*w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    have scalar : b * algebraMap K D δ * d = δ • (b*d) := by
      rw [← Algebra.commutes δ b, ← Algebra.smul_def, smul_mul_assoc]
    simp only [pair, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ww, scalar, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  rw [← quadratic_pair_criterion]
  constructor
  · intro domain a b c d hre him
    have z : pair a b * pair c d = 0 := (product a b c d).trans ((zero _ _).2 ⟨hre,him⟩)
    exact (domain.eq_zero_or_eq_zero_of_mul_eq_zero z).imp (zero a b).mp (zero c d).mp
  · intro criterion
    constructor
    intro x y h
    obtain ⟨a, b, rfl⟩ := decompose x
    obtain ⟨c, d, rfl⟩ := decompose y
    obtain ⟨hre, him⟩ := (zero _ _).mp ((product a b c d).symm.trans h)
    exact (criterion a b c d hre him).imp (zero a b).mpr (zero c d).mpr

end KaplanskyQuadric

end

section

namespace KaplanskyIndex
open Finset

/-- Nonzero simultaneous eigenvectors with distinct eigenvalue profiles are
linearly independent. The operators need only be diagonal on the given family. -/
theorem independent_of_profiles {K A I J : Type*} [Field K] [AddCommGroup A] [Module K A]
    (v : I → A) (nz : ∀ i, v i ≠ 0) (T : J → A →ₗ[K] A) (χ : I → J → K)
    (eig : ∀ i j, T j (v i) = χ i j • v i)
    (sep : ∀ {i i'}, i ≠ i' → ∃ j, χ i j ≠ χ i' j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c zero i hi
    by_cases possible : ∃ b ∈ S, b ≠ i
    · obtain ⟨b,hb,ne⟩ := possible
      obtain ⟨j,dist⟩ := sep ne.symm
      let U : A →ₗ[K] A := T j - χ b j • LinearMap.id
      have action (a : I) : U (v a) = (χ a j - χ b j) • v a := by
        simp [U,eig,sub_smul]
      have rel := congrArg U zero
      simp only [map_sum,map_smul,action,smul_smul,map_zero] at rel
      have erased : ∑ a ∈ S.erase b, (c a * (χ a j - χ b j)) • v a = 0 := by
        rwa [← Finset.sum_erase_add _ _ hb,sub_self,mul_zero,zero_smul,add_zero] at rel
      exact (mul_eq_zero.mp (ih (S.erase b) (Finset.erase_ssubset hb) _ erased i
        (Finset.mem_erase.mpr ⟨ne.symm,hi⟩))).resolve_right (sub_ne_zero.mpr dist)
    · have single : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun b hb => by by_contra bad; exact possible ⟨b,hb,bad⟩⟩
      rw [single,Finset.sum_singleton] at zero
      exact (smul_eq_zero.mp zero).resolve_right (nz i)

end KaplanskyIndex

end

section

namespace KaplanskyIndex

/-- On an even set, the parities of all single-element erasures determine
a subset. For the empty ambient set this says its powerset is a singleton. -/
theorem even_erasure_parity_injective {I : Type*} [Fintype I] [DecidableEq I]
    (ev : Fintype.card I % 2 = 0) :
    Function.Injective (fun S : Finset I => fun k => (S.erase k).card % 2) := by
  intro S T eq
  have relation (k : I) := congrFun eq k
  have info (U : Finset I) (k : I) :
      (U.erase k).card + (if k ∈ U then 1 else 0) = U.card := by
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · simp [Finset.erase_eq_of_notMem h]
  by_cases par : S.card % 2 = T.card % 2
  · ext k
    have a := info S k
    have b := info T k
    have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all <;> omega
  · have comp : S = Tᶜ := by
      ext k
      have a := info S k
      have b := info T k
      have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
      by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all
      all_goals omega
    have sum : S.card + T.card = Fintype.card I := by rw [comp,Finset.card_compl_add_card]
    omega

end KaplanskyIndex

end

section

namespace KaplanskyIndex

/-- For any even number of anticommuting units, the ordered Clifford monomials
are linearly independent; in particular the algebra has the stated dimension bound. -/
theorem pow_card_le_finrank_of_anticommuting {K A I : Type*} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (g : I → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * g j = -(g j * (g i : A) : A)) :
    2 ^ Fintype.card I ≤ Module.finrank K A := by
  classical
  let flip (k : I) (l : List (I)) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Finset I) := m.toList
  let word (l : List (I)) := (l.map g).prod
  have move (k : I) (l : List (I)) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip,word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j::l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc
          _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc,anti k j (Ne.symm eq),neg_mul,mul_assoc,ih]
        cases flip k l <;> simp [eq,mul_assoc]
  let v (m : Finset I) : A := word (letters m)
  let T (k : I) : A →ₗ[K] A := {
    toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
    map_add' := fun _ _ => by simp [mul_add,add_mul]
    map_smul' := fun r x => by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  }
  let χ (m : Finset I) (k : I) : K := if flip k (letters m) then -1 else 1
  have eig (m : Finset I) (k : I) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]
    cases h : flip k (letters m) <;> simp [χ,v,h,mul_assoc,neg_mul]
  have count (k : I) (l : List I) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e,ih]
      · cases h : flip k l <;> simp [e,h] at ih ⊢ <;> omega
  have erase (k : I) (m : Finset I) : (if flip k (letters m) then 1 else 0 : ℕ) =
      (m.erase k).card % 2 := by
    rw [count]
    have c := m.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset,Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have sep {a b : Finset I} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := by
        intro bad
        exact NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq))
      · rfl
    apply ne (even_erasure_parity_injective ev ?_)
    funext k
    change (a.erase k).card % 2 = (b.erase k).card % 2
    rw [← erase k a,← erase k b]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  simpa using indep.fintype_card_le_finrank

end KaplanskyIndex

end

section

namespace KaplanskyIndex

/-- A sufficiently small algebra cannot represent a diagonal Clifford system
with invertible scalar squares. -/
theorem no_frame_below_pow {K A I : Type*} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (bound : Module.finrank K A < 2 ^ Fintype.card I)
    (w : I → K) (nz : ∀ i, w i ≠ 0) :
    ¬ ∃ x : I → A, (∀ i, x i ^ 2 = algebraMap K A (w i)) ∧
        ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
  rintro ⟨x,sq,anti⟩
  have unit (i : I) : IsUnit (x i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map (algebraMap K A)
  exact (not_le_of_gt bound) (pow_card_le_finrank_of_anticommuting (K := K) ev
    (fun i => (unit i).unit) (fun i j ne => by simpa using anti i j ne))

end KaplanskyIndex

end
open scoped TensorProduct in
private theorem division_small_chart {K A : Type} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (hsize : Module.finrank K A < 256) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) + ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    NoZeroDivisors (Q ⊗[K] A) := by
  intro R L δ Q
  let c := -(b 8)⁻¹
  let v (k : Fin 8) := c * b k.castSucc.castSucc
  obtain ⟨T, instT, algT, t, d, ht, dom, hd, extract⟩ :=
    KaplanskyTrans.independent_pencil_induction (@KaplanskyTrans.frame_step) 8 K A (c * b 9) v
  let φ : L →ₐ[K] T := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval t) (algebraicIndependent_iff_injective_aeval.mp ht)
  have hX (k : Fin 8) : φ (algebraMap R L (MvPolynomial.X k)) = t k := by
    dsimp only [φ, IsFractionRing.liftAlgHom_apply]
    rw [IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X t k
  have hδ : φ δ = d := by
    rw [hd]
    simp only [δ, map_neg, map_mul, map_add, map_sum, map_pow, φ.commutes, hX, c, v]
    rw [mul_add, Finset.mul_sum]
    have hn : φ (-(algebraMap K L ((b 8)⁻¹))) = -(algebraMap K T ((b 8)⁻¹)) :=
      (map_neg φ _).trans (congrArg Neg.neg (φ.commutes _))
    simp only [mul_assoc, hn]
  let B := L ⊗[K] A
  let f : B →ₐ[K] T ⊗[K] A := Algebra.TensorProduct.map φ (AlgHom.id K A)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) φ.toLinearMap φ.injective
  let _ : NoZeroDivisors B := hf.noZeroDivisors f (map_zero _) (map_mul _)
  let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
    K L A (algebraMap K L).injective
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional L B
  have hns : ∀ x : B, x * x ≠ algebraMap L B δ := by
    intro x hx
    have sqr : f x * f x = algebraMap T (T ⊗[K] A) d := by
      rw [← map_mul, hx, ← hδ]
      change (φ δ) ⊗ₜ[K] (AlgHom.id K A 1) = (φ δ) ⊗ₜ[K] 1
      rfl
    obtain ⟨g, hs, ha⟩ := extract (f x) sqr
    have hv (i : Fin 8) : v i ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb _)
    apply KaplanskyIndex.no_frame_below_pow (K := K) (A := A) (I := Fin 8)
      (by decide) (by simpa using hsize) v hv
    exact ⟨fun i ↦ g i.succ, fun i ↦ by simpa only [sq, Fin.cons_succ] using hs i.succ,
      fun i j h ↦ ha i.succ j.succ (Fin.succ_injective _ |>.ne h)⟩
  let _ : NoZeroDivisors (Q ⊗[L] B) :=
    (KaplanskyQuadric.nosquare_iff_quadratic_tensor δ).mpr hns
  have hn : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨IzhboldinQuadric.quadric_radicand_not_sq b hb⟩
  let _ : Field Q := inferInstance
  obtain ⟨e⟩ := KaplanskyTrans.noncomm_basechange K L Q A
  exact e.injective.noZeroDivisors e (map_zero _) (map_mul _)

open scoped TensorProduct in
private theorem rat_domain {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] :
    NoZeroDivisors ((FractionRing (MvPolynomial (Fin 8) K)) ⊗[K] D) := by
  obtain ⟨T, instT, algT, t, _, ht, dom, _, _⟩ :=
    KaplanskyTrans.independent_pencil_induction (@KaplanskyTrans.frame_step) 8 K D 0 0
  let L := FractionRing (MvPolynomial (Fin 8) K)
  let φ : L →ₐ[K] T := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval t) (algebraicIndependent_iff_injective_aeval.mp ht)
  let f := Algebra.TensorProduct.map φ (AlgHom.id K D)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := D) φ.toLinearMap φ.injective
  exact hf.noZeroDivisors f (map_zero _) (map_mul _)

private theorem dim_le_of_rep {F D V : Type} [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] [Nontrivial V] [FiniteDimensional F V]
    (ρ : D →ₐ[F] Module.End F V) : Module.finrank F D ≤ Module.finrank F V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ev := (LinearMap.applyₗ (R := F) v).comp ρ.toLinearMap
  apply LinearMap.finrank_le_finrank_of_injective (f := ev)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra h
  exact hv (calc
    v = ρ (x⁻¹ * x) v := by rw [inv_mul_cancel₀ h, map_one, Module.End.one_apply]
    _ = 0 := by rw [map_mul, Module.End.mul_apply]; change ρ x⁻¹ (ev x) = 0; rw [hx, map_zero])

private noncomputable def quaternionAction {F : Type} [Field F] (p q : F) :
    Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q) →ₐ[F]
      Module.End F (Fin 8 → QuaternionAlgebra F p 0 q) :=
  (endVecAlgEquivMatrixEnd (Fin 8) F F _).symm.toAlgHom.comp (Algebra.lmul F _).mapMatrix

private theorem column_dimension {F : Type} [Field F] (p q : F) :
    Module.finrank F (Fin 8 → QuaternionAlgebra F p 0 q) = 32 := by
  simp [Module.finrank_pi_fintype, QuaternionAlgebra.finrank_eq_four]

private noncomputable def restrictedEvenAction {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 9 → K) {V : Type} [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower K F V]
    (r : CliffordAlgebra.even (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i)))
      →ₐ[F] Module.End F V) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) →ₐ[K] Module.End K V := by
  let f := ((Algebra.ofId K F).compLeft (Fin 9)).toLinearMap
  let A := QuadraticMap.weightedSumSquares K a
  let B := QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))
  let h := (CliffordAlgebra.even.ι B).compr₂ r
  let res : Module.End F V →ₗ[K] Module.End K V :=
    { toFun := LinearMap.restrictScalars K
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hab (x : Fin 9 → K) : B (f x) = algebraMap K F (A x) := by
    simp [B, A, f, QuadraticMap.weightedSumSquares_apply]
  refine CliffordAlgebra.even.lift A ⟨
    (((h.bilin.restrictScalars₁₂ K K).compl₁₂ f f).compr₂ res), ?_, ?_⟩
  · intro x
    change (h.bilin (f x) (f x)).restrictScalars K = _
    rw [h.contract, hab]
    ext v
    exact IsScalarTower.algebraMap_smul F _ _
  · intro x y z
    ext v
    change (h.bilin (f x) (f y) * h.bilin (f y) (f z)) v = A y • (h.bilin (f x) (f z)) v
    rw [h.contract_mid, hab, LinearMap.smul_apply, IsScalarTower.algebraMap_smul]

open scoped TensorProduct

private noncomputable def diagonalIsometry {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) :
    (QuadraticForm.baseChange F (QuadraticMap.weightedSumSquares K a)).IsometryEquiv
      (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))) := by
  let E := TensorProduct.piScalarRight K F F (Fin 9)
  let A := QuadraticMap.weightedSumSquares K a
  let B := QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))
  have h : B.comp E.toLinearMap = QuadraticForm.baseChange F A := by
    apply baseChange_ext
    intro x
    simp [B, A, E, QuadraticMap.comp_apply, TensorProduct.piScalarRight_apply,
      QuadraticForm.baseChange_tmul, Algebra.smul_def, QuadraticMap.weightedSumSquares_apply]
  exact ⟨E, fun x ↦ DFunLike.congr_fun h x⟩

private noncomputable def diagonalFullEquiv {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) :
    (F ⊗[K] CliffordAlgebra (QuadraticMap.weightedSumSquares K a)) ≃ₐ[F]
      CliffordAlgebra (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))) :=
  (CliffordAlgebra.equivBaseChange F _).symm.trans
    (CliffordAlgebra.equivOfIsometry (diagonalIsometry (F := F) a))

private theorem diagonalFullEquiv_gen {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) (v : Fin 9 → K) :
    diagonalFullEquiv (F := F) a (1 ⊗ₜ[K] CliffordAlgebra.ι _ v) =
      CliffordAlgebra.ι _ (fun i ↦ algebraMap K F (v i)) := by
  change CliffordAlgebra.map (diagonalIsometry (F := F) a).toIsometry (CliffordAlgebra.ofBaseChange F (QuadraticMap.weightedSumSquares K a) (1 ⊗ₜ[K] CliffordAlgebra.ι _ v)) = _
  rw [CliffordAlgebra.ofBaseChange_tmul_ι, CliffordAlgebra.map_apply_ι]
  congr 1
  change TensorProduct.piScalarRight K F F (Fin 9) _ = _
  simp [TensorProduct.piScalarRight_apply, Algebra.smul_def]

open scoped TensorProduct in
private noncomputable def diagonalEvenEquiv {K F : Type} [Field K] [Field F] [Algebra K F]
    [Invertible (2 : K)] (a : Fin 9 → K) :
    (F ⊗[K] (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a))) ≃ₐ[F]
       CliffordAlgebra.even (QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))) := by
  classical
  let A := QuadraticMap.weightedSumSquares K a
  let B := QuadraticMap.weightedSumSquares F (fun i ↦ algebraMap K F (a i))
  let U := CliffordAlgebra.even A
  let W := CliffordAlgebra.even B
  let e := diagonalFullEquiv (F := F) a
  let j : (F ⊗[K] U) →ₐ[F] (F ⊗[K] CliffordAlgebra A) :=
    Algebra.TensorProduct.map (AlgHom.id F F) U.val
  let h := e.toAlgHom.comp j
  have inj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap U.val.toLinearMap Subtype.val_injective
  have range_eq : h.range = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
      | tmul r u =>
        have mem (z : CliffordAlgebra A) (hz : z ∈ U) : e ((1:F) ⊗ₜ[K] z) ∈ W := by
          induction z, hz using CliffordAlgebra.even_induction A with
          | algebraMap c =>
            rw [show ((1:F) ⊗ₜ[K] algebraMap K (CliffordAlgebra A) c) =
                algebraMap F _ (algebraMap K F c) by
              rw [Algebra.algebraMap_eq_smul_one c,
                ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
              rfl, e.commutes]
            exact W.algebraMap_mem _
          | add x y hx hy ihx ihy => simpa [TensorProduct.tmul_add] using W.add_mem ihx ihy
          | ι_mul_ι_mul x y z hz ih =>
            have mul1 (x y : CliffordAlgebra A) : (1:F) ⊗ₜ[K] (x*y) =
                ((1:F) ⊗ₜ[K] x) * ((1:F) ⊗ₜ[K] y) := by simp
            rw [mul1, map_mul, mul1, map_mul, diagonalFullEquiv_gen, diagonalFullEquiv_gen]
            exact W.mul_mem (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero B _ _) ih
        change e (r ⊗ₜ[K] (u : CliffordAlgebra A)) ∈ W
        have eqr : r ⊗ₜ[K] (u : CliffordAlgebra A) = r • ((1:F) ⊗ₜ[K] (u : CliffordAlgebra A)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [eqr, map_smul]
        exact W.smul_mem (mem u u.property) r
    · intro x hx
      induction x, hx using CliffordAlgebra.even_induction B with
      | algebraMap c => exact h.range.algebraMap_mem c
      | add x y hx hy ix iy => exact h.range.add_mem ix iy
      | ι_mul_ι_mul x y z hz ih =>
        apply h.range.mul_mem _ ih
        let v (i : Fin 9) : Fin 9 → K := Pi.single i (1 : K)
        let w (i : Fin 9) := fun j ↦ algebraMap K F (v i j)
        have gen (i j : Fin 9) : CliffordAlgebra.ι B (w i) * CliffordAlgebra.ι B (w j) ∈ h.range := by
          refine ⟨1 ⊗ₜ[K] (CliffordAlgebra.even.ι A).bilin (v i) (v j), ?_⟩
          change e (1 ⊗ₜ[K] (CliffordAlgebra.ι A (v i) * CliffordAlgebra.ι A (v j))) = _
          rw [show (1:F) ⊗ₜ[K] (CliffordAlgebra.ι A (v i) * CliffordAlgebra.ι A (v j)) =
              ((1:F) ⊗ₜ[K] CliffordAlgebra.ι A (v i)) * ((1:F) ⊗ₜ[K] CliffordAlgebra.ι A (v j)) by simp,
            map_mul, diagonalFullEquiv_gen, diagonalFullEquiv_gen]
        have decomp (v' : Fin 9 → F) : v' = ∑ i, v' i • w i := by
          ext j
          simp [w, v, Pi.single_apply, Finset.sum_apply, apply_ite]
        rw [decomp x, decomp y, map_sum, map_sum, Finset.sum_mul]
        apply h.range.sum_mem
        intro i _
        rw [Finset.mul_sum]
        apply h.range.sum_mem
        intro j _
        rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
        exact h.range.smul_mem (h.range.smul_mem (gen i j) _) _
  exact (AlgEquiv.ofInjective h (e.injective.comp inj)).trans (Subalgebra.equivOfEq _ _ range_eq)

open scoped TensorProduct in
private theorem simple_descend {K F A : Type} [Field K] [Field F] [Algebra K F]
    [Ring A] [Algebra K A] [Nontrivial A] [IsSimpleRing (F ⊗[K] A)] : IsSimpleRing A := by
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, ?_⟩
  intro I instI
  by_cases hI : I = ⊤
  · exact Or.inr hI
  left
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let _ : Nontrivial (F ⊗[K] (A ⧸ I)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K F _
      (algebraMap K F).injective
  let g : (F ⊗[K] A) →ₐ[F] (F ⊗[K] (A ⧸ I)) :=
    Algebra.TensorProduct.map (AlgHom.id F F) (Ideal.Quotient.mkₐ K I)
  apply le_antisymm _ bot_le
  intro x hx
  have qx : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hz : (1 : F) ⊗ₜ[K] x = 0 := g.toRingHom.injective (by
    change (1 : F) ⊗ₜ[K] (Ideal.Quotient.mk I x) = g 0
    rw [qx, TensorProduct.tmul_zero, map_zero])
  exact Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap K F).injective
    (hz.trans (map_zero Algebra.TensorProduct.includeRight).symm)

open Matrix in
private theorem matrix_size_bound {m n : ℕ} {S D : Type} [Ring S] [Nontrivial S]
    [DivisionRing D] (f : Matrix (Fin m) (Fin m) S →+* Matrix (Fin n) (Fin n) D)
    (inj : Function.Injective f) : m ≤ n := by
  classical
  let P (i : Fin m) := f (single i i 1)
  have nz (i : Fin m) : P i ≠ 0 := by
    intro h
    have hz := inj (h.trans (map_zero f).symm)
    exact (one_ne_zero (α := S)) (by simpa using congrArg (fun M : Matrix (Fin m) (Fin m) S ↦ M i i) hz)
  have rowEx (i : Fin m) : ∃ k, P i k ≠ 0 := by
    by_contra! h
    exact nz i (funext h)
  choose k hk using rowEx
  let v (i : Fin m) := P i (k i)
  have project (i j : Fin m) : (P j).vecMulLinear (v i) = if i = j then v i else 0 := by
    change (P i * P j) (k i) = _
    by_cases he : i = j
    · subst j
      simp [P, v, ← map_mul]
    · simp [P, ← map_mul, he, single_mul_single_of_ne _ _ _ _ he]
      rfl
  have hi : LinearIndependent D v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h := congrArg (P i).vecMulLinear hg
    simp only [map_sum, map_smul, map_zero, project] at h
    have H : g i • v i = 0 := by simpa [smul_ite] using h
    exact (smul_eq_zero.mp H).resolve_right (hk i)
  simpa [Module.finrank_pi] using hi.fintype_card_le_finrank

open scoped TensorProduct in
private noncomputable def matrixExtend {K F D : Type} [Field K] [Field F] [Algebra K F]
    [Ring D] [Algebra K D] (n : ℕ) :
    (F ⊗[K] Matrix (Fin n) (Fin n) D) →ₐ[F] Matrix (Fin n) (Fin n) (F ⊗[K] D) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _)
    (Algebra.TensorProduct.includeRight : D →ₐ[K] F ⊗[K] D).mapMatrix
    (fun x _ ↦ Algebra.commutes x _)

section

namespace KaplanskyCentral
open QuaternionAlgebra

/-- Conjugating by the four quaternion basis units and averaging gives
the real part, whose four translates read off every coordinate. -/
theorem quaternion_averaging {K : Type*} [Field K] [NeZero (2:K)] (a b : K) (ha : a≠0) (hb : b≠0) :
    let Q := QuaternionAlgebra K a 0 b
    ∃ π : Q →ₗ[K] K, ∃ l r h w : Fin 4 → Q,
      π 1 = 1 ∧
      (∀ x, ∑ i,l i*x*r i=algebraMap K Q (π x)) ∧
      (∀ x, ∑ i,π (h i*x) • w i=x) := by
  intro Q
  let e : Fin 4 → Q := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  let d : Fin 4 → Q := ![⟨1,0,0,0⟩,⟨0,a⁻¹,0,0⟩,⟨0,0,b⁻¹,0⟩,⟨0,0,0,-(a*b)⁻¹⟩]
  let π : Q →ₗ[K] K := reₗ a 0 b
  have two : (2:K) ≠ 0 := NeZero.ne _
  have four : (4:K) ≠ 0 := by convert mul_ne_zero two two using 1; ring
  refine ⟨π,fun i=>(4:K)⁻¹ • e i,d,d,e,rfl,?_,?_⟩
  · intro x
    rcases x with ⟨x₀,x₁,x₂,x₃⟩
    ext <;> simp [Q,Fin.sum_univ_succ,e,d,π,reₗ,QuaternionAlgebra.algebraMap_eq,smul_eq_mul]
      <;> field_simp <;> ring
  · intro x
    rcases x with ⟨x₀,x₁,x₂,x₃⟩
    ext <;> simp [Q,Fin.sum_univ_succ,e,d,π,reₗ,re_mul,smul_eq_mul]
      <;> field_simp

end KaplanskyCentral

end

section

namespace KaplanskyCentral

theorem simple_of_averaging {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [Fintype ι]
    (π : A →ₗ[K] K) (l r h w : ι → A) (one : π 1 = 1)
    (avg : ∀x,∑i,l i*x*r i=algebraMap K A (π x)) (recover : ∀x,∑i, π (h i*x) • w i=x) :
    IsSimpleRing A ∧ Algebra.IsCentral K A := by
  classical
  have : Nontrivial A := nontrivial_of_ne 0 1 (fun h => zero_ne_one ((map_zero π).symm.trans ((congrArg π h).trans one)))
  constructor
  · apply isSimpleRing_iff_isTwoSided_imp.mpr
    refine ⟨inferInstance,?_⟩
    intro I two
    by_cases bot : I=⊥
    · exact Or.inl bot
    right
    obtain ⟨x,hx,x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
    have somei : ∃ i,π (h i*x) ≠ 0 := by
      by_contra! zero
      exact x0 (by simpa [zero] using (recover x).symm)
    obtain ⟨i,hi⟩ := somei
    apply I.eq_top_of_isUnit_mem (x:=algebraMap K A (π (h i*x))) _ ((isUnit_iff_ne_zero.mpr hi).map _)
    rw [←avg]
    exact I.sum_mem fun z _ => I.mul_mem_right _ (I.mul_mem_left _ (I.mul_mem_left _ hx))
  · constructor
    intro x hx
    refine ⟨π x,?_⟩
    have comm := Subalgebra.mem_center_iff.mp hx
    have base : ∑ i, l i * r i=1 := by simpa [one] using avg 1
    change algebraMap K A (π x)=x
    rw [←avg]
    calc
      _ = ∑ i,x*(l i*r i) := Finset.sum_congr rfl fun i _ => by rw [comm (l i),mul_assoc]
      _ = x := by rw [←Finset.mul_sum,base,mul_one]

end KaplanskyCentral

end
namespace KaplanskyCentral
open scoped TensorProduct

theorem quaternion_central_simple {K : Type*} [Field K] [NeZero (2:K)] (a b : K)
    (ha : a≠0) (hb : b≠0) : let Q := QuaternionAlgebra K a 0 b
    IsSimpleRing Q ∧ Algebra.IsCentral K Q := by
  obtain ⟨π,l,r,h,w,one,avg,rec⟩ := quaternion_averaging a b ha hb
  exact simple_of_averaging π l r h w one avg rec

end KaplanskyCentral

open scoped TensorProduct in
private theorem central_descend {K F A : Type} [Field K] [Field F] [Algebra K F]
    [Ring A] [Algebra K A] [Algebra.IsCentral F (F ⊗[K] A)] : Algebra.IsCentral K A := by
  constructor
  intro x hx
  have hz : (1:F) ⊗ₜ[K] x ∈ Subalgebra.center F (F ⊗[K] A) := by
    apply Subalgebra.mem_center_iff.mpr
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f a => simp [Algebra.TensorProduct.tmul_mul_tmul, Subalgebra.mem_center_iff.mp hx a]
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff F).mp hz
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:F) ≠ 0)
  let j := (TensorProduct.lid K A).toLinearMap.comp (π.rTensor A)
  refine ⟨π r, ?_⟩
  have h := congrArg j hr
  change j ((1:F) ⊗ₜ[K] x) = j (r ⊗ₜ[K] (1:A)) at h
  simpa [j, hπ, Algebra.algebraMap_eq_smul_one] using h.symm

private theorem center_division_from_matrix {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (n : ℕ) [NeZero n] [Algebra.IsCentral K (Matrix (Fin n) (Fin n) D)] : Algebra.IsCentral K D := by
  constructor
  intro x hx
  have mx : Matrix.scalarAlgHom (Fin n) K x ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
    rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
    exact ⟨x,hx,rfl⟩
  obtain ⟨r,hr⟩ := (Algebra.IsCentral.mem_center_iff K).mp mx
  exact ⟨r, by simpa [Matrix.algebraMap_matrix_apply] using
    (congrArg (fun m : Matrix (Fin n) (Fin n) D ↦ m 0 0) hr).symm⟩

private theorem possible_sizes {n d : ℕ} (h : 256 = n*n*d) (hn : 8 ≤ n) :
    (n = 8 ∧ d = 4) ∨ (n = 16 ∧ d = 1) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have hnn : n*n ≤ 256 := by
    calc n*n = n*n*1 := by simp
         _ ≤ n*n*d := Nat.mul_le_mul_left _ hd
         _ = _ := h.symm
  have hi : n ≤ 16 := by nlinarith
  interval_cases n <;> norm_num at * <;> omega

set_option maxHeartbeats 600000 in
private theorem quadratic_noncentral {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] (hdim : Module.finrank K D = 4) {x y : D} (hxy : x*y ≠ y*x) :
    ∃ r s : K, x*x = algebraMap K D r * x + algebraMap K D s := by
  classical
  let C := Subalgebra.centralizer K ({x} : Set D)
  have hy : y ∉ C := fun h ↦ hxy (((Subalgebra.mem_centralizer_iff _).mp h) x (by simp))
  have proper : C.toSubmodule ≠ ⊤ := fun e ↦ hy (show y ∈ C.toSubmodule by rw [e]; trivial)
  have lt : Module.finrank K C < 4 := (Submodule.finrank_lt proper).trans_eq hdim
  let _ : DivisionRing C := divisionRingOfFiniteDimensional K C
  let z : C := ⟨x, (Subalgebra.mem_centralizer_iff _).mpr (by simp)⟩
  have li : LinearIndependent K ![(1:C), z] := by
    apply (LinearIndependent.pair_iff' one_ne_zero).mpr
    intro a h
    have eq : algebraMap K D a = x := by
      simpa [Algebra.smul_def] using congrArg (fun t : C ↦ (t:D)) h
    exact hxy (eq ▸ Algebra.commutes a y)
  have lo : 2 ≤ Module.finrank K C := by simpa using li.fintype_card_le_finrank
  have hm := Module.finrank_mul_finrank K C D
  rw [hdim] at hm
  have dimC : Module.finrank K C = 2 := by
    by_contra hn
    rw [show Module.finrank K C = 3 by omega] at hm
    omega
  let f := Fintype.linearCombination K ![(1:C), z]
  have inj : Function.Injective f := (linearIndependent_iff_injective_fintypeLinearCombination).mp li
  have sur : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa [Module.finrank_pi] using dimC.symm)
      (f := f)).mp inj
  obtain ⟨w, hw⟩ := sur (z*z)
  refine ⟨w 1, w 0, ?_⟩
  have heq : w 0 • (1:C) + w 1 • z = z*z := by
    simpa [f, Fintype.linearCombination_apply, Fin.sum_univ_two] using hw
  have hd := congrArg (fun t : C ↦ (t:D)) heq.symm
  change x*x = w 0 • (1:D) + w 1 • x at hd
  simpa only [Algebra.smul_def, mul_one, add_comm] using hd

private theorem iso_of_basis {K A : Type} [Field K] [NeZero (2 : K)] [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] {p q : K} (hp : p ≠ 0) (hq : q ≠ 0)
    (B : QuaternionAlgebra.Basis A p 0 q) (hd : Module.finrank K A = 4) :
    Nonempty (A ≃ₐ[K] QuaternionAlgebra K p 0 q) := by
  let _ := (KaplanskyCentral.quaternion_central_simple p q hp hq).1
  let f := B.liftHom
  have inj := f.toRingHom.injective
  have sur : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [QuaternionAlgebra.finrank_eq_four, hd]) (f := f.toLinearMap)).mp inj
  exact ⟨(AlgEquiv.ofBijective f ⟨inj, sur⟩).symm⟩

private theorem split_quaternion (K : Type) [Field K] [NeZero (2 : K)] :
    Nonempty (Matrix (Fin 2) (Fin 2) K ≃ₐ[K] QuaternionAlgebra K 1 0 1) := by
  let i : Matrix (Fin 2) (Fin 2) K := !![1,0;0,-1]
  let j : Matrix (Fin 2) (Fin 2) K := !![0,1;1,0]
  apply iso_of_basis one_ne_zero one_ne_zero (⟨i, j, i*j, ?_, ?_, rfl, ?_⟩)
    (by simp [Module.finrank_matrix])
  all_goals ext x y; fin_cases x <;> fin_cases y <;>
    simp [i, j, Matrix.mul_apply, Fin.sum_univ_two]

private theorem degree_one_finish {K D A : Type} [Field K] [NeZero (2 : K)] [DivisionRing D]
    [Ring A] [Algebra K A] [Algebra K D] (h : Module.finrank K D = 1)
    (ψ : A ≃ₐ[K] Matrix (Fin 16) (Fin 16) D) :
    Nonempty (A ≃ₐ[K] Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K 1 0 1)) := by
  obtain ⟨E⟩ := split_quaternion K
  let d := (AlgEquiv.ofBijective (Algebra.ofId K D)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)).symm
  exact ⟨ψ.trans <| d.mapMatrix.trans <| (Matrix.reindexAlgEquiv K K
    (finProdFinEquiv (m := 8) (n := 2))).symm.trans <|
    (Matrix.compAlgEquiv (Fin 8) (Fin 2) K K).symm.trans E.mapMatrix⟩

private theorem degree_four_quaternion {K D : Type} [Field K] [NeZero (2 : K)]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (dim : Module.finrank K D = 4) :
    ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ Nonempty (D ≃ₐ[K] QuaternionAlgebra K p 0 q) := by
  let f := algebraMap K D
  have hn : ∃ x y : D, x*y ≠ y*x := by
    by_contra! h
    have onto : Function.Surjective f := by
      intro x
      obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff K).mp
        (Subalgebra.mem_center_iff.mpr (fun z ↦ h z x))
      exact ⟨c, hc.symm⟩
    have := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨f.injective, onto⟩
    omega
  obtain ⟨x, y, hxy⟩ := hn
  obtain ⟨r, s, hxx⟩ := quadratic_noncentral dim hxy
  let t := r / 2
  let i := x - f t
  let p := s + t*t
  have hr : f r = f t + f t := by rw [← map_add]; congr 1; dsimp [t]; field_simp; ring
  have hxx' : x*x = f r*x + f s := hxx
  have hct (z : D) : z * f t = f t * z := (Algebra.commutes t z).symm
  have his : i*i = f p := by
    simp only [i, p, sub_mul, mul_sub, hct x, hxx', hr, add_mul, map_add, map_mul]
    abel
  have hiy : i*y ≠ y*i := by
    intro he
    apply hxy
    have H : x*y - f t*y = y*x - f t*y := by simpa only [i, sub_mul, mul_sub, hct y] using he
    simpa only [sub_add_cancel] using congrArg (· + f t*y) H
  have hi : i ≠ 0 := by rintro h; simp [h] at hiy
  let j := i*y-y*i
  have hj : j ≠ 0 := sub_ne_zero.mpr hiy
  have anti : i*j = -(j*i) := by
    change i*(i*y-y*i) = -((i*y-y*i)*i)
    rw [mul_sub i (i*y) (y*i), sub_mul (i*y) (y*i) i, ← mul_assoc i i y, mul_assoc y i i, his, Algebra.commutes p y]
    noncomm_ring
  let _ : NeZero (2 : D) := NeZero.nat_of_injective (n := 2) f.injective
  have nij : i*j ≠ j*i := by
    intro h
    have z : (2:D)*(j*i) = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (h.symm.trans anti)
    exact mul_ne_zero (NeZero.ne _) (mul_ne_zero hj hi) z
  obtain ⟨u, q, hjj⟩ := quadratic_noncentral dim (Ne.symm nij)
  have hjj' : j*j = f u*j + f q := hjj
  have commute_sq : i*(j*j) = j*j*i := by
    rw [← mul_assoc i, anti, neg_mul, mul_assoc j i j, anti, mul_neg, neg_neg, mul_assoc]
  have hzero : f u * (i*j-j*i) = 0 := by
    rw [hjj', mul_add, add_mul, ← mul_assoc i, ← Algebra.commutes u i, mul_assoc,
      mul_assoc (f u), ← Algebra.commutes q i] at commute_sq
    rw [mul_sub, sub_eq_zero]
    exact add_right_cancel commute_sq
  have hu := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr nij)
  have hjs : j*j = f q := by simpa only [hu, zero_mul, zero_add] using hjj'
  have hp : p ≠ 0 := by rintro h; exact mul_ne_zero hi hi (his.trans (h ▸ map_zero f))
  have hq : q ≠ 0 := by rintro h; exact mul_ne_zero hj hj (hjs.trans (h ▸ map_zero f))
  refine ⟨p, q, hp, hq, iso_of_basis hp hq ⟨i,j,i*j,?_,?_,rfl,?_⟩ dim⟩
  · simpa only [zero_smul, add_zero, Algebra.algebraMap_eq_smul_one, f] using his
  · simpa only [Algebra.algebraMap_eq_smul_one, f] using hjs
  · simpa only [zero_smul, zero_sub, neg_neg] using (congrArg Neg.neg anti).symm

open scoped TensorProduct
set_option maxHeartbeats 900000 in
theorem clifford_index_preserved : IzhboldinQuadric.H3 := by
  intro K _ _ a ha hana hpf hc b hb R L δ Q p q hp hq
  have hnsq : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨IzhboldinQuadric.quadric_radicand_not_sq b
      (IzhboldinQuadric.anisotropic_ten_coeff_ne_zero b hb)⟩
  let _ : Field Q := inferInstance
  constructor
  intro e
  let V := Fin 8 → QuaternionAlgebra Q p 0 q
  let rep := (quaternionAction p q).comp e.toAlgHom
  let ρ := restrictedEvenAction (K := L) (F := Q) (fun i ↦ algebraMap K L (a i)) rep
  have hdim : Module.finrank L V = 64 := by
    rw [← Module.finrank_mul_finrank L Q V, QuadraticAlgebra.finrank_eq_two, column_dimension]
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let _ : Invertible (2 : L) := invertibleOfNonzero
    (NeZero.nat_of_injective (n := 2) (algebraMap K L).injective).out
  let _ : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) (algebraMap K Q).injective
  let A := CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)
  let S := QuaternionAlgebra Q p 0 q
  obtain ⟨hS, cenS⟩ := KaplanskyCentral.quaternion_central_simple p q hp hq
  let E : (Q ⊗[K] A) ≃ₐ[Q] Matrix (Fin 8) (Fin 8) S := (diagonalEvenEquiv a).trans e
  have dimA : Module.finrank K A = 256 := by
    have h := E.toLinearEquiv.finrank_eq
    simpa only [Module.finrank_baseChange, Module.finrank_matrix, Fintype.card_fin,
      S, QuaternionAlgebra.finrank_eq_four] using h
  let _ : Module.Finite K A := Module.finite_of_finrank_pos (by omega)
  let _ : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  let _ : IsSimpleRing (Q ⊗[K] A) := IsSimpleRing.of_ringEquiv E.symm.toRingEquiv inferInstance
  let _ : IsSimpleRing A := simple_descend (K := K) (F := Q)
  let _ : IsArtinianRing A := isArtinian_of_tower K inferInstance
  obtain ⟨n, hn, D, divD, algD, fdD, ⟨ψ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have calcDim := ψ.toLinearEquiv.finrank_eq
  rw [dimA, Module.finrank_matrix, Fintype.card_fin] at calcDim
  let inc : D →ₐ[K] A := ψ.symm.toAlgHom.comp (Matrix.scalarAlgHom (Fin n) K)
  let B := L ⊗[K] D
  let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
    K L D (algebraMap K L).injective
  let _ : NoZeroDivisors B := rat_domain
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional L B
  let rL : B →ₐ[L] Module.End L V := ρ.comp ((diagonalEvenEquiv a).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id L L) inc))
  let _ : Module.Finite L V := Module.finite_of_finrank_pos (by omega)
  have dimD := dim_le_of_rep rL
  rw [hdim, Module.finrank_baseChange] at dimD
  let C := Q ⊗[K] D
  let _ : Nontrivial C := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
    K Q D (algebraMap K Q).injective
  let _ : NoZeroDivisors C := division_small_chart (A := D) (by omega) b
    (IzhboldinQuadric.anisotropic_ten_coeff_ne_zero b hb)
  let _ : IsDomain C := NoZeroDivisors.to_isDomain C
  let _ : DivisionRing C := divisionRingOfFiniteDimensional Q C
  let f : Matrix (Fin 8) (Fin 8) S →ₐ[Q] Matrix (Fin n) (Fin n) C :=
    (matrixExtend n).comp ((Algebra.TensorProduct.map (AlgHom.id Q Q) ψ.toAlgHom).comp E.symm.toAlgHom)
  have hn8 : 8 ≤ n := matrix_size_bound f.toRingHom f.toRingHom.injective
  let _ : Algebra.IsCentral Q (Q ⊗[K] A) := Algebra.IsCentral.of_algEquiv Q _ _ E.symm
  let _ : Algebra.IsCentral K A := central_descend (F := Q)
  let _ : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) := Algebra.IsCentral.of_algEquiv K _ _ ψ
  let _ : Algebra.IsCentral K D := center_division_from_matrix n
  rcases possible_sizes calcDim hn8 with ⟨rfl, hd4⟩ | ⟨rfl, hd1⟩
  · obtain ⟨u, v, hu, hv, ⟨θ⟩⟩ := degree_four_quaternion hd4
    exact (hc u v hu hv).false (ψ.trans θ.mapMatrix)
  · obtain ⟨θ⟩ := degree_one_finish hd1 ψ
    exact (hc 1 1 one_ne_zero one_ne_zero).false θ


end IzhboldinPreservation

namespace IzhboldinTower

/-- Specialize the tower using preservation of the even Clifford index. -/
theorem from_anisotropy_and_pfister (anisotropy : IzhboldinQuadric.H1)
    (pfister : IzhboldinQuadric.H2) : izhboldin :=
  from_quadric_inputs anisotropy pfister IzhboldinPreservation.clifford_index_preserved

#print axioms IzhboldinPreservation.clifford_index_preserved
#print axioms from_anisotropy_and_pfister
end IzhboldinTower

/-!
# A pure-subform reduction for Izhboldin's theorem

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Adapted under Apache-2.0. See `SmallPlanes/LICENSE`.

The argument uses the quadric chart formalized in this file from
https://github.com/lefttosolve2/open-math-agents/pull/111384
(revision 95136c994c4f2a3e778fb8587d4e4164c2d31cc7).
The pure-frame reduction, octonion identities and double-form normalization
are from @deepqntm's submission at
https://github.com/lefttosolve2/open-math-agents/pull/181970
(revision bb58e00054ab456ad42dd4a0eeee376c52625bbf).
This section renames declarations and combines the proofs with the tower above.

A similarity of a diagonal nine-dimensional form into a four-fold Pfister form
produces eight vectors in the pure subform with prescribed scalar products.
The final tower reduction takes the polynomial anisotropy condition and exclusion
of the pure frame over the quadric function field as hypotheses.
-/

namespace IzhboldinAlternative

variable {K I : Type} [Field K] [Fintype I]

/-- Generalized octonion multiplication and its conjugate compose the three-fold
Pfister norm and are adjoint for its diagonal pairing. -/
def OctonionComposition : Prop :=
  ∀ (F : Type) [Field F] (a b c : F),
    let w : Fin 8 → F := ![1, a, b, a*b, c, a*c, b*c, a*b*c]
    let B (x y : Fin 8 → F) := ∑ i, w i * x i * y i
    let e : Fin 8 → F := Pi.single 0 1
    ∀ z : Fin 8 → F, ∃ l r : (Fin 8 → F) →ₗ[F] (Fin 8 → F),
      l e = z ∧ r z = B z z • e ∧
      (∀ x, B (l x) (l x) = B z z * B x x) ∧
      (∀ x, B (r x) (r x) = B z z * B x x) ∧
      ∀ x y, B x (r y) = B (l x) y

/-- A vector of nonzero norm in the double of a composition form can be sent to
the distinguished unit by a similarity. Its multiplier is the inverse norm. -/
def DoubleNormalization : Prop :=
  ∀ (F J : Type) [Field F] [Fintype J] (w e : J → F),
    let B (x y : J → F) := ∑ i, w i * x i * y i
    let D (t : F) (x : (J → F) × (J → F)) := B x.1 x.1 + t * B x.2 x.2
    (∀ z : J → F, ∃ l r : (J → F) →ₗ[F] (J → F),
      l e = z ∧ r z = B z z • e ∧
      (∀ x, B (l x) (l x) = B z z * B x x) ∧
      (∀ x, B (r x) (r x) = B z z * B x x) ∧
      ∀ x y, B x (r y) = B (l x) y) →
    ∀ t : F, t ≠ 0 → ∀ v, D t v ≠ 0 →
      ∃ g : ((J → F) × (J → F)) →ₗ[F] ((J → F) × (J → F)),
        g v = (e, 0) ∧ ∀ x, D t v * D t (g x) = D t x

/-- Over the quadric function field, rule out an eight-vector frame in the pure
part of a four-fold Pfister form. Its Gram matrix, scaled by the first coefficient
of the nine-form, must be diagonal with the other eight coefficients. -/
def PureFrameObstruction : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ (u : Fin 4 → Q), (∀ j, u j ≠ 0) →
        let w : Fin 8 → Q := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
        let B (x y : Fin 8 → Q) := ∑ k, w k * x k * y k
        ∀ V : Fin 8 → ((Fin 8 → Q) × (Fin 8 → Q)), (∀ i, (V i).1 0 = 0) →
          ¬ ∀ i j, algebraMap K Q (a 0) *
            (B (V i).1 (V j).1 + u 0 * B (V i).2 (V j).2) =
              if i = j then algebraMap K Q (a i.succ) else 0

namespace PfisterOctonion

variable {F I : Type} [Field F] [Fintype I]

private def dot (w x y : I → F) : F := ∑ i, w i * x i * y i

private def weights (a b c : F) : Fin 8 → F := ![1, a, b, a*b, c, a*c, b*c, a*b*c]

private def unitVec (F : Type) [Field F] : Fin 8 → F := Pi.single 0 1

/-- Left multiplication in the basis obtained by three Cayley–Dickson doublings,
with successive generator squares `-a`, `-b`, `-c`. -/
private def leftMatrix (a b c : F) (z : Fin 8 → F) : Matrix (Fin 8) (Fin 8) F :=
  !![z 0, -a*z 1, -b*z 2, -a*b*z 3, -c*z 4, -a*c*z 5, -b*c*z 6, -a*b*c*z 7;
     z 1, z 0, -b*z 3, b*z 2, -c*z 5, c*z 4, b*c*z 7, -b*c*z 6;
     z 2, a*z 3, z 0, -a*z 1, -c*z 6, -a*c*z 7, c*z 4, a*c*z 5;
     z 3, -z 2, z 1, z 0, -c*z 7, c*z 6, -c*z 5, c*z 4;
     z 4, a*z 5, b*z 6, a*b*z 7, z 0, -a*z 1, -b*z 2, -a*b*z 3;
     z 5, -z 4, b*z 7, -b*z 6, z 1, z 0, b*z 3, -b*z 2;
     z 6, -a*z 7, -z 4, a*z 5, z 2, -a*z 3, z 0, a*z 1;
     z 7, z 6, -z 5, -z 4, z 3, z 2, -z 1, z 0]

private def conjugate (z : Fin 8 → F) : Fin 8 → F :=
  ![z 0, -z 1, -z 2, -z 3, -z 4, -z 5, -z 6, -z 7]

private def leftMul (a b c : F) (z : Fin 8 → F) := (leftMatrix a b c z).mulVecLin

private lemma conjugate_norm (a b c : F) (z : Fin 8 → F) :
    dot (weights a b c) (conjugate z) (conjugate z) = dot (weights a b c) z z := by
  simp [dot, conjugate, Fin.sum_univ_succ]

private lemma left_unit (a b c : F) (z : Fin 8 → F) :
    leftMul a b c z (unitVec F) = z := by
  change (leftMatrix a b c z).mulVec (Pi.single 0 1) = z
  rw [Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 3200000 in
private lemma adjoint (a b c : F) (z x y : Fin 8 → F) :
    dot (weights a b c) x (leftMul a b c (conjugate z) y) =
      dot (weights a b c) (leftMul a b c z x) y := by
  simp [leftMul, Matrix.mulVec, dotProduct, dot,
    weights, leftMatrix, conjugate, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 4800000 in
private lemma conj_left_cancel (a b c : F) (z x : Fin 8 → F) :
    leftMul a b c (conjugate z) (leftMul a b c z x) = dot (weights a b c) z z • x := by
  funext i
  fin_cases i <;>
    simp [leftMul, Matrix.mulVec, dotProduct, dot,
      weights, leftMatrix, conjugate, Fin.sum_univ_succ] <;> ring

private lemma norm_left (a b c : F) (z x : Fin 8 → F) :
    dot (weights a b c) (leftMul a b c z x) (leftMul a b c z x) =
      dot (weights a b c) z z * dot (weights a b c) x x := by
  rw [← adjoint, conj_left_cancel]
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PfisterOctonion

open PfisterOctonion in
theorem octonion_composition : OctonionComposition := by
  dsimp only [OctonionComposition]
  intro F _ a b c z
  refine ⟨leftMul a b c z, leftMul a b c (conjugate z), left_unit a b c z,
    ?_, norm_left a b c z, ?_, adjoint a b c z⟩
  · have h := conj_left_cancel a b c z (unitVec F)
    rw [left_unit] at h
    simpa only [dot, weights, unitVec] using h
  · intro x
    exact (norm_left a b c (conjugate z) x).trans (by rw [conjugate_norm]; rfl)

namespace PfisterDouble

variable {F J : Type} [Field F] [Fintype J]

private def dot (w x y : J → F) : F := ∑ i, w i * x i * y i

/-- Pairing on the orthogonal sum of a form and its scalar multiple. -/
private def doubleDot (w : J → F) (t : F) (v v' : (J → F) × (J → F)) : F :=
  dot w v.1 v'.1 + t * dot w v.2 v'.2

private def HasComposition (w e : J → F) : Prop :=
  ∀ z : J → F, ∃ l r : (J → F) →ₗ[F] (J → F),
    l e = z ∧ r z = dot w z z • e ∧
    (∀ x, dot w (l x) (l x) = dot w z z * dot w x x) ∧
    (∀ x, dot w (r x) (r x) = dot w z z * dot w x x) ∧
    ∀ x y, dot w x (r y) = dot w (l x) y

private theorem dot_smul_sq (w x : J → F) (s : F) :
    dot w (s • x) (s • x) = s ^ 2 * dot w x x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem dot_axpy (w x y : J → F) (s : F) :
    dot w (x + s • y) (x + s • y) =
      dot w x x + 2 * s * dot w x y + s ^ 2 * dot w y y := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem dot_comm (w x y : J → F) : dot w x y = dot w y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- First normalize the left component by conjugation. In these coordinates
the vector is `(e,z)`, where an octonionic block rotation cancels `z`. -/
private theorem normalizeLeft (w e : J → F)
    (comp : HasComposition w e) (t : F) (p q : J → F)
    (hp : dot w p p ≠ 0) (hv : doubleDot w t (p,q) (p,q) ≠ 0) :
    ∃ g : ((J → F) × (J → F)) →ₗ[F] ((J → F) × (J → F)),
      g (p,q) = (e,0) ∧ ∀ x, doubleDot w t (p,q) (p,q) *
        doubleDot w t (g x) (g x) = doubleDot w t x x := by
  obtain ⟨_, r, _, hr, _, hnr, _⟩ := comp p
  let C := (dot w p p)⁻¹ • r
  have hCp : C p = e := by simp [C, hr, smul_smul, hp]
  have hC (x : J → F) : dot w (C x) (C x) = dot w x x / dot w p p := by
    change dot w ((dot w p p)⁻¹ • r x) ((dot w p p)⁻¹ • r x) = _
    rw [dot_smul_sq, hnr]
    field_simp
  let z := C q
  obtain ⟨L, R, hL, hR, hNL, hNR, adj⟩ := comp z
  let d := 1 + t * dot w z z
  have hdv : dot w p p * d = doubleDot w t (p,q) (p,q) := by
    dsimp only [d, z, doubleDot]
    rw [hC]
    field_simp
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (hdv ▸ hv)).2
  let P := LinearMap.fst F (J → F) (J → F)
  let Q := LinearMap.snd F (J → F) (J → F)
  let rotation := (P + t • R.comp Q).prod (Q - L.comp P)
  have hrot (x y : J → F) :
      doubleDot w t (rotation (x,y)) (rotation (x,y)) =
        d * doubleDot w t (x,y) (x,y) := by
    change dot w (x + t • R y) (x + t • R y) + t * dot w (y - L x) (y - L x) = _
    rw [show y - L x = y + (-1 : F) • L x by simp [sub_eq_add_neg],
      dot_axpy, dot_axpy, hNR, hNL, adj, dot_comm w y (L x)]
    dsimp only [d, doubleDot]
    ring
  let g := d⁻¹ • rotation.comp ((C.comp P).prod (C.comp Q))
  refine ⟨g, ?_, ?_⟩
  · have hfirst : e + t • (dot w z z • e) = d • e := by
      rw [smul_smul, show d = 1 + t * dot w z z from rfl, add_smul, one_smul]
    apply Prod.ext
    · change d⁻¹ • (C p + t • R (C q)) = e
      rw [hCp, show C q = z from rfl, hR, hfirst, smul_smul, inv_mul_cancel₀ hd, one_smul]
    · change d⁻¹ • (C q - L (C p)) = 0
      rw [hCp, hL, show C q = z from rfl, sub_self, smul_zero]
  · rintro ⟨x,y⟩
    let v := rotation (C x,C y)
    change doubleDot w t (p,q) (p,q) *
      (dot w (d⁻¹ • v.1) (d⁻¹ • v.1) + t * dot w (d⁻¹ • v.2) (d⁻¹ • v.2)) = _
    rw [dot_smul_sq, dot_smul_sq, ← hdv]
    have h := hrot (C x) (C y)
    change dot w v.1 v.1 + t * dot w v.2 v.2 =
      d * (dot w (C x) (C x) + t * dot w (C y) (C y)) at h
    rw [hC, hC] at h
    change _ = dot w x x + t * dot w y y
    field_simp [hd, hp] at h ⊢
    linear_combination h

end PfisterDouble

open PfisterDouble in
theorem double_normalization : DoubleNormalization := by
  dsimp only [DoubleNormalization]
  intro F J _ _ w e comp t ht v hv
  change PfisterDouble.doubleDot w t v v ≠ 0 at hv
  change ∃ g : ((J → F) × (J → F)) →ₗ[F] ((J → F) × (J → F)), g v = (e,0) ∧
    ∀ x, doubleDot w t v v * doubleDot w t (g x) (g x) = doubleDot w t x x
  obtain ⟨p,q⟩ := v
  by_cases hp : dot w p p = 0
  · have hq : dot w q q ≠ 0 := by
      intro hq
      exact hv (by simp [doubleDot, hp, hq])
    let P := LinearMap.fst F (J → F) (J → F)
    let Q := LinearMap.snd F (J → F) (J → F)
    let swap := (t • Q).prod P
    have hs (x y : J → F) : doubleDot w t (swap (x,y)) (swap (x,y)) =
        t * doubleDot w t (x,y) (x,y) := by
      change dot w (t • y) (t • y) + t * dot w x x = _
      rw [dot_smul_sq]
      dsimp only [doubleDot]
      ring
    obtain ⟨g, hgv, hg⟩ := PfisterDouble.normalizeLeft w e comp t (t • q) p
      (by rw [dot_smul_sq]; exact mul_ne_zero (pow_ne_zero 2 ht) hq)
      (by change doubleDot w t (swap (p,q)) (swap (p,q)) ≠ 0
          rw [hs]; exact mul_ne_zero ht hv)
    refine ⟨g.comp swap, hgv, ?_⟩
    rintro ⟨x,y⟩
    have h := hg (swap (x,y))
    change doubleDot w t (swap (p,q)) (swap (p,q)) * _ = _ at h
    rw [hs, hs] at h
    apply mul_left_cancel₀ ht
    simpa only [mul_assoc, LinearMap.comp_apply] using h
  · exact PfisterDouble.normalizeLeft w e comp t p q hp hv

section

private lemma diag_polar (w x y : I → K) :
    (∑ i, w i * (x + y) i * (x + y) i) =
      (∑ i, w i * x i * x i) + 2 * (∑ i, w i * x i * y i) + ∑ i, w i * y i * y i := by
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma basis_dot (a : Fin 9 → K) (i j : Fin 9) :
    (∑ k, a k * (Pi.single i (1 : K) : Fin 9 → K) k * (Pi.single j (1 : K) : Fin 9 → K) k) =
      if i = j then a i else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply, mul_ite]
  · simp [Pi.single_apply, mul_ite, h, Ne.symm h]

/-- Separate the Boolean coordinates of the four-fold Pfister form into two
octets. The first Boolean slot supplies the scalar on the second summand. -/
private lemma split_norm (u : Fin 4 → K) :
    let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
    let B (x y : Fin 8 → K) := ∑ i, w i * x i * y i
    ∃ halves : ((Fin 4 → Bool) → K) →ₗ[K] ((Fin 8 → K) × (Fin 8 → K)),
      ∀ y, B (halves y).1 (halves y).1 + u 0 * B (halves y).2 (halves y).2 =
        ∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * y s ^ 2 := by
  dsimp only
  let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
  let bits (p : Bool × Fin 8) : Fin 4 → Bool :=
    Fin.cons p.1 (![![false, false, false],
      ![true, false, false],
      ![false, true, false],
      ![true, true, false],
      ![false, false, true],
      ![true, false, true],
      ![false, true, true],
      ![true, true, true]] p.2)
  let E : (Bool × Fin 8) ≃ (Fin 4 → Bool) := Equiv.ofBijective bits (by decide +kernel)
  have weight (s : Bool) (i : Fin 8) : (∏ j, if bits (s,i) j then u j else 1) =
      (if s then u 0 else 1) * w i := by
    cases s <;> fin_cases i <;> simp [bits, w, Fin.prod_univ_four] <;> ring
  refine ⟨(LinearMap.funLeft K K (fun i => bits (false,i))).prod
    (LinearMap.funLeft K K (fun i => bits (true,i))), ?_⟩
  intro y
  let f (s : Fin 4 → Bool) := (∏ j, if s j then u j else 1) * y s ^ 2
  rw [← E.sum_comp f]
  change (∑ i, w i * y (bits (false,i)) * y (bits (false,i))) +
    u 0 * (∑ i, w i * y (bits (true,i)) * y (bits (true,i))) =
    ∑ p : Bool × Fin 8, (∏ j, if bits p j then u j else 1) * y (bits p) ^ 2
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [weight, pow_two, Finset.mul_sum, mul_assoc, add_comm]

/-- Normalize the image of the first basis vector, then polarize the isometry
on the remaining basis vectors. Orthogonality to the unit kills one coordinate. -/
theorem pure_frame [NeZero (2 : K)]
    (a : Fin 9 → K) (ha : a 0 ≠ 0) (c : K) (hc : c ≠ 0)
    (u : Fin 4 → K) (ht : u 0 ≠ 0)
    (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K))
    (hT : ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s)^2) =
      c * ∑ i, a i * x i^2) :
    let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
    let B (x y : Fin 8 → K) := ∑ i, w i * x i * y i
    ∃ V : Fin 8 → ((Fin 8 → K) × (Fin 8 → K)),
      (∀ i, (V i).1 0 = 0) ∧ ∀ i j, a 0 *
        (B (V i).1 (V j).1 + u 0 * B (V i).2 (V j).2) =
          if i = j then a i.succ else 0 := by
  dsimp only
  let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
  let dot {n : ℕ} (k x y : Fin n → K) := ∑ i, k i * x i * y i
  let B (v v' : (Fin 8 → K) × (Fin 8 → K)) :=
    dot w v.1 v'.1 + u 0 * dot w v.2 v'.2
  obtain ⟨halves, split⟩ := split_norm u
  let A := halves.comp T
  have hA (x : Fin 9 → K) : B (A x) (A x) = c * dot a x x := by
    exact (split (T x)).trans ((hT x).trans (by simp only [dot, pow_two, mul_assoc]))
  let e (i : Fin 9) : Fin 9 → K := Pi.single i 1
  have h0 : B (A (e 0)) (A (e 0)) = c * a 0 := by
    rw [hA, show dot a (e 0) (e 0) = _ from basis_dot a 0 0, if_pos rfl]
  have hv : B (A (e 0)) (A (e 0)) ≠ 0 := h0.trans_ne (mul_ne_zero hc ha)
  obtain ⟨g, hg, scaling⟩ := double_normalization K (Fin 8) w (Pi.single 0 1)
    (octonion_composition K (u 1) (u 2) (u 3)) (u 0) ht (A (e 0))
    hv
  let G := g.comp A
  have hG (x : Fin 9 → K) : a 0 * B (G x) (G x) = dot a x x := by
    have h : B (A (e 0)) (A (e 0)) * B (G x) (G x) = B (A x) (A x) := scaling (A x)
    rw [h0, hA, mul_assoc] at h
    exact mul_left_cancel₀ hc h
  have polar (x y : Fin 9 → K) :
      a 0 * B (G x) (G y) = dot a x y := by
    have h := hG (x + y)
    have dup (p q : (Fin 8 → K) × (Fin 8 → K)) :
        B (p + q) (p + q) = B p p + 2 * B p q + B q q := by
      dsimp only [B, dot, Prod.fst_add, Prod.snd_add]
      rw [diag_polar, diag_polar]
      ring
    rw [map_add, dup] at h
    change _ = ∑ i, a i * (x+y) i * (x+y) i at h
    rw [diag_polar] at h
    apply mul_left_cancel₀ (NeZero.ne (2 : K))
    dsimp only [dot] at *
    linear_combination h - hG x - hG y
  refine ⟨fun i => G (e i.succ), ?_, ?_⟩
  · intro i
    have h := polar (e 0) (e i.succ)
    have unit_pair (v : (Fin 8 → K) × (Fin 8 → K)) : B (Pi.single 0 1,0) v = v.1 0 := by
      simp [B, dot, Pi.single_apply, mul_ite, ite_mul, w]
    rw [show G (e 0) = (Pi.single 0 1, 0) from hg, unit_pair, show dot a (e 0) (e i.succ) = _ from basis_dot a 0 i.succ,
      if_neg (Fin.succ_ne_zero i).symm] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  · intro i j
    simpa only [e, dot, basis_dot, Fin.succ_inj] using polar (e i.succ) (e j.succ)

end

set_option maxHeartbeats 2000000 in
theorem preserves_non_pfister : PureFrameObstruction → IzhboldinQuadric.H2 := by
  intro obstruction K _ _ a ha an np cl b hb R L δ Q
  have bn := IzhboldinQuadric.anisotropic_ten_coeff_ne_zero b hb
  have : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨IzhboldinQuadric.quadric_radicand_not_sq b bn⟩
  let _ : Field Q := inferInstanceAs (Field (QuadraticAlgebra L δ 0))
  have nz {x : K} (hx : x ≠ 0) : algebraMap K Q x ≠ 0 := by
    rw [← map_zero (algebraMap K Q)]
    exact (algebraMap K Q).injective.ne hx
  have : NeZero (2 : Q) := ⟨by simpa only [map_ofNat] using nz (NeZero.ne (2 : K))⟩
  intro c hc u hu M hM
  let d := fun i => algebraMap K Q (a i)
  let w := fun s : Fin 4 → Bool => ∏ j, if s j then u j else 1
  let T := Matrix.mulVecLin (M : Matrix (Fin 4 → Bool) (Fin 9) Q)
  have hT (x : Fin 9 → Q) :
      (∑ s, w s * (T x s)^2) = c * ∑ i, d i * x i^2 :=
    IzhboldinQuadric.form_of_gram d w c M hM x
  obtain ⟨V, hunit, hgram⟩ := pure_frame
    (fun i => algebraMap K Q (a i)) (nz (ha 0))
    c hc u (hu 0) T hT
  exact obstruction K a ha an np cl b hb u hu V hunit hgram

/-- Given the polynomial obstruction to isotropy and the pure-frame obstruction,
the field supplied by the tower has $u$-invariant nine. -/
theorem from_anisotropy_and_pure_frame (anisotropy : IzhboldinQuadric.H1)
    (obstruction : PureFrameObstruction) : IzhboldinTower.izhboldin :=
  IzhboldinTower.from_anisotropy_and_pfister anisotropy (preserves_non_pfister obstruction)

#print axioms from_anisotropy_and_pure_frame
#print axioms octonion_composition
#print axioms double_normalization
#print axioms pure_frame
#print axioms preserves_non_pfister
end IzhboldinAlternative
