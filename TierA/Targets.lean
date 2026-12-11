import Mathlib

/-!
Copyright 2025–2026 The Formal Conjectures Authors.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0

The four named target definitions and their mathematical predicates are adapted from
google-deepmind/formal-conjectures at e1528c85e79cbeb98f16943eeef9079c068c79e7.
The tree-packing specialization adapts Bondyboy2001's reduction R1 at
lefttosolve2/open-math-agents revision 0004eb3b27c9d0678cf58af65344df03e114a3d2.
The quadratic-form criterion is from the catalogue's Izhboldin R1 reduction,
credited to treybeathard-jpg; revision 4c65baed683e23d264cc2a2eae6a0159bb39947e.
This adaptation states outstanding goals as propositions and separates their
proofs from the derived lemmas. See SmallPlanes/LICENSE for the license text.
-/

namespace TierATargets

open Configuration Filter SimpleGraph
open scoped Classical BigOperators

def projectivePlaneThroughEleven : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L],
    ∀ pp : ProjectivePlane P L, pp.order ≤ 11 → IsPrimePow pp.order

def twentyFiveVertexCut : Prop :=
  ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 25)),
    H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

def almostLinearDegree : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
    IsPacking n (Set.Icc 2 n) T

def anisotropicDims (F : Type*) [Field F] : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}

def izhboldin : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (anisotropicDims F) 9

theorem sum_Icc_two_sub_one (n : ℕ) : ∑ k ∈ Finset.Icc 2 n, (k - 1) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h | h
    · interval_cases n
      simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih,
        show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
        Nat.choose_one_right]
      omega

/-- The complete-host instance of the general tree-packing theorem of Allen, Böttcher,
Clemens, Hladký, Piguet, and Taraz, with a fixed margin around the medium-sized trees.
This permits arbitrary families of sizes, with only the total edge budget constrained. -/
def largeFamilyPacking : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ S, 1 ≤ k ∧ k ≤ n ∧ (T k).IsTree) →
      (∀ k ∈ S, ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
      (∑ k ∈ S, (T k).edgeFinset.card) ≤
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card →
      5 * n ≤ 8 * (S.filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)).card →
        IsPacking n (S : Set ℕ) T

/-- A full interval of tree sizes contains sufficiently many medium-sized trees. -/
def manyMediumTrees : Prop := ∀ᶠ n : ℕ in atTop,
  5 * n ≤ 8 * ((Finset.Icc 2 n).filter
    (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)).card

theorem medium_trees_eventually : manyMediumTrees := by
  apply Filter.eventually_atTop.2
  refine ⟨64, ?_⟩
  intro n hn
  have hs : Finset.Icc (n / 8 + 1) (7 * n / 8) ⊆
      (Finset.Icc 2 n).filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n) := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    constructor
    · constructor <;> omega
    · constructor <;> omega
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  omega

theorem almostLinearDegree_of_largeFamilyPacking : largeFamilyPacking → almostLinearDegree := by
  rintro ⟨c, hc, hpack⟩
  have hmedium := medium_trees_eventually
  refine ⟨c, hc, ?_⟩
  filter_upwards [hpack, hmedium] with n hp hm
  intro T hT
  have hpack' := hp (Finset.Icc 2 n) T
  have hcoe : ((Finset.Icc 2 n : Finset ℕ) : Set ℕ) = Set.Icc 2 n := by
    ext k
    simp
  rw [← hcoe]
  apply hpack'
  · intro k hk
    have hkn := Finset.mem_Icc.mp hk
    exact ⟨by omega, hkn.2, (hT k hkn).1⟩
  · intro k hk
    exact (hT k (Finset.mem_Icc.mp hk)).2
  · apply le_of_eq
    calc
      (∑ k ∈ Finset.Icc 2 n, (T k).edgeFinset.card)
          = ∑ k ∈ Finset.Icc 2 n, (k - 1) := by
              apply Finset.sum_congr rfl
              intro k hk
              have htree := (hT k (Finset.mem_Icc.mp hk)).1.card_edgeFinset
              simp only [Fintype.card_fin] at htree
              omega
      _ = n.choose 2 := sum_Icc_two_sub_one n
      _ = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
        simpa using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)).symm
  · exact hm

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

theorem izhboldin_of_diagonal_forms (F : Type) [Field F] [NeZero (2 : F)]
    (a : Fin 9 → F)
    (ha : ∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ j, b j * y j ^ 2) = 0) :
    izhboldin :=
  ⟨F, inferInstance, inferInstance, isGreatest_anisotropicDims_nine_of_forms F a ha hb⟩

#print axioms TierATargets.almostLinearDegree_of_largeFamilyPacking
#print axioms TierATargets.izhboldin_of_diagonal_forms
end TierATargets

/- Adapted from VestigeClub's R2 reduction at ba9d1cf91fc0717d3a59922fc59b1d41bbea9e24. -/

/-!
The two perfect-packing inputs here correspond to the leaf case in Theorem 5 and
the bare-path case in Theorem 10 of Allen, Böttcher, Clemens, Hladký, Piguet and
Taraz, arXiv:2106.11720v3, specialized to the complete host and the prescribed
tree orders. In the second case the proof supplies a disjoint family of trees
carrying independent vertices of odd degree, as required by Definition 9.

The degree accounting and the twelve-vertex path extraction below are the
existing proofs from this project's bounded-degree reduction R2, whose source
blob is fec1a8dcc60f53909934949d3ad1f8de7dd19c15. Both work for arbitrary trees.
-/

namespace TierATargets.TreeDichotomy

open Filter Finset SimpleGraph
open scoped Classical

/-- Perfect packing when many nonspanning trees each have many leaves. -/
def H1 : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k))
    (J : Finset ℕ), (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
    J ⊆ Icc ((n+3)/4) (n/2) →
    n^2 ≤ 4000000 * (∑ k ∈ J, (univ.filter (fun x : Fin k => (T k).degree x=1)).card) →
    IsPacking n (Set.Icc 2 n) T

/-- Perfect packing with vertex-disjoint bare paths and a separate parity family. -/
def H2 : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k))
    (J K : Finset ℕ), (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
    J ⊆ Icc ((n+3)/4) (n/2) → J.card=n/1000 →
    (∀ k ∈ J, ∃ f : Fin (n/1000) × Fin 12 → Fin k, Function.Injective f ∧
      (∀ i (j : Fin 11), (T k).Adj (f (i,j.castSucc)) (f (i,j.succ))) ∧
      (∀ i j, (T k).degree (f (i,j))=2)) →
    K ⊆ Icc 3 (3*n/4) → Disjoint J K → 4*n ≤ 3*(2*K.card) → 2 ≤ c*n/Real.log n →
    (∀ k ∈ K, ∃ x y : Fin k, x ≠ y ∧ (T k).degree x=1 ∧
      (T k).degree y=1 ∧ ¬ (T k).Adj x y) → IsPacking n (Set.Icc 2 n) T

section StructuralLemmas

private lemma tree_degree_accounting {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) :
    let L := (Finset.univ.filter (fun v : Fin k => G.degree v = 1)).card
    let B := Finset.univ.filter (fun v : Fin k => G.degree v ≠ 2)
    B.card ≤ 2 * L ∧ ∑ v ∈ B, G.degree v ≤ 4 * L := by
  intro L B
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have hmin : G.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
  have hdeg_pos : ∀ v : Fin k, 1 ≤ G.degree v := fun v => by
    rw [← hmin]
    exact G.minDegree_le_degree v
  have hedge : G.edgeFinset.card + 1 = k := by
    simpa only [Fintype.card_fin] using hT.card_edgeFinset
  have hsum_all : ∑ v : Fin k, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum_tot : ∑ v : Fin k, G.degree v + 2 = 2 * k := by omega
  let D2 := Finset.univ.filter (fun v : Fin k => G.degree v = 2)
  have hdisj_BD2 : Disjoint B D2 := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact h1 h2
  have hunion_BD2 : B ∪ D2 = Finset.univ := by
    ext v
    simp only [B, D2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em' _
  have hcard_BD2 : B.card + D2.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj_BD2, hunion_BD2, Finset.card_univ, Fintype.card_fin]
  have hsum_D2 : ∑ v ∈ D2, G.degree v = 2 * D2.card := by
    calc
      ∑ v ∈ D2, G.degree v = ∑ _v ∈ D2, 2 :=
        Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = 2 * D2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_split : ∑ v ∈ B, G.degree v + ∑ v ∈ D2, G.degree v = ∑ v : Fin k, G.degree v := by
    rw [← Finset.sum_union hdisj_BD2, hunion_BD2]
  have hsum_B_eq : ∑ v ∈ B, G.degree v + 2 = 2 * B.card := by omega
  let B1 := Finset.univ.filter (fun v : Fin k => G.degree v = 1)
  let B3 := Finset.univ.filter (fun v : Fin k => 3 ≤ G.degree v)
  have hdisj_13 : Disjoint B1 B3 := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h3
    omega
  have hunion_13 : B1 ∪ B3 = B := by
    ext v
    simp only [B, B1, B3, mem_union, mem_filter, mem_univ, true_and]
    have := hdeg_pos v
    omega
  have hcard_B : B.card = L + B3.card := by
    rw [← hunion_13, Finset.card_union_of_disjoint hdisj_13]
  have hsum_B1 : ∑ v ∈ B1, G.degree v = L := by
    calc
      ∑ v ∈ B1, G.degree v = ∑ _v ∈ B1, 1 :=
        Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = L := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_B3 : 3 * B3.card ≤ ∑ v ∈ B3, G.degree v := by
    calc
      3 * B3.card = ∑ _v ∈ B3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ B3, G.degree v :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
  have hsum_B_split : ∑ v ∈ B, G.degree v = L + ∑ v ∈ B3, G.degree v := by
    rw [← hunion_13, Finset.sum_union hdisj_13, hsum_B1]
  have hB3_le : B3.card + 2 ≤ L := by omega
  constructor <;> omega

/-- Part 2: Bare-path extraction for a tree on `Fin k` (`k ≥ 2`).
If `12 * r + 24 * L ≤ k`, then `G` contains `r` vertex-disjoint paths of `12` vertices
all having degree `2` in `G`. -/
private lemma tree_extract_bare_paths {k r : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree)
    (hbound : 12 * r + 24 * (Finset.univ.filter (fun v : Fin k => G.degree v = 1)).card ≤ k) :
    ∃ f : Fin r × Fin 12 → Fin k,
      Function.Injective f ∧
      (∀ i (j : Fin 11), G.Adj (f (i, j.castSucc)) (f (i, j.succ))) ∧
      (∀ i j, G.degree (f (i, j)) = 2) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨root, hroot_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
  let B := Finset.univ.filter (fun v : Fin k => G.degree v ≠ 2)
  let D2 := Finset.univ.filter (fun v : Fin k => G.degree v = 2)
  have hB_le : B.card ≤ 2 * (Finset.univ.filter (fun v : Fin k => G.degree v = 1)).card :=
    (tree_degree_accounting hk G hT).1
  choose p hp hp_uniq using (fun v : Fin k => hT.existsUnique_path v root)
  let par : Fin k → Fin k := fun v => (p v).snd
  have hp_root : p root = Walk.nil := (hp_uniq root Walk.nil Walk.IsPath.nil).symm
  have hpar_adj : ∀ v : Fin k, v ≠ root → G.Adj v (par v) := fun v hv =>
    (p v).adj_snd (Walk.not_nil_of_ne hv)
  have hp_cons : ∀ (v : Fin k) (hv : v ≠ root),
      p v = Walk.cons (hpar_adj v hv) (p (par v)) := by
    intro v hv
    have hnil : ¬ (p v).Nil := Walk.not_nil_of_ne hv
    have htail_eq : Walk.cons ((p v).adj_snd hnil) (p v).tail = p v :=
      (p v).cons_tail_eq hnil
    have htail_path : (p v).tail.IsPath := by
      have h1 : (Walk.cons ((p v).adj_snd hnil) (p v).tail).IsPath := by
        rw [htail_eq]
        exact hp v
      exact (Walk.cons_isPath_iff _ _).mp h1 |>.1
    have htail_p : (p v).tail = p (par v) := hp_uniq (par v) (p v).tail htail_path
    rw [← htail_eq, htail_p]
  have hpar_len : ∀ v : Fin k, v ≠ root → (p v).length = (p (par v)).length + 1 := by
    intro v hv
    conv_lhs => rw [hp_cons v hv]
    simp only [Walk.length_cons]
  have hadj_other : ∀ {v u : Fin k}, G.Adj v u → u ≠ par v →
      u ≠ root ∧ par u = v ∧ (p u).length = (p v).length + 1 := by
    intro v u hadj hne
    have hu_not : u ∉ (p v).support := by
      intro hmem
      exact hne (hT.isAcyclic.eq_snd_of_adj_start (hp v) hadj hmem)
    have hq_path : (Walk.cons hadj.symm (p v)).IsPath :=
      (Walk.cons_isPath_iff hadj.symm (p v)).mpr ⟨hp v, hu_not⟩
    have hpu : p u = Walk.cons hadj.symm (p v) :=
      (hp_uniq u (Walk.cons hadj.symm (p v)) hq_path).symm
    have hu_ne : u ≠ root := by
      intro hEq
      have hlen : (p u).length = 0 := by rw [hEq, hp_root]; rfl
      rw [hpu] at hlen
      simp only [Walk.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hlen
    refine ⟨hu_ne, ?_, ?_⟩
    · simp only [par, hpu, Walk.snd_cons]
    · simp only [hpu, Walk.length_cons]
  -- Define child function on D2 (the unique neighbor of v other than par v)
  have hex_ch : ∀ v : Fin k, v ∈ D2 → ∃ u : Fin k, G.Adj v u ∧ u ≠ par v := by
    intro v hv
    have hv_deg : G.degree v = 2 := (Finset.mem_filter.mp hv).2
    have hv_ne : v ≠ root := by
      intro h; rw [h] at hv_deg; omega
    have hpar_mem : par v ∈ G.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hpar_adj v hv_ne
    have hcard_erase : ((G.neighborFinset v).erase (par v)).card = 1 := by
      rw [Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree, hv_deg]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase (par v)).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨u, hu.2, hu.1⟩
  let ch : Fin k → Fin k := fun v =>
    if hv : v ∈ D2 then Classical.choose (hex_ch v hv) else root
  have hch_spec : ∀ {v : Fin k}, v ∈ D2 → G.Adj v (ch v) ∧ ch v ≠ par v := by
    intro v hv
    simp only [ch, dif_pos hv]
    exact Classical.choose_spec (hex_ch v hv)
  have hch_par : ∀ {v : Fin k}, v ∈ D2 → ch v ≠ root ∧ par (ch v) = v := by
    intro v hv
    have hs := hch_spec hv
    have ho := hadj_other hs.1 hs.2
    exact ⟨ho.1, ho.2.1⟩
  have hch_inj : ∀ {v₁ v₂ : Fin k}, v₁ ∈ D2 → v₂ ∈ D2 → ch v₁ = ch v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    have h1 := (hch_par hv₁).2
    have h2 := (hch_par hv₂).2
    rw [← h1, heq, h2]
  have hpar_inj_D2 : ∀ {w₁ w₂ : Fin k}, w₁ ≠ root → w₂ ≠ root →
      par w₁ = par w₂ → par w₁ ∈ D2 → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq hyD2
    let y := par w₁
    have hy_deg : G.degree y = 2 := (Finset.mem_filter.mp hyD2).2
    have hy_ne : y ≠ root := by
      intro h
      rw [h] at hy_deg
      omega
    have hadj1 : G.Adj y w₁ := (hpar_adj w₁ hw₁).symm
    have hadj2 : G.Adj y w₂ := by
      have h2 := (hpar_adj w₂ hw₂).symm
      rwa [← heq] at h2
    have hne1 : w₁ ≠ par y := by
      intro h
      have hl1 : (p w₁).length = (p y).length + 1 := hpar_len w₁ hw₁
      have hl2 : (p y).length = (p (par y)).length + 1 := hpar_len y hy_ne
      rw [h] at hl1
      omega
    have hne2 : w₂ ≠ par y := by
      intro h
      have hl1 : (p w₂).length = (p y).length + 1 := by
        have h2 := hpar_len w₂ hw₂
        rwa [← heq] at h2
      have hl2 : (p y).length = (p (par y)).length + 1 := hpar_len y hy_ne
      rw [h] at hl1
      omega
    have hmem1 : w₁ ∈ (G.neighborFinset y).erase (par y) := by
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hne1, hadj1⟩
    have hmem2 : w₂ ∈ (G.neighborFinset y).erase (par y) := by
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hne2, hadj2⟩
    have hpar_mem : par y ∈ G.neighborFinset y := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hpar_adj y hy_ne
    have hcard_one : ((G.neighborFinset y).erase (par y)).card = 1 := by
      rw [Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree, hy_deg]
    exact Finset.card_le_one.mp (le_of_eq hcard_one) w₁ hmem1 w₂ hmem2
  -- Define upward D2-chain length `d v` using `List.takeWhile` on `(p v).support.tail`
  let d : Fin k → ℕ := fun v =>
    ((p v).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length
  have hsupp_cons : ∀ {a b : Fin k} (w : G.Walk a b), w.support = a :: w.support.tail := by
    intro a b w
    cases w <;> rfl
  have hd_step : ∀ {v : Fin k}, v ∈ D2 →
      (par v ∈ D2 → d v = d (par v) + 1) ∧ (par v ∉ D2 → d v = 0) := by
    intro v hv
    have hv_ne : v ≠ root := by
      intro h
      have hdeg := (Finset.mem_filter.mp hv).2
      rw [h] at hdeg
      omega
    have hsupp : (p v).support.tail = (p (par v)).support := by
      conv_lhs => rw [hp_cons v hv_ne]
      simp only [Walk.support_cons, List.tail_cons]
    constructor
    · intro hparD2
      have hdeg : G.degree (par v) = 2 := (Finset.mem_filter.mp hparD2).2
      change ((p v).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length =
        ((p (par v)).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length + 1
      rw [hsupp, hsupp_cons (p (par v)), List.takeWhile_cons]
      simp only [hdeg, decide_true, ↓reduceIte, List.length_cons, List.tail_cons]
    · intro hparND2
      have hdeg : G.degree (par v) ≠ 2 := fun h =>
        hparND2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      change ((p v).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length = 0
      rw [hsupp, hsupp_cons (p (par v)), List.takeWhile_cons]
      simp only [hdeg, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  -- Define Bot := {v ∈ D2 | ch v ∈ B}
  let Bot := D2.filter (fun v => ch v ∈ B)
  have hBot_le : Bot.card ≤ B.card := by
    have hmaps : ∀ v ∈ Bot, ch v ∈ B := fun v hv => (Finset.mem_filter.mp hv).2
    have hinj : Set.InjOn ch (Bot : Set (Fin k)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe] at hv₁ hv₂
      exact hch_inj (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 heq
    exact Finset.card_le_card_of_injOn ch hmaps hinj
  -- Residue classes C t := {v ∈ D2 | d v % 12 = t}
  let C : ℕ → Finset (Fin k) := fun t => D2.filter (fun v => d v % 12 = t)
  have hC_step : ∀ t < 11, (C t).card ≤ (C (t + 1)).card + (C t ∩ Bot).card := by
    intro t ht
    have hsplit : (C t).card = (C t \ Bot).card + (C t ∩ Bot).card := by
      rw [add_comm, Finset.card_inter_add_card_sdiff]
    rw [hsplit]
    have hle : (C t \ Bot).card ≤ (C (t + 1)).card := by
      refine Finset.card_le_card_of_injOn ch ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv
        rw [Finset.mem_coe]
        have hvD2 : v ∈ D2 := (Finset.mem_filter.mp hv.1).1
        have hmod : d v % 12 = t := (Finset.mem_filter.mp hv.1).2
        have hch_notB : ch v ∉ B := by
          intro hB
          exact hv.2 (Finset.mem_filter.mpr ⟨hvD2, hB⟩)
        have hchD2 : ch v ∈ D2 := by
          simp only [B, mem_filter, mem_univ, true_and, not_not] at hch_notB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch_notB⟩
        have hpar_ch : par (ch v) = v := (hch_par hvD2).2
        have hd_ch : d (ch v) = d v + 1 := by
          have := (hd_step hchD2).1
          rw [hpar_ch] at this
          exact this hvD2
        refine Finset.mem_filter.mpr ⟨hchD2, ?_⟩
        rw [hd_ch]
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv₁ hv₂
        exact hch_inj (Finset.mem_filter.mp hv₁.1).1 (Finset.mem_filter.mp hv₂.1).1 heq
    omega
  have hC_chain : ∀ t ≤ 11, (C t).card ≤ (C 11).card + ∑ s ∈ Finset.Ico t 11, (C s ∩ Bot).card := by
    intro t ht
    have haux : ∀ m, m ≤ 11 →
        (C (11 - m)).card ≤ (C 11).card + ∑ s ∈ Finset.Ico (11 - m) 11, (C s ∩ Bot).card := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero, le_refl]
      | succ m ih =>
        intro hm
        have hm1 : 11 - (m + 1) < 11 := by omega
        have hm2 : 11 - (m + 1) + 1 = 11 - m := by omega
        have hstep := hC_step (11 - (m + 1)) hm1
        rw [hm2] at hstep
        have hih := ih (by omega)
        have hico : Finset.Ico (11 - (m + 1)) 11 =
            insert (11 - (m + 1)) (Finset.Ico (11 - m) 11) := by
          ext x
          simp only [mem_Ico, mem_insert]
          omega
        have hsum_ico :
            ∑ s ∈ Finset.Ico (11 - (m + 1)) 11, (C s ∩ Bot).card =
            (C (11 - (m + 1)) ∩ Bot).card + ∑ s ∈ Finset.Ico (11 - m) 11, (C s ∩ Bot).card := by
          rw [hico, Finset.sum_insert (by simp only [mem_Ico]; omega)]
        omega
    have := haux (11 - t) (by omega)
    have hsub : 11 - (11 - t) = t := by omega
    rwa [hsub] at this
  have hsum_Bot : ∑ s ∈ Finset.range 12, (C s ∩ Bot).card = Bot.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range 12 : Set ℕ) (fun s => C s ∩ Bot) := by
      intro s₁ _ s₂ _ hne
      show Disjoint (C s₁ ∩ Bot) (C s₂ ∩ Bot)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Finset.mem_inter] at hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁.1).2
      have h2 := (Finset.mem_filter.mp hv₂.1).2
      omega
    rw [← Finset.card_biUnion hdisj]
    apply congrArg Finset.card
    ext v
    simp only [mem_biUnion, mem_range, mem_inter, C, mem_filter]
    constructor
    · rintro ⟨_, _, _, hv⟩; exact hv
    · intro hv
      exact ⟨d v % 12, Nat.mod_lt _ (by omega), ⟨(Finset.mem_filter.mp hv).1, rfl⟩, hv⟩
  have hC_le_11 : ∀ t ∈ Finset.range 11, (C t).card ≤ (C 11).card + Bot.card := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h1 := hC_chain t (by omega)
    have hsub : Finset.Ico t 11 ⊆ Finset.range 12 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_range]
      omega
    have h2 : ∑ s ∈ Finset.Ico t 11, (C s ∩ Bot).card ≤ ∑ s ∈ Finset.range 12, (C s ∩ Bot).card :=
      Finset.sum_le_sum_of_subset hsub
    omega
  have hD2_sum : D2.card = ∑ t ∈ Finset.range 12, (C t).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range 12 : Set ℕ) C := by
      intro s₁ _ s₂ _ hne
      show Disjoint (C s₁) (C s₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      omega
    rw [← Finset.card_biUnion hdisj]
    apply congrArg Finset.card
    ext v
    simp only [mem_biUnion, mem_range, C, mem_filter]
    constructor
    · intro hv; exact ⟨d v % 12, Nat.mod_lt _ (by omega), hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩; exact hv
  have hD2_bound : D2.card ≤ 12 * (C 11).card + 11 * Bot.card := by
    rw [hD2_sum, Finset.sum_range_succ]
    have hsum11 : ∑ t ∈ Finset.range 11, (C t).card ≤ ∑ _t ∈ Finset.range 11, ((C 11).card + Bot.card) :=
      Finset.sum_le_sum hC_le_11
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum11
    omega
  have hcard_BD2 : B.card + D2.card = k := by
    have hdisj : Disjoint B D2 := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2; exact h1 h2
    have hunion : B ∪ D2 = Finset.univ := by
      ext v
      simp only [B, D2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact em' _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hr_le : r ≤ (C 11).card := by omega
  -- Construct the r disjoint 12-bare-paths by walking UP from elements of C 11 via `par`
  have hiter_props : ∀ (v : Fin k), v ∈ D2 → ∀ j ≤ d v,
      par^[j] v ∈ D2 ∧ d (par^[j] v) = d v - j := by
    intro v hv j
    induction j with
    | zero =>
      intro _
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero, hv, and_self]
    | succ j ih =>
      intro hj
      obtain ⟨hxD2, hdx⟩ := ih (by omega)
      have hparD2 : par (par^[j] v) ∈ D2 := by
        by_contra hnot
        have h0 := (hd_step hxD2).2 hnot
        omega
      have hdp := (hd_step hxD2).1 hparD2
      rw [Function.iterate_succ_apply']
      exact ⟨hparD2, by omega⟩
  have hiter_inj : ∀ (m : ℕ) (x₁ x₂ : Fin k), x₁ ∈ D2 → x₂ ∈ D2 →
      m ≤ d x₁ → m ≤ d x₂ → par^[m] x₁ = par^[m] x₂ → x₁ = x₂ := by
    intro m
    induction m with
    | zero =>
      intro x₁ x₂ _ _ _ _ h
      simpa only [Function.iterate_zero, id_eq] using h
    | succ m ih =>
      intro x₁ x₂ hx₁ hx₂ hm₁ hm₂ h
      have hpx₁_D2 : par x₁ ∈ D2 := by
        by_contra hnot
        have h0 := (hd_step hx₁).2 hnot
        omega
      have hpx₂_D2 : par x₂ ∈ D2 := by
        by_contra hnot
        have h0 := (hd_step hx₂).2 hnot
        omega
      have hdx₁ := (hd_step hx₁).1 hpx₁_D2
      have hdx₂ := (hd_step hx₂).1 hpx₂_D2
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      have hpar_eq : par x₁ = par x₂ := ih (par x₁) (par x₂) hpx₁_D2 hpx₂_D2 (by omega) (by omega) h
      have hx₁_ne : x₁ ≠ root := by
        intro heq; have hdeg := (Finset.mem_filter.mp hx₁).2; rw [heq] at hdeg; omega
      have hx₂_ne : x₂ ≠ root := by
        intro heq; have hdeg := (Finset.mem_filter.mp hx₂).2; rw [heq] at hdeg; omega
      exact hpar_inj_D2 hx₁_ne hx₂_ne hpar_eq hpx₁_D2
  -- Pick an injection e : Fin r → Fin k with image in C 11
  let e_equiv := (C 11).equivFin.symm
  let e : Fin r → Fin k := fun i => (e_equiv ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩).val
  have he_mem : ∀ i : Fin r, e i ∈ C 11 := fun i =>
    (e_equiv ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩).property
  have he_inj : Function.Injective e := by
    intro i₁ i₂ h
    have hsub : e_equiv ⟨i₁.val, lt_of_lt_of_le i₁.isLt hr_le⟩ =
        e_equiv ⟨i₂.val, lt_of_lt_of_le i₂.isLt hr_le⟩ := Subtype.ext h
    have hfin := e_equiv.injective hsub
    exact Fin.ext (congrArg (fun x : Fin (C 11).card => x.val) hfin)
  refine ⟨fun p => par^[p.2.val] (e p.1), ?_, ?_, ?_⟩
  · -- Injectivity
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    dsimp only at h
    have h1D2 : e i₁ ∈ D2 := (Finset.mem_filter.mp (he_mem i₁)).1
    have h2D2 : e i₂ ∈ D2 := (Finset.mem_filter.mp (he_mem i₂)).1
    have h1mod : d (e i₁) % 12 = 11 := (Finset.mem_filter.mp (he_mem i₁)).2
    have h2mod : d (e i₂) % 12 = 11 := (Finset.mem_filter.mp (he_mem i₂)).2
    have h1ge : 11 ≤ d (e i₁) := by omega
    have h2ge : 11 ≤ d (e i₂) := by omega
    have hd1 := (hiter_props (e i₁) h1D2 j₁.val (by omega)).2
    have hd2 := (hiter_props (e i₂) h2D2 j₂.val (by omega)).2
    have hdeq : d (e i₁) - j₁.val = d (e i₂) - j₂.val := by
      rw [← hd1, h, hd2]
    have hj_eq : j₁ = j₂ := by
      apply Fin.ext
      have hj1 : j₁.val < 12 := j₁.isLt
      have hj2 : j₂.val < 12 := j₂.isLt
      omega
    subst hj_eq
    have hi_eq : e i₁ = e i₂ :=
      hiter_inj j₁.val (e i₁) (e i₂) h1D2 h2D2 (by omega) (by omega) h
    exact Prod.ext (he_inj hi_eq) rfl
  · -- Adjacency
    intro i j
    have hiD2 : e i ∈ D2 := (Finset.mem_filter.mp (he_mem i)).1
    have himod : d (e i) % 12 = 11 := (Finset.mem_filter.mp (he_mem i)).2
    have hjD2 : par^[j.val] (e i) ∈ D2 :=
      (hiter_props (e i) hiD2 j.val (by omega)).1
    have hj_ne : par^[j.val] (e i) ≠ root := by
      intro heq
      have hdeg := (Finset.mem_filter.mp hjD2).2
      rw [heq] at hdeg
      omega
    change G.Adj (par^[j.val] (e i)) (par^[j.val + 1] (e i))
    rw [Function.iterate_succ_apply']
    exact hpar_adj (par^[j.val] (e i)) hj_ne
  · -- Degree 2
    intro i j
    have hiD2 : e i ∈ D2 := (Finset.mem_filter.mp (he_mem i)).1
    have himod : d (e i) % 12 = 11 := (Finset.mem_filter.mp (he_mem i)).2
    have hjD2 : par^[j.val] (e i) ∈ D2 :=
      (hiter_props (e i) hiD2 j.val (by omega)).1
    exact (Finset.mem_filter.mp hjD2).2

theorem independent_leaf_pair {k : ℕ} (G : SimpleGraph (Fin k)) (hT : G.IsTree) (hk : 3 ≤ k) :
    ∃ x y : Fin k, x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 ∧ ¬ G.Adj x y := by
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨x,y,hxy,hx,hy⟩ := hT.exists_ne_and_degree_eq_one
  refine ⟨x,y,hxy,hx,hy,?_⟩
  intro adjacent
  obtain ⟨_,_,ux⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  obtain ⟨_,_,uy⟩ := degree_eq_one_iff_existsUnique_adj.mp hy
  have closed {a b : Fin k} (hab : G.Adj a b) (ha : a=x ∨ a=y) : b=x ∨ b=y := by
    rcases ha with rfl | rfl
    · exact Or.inr ((ux _ hab).trans (ux _ adjacent).symm)
    · exact Or.inl ((uy _ hab).trans (uy _ adjacent.symm).symm)
  have stays {a b : Fin k} (w : G.Walk a b) : a=x ∨ a=y → b=x ∨ b=y := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (closed h ha)
  have cover : (univ : Finset (Fin k)) ⊆ {x,y} := by
    intro b _
    obtain ⟨w⟩ := hT.connected.preconnected x b
    simpa using stays w (Or.inl rfl)
  have hc := card_le_card cover
  simp [hxy] at hc
  omega

theorem odd_reservoir {n : ℕ} (hn : 1000 ≤ n) (J : Finset ℕ) (hJ : J.card ≤ n/16)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree) :
    ∃ K : Finset ℕ, K ⊆ Icc 3 (3*n/4) ∧ Disjoint J K ∧
      4*n ≤ 3*(2*K.card) ∧ ∀ k ∈ K, ∃ x y : Fin k,
        x ≠ y ∧ (T k).degree x=1 ∧ (T k).degree y=1 ∧ ¬ (T k).Adj x y := by
  let S := Icc 3 (3*n/4)
  let K := S \ J
  have cover : S ⊆ K ∪ J := by
    intro k hk
    by_cases hj : k ∈ J
    · exact mem_union_right _ hj
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,hj⟩)
  have count := (card_le_card cover).trans (card_union_le K J)
  have size : S.card=3*n/4+1-3 := Nat.card_Icc _ _
  have sub : K ⊆ S := sdiff_subset
  refine ⟨K,sub,?_,by omega,?_⟩
  · rw [Finset.disjoint_left]
    intro k hj hk
    exact (mem_sdiff.mp hk).2 hj
  · intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hk)
    exact independent_leaf_pair (T k) (hT k ⟨by omega,by omega⟩) lo

theorem leaf_mass {n : ℕ} (hn : 1000 ≤ n) (J : Finset ℕ) (leafCount : ℕ → ℕ)
    (hJ : J.card = n/1000) (hl : ∀ k ∈ J, n/1000 ≤ leafCount k) :
    n^2 ≤ 4000000 * (∑ k ∈ J, leafCount k) := by
  have lower : (n/1000)^2 ≤ ∑ k ∈ J, leafCount k := by
    calc
      (n/1000)^2 = ∑ _k ∈ J, n/1000 := by simp [hJ,pow_two]
      _ ≤ _ := sum_le_sum hl
  have bound : n ≤ 2000*(n/1000) := by omega
  calc
    n^2 ≤ (2000*(n/1000))^2 := Nat.pow_le_pow_left bound 2
    _ = 4000000*(n/1000)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower

theorem two_le_tree_maxDegree {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hG : G.IsTree) :
    2 ≤ G.maxDegree := by
  by_contra! bad
  have hsum : ∑ v : Fin k, G.degree v ≤ k := by
    calc
      _ ≤ ∑ _v : Fin k, 1 := sum_le_sum (fun v _ => (G.degree_le_maxDegree v).trans (by omega))
      _ = k := by simp
  have ee := hG.card_edgeFinset
  simp only [Fintype.card_fin] at ee
  have tt := G.sum_degrees_eq_twice_card_edges
  omega

end StructuralLemmas

theorem from_leaf_and_bare_path_packing : H1 → H2 → TierATargets.almostLinearDegree := by
  rintro ⟨c₁, hc₁, hleaf⟩ ⟨c₂, hc₂, hbare⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂,?_⟩
  filter_upwards [hleaf,hbare,eventually_ge_atTop 1000] with n h₁ h₂ hn
  intro T hT
  have logpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have weaken (d : ℝ) (hd : min c₁ c₂ ≤ d) (k : ℕ) (hk : k ∈ Set.Icc 2 n) :
      (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ d*n/Real.log n :=
    ⟨(hT k hk).1, (hT k hk).2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) logpos)⟩
  let M := Icc ((n+3)/4) (n/2)
  let leaves (k : ℕ) := (univ.filter (fun x : Fin k => (T k).degree x=1)).card
  let L := M.filter (fun k => n/1000 ≤ leaves k)
  have ls : L ⊆ M := filter_subset _ _
  have big : 2*(n/1000) ≤ M.card := by dsimp [M]; rw [Nat.card_Icc]; omega
  by_cases many : n/1000 ≤ L.card
  · obtain ⟨J,hJ,card⟩ := exists_subset_card_eq many
    exact h₁ T J (weaken c₁ (min_le_left _ _)) (hJ.trans ls)
      (leaf_mass hn J leaves card (fun k hk => (mem_filter.mp (hJ hk)).2))
  · have enough : n/1000 ≤ (M \ L).card := by
      rw [card_sdiff_of_subset ls]
      omega
    obtain ⟨J,hJ,card⟩ := exists_subset_card_eq enough
    have jm : J ⊆ M := hJ.trans sdiff_subset
    obtain ⟨K,ks,dis,cap,oddpair⟩ := odd_reservoir hn J (by rw [card]; omega) T
      (fun k hk => (hT k hk).1)
    have tree3 := weaken c₂ (min_le_right _ _) 3 ⟨by omega,by omega⟩
    have limit : (2:ℝ) ≤ c₂*n/Real.log n := le_trans
      (by exact_mod_cast two_le_tree_maxDegree (k:=3) (by decide) (T 3) tree3.1) tree3.2
    apply h₂ T J K (weaken c₂ (min_le_right _ _)) jm card _ ks dis cap limit oddpair
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp (jm hk)
    have small : leaves k < n/1000 := by
      by_contra! bad
      exact (mem_sdiff.mp (hJ hk)).2 (mem_filter.mpr ⟨jm hk,bad⟩)
    refine tree_extract_bare_paths (by omega) (T k) (hT k ⟨by omega,by omega⟩).1 ?_
    change 12*(n/1000)+24*leaves k ≤ k
    omega

#print axioms from_leaf_and_bare_path_packing
end TierATargets.TreeDichotomy

/-! ## Completing the leaf matching from a prepared core packing

The following components are adapted from lefttosolve2/open-math-agents, commit
b4d009e7acdecd8d77c60a6db835137d29326926, under Apache-2.0 (SmallPlanes/LICENSE).
@peters (PR 112729) supplied the guest-coloured matching proof,
and @sprajs (PR 84097) supplied the outdegree repair. The reduction modules
by @wispiANt (PR 40090) and @tembot-kerefov (PR 67655) compose these with
core preparation. The mathematical sources are Allen, Böttcher, Clemens and
Taraz, *Perfectly packing graphs with bounded degeneracy and many leaves*,
arXiv:1906.11558, Lemmas 18–20 and Claims 21–24, and the almost-linear-degree
tree packing paper arXiv:2106.11720. -/

section

/-!
Leaf-rich packing, split at the beginning of MatchLeaves (Algorithm 3 in
Allen et al., arXiv:1906.11558). H1 uses the preparation for uniformly leaf-rich guests in Definition 12, Lemmas 18 and 19 and Claim 21. H3 supplies that uniform family and is proved below. H2 isolates the matching
argument of Lemma 20 and Claims 22–24. The guest lists A may exclude padded
vertices as well as the core. D u is the set of out-neighbors at parent u.
The weight w u k counts guest k's omitted leaves at u. The final three
bounds control cross-round collisions as in the proof of Claim 24.
The residual density p is chosen after μ, and the weight cap d after p.
The local degree and distinct-guest codegree targets are μm and μ²m.
The weight cap controls exceptional pairs belonging to a single guest.
-/
namespace TierATargets.LeafMatching

open SimpleGraph Filter Finset
open scoped Classical

/-- Prepare the cores, orientation, and local estimates for the matching phase. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∀ q > (0 : ℝ), ∃ p ∈ Set.Ioo 0 q,
  ∀ d > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
    J ⊆ Icc ((n + 3) / 4) (n / 2) →
    J.card = n/8000000 →
    (∀ k ∈ J, n/8000000 ≤ (univ.filter (fun x => (T k).degree x = 1)).card) →
    let S := Set.Icc 2 n
    ∃ (C : (k : S) → Set (Fin k)) (par : (k : S) → {v : Fin k // v ∉ C k} → C k)
      (f : (k : S) → C k ↪ Fin n) (D : Fin n → Finset (Fin n)) (A : S → Finset (Fin n)),
    let G (k : S) := ((T k).induce (C k)).map (f k)
    let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
    (∀ k x y, (T (k : S)).Adj x.val y → y = (par k x).val) ∧
    (∀ k l : S, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
    (∀ u v, v ∈ D u → u ∉ D v) ∧ (∀ k u v, v ∈ D u → ¬ (G k).Adj u v) ∧
    (∀ k y, f k y ∉ A k) ∧
    let m := p * n / 2
    let near (x y : ℝ) := |x - y| ≤ p * y
    (∀ u, ∑ k, w u k = (D u).card) ∧
    (∀ u, near (D u).card m) ∧
    (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
    (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
    (∀ u, ∀ y ∈ D u, near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
    (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
      near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
    (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
    (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
    (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)

/-- A matching problem with guest colors. The distinct destinations for each
guest implement the cross-round update. Each host pair is used at most once. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q,
  ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  let S := Set.Icc 2 n
  ∀ (C : (k : S) → Set (Fin k)) (host : (k : S) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : S → Finset (Fin n)),
    let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (let m := p * n / 2
     let near (x y : ℝ) := |x - y| ≤ p * y
     (∀ u, ∑ k, w u k = (D u).card) ∧
     (∀ u, near (D u).card m) ∧
     (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
     (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
     (∀ u, ∀ y ∈ D u, near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
     (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
       near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
     (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
     (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
     (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)) →
    ∃ g : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l

/-- Extract a uniform family of leaf-rich guests from an aggregate bound. -/
def H3 : Prop := ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  J ⊆ Icc ((n+3)/4) (n/2) →
  n^2 ≤ 4000000 * ∑ k ∈ J, (univ.filter fun x => (T k).degree x = 1).card →
  ∃ B ⊆ J, B.card = n/8000000 ∧
    ∀ k ∈ B, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card

theorem select_leaf_reserves (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (J : Finset ℕ) (medium : J ⊆ Icc ((n+3)/4) (n/2))
    (mass : n^2 ≤ 4000000 * ∑ k ∈ J, (univ.filter fun x => (T k).degree x = 1).card)
    (a b : ℕ) (ha : a ≤ n/8000000) (hb : b ≤ n/8000000) :
    ∃ B ⊆ J, B.card = a ∧ ∀ k ∈ B, ∃ R : Finset (Fin k),
      R.card = b ∧ ∀ x ∈ R, (T k).degree x = 1 := by
  classical
  let leaves k := univ.filter fun x => (T k).degree x = 1
  let rich := J.filter fun k => b ≤ (leaves k).card
  by_cases h : n = 0
  · have az : a = 0 := by omega
    exact ⟨∅,empty_subset _,by simp [az],by simp⟩
  have hJ : J.card ≤ n := by
    have hsize := card_le_card medium
    rw [Nat.card_Icc] at hsize
    omega
  have cap (k) (hk : k ∈ J) : (leaves k).card ≤ n :=
    (card_filter_le ..).trans ((card_univ.trans (Fintype.card_fin k)).le.trans (by
      have := (mem_Icc.mp (medium hk)).2
      omega))
  have enough : a ≤ rich.card := by
    by_contra! few
    have estimate (k) (hk : k ∈ J) :
        (leaves k).card ≤ b + (if b ≤ (leaves k).card then n else 0) := by
      split <;> first | exact (cap k hk).trans (Nat.le_add_left ..) | omega
    have upper := sum_le_sum estimate
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← sum_filter] at upper
    change ∑ k ∈ J, (leaves k).card ≤ J.card*b + rich.card*n at upper
    change n^2 ≤ 4000000 * ∑ k ∈ J, (leaves k).card at mass
    have hp : 8000000*b ≤ n := by omega
    have hq : 8000000*rich.card < n := by omega
    have pos : 0 < n := by omega
    have e1 := Nat.mul_le_mul_right n hp
    have e2 := Nat.mul_lt_mul_of_pos_right hq pos
    have u := upper.trans (Nat.add_le_add_right (Nat.mul_le_mul_right b hJ) _)
    nlinarith only [mass,u,e1,e2]
  obtain ⟨B,sub,count⟩ := exists_subset_card_eq enough
  refine ⟨B,sub.trans (filter_subset ..),count,?_⟩
  intro k hk
  obtain ⟨R,subR,countR⟩ := exists_subset_card_eq (mem_filter.mp (sub hk)).2
  exact ⟨R,countR,fun x hx => (mem_filter.mp (subR hx)).2⟩

theorem uniform_family_exists : H3 := by
  intro n T J orders mass
  obtain ⟨B,sub,size,chooseLeaves⟩ := select_leaf_reserves n T J orders mass
    (n/8000000) (n/8000000) le_rfl le_rfl
  refine ⟨B,sub,size,?_⟩
  intro k hk
  obtain ⟨R,card,leaves⟩ := chooseLeaves k hk
  rw [←card]
  exact card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,leaves x hx⟩)

/-- The deterministic completion step for a leaf packing. At each host parent,
the matching uses distinct outgoing edges. Freshness and injectivity of the
leaf destinations within each guest preserve vertex injectivity. -/
theorem packing_of_leaf_assignments {n : ℕ} {S : Set ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : S) → Set (Fin k))
    (parent : (k : S) → {v : Fin k // v ∉ C k} → C k)
    (neighbor : ∀ (k : S) (x : {v : Fin k // v ∉ C k}) y, (T k).Adj x.val y → y = (parent k x).val)
    (core : (k : S) → C k ↪ Fin n)
    (packed : ∀ k l : S, k.val < l.val →
      Disjoint (((T k).induce (C k)).map (core k)).edgeSet
               (((T l).induce (C l)).map (core l)).edgeSet)
    (dest : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n)
    (fresh : ∀ (k : S) (x : {v : Fin k // v ∉ C k}) (y : C k), dest k x ≠ core k y)
    (R : Fin n → Fin n → Prop)
    (asymm : ∀ u v, R u v → ¬ R v u)
    (unused : ∀ (k : S) u v, R u v → ¬ (((T k).induce (C k)).map (core k)).Adj u v)
    (allowed : ∀ k x, R (core k (parent k x)) (dest k x))
    (matching : ∀ (k l : S) (x : {v : Fin k // v ∉ C k}) (y : {v : Fin l // v ∉ C l}),
      core k (parent k x) = core l (parent l y) → dest k x = dest l y → k = l) :
    TierATargets.IsPacking n S T := by
  classical
  let f (k : S) (x : Fin k) : Fin n :=
    if h : x ∈ C k then core k ⟨x, h⟩ else dest k ⟨x, h⟩
  have fc (k : S) (x : C k) : f k x.val = core k x := by simp [f, x.property]
  have fl (k : S) (x : {v : Fin k // v ∉ C k}) : f k x.val = dest k x := by
    have hx : x.val ∉ C k := x.property
    simp [f, hx]
  have inj (k : S) : Function.Injective (f k) := by
    intro x y he
    by_cases hx : x ∈ C k <;> by_cases hy : y ∈ C k
    · simpa [f, hx, hy] using he
    · exact False.elim (fresh k ⟨y, hy⟩ ⟨x, hx⟩ (by simpa [f, hx, hy] using he.symm))
    · exact False.elim (fresh k ⟨x, hx⟩ ⟨y, hy⟩ (by simpa [f, hx, hy] using he))
    · simpa [f, hx, hy] using he
  let old (k : S) := (((T k).induce (C k)).map (core k)).edgeSet
  let extra (k : S) (x : {v : Fin k // v ∉ C k}) := s(core k (parent k x), dest k x)
  have leaf_edge (k : S) (x : {v : Fin k // v ∉ C k}) {y : Fin k} (h : (T k).Adj x.val y) :
      s(f k x.val, f k y) = extra k x := by
    rw [neighbor k x y h, fl, fc]
    exact Sym2.eq_swap
  have classify (k : S) (e : Sym2 (Fin n)) (he : e ∈ ((T k).map (f k)).edgeSet) :
      e ∈ old k ∨ ∃ x, e = extra k x := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (map_adj' _ _ _ _).mp he
      by_cases hx : x ∈ C k
      · by_cases hy : y ∈ C k
        · left
          exact (map_adj _ _ _ _).mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, (fc _ _).symm, (fc _ _).symm⟩
        · exact Or.inr ⟨⟨y, hy⟩, Sym2.eq_swap.trans (leaf_edge k ⟨y, hy⟩ hxy.symm)⟩
      · exact Or.inr ⟨⟨x, hx⟩, leaf_edge k ⟨x, hx⟩ hxy⟩
  have avoid (k l : S) (x : {v : Fin l // v ∉ C l}) : extra l x ∉ old k :=
    unused k _ _ (allowed l x)
  refine ⟨f, inj, fun k l hkl => Set.disjoint_left.mpr ?_⟩
  intro e hek hel
  rcases classify k e hek with hk | ⟨x, rfl⟩
  · rcases classify l e hel with hl | ⟨y, rfl⟩
    · exact Set.disjoint_left.mp (packed k l hkl) hk hl
    · exact avoid k l y hk
  · rcases classify l _ hel with hl | ⟨y, equal⟩
    · exact avoid l k x hl
    · rcases Sym2.eq_iff.mp equal with ⟨hp, hd⟩ | ⟨hp, hd⟩
      · exact (ne_of_lt hkl) (congrArg Subtype.val (matching k l x y hp hd))
      · have reversed := allowed k x
        rw [hp, hd] at reversed
        exact asymm _ _ (allowed l y) reversed

theorem main : H1 → H2 → H3 → TierATargets.TreeDichotomy.H1 := by
  rintro ⟨μ, hμ, μle, prepare⟩ matchLeaves extract
  obtain ⟨q, hq, matchAt⟩ := matchLeaves μ hμ μle
  obtain ⟨p, hp, coreAt⟩ := prepare q hq
  obtain ⟨d, hd, complete⟩ := matchAt p hp
  obtain ⟨c, hc, build⟩ := coreAt d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [build, complete] with n buildN completeN
  intro T J trees orders leaves
  obtain ⟨B,subB,countB,richB⟩ := extract n T J orders leaves
  obtain ⟨C, par, f, D, A, neighbor, packed, oriented, unused, fresh, estimates⟩ :=
    buildN T B trees (subB.trans orders) countB richB
  obtain ⟨g, permitted, unique⟩ := completeN C (fun k x => f k (par k x)) D A estimates
  apply packing_of_leaf_assignments T C par neighbor f packed g _ (fun u v => v ∈ D u)
    oriented unused (fun k x => (mem_inter.mp (permitted k x)).1) unique
  intro k x y he
  exact fresh k y (he ▸ (mem_inter.mp (permitted k x)).2)

end TierATargets.LeafMatching

end

section

/-! Separate near-balanced core preparation from prescribed-outdegree repair
by directed two-edge reversals (Allen, Böttcher, Clemens and Taraz, Lemma 19).
The preparation phase supplies an orientation with a reserve of directed
two-paths, the correct total number of edges, and sufficiently stable local
estimates. The repair phase is independent of the guest trees. -/

namespace TierATargets.OutdegreePreparation
open Filter Finset SimpleGraph
open scoped Classical



variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

/-- In a fixed test set, each gain or loss is an incident change. -/
theorem inter_changes {D E : V → Finset V} (v : V) (L : Finset V) :
    ((E v ∩ L).card : ℝ) ≤ (D v ∩ L).card + (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ∧
    ((D v ∩ L).card : ℝ) ≤ (E v ∩ L).card + (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card := by
  have up : (E v ∩ L) \ (D v ∩ L) ⊆ univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ D v by tauto])
  have dn : (D v ∩ L) \ (E v ∩ L) ⊆ univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ E v by tauto])
  have hu := (card_le_card_sdiff_add_card : (E v ∩ L).card ≤ _ + (D v ∩ L).card)
  have hd := (card_le_card_sdiff_add_card : (D v ∩ L).card ≤ _ + (E v ∩ L).card)
  have hu' := card_le_card up
  have hd' := card_le_card dn
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

/-- A margin of B in the original estimate suffices for every B-touch perturbation. -/
theorem stable_near {D E : V → Finset V} (v : V) (L : Finset V) {B : ℕ}
    (edit : (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ≤ B) {y ε : ℝ}
    (margin : |((D v ∩ L).card : ℝ)-y| + B ≤ ε*y) :
    |((E v ∩ L).card : ℝ)-y| ≤ ε*y := by
  obtain ⟨up, dn⟩ := inter_changes (D:=D) (E:=E) v L
  have edit' : ((univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card : ℝ) ≤ B := by exact_mod_cast edit
  have plus := le_abs_self (((D v ∩ L).card : ℝ)-y)
  have minus := neg_le_abs (((D v ∩ L).card : ℝ)-y)
  apply abs_le.mpr
  constructor <;> linarith

theorem supported_codegree {D E : V → Finset V}
    (sub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (u v : V) :
    (E u ∩ E v).card ≤ ((univ.filter fun t => t∈D u ∨ u∈D t) ∩ (univ.filter fun t => t∈D v ∨ v∈D t)).card := by
  apply card_le_card
  intro t ht
  simp only [mem_inter, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨sub _ _ ht.1, sub _ _ ht.2⟩

/-- Nonnegative leaf weights allow a direct estimate using (P6). No bound on
the maximum weight of a single vertex enters. -/
theorem incoming_le_shadow {D E : V → Finset V}
    (sub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (w : V → ℕ) (y : V) :
    (∑ u, if y∈E u then (w u:ℝ) else 0) ≤
    ∑ u, if u∈(univ.filter fun t => t∈D y ∨ y∈D t) then (w u:ℝ) else 0 := by
  apply sum_le_sum
  intro u _
  by_cases h : y∈E u
  · have hr : u∈(univ.filter fun t => t∈D y ∨ y∈D t) := mem_filter.mpr ⟨mem_univ _, (sub u y h).symm⟩
    simp [h,hr]
  · simp [h]
    split <;> positivity

/-- The orientation-dependent estimates in the near-balanced core condition follow
for every admissible perturbation from initial count margins, (P1), (P5), and (P6). -/
theorem stable_estimates (D E : V → Finset V) (w : V → K → ℕ) (A : K → Finset V)
    (B : ℕ) (μ p m N : ℝ)
    (sub : ∀ u v, v∈E u → v∈D u ∨ u∈D v)
    (edit : ∀ v, (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ≤ B)
    (deg : ∀ u, |((D u).card:ℝ)-m| + B ≤ p*m)
    (one : ∀ u k, 0<w u k → |((D u ∩ A k).card:ℝ)-μ*m| + B ≤ p*(μ*m))
    (two : ∀ u k l, k≠l → 0<w u k → 0<w u l →
      |((D u ∩ A k ∩ A l).card:ℝ)-μ^2*m| + B ≤ p*(μ^2*m))
    (row : ∀ u y, y∈(univ.filter fun t => t∈D u ∨ u∈D t) → |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m))
    (codeg : ∀ u v, u≠v → (((univ.filter fun t => t∈D u ∨ u∈D t) ∩ (univ.filter fun t => t∈D v ∨ v∈D t)).card:ℝ) ≤ 2*p^2*N)
    (incoming : ∀ k, ∀ y∈A k,
      (∑ u, if u∈(univ.filter fun t => t∈D y ∨ y∈D t) then (w u k:ℝ) else 0) ≤ 10*p^2*N/μ) :
    (∀ u, |((E u).card:ℝ)-m| ≤ p*m) ∧
    (∀ u k, 0<w u k → |((E u ∩ A k).card:ℝ)-μ*m| ≤ p*(μ*m)) ∧
    (∀ u, ∀ y∈E u, |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
    (∀ u k l, k≠l → 0<w u k → 0<w u l →
      |((E u ∩ A k ∩ A l).card:ℝ)-μ^2*m| ≤ p*(μ^2*m)) ∧
    (∀ u v, u≠v → ((E u ∩ E v).card:ℝ) ≤ 2*p^2*N) ∧
    (∀ k, ∀ y∈A k, (∑ u, if y∈E u then (w u k:ℝ) else 0) ≤ 10*p^2*N/μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simpa using stable_near u univ (edit u) (by simpa using deg u)
  · exact fun u k h => stable_near u (A k) (edit u) (one u k h)
  · exact fun u y hy => row u y (mem_filter.mpr ⟨mem_univ _, sub u y hy⟩)
  · intro u k l hkl hk hl
    simpa only [inter_assoc] using stable_near u (A k ∩ A l) (edit u)
      (by simpa only [inter_assoc] using two u k l hkl hk hl)
  · intro u v huv
    exact (by exact_mod_cast supported_codegree sub u v :
      ((E u ∩ E v).card:ℝ) ≤ ((univ.filter fun t => t∈D u ∨ u∈D t) ∩ (univ.filter fun t => t∈D v ∨ v∈D t)).card).trans (codeg u v huv)
  · exact fun k y hy => (incoming_le_shadow sub (fun u => w u k) y).trans (incoming k y hy)


/-- Prepare a near-balanced orientation with a two-path reserve and local
estimates on the original orientation and the undirected leftover graph. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  J ⊆ Icc ((n+3)/4) (n/2) → J.card = n/8000000 →
  (∀ k ∈ J, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (D : V → Finset V) (A : S → Finset V) (b M : ℕ),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k, w u k
  let B := b+2*M
  let m := p*n/2
  let near (x y:ℝ) := |x-y| ≤ p*y
  let U u := univ.filter fun t => t∈D u ∨ u∈D t
  (∀ k x y, (T (k:S)).Adj x.val y → y = (par k x).val) ∧
  (∀ k l:S, k.val<l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ u v, v ∈ D u → u ∉ D v) ∧ (∀ k u v, v ∈ D u → ¬(G k).Adj u v) ∧
  (∀ k y, f k y ∉ A k) ∧ 0<M ∧ (∑ u, (D u).card) = ∑ u, a u ∧
  (∀ u, (D u).card ≤ a u+b ∧ a u ≤ (D u).card+b) ∧
  (∀ x y, x≠y → 2*B+n*b/M < (univ.filter fun z => z∈D x ∧ y∈D z).card) ∧
  (∀ u, |((D u).card:ℝ)-m|+B ≤ p*m) ∧ (∀ u k, (w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k, 0<w u k → |((D u ∩ A k).card:ℝ)-μ*m|+B ≤ p*(μ*m)) ∧
  (∀ u, ∀ y ∈ U u, near (∑ k, if y∈A k then (w u k:ℝ) else 0) (μ*m)) ∧
  (∀ u k l, k≠l → 0<w u k → 0<w u l →
    |((D u ∩ A k ∩ A l).card:ℝ)-μ^2*m|+B ≤ p*(μ^2*m)) ∧
  (∀ u v, u≠v → ((U u ∩ U v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k, (∑ u, (w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k, ∀ y ∈ A k, (∑ u, if u∈U y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

/-- Repair the oriented degrees, using the two-path reserve to limit the
total number of neighbors whose orientation changes at each vertex. -/
def H2 : Prop :=
  ∀ n (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ), 0<M →
  (∀ u v, v∈D u → u∉D v) → (∑ u, (D u).card) = ∑ u, w u →
  (∀ u, (D u).card ≤ w u+b ∧ w u ≤ (D u).card+b) →
  (∀ x y, x≠y → 2*(b+2*M)+n*b/M < (univ.filter fun z => z∈D x ∧ y∈D z).card) →
  ∃ E : Fin n → Finset (Fin n),
    (∀ u v, v∈E u → u∉E v) ∧ (∀ u v, v∈E u → v∈D u ∨ u∈D v) ∧
    (∀ v, (E v).card = w v) ∧
    (∀ v, (univ.filter fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)).card ≤ b+2*M)

theorem main : H1 → H2 → TierATargets.LeafMatching.H1 := by
  intro prep repair
  obtain ⟨μ, hμ, μ1, prep⟩ := prep
  refine ⟨μ, hμ, μ1, ?_⟩
  intro q hq
  obtain ⟨p, hp, prep⟩ := prep q hq
  refine ⟨p, hp, ?_⟩
  intro d hd
  obtain ⟨c, hc, prep⟩ := prep d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [prep] with n hn
  intro T J hT hJ hcard hleaves
  obtain ⟨C, par, f, D, A, b, M, hpar, hcore, hasym, hfree, havoid, hM,
    htotal, hclose, hpaths, hd0, hmax, hone, hrow, htwo, hco, hguest, hin⟩ := hn T J hT hJ hcard hleaves
  obtain ⟨E, hE, hsub, hdeg, htouched⟩ := repair n D _ b M hM hasym htotal hclose hpaths
  obtain ⟨hdegree, hlist, hweight, hlist₂, hcodegree, hweightIn⟩ :=
    stable_estimates D E _ A (b+2*M) μ p (p*n/2) n hsub htouched hd0 hone htwo hrow hco hin
  refine ⟨C, par, f, E, A, hpar, hcore, hE, ?_, havoid, fun u => (hdeg u).symm,
    hdegree, hmax, hlist, hweight, hlist₂, hcodegree, hguest, hweightIn⟩
  intro k u v huv hused
  rcases hsub u v huv with h | h
  · exact hfree k u v h hused
  · exact hfree k v u h hused.symm

end TierATargets.OutdegreePreparation

end

section

/-!
Guest-colored leaf matching in the reduction of Erdős 743.
For the tree-packing context see Allen, Böttcher, Clemens and Taraz,
arXiv 1906.11558, Lemma 20 and Claims 22–24.

A cyclic switch of four positions bounds how often any edge occurs among the
perfect matchings at a host. A second-moment estimate supplies the cut bounds
for this switch. Pairs of slots belonging to one guest enter as exceptions.

The hosts are processed in order. At each host an exponential potential selects a
matching while controlling all future row and column deletions. Its logarithmic
loss is absorbed by the assumed cap on the number of slots of a single guest.
-/

-- Credit: @peters

namespace LeafSwitch
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

def turn (x i j : X) : Equiv.Perm X :=
  (Equiv.swap x j).trans (Equiv.swap i j)

noncomputable def pool (A : X → Y → Prop) : Finset (X ≃ Y) :=
  univ.filter fun f => ∀ u, A u (f u)

noncomputable def hit (A : X → Y → Prop) (x : X) (y : Y) : Finset (X ≃ Y) :=
  (pool A).filter fun f => f x = y

noncomputable def miss (A : X → Y → Prop) (x : X) (y : Y) : Finset (X ≃ Y) :=
  (pool A).filter fun f => f x ≠ y

end LeafSwitch


namespace LeafQuad
open Finset
open scoped Classical
variable {X Y : Type*} [DecidableEq X]

def cycle (x i j k : X) : Equiv.Perm X :=
  (Equiv.swap x k).trans (LeafSwitch.turn i j k)

def exchange (f : X ≃ Y) (x i j k : X) : X ≃ Y := (cycle x i j k).trans f

lemma first (f : X ≃ Y) {x i j k : X} (hij : i ≠ j) (hik : i ≠ k) :
    exchange f x i j k x = f i := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hij hik]

lemma second (f : X ≃ Y) {x i j k : X} (hxi : x ≠ i) (hik : i ≠ k) :
    exchange f x i j k i = f j := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hxi.symm hik]

lemma third (f : X ≃ Y) {x i j k : X} (hxj : x ≠ j) (hij : i ≠ j) (hjk : j ≠ k) :
    exchange f x i j k j = f k := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hxj.symm hjk,
    Equiv.swap_apply_of_ne_of_ne hij.symm hjk]

lemma fourth (f : X ≃ Y) {x i j k : X} (hxi : x ≠ i) (hxj : x ≠ j) (hxk : x ≠ k) :
    exchange f x i j k k = f x := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hxi hxk,
    Equiv.swap_apply_of_ne_of_ne hxj hxk]

lemma other (f : X ≃ Y) {x i j k v : X} (hx : v ≠ x) (hi : v ≠ i)
    (hj : v ≠ j) (hk : v ≠ k) : exchange f x i j k v = f v := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hx hk,
    Equiv.swap_apply_of_ne_of_ne hi hk, Equiv.swap_apply_of_ne_of_ne hj hk]

variable [Fintype X] [Fintype Y]

noncomputable def ways (A : X → Y → Prop) (f : X ≃ Y) (x : X) : Finset (X × X × X) :=
  univ.filter fun ⟨i,j,k⟩ => x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    A x (f i) ∧ A i (f j) ∧ A j (f k) ∧ A k (f x)

noncomputable def back (A : X → Y → Prop) (g : X ≃ Y) (x : X) (y : Y) : Finset (X × X) :=
  univ.filter fun ⟨i,j⟩ => A i (g x) ∧ A j (g i) ∧ A (g.symm y) (g j)

lemma valid (A : X → Y → Prop) {f : X ≃ Y} {x i j k : X} {y : Y}
    (hf : f ∈ LeafSwitch.hit A x y) (h : (i,j,k) ∈ ways A f x) :
    let g := exchange f x i j k
    g ∈ LeafSwitch.miss A x y ∧ g k = y ∧ (i,j) ∈ back A g x y := by
  obtain ⟨hp,hxy⟩ := mem_filter.mp hf
  have old : ∀ u, A u (f u) := (mem_filter.mp hp).2
  obtain ⟨hxi,hxj,hxk,hij,hik,hjk,ai,aj,ak,ax⟩ := (mem_filter.mp h).2
  have ex := @first _ _ _ f x i j k hij hik
  have ei := @second _ _ _ f x i j k hxi hik
  have ej := @third _ _ _ f x i j k hxj hij hjk
  have ek := @fourth _ _ _ f x i j k hxi hxj hxk
  have ey := ek.trans hxy
  have inv : (exchange f x i j k).symm y = k := (Equiv.symm_apply_eq _).mpr ey.symm
  dsimp only
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩, ey,?_⟩
  · intro u
    by_cases a : u = x
    · simpa [a,ex] using ai
    by_cases b : u = i
    · simpa [b,ei] using aj
    by_cases c : u = j
    · simpa [c,ej] using ak
    by_cases d : u = k
    · simpa [d,ek] using ax
    simpa [other f a b c d] using old u
  · rw [ex, ← hxy]
    exact fun he => hxi (f.injective he).symm
  · apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa [ex,ei,ej,inv] using And.intro (old i) ⟨old j,old k⟩⟩

theorem count (A : X → Y → Prop) (x : X) (y : Y) (lo hi : ℕ)
    (lower : ∀ f ∈ LeafSwitch.hit A x y, lo ≤ (ways A f x).card)
    (upper : ∀ g ∈ LeafSwitch.miss A x y, (back A g x y).card ≤ hi) :
    (lo + hi) * (LeafSwitch.hit A x y).card ≤ hi * (LeafSwitch.pool A).card := by
  classical
  let source := (LeafSwitch.hit A x y).sigma fun f => ways A f x
  let target := (LeafSwitch.miss A x y).sigma fun g => back A g x y
  let tag (a : (f : X ≃ Y) × (X × X × X)) : (g : X ≃ Y) × (X × X) :=
    ⟨exchange a.1 x a.2.1 a.2.2.1 a.2.2.2,a.2.1,a.2.2.1⟩
  have into : Set.MapsTo tag source target := by
    rintro ⟨f,i,j,k⟩ hs
    obtain ⟨hf,hm⟩ := mem_sigma.mp hs
    obtain ⟨ht,_,hb⟩ := valid A hf hm
    exact mem_sigma.mpr ⟨ht,hb⟩
  have one : (source : Set ((f : X ≃ Y) × (X × X × X))).InjOn tag := by
    rintro ⟨f,i,j,k⟩ hs ⟨g,u,v,z⟩ ht eq
    obtain ⟨hf,hm⟩ := mem_sigma.mp hs
    obtain ⟨hg,hn⟩ := mem_sigma.mp ht
    have hui : i = u := congrArg (fun e => (Sigma.snd e : X × X).1) eq
    have hvj : j = v := congrArg (fun e => (Sigma.snd e : X × X).2) eq
    subst u; subst v
    have he : exchange f x i j k = exchange g x i j z := congrArg Sigma.fst eq
    have hk : exchange f x i j k k = y := (valid A hf hm).2.1
    have hz : exchange f x i j k z = y := he ▸ (valid A hg hn).2.1
    have hkz : k = z := (exchange f x i j k).injective (hk.trans hz.symm)
    subst z
    have hfg : f = g := by
      ext a
      obtain ⟨t,rfl⟩ := (cycle x i j k).surjective a
      exact congrArg (fun e : X ≃ Y => e t) he
    subst g
    rfl
  have bound : lo * (LeafSwitch.hit A x y).card ≤ hi * (LeafSwitch.miss A x y).card := calc
    _ = ∑ _f ∈ LeafSwitch.hit A x y, lo := by simp [mul_comm]
    _ ≤ ∑ f ∈ LeafSwitch.hit A x y, (ways A f x).card := sum_le_sum lower
    _ = source.card := by simp [source]
    _ ≤ target.card := card_le_card_of_injOn tag into one
    _ = ∑ g ∈ LeafSwitch.miss A x y, (back A g x y).card := by simp [target]
    _ ≤ ∑ _g ∈ LeafSwitch.miss A x y, hi := sum_le_sum upper
    _ = hi * (LeafSwitch.miss A x y).card := by simp [mul_comm]
  have part : (LeafSwitch.hit A x y).card + (LeafSwitch.miss A x y).card =
      (LeafSwitch.pool A).card := card_filter_add_card_filter_not _
  rw [← part, add_mul, mul_add]
  omega

end LeafQuad

namespace LeafCuts
open Finset
open scoped Classical
variable {X Y : Type*}

noncomputable def edges (B : X → Y → Prop) (U : Finset X) (W : Finset Y) : Finset (X × Y) :=
  (U ×ˢ W).filter fun p => B p.1 p.2

lemma row_sum (B : X → Y → Prop) (U : Finset X) (W : Finset Y) :
    (edges B U W).card = ∑ i ∈ U, (W.filter fun j => B i j).card := by
  simp only [edges,Finset.card_filter,Finset.sum_product]

lemma col_sum (B : X → Y → Prop) (U : Finset X) (W : Finset Y) :
    (edges B U W).card = ∑ j ∈ W, (U.filter fun i => B i j).card := by
  rw [row_sum]
  simp only [Finset.card_filter]
  rw [sum_comm]

lemma few {V : Type*} [Fintype V] (num : V → ℕ) {r s : ℕ} (hr : 0 < r)
    (density : ∀ W : Finset V, r ≤ W.card → W.card*s ≤ ∑ v ∈ W, num v) :
    (univ.filter fun v => num v < s).card < r := by
  let W := univ.filter fun v => num v < s
  by_contra! h
  change r ≤ W.card at h
  have hi := density W h
  have someW : W.Nonempty := card_pos.mp (hr.trans_le h)
  have step : ∑ v ∈ W, num v < ∑ _v ∈ W, s :=
    sum_lt_sum_of_nonempty someW fun v hv => (mem_filter.mp hv).2
  simp only [sum_const, smul_eq_mul] at step
  omega

variable [Fintype X] [Fintype Y] [DecidableEq X]

lemma back_count (A : X → Y → Prop) (g : X ≃ Y) (x : X) (y : Y) :
    let B (i j : X) := A i (g j)
    (LeafQuad.back A g x y).card = (edges B
      (univ.filter fun j => B (g.symm y) j)
      (univ.filter fun i => B i x)).card := by
  dsimp only
  apply Finset.card_bijective Prod.swap (Equiv.prodComm X X).bijective
  rintro ⟨i,j⟩
  simp [LeafQuad.back,edges,and_comm,and_left_comm]

theorem forward_count (A : X → Y → Prop) (f : X ≃ Y) (x : X) (I K : Finset X)
    (hI : ∀ i ∈ I, x ≠ i ∧ A x (f i)) (hK : ∀ k ∈ K, x ≠ k ∧ A k (f x))
    (r s : ℕ) (hr : 0 < r)
    (firstCut : ∀ W : Finset X, r ≤ W.card →
       W.card * s ≤ (edges (fun i j => A i (f j)) I W).card)
    (lastCut : ∀ W : Finset X, r ≤ W.card →
       W.card * s ≤ (edges (fun i j => A i (f j)) W K).card) :
    (Fintype.card X - (2*r+1)) * (s-1) * (s-2) ≤ (LeafQuad.ways A f x).card := by
  classical
  let left (j : X) := I.filter fun i => A i (f j)
  let right (j : X) := K.filter fun k => A j (f k)
  let badL := univ.filter fun j => (left j).card < s
  let badR := univ.filter fun j => (right j).card < s
  have smallL : badL.card < r := few (fun j => (left j).card) hr fun W hW => by
    simpa [col_sum,left] using firstCut W hW
  have smallR : badR.card < r := few (fun j => (right j).card) hr fun W hW => by
    simpa [row_sum,right] using lastCut W hW
  let excluded := insert x (badL ∪ badR)
  let good := univ \ excluded
  have discarded : excluded.card ≤ 2*r+1 := by
    have h1 := card_insert_le x (badL ∪ badR)
    have h2 := card_union_le badL badR
    dsimp [excluded]
    omega
  have goodSize : Fintype.card X - (2*r+1) ≤ good.card := by
    have h := le_card_sdiff excluded (univ : Finset X)
    rw [card_univ] at h
    exact (Nat.sub_le_sub_left discarded _).trans h
  have ok {j} (hj : j ∈ good) : x ≠ j ∧ s ≤ (left j).card ∧ s ≤ (right j).card := by
    have hx := (mem_sdiff.mp hj).2
    simp [excluded,badL,badR] at hx
    exact ⟨fun eq => hx.1 eq.symm,hx.2.1,hx.2.2⟩
  let triples := good.sigma fun j => ((left j).erase j).sigma fun i =>
    ((right j).erase j).erase i
  let reorder (z : (j : X) × (i : X) × X) := (z.2.1,z.1,z.2.2)
  have into : Set.MapsTo reorder triples (LeafQuad.ways A f x) := by
    rintro ⟨j,i,k⟩ h
    obtain ⟨hj,hh⟩ := mem_sigma.mp h
    obtain ⟨hi,hk⟩ := mem_sigma.mp hh
    obtain ⟨hij,hi⟩ := mem_erase.mp hi
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    obtain ⟨hiI,hiA⟩ := mem_filter.mp hi
    obtain ⟨hkK,hkA⟩ := mem_filter.mp hk
    obtain ⟨hxi,ax⟩ := hI i hiI
    obtain ⟨hxk,ak⟩ := hK k hkK
    exact mem_filter.mpr ⟨mem_univ _,hxi,(ok hj).1,hxk,hij,hki.symm,hkj.symm,ax,hiA,hkA,ak⟩
  have one : Function.Injective reorder := by
    rintro ⟨a,b,c⟩ ⟨d,e,z⟩ h
    change (b,a,c) = (e,d,z) at h
    simp_all
  have each (j) (hj : j ∈ good) :
      (s-1)*(s-2) ≤ (((left j).erase j).sigma fun i => ((right j).erase j).erase i).card := by
    have hj1 := (ok hj).2.1
    have hj2 := (ok hj).2.2
    have hleft := (pred_card_le_card_erase (s := left j) (a := j))
    calc
      _ ≤ ((left j).erase j).card * (s-2) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _i ∈ (left j).erase j, (s-2) := by simp
      _ ≤ ∑ i ∈ (left j).erase j, (((right j).erase j).erase i).card := by
        apply sum_le_sum
        intro i _
        have h1 := (pred_card_le_card_erase (s := right j) (a := j))
        have h2 := (pred_card_le_card_erase (s := (right j).erase j) (a := i))
        omega
      _ = _ := by simp
  calc
    _ = (Fintype.card X - (2*r+1)) * ((s-1)*(s-2)) := by ac_rfl
    _ ≤ good.card * ((s-1)*(s-2)) := Nat.mul_le_mul_right _ goodSize
    _ = ∑ _j ∈ good, (s-1)*(s-2) := by simp
    _ ≤ ∑ j ∈ good, (((left j).erase j).sigma fun i => ((right j).erase j).erase i).card :=
      sum_le_sum each
    _ = triples.card := by simp [triples]
    _ ≤ _ := card_le_card_of_injOn reorder into one.injOn

end LeafCuts

namespace LeafRegular
open Finset
open scoped Classical
variable {X Y : Type*}

lemma map_edges (A : X → Y → Prop) (f : X ≃ Y) (U W : Finset X) :
    (LeafCuts.edges (fun u v => A u (f v)) U W).card =
    (LeafCuts.edges A U (W.map f.toEmbedding)).card := by
  let e := Equiv.prodCongr (Equiv.refl X) f
  apply Finset.card_bijective e e.bijective
  rintro ⟨u,v⟩
  simp [LeafCuts.edges,e]

variable [Fintype X] [Fintype Y]

noncomputable def row (A : X → Y → Prop) (x : X) := univ.filter fun y => A x y
noncomputable def col (A : X → Y → Prop) (y : Y) := univ.filter fun x => A x y

lemma row_relabel (A : X → Y → Prop) (f : X ≃ Y) (x : X) :
    (row (fun u v => A u (f v)) x).card = (row A x).card := by
  apply Finset.card_bijective f f.bijective
  simp [row]

end LeafRegular

namespace LeafHall
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem nonempty (A : X → Y → Prop) (r : ℕ) (bal : Fintype.card X = Fintype.card Y)
    (rd : ∀ x, r ≤ (LeafRegular.row A x).card)
    (cd : ∀ y, r ≤ (LeafRegular.col A y).card)
    (cut : ∀ U : Finset X, ∀ W : Finset Y, r ≤ U.card → r ≤ W.card →
      0 < (LeafCuts.edges A U W).card) : (LeafSwitch.pool A).Nonempty := by
  classical
  have hall (U : Finset X) : U.card ≤ (U.biUnion (LeafRegular.row A)).card := by
    by_contra! short
    let N := U.biUnion (LeafRegular.row A)
    let W := (univ : Finset Y) \ N
    let outside := (univ : Finset X) \ U
    change N.card < U.card at short
    have splitU : outside.card + U.card = Fintype.card X := by
      simpa [outside] using card_sdiff_add_card_eq_card (s := U) (t := univ) (subset_univ U)
    have splitW : W.card + N.card = Fintype.card Y := by
      simpa [W] using card_sdiff_add_card_eq_card (s := N) (t := univ) (subset_univ N)
    have bigger : outside.card < W.card := by omega
    obtain ⟨u,hu⟩ := card_pos.mp ((Nat.zero_le _).trans_lt short)
    have hrow : LeafRegular.row A u ⊆ N := fun y hy => mem_biUnion.mpr ⟨u,hu,hy⟩
    have hU := ((rd u).trans (card_le_card hrow)).trans short.le
    obtain ⟨y,hy⟩ := card_pos.mp ((Nat.zero_le _).trans_lt bigger)
    have noEdge {v z} (hv : v ∈ U) (hz : z ∈ W) : ¬ A v z := by
      intro haz
      exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,haz⟩⟩)
    have hcol : LeafRegular.col A y ⊆ outside := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => noEdge h hy (mem_filter.mp hv).2⟩
    have hW := ((cd y).trans (card_le_card hcol)).trans bigger.le
    obtain ⟨⟨v,z⟩,he⟩ := card_pos.mp (cut U W hU hW)
    obtain ⟨hp,hadj⟩ := mem_filter.mp he
    exact noEdge (mem_product.mp hp).1 (mem_product.mp hp).2 hadj
  obtain ⟨f,hinj,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' (LeafRegular.row A)).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,bal⟩)
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,fun x => (mem_filter.mp (hm x)).2⟩⟩

theorem numeric {α m s r h : ℝ} (ha : 0 ≤ α) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (rsmall : 2*r+1 ≤ m/20) (slarge : 9/10*α^2*m ≤ s-2)
    (hsmall : h ≤ 11/10*α^3*m^2) :
    α*m*h ≤ 2*((m-(2*r+1))*(s-1)*(s-2)+h) := by
  have hs0 : 0 ≤ 9/10*α^2*m := by positivity
  have hr0 : 19/20*m ≤ m-(2*r+1) := by linarith
  have h1 : 9/10*α^2*m ≤ s-1 := by linarith
  have hrem : 0 ≤ m-(2*r+1) := (by positivity : 0 ≤ 19/20*m).trans hr0
  have hs1 : 0 ≤ s-1 := hs0.trans h1
  have hprod := mul_nonneg hrem hs1
  have product : (19/20*m)*(9/10*α^2*m)*(9/10*α^2*m) ≤ (m-(2*r+1))*(s-1)*(s-2) := by
    gcongr
  have lhs := mul_le_mul_of_nonneg_left hsmall (mul_nonneg ha hm)
  have positive : 0 ≤ α^4*m^3 := by positivity
  nlinarith only [product,lhs,hh,positive]

theorem twice_bound {α m L H used total : ℝ} (used0 : 0 ≤ used) (Hpos : 0 < H)
    (switch : (L+H)*used ≤ H*total) (ratio : α*m*H ≤ 2*(L+H)) :
    α*m*used ≤ 2*total := by
  apply le_of_mul_le_mul_left _ Hpos
  calc
    H*(α*m*used) = (α*m*H)*used := by ring
    _ ≤ (2*(L+H))*used := mul_le_mul_of_nonneg_right ratio used0
    _ = 2*((L+H)*used) := by ring
    _ ≤ 2*(H*total) := by gcongr
    _ = H*(2*total) := by ring

end LeafHall

namespace LeafUniform
open Finset
open scoped Classical

lemma after_erase {V : Type*} [DecidableEq V] (P : Finset V) (v : V) {z : ℝ}
    (hz : 100 ≤ z) (h : 99/100*z ≤ (P.card : ℝ)) :
    98/100*z ≤ ((P.erase v).card : ℝ) := by
  have h0 := pred_card_le_card_erase (s := P) (a := v)
  have h1 : P.card ≤ (P.erase v).card+1 := by omega
  have h2 : (P.card : ℝ) ≤ ((P.erase v).card : ℝ)+1 := by exact_mod_cast h1
  linarith

lemma first_mass {α m z s : ℝ} (ha : 0 ≤ α) (hm : 0 ≤ m)
    (hz : 98/100*α*m ≤ z) (hs : s ≤ 95/100*α^2*m) : s ≤ 99/100*α*z := by
  have moved := mul_le_mul_of_nonneg_left hz ha
  have nonneg := mul_nonneg (sq_nonneg α) hm
  nlinarith only [moved,nonneg,hs]

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem one_edge (A : X → Y → Prop) (α : ℝ) (r : ℕ) (ha : 0 < α) (ha1 : α ≤ 1)
    (hr : 0 < r) (bal : Fintype.card X = Fintype.card Y)
    (size : 100 ≤ α^2*(Fintype.card X : ℝ))
    (scale : (r : ℝ) ≤ α*(Fintype.card X : ℝ)/100)
    (rd : ∀ i, 99/100*α*(Fintype.card X : ℝ) ≤ (LeafRegular.row A i).card ∧
      ((LeafRegular.row A i).card : ℝ) ≤ 101/100*α*(Fintype.card X : ℝ))
    (cd : ∀ j, 99/100*α*(Fintype.card X : ℝ) ≤ (LeafRegular.col A j).card ∧
      ((LeafRegular.col A j).card : ℝ) ≤ 101/100*α*(Fintype.card X : ℝ))
    (reg : ∀ U : Finset X, ∀ W : Finset Y, r ≤ U.card → r ≤ W.card →
      99/100*α*(U.card : ℝ)*(W.card : ℝ) ≤ (LeafCuts.edges A U W).card ∧
      ((LeafCuts.edges A U W).card : ℝ) ≤ 101/100*α*(U.card : ℝ)*(W.card : ℝ)) :
    (LeafSwitch.pool A).Nonempty ∧ ∀ x y, α*(Fintype.card X : ℝ)*(LeafSwitch.hit A x y).card ≤
      2*(LeafSwitch.pool A).card := by
  classical
  let m : ℝ := Fintype.card X
  have m0 : 0 ≤ m := by dsimp [m]; positivity
  have am0 := mul_nonneg ha.le m0
  have amMax : α*m ≤ m := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) m0]
  have aMax : α^2*m ≤ α*m := by nlinarith only [mul_nonneg am0 (sub_nonneg.mpr ha1)]
  change 100 ≤ α^2*m at size
  change (r : ℝ) ≤ α*m/100 at scale
  have amLarge := size.trans aMax
  have mLarge := amLarge.trans amMax
  have rsmall : 2*(r : ℝ)+1 ≤ m/20 := by linarith
  have rD : (r : ℝ) ≤ 98/100*α*m := by linarith
  have allrow (i : X) : r ≤ (LeafRegular.row A i).card := by
    have h := (rd i).1
    change 99/100*α*m ≤ _ at h
    exact_mod_cast (show (r : ℝ) ≤ (LeafRegular.row A i).card by linarith)
  have allcol (j : Y) : r ≤ (LeafRegular.col A j).card := by
    have h := (cd j).1
    change 99/100*α*m ≤ _ at h
    exact_mod_cast (show (r : ℝ) ≤ (LeafRegular.col A j).card by linarith)
  constructor
  · apply LeafHall.nonempty A r bal allrow allcol
    intro U W hU hW
    have hx : (0:ℝ) < U.card := by exact_mod_cast hr.trans_le hU
    have hy : (0:ℝ) < W.card := by exact_mod_cast hr.trans_le hW
    have pos : (0:ℝ) < 99/100*α*(U.card : ℝ)*(W.card : ℝ) := by positivity
    exact_mod_cast (pos.trans_le (reg U W hU hW).1)
  intro x y
  let s := ⌊95/100*α^2*m⌋₊
  let H := ⌊11/10*α^3*m^2⌋₊
  let L := (Fintype.card X-(2*r+1))*(s-1)*(s-2)
  have sf : (s : ℝ) ≤ 95/100*α^2*m := Nat.floor_le (by positivity)
  have sr : 9/10*α^2*m ≤ (s : ℝ)-2 := by
    have z : 95/100*α^2*m < (s : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have Hf : (H : ℝ) ≤ 11/10*α^3*m^2 := Nat.floor_le (by positivity)
  have Hp : 0 < H := by
    have prod : (100:ℝ)*100 ≤ (α^2*m)*(α*m) := mul_le_mul size amLarge (by norm_num) (by positivity)
    have nn : 0 ≤ α^3*m^2 := by positivity
    apply (Nat.one_le_floor_iff _).2
    nlinarith only [prod,nn]
  have hcount : (L+H)*(LeafSwitch.hit A x y).card ≤ H*(LeafSwitch.pool A).card := by
    apply LeafQuad.count
    · intro f _
      let B (u v : X) := A u (f v)
      let I := (LeafRegular.row B x).erase x
      let K := (LeafRegular.col B x).erase x
      have hI : 98/100*α*m ≤ (I.card : ℝ) := by
        rw [mul_assoc]
        apply after_erase (LeafRegular.row B x) x amLarge
        change 99/100*(α*m) ≤ ((LeafRegular.row (fun u v => A u (f v)) x).card : ℝ)
        rw [LeafRegular.row_relabel]
        simpa [m,mul_assoc] using (rd x).1
      have hK : 98/100*α*m ≤ (K.card : ℝ) := by
        rw [mul_assoc]
        apply after_erase (LeafRegular.col B x) x amLarge
        change 99/100*(α*m) ≤ ((LeafRegular.col A (f x)).card : ℝ)
        simpa [m,mul_assoc] using (cd (f x)).1
      have ri : r ≤ I.card := by exact_mod_cast rD.trans hI
      have rk : r ≤ K.card := by exact_mod_cast rD.trans hK
      refine LeafCuts.forward_count A f x I K ?_ ?_ r s hr ?_ ?_
      · intro i hi
        obtain ⟨ne,h⟩ := mem_erase.mp hi
        exact ⟨Ne.symm ne,(mem_filter.mp h).2⟩
      · intro k hk
        obtain ⟨ne,h⟩ := mem_erase.mp hk
        exact ⟨Ne.symm ne,(mem_filter.mp h).2⟩
      · intro W hW
        have e := (reg I (W.map f.toEmbedding) ri (by simpa using hW)).1
        rw [card_map, ← LeafRegular.map_edges] at e
        have a := mul_le_mul_of_nonneg_right (first_mass ha.le m0 hI sf) (Nat.cast_nonneg W.card)
        exact_mod_cast (show (W.card : ℝ)*(s : ℝ) ≤ (LeafCuts.edges B I W).card by
          change _ ≤ ((LeafCuts.edges B I W).card : ℝ) at e
          linarith only [a,e])
      · intro W hW
        have e := (reg W (K.map f.toEmbedding) hW (by simpa using rk)).1
        rw [card_map, ← LeafRegular.map_edges] at e
        have a := mul_le_mul_of_nonneg_right (first_mass ha.le m0 hK sf) (Nat.cast_nonneg W.card)
        exact_mod_cast (show (W.card : ℝ)*(s : ℝ) ≤ (LeafCuts.edges B W K).card by
          change _ ≤ ((LeafCuts.edges B W K).card : ℝ) at e
          linarith only [a,e])
    · intro g _
      let B (u v : X) := A u (g v)
      let U := LeafRegular.row B (g.symm y)
      let W := LeafRegular.col B x
      have ue : U.card = (LeafRegular.row A (g.symm y)).card := LeafRegular.row_relabel _ _ _
      have we : W.card = (LeafRegular.col A (g x)).card := rfl
      have ru : r ≤ U.card := ue ▸ allrow _
      have rw' : r ≤ W.card := we ▸ allcol _
      have u : (U.card : ℝ) ≤ 101/100*α*m := by rw [ue]; exact (rd _).2
      have v : (W.card : ℝ) ≤ 101/100*α*m := by rw [we]; exact (cd _).2
      have e := (reg U (W.map g.toEmbedding) ru (by simpa using rw')).2
      rw [card_map, ← LeafRegular.map_edges] at e
      change ((LeafCuts.edges B U W).card : ℝ) ≤ _ at e
      have p : 101/100*α*(U.card : ℝ)*(W.card : ℝ) ≤ 101/100*α*(101/100*α*m)*(101/100*α*m) := by
        gcongr
      have nn : 0 ≤ α^3*m^2 := by positivity
      rw [LeafCuts.back_count]
      apply Nat.le_floor
      change ((LeafCuts.edges B U W).card : ℝ) ≤ 11/10*α^3*m^2
      nlinarith only [e,p,nn]
  have rn : 2*r+1 ≤ Fintype.card X := by
    exact_mod_cast (show (2:ℝ)*r+1 ≤ (Fintype.card X : ℝ) by change _ ≤ m; linarith)
  have s2 : 2 ≤ s := by
    have nn := mul_nonneg (sq_nonneg α) m0
    exact_mod_cast (show (2:ℝ) ≤ (s : ℝ) by linarith)
  have s1 : 1 ≤ s := by omega
  have lc : (L : ℝ) = (m-(2*(r:ℝ)+1))*((s:ℝ)-1)*((s:ℝ)-2) := by
    simp only [L,m,Nat.cast_mul,Nat.cast_sub rn,Nat.cast_sub s1,Nat.cast_sub s2,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have ratio := LeafHall.numeric ha.le m0 (Nat.cast_nonneg H) rsmall sr Hf
  rw [← lc] at ratio
  have counted : ((L:ℝ)+H)*(LeafSwitch.hit A x y).card ≤ (H:ℝ)*(LeafSwitch.pool A).card := by
    exact_mod_cast hcount
  exact LeafHall.twice_bound (Nat.cast_nonneg _) (by exact_mod_cast Hp) counted ratio

end LeafUniform

namespace LeafMoments
open Finset
open scoped Classical
variable {X Y : Type*}

noncomputable def mark (A : X → Y → Prop) (i : X) (j : Y) : ℝ := if A i j then 1 else 0
noncomputable def load (A : X → Y → Prop) (U : Finset X) (j : Y) : ℝ := ∑ i ∈ U, mark A i j

lemma cuts (A : X → Y → Prop) (U : Finset X) (W : Finset Y) :
    ((LeafCuts.edges A U W).card : ℝ) = ∑ j ∈ W, load A U j := by
  rw [LeafCuts.col_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  simp only [load,mark,Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

variable [Fintype Y]

noncomputable def degree (A : X → Y → Prop) (i : X) : ℝ := ∑ j, mark A i j
noncomputable def codegree (A : X → Y → Prop) (i k : X) : ℝ := ∑ j, mark A i j*mark A k j

lemma first_moment (A : X → Y → Prop) (U : Finset X) :
    ∑ j, load A U j = ∑ i ∈ U, degree A i := Finset.sum_comm

lemma second_moment (A : X → Y → Prop) (U : Finset X) :
    ∑ j, (load A U j)^2 = ∑ p ∈ U ×ˢ U, codegree A p.1 p.2 := by
  calc
    _ = ∑ j, ∑ p ∈ U ×ˢ U, mark A p.1 j * mark A p.2 j := by
      apply sum_congr rfl
      intro j _
      simp only [load,pow_two,sum_product,sum_mul,mul_sum]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => mul_comm _ _))
    _ = _ := sum_comm

lemma codegree_le (A : X → Y → Prop) (i k : X) : codegree A i k ≤ Fintype.card Y := by
  calc
    _ ≤ ∑ _j : Y, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      simp only [mark]
      split <;> split <;> norm_num
    _ = _ := by simp

theorem variance (A : X → Y → Prop) (U : Finset X) (bad : Finset (X × X)) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (low : ∀ i ∈ U, (1-γ)*d*(Fintype.card Y : ℝ) ≤ degree A i)
    (high : ∀ i ∈ U, ∀ k ∈ U, (i,k) ∉ bad → codegree A i k ≤ (1+γ)*d^2*(Fintype.card Y : ℝ)) :
    ∑ j, (load A U j - d*(U.card:ℝ))^2 ≤
      3*γ*d^2*(Fintype.card Y : ℝ)*(U.card:ℝ)^2 + (bad.card : ℝ)*(Fintype.card Y : ℝ) := by
  classical
  let m : ℝ := Fintype.card Y
  let u : ℝ := U.card
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have u0 : 0 ≤ u := Nat.cast_nonneg _
  have mean : u*((1-γ)*d*m) ≤ ∑ j, load A U j := by
    rw [first_moment]
    calc
      _ = ∑ _i ∈ U, (1-γ)*d*m := by simp [u]
      _ ≤ _ := sum_le_sum low
  have exceptional : (∑ p ∈ U ×ˢ U, if p ∈ bad then m else 0) ≤ (bad.card:ℝ)*m := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ m0
    exact_mod_cast (card_le_card (fun p hp => (mem_filter.mp hp).2) :
      ((U ×ˢ U).filter fun p => p ∈ bad).card ≤ bad.card)
  have moments : (∑ j, (load A U j)^2) ≤ u^2*((1+γ)*d^2*m) + (bad.card:ℝ)*m := by
    rw [second_moment]
    calc
      _ ≤ ∑ p ∈ U ×ˢ U, ((1+γ)*d^2*m + if p ∈ bad then m else 0) := by
        apply sum_le_sum
        rintro ⟨i,k⟩ hp
        by_cases mem : (i,k) ∈ bad
        · simp only [mem,ite_true]
          have h := codegree_le A i k
          change _ ≤ m at h
          have n : 0 ≤ (1+γ)*d^2*m := by positivity
          linarith
        · simp only [mem,ite_false,add_zero]
          exact high i (mem_product.mp hp).1 k (mem_product.mp hp).2 mem
      _ ≤ _ := by
        rw [sum_add_distrib]
        simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
        change u*u*((1+γ)*d^2*m) + _ ≤ _
        rw [pow_two u]
        exact add_le_add le_rfl exceptional
  have expand : (∑ j, (load A U j - d*u)^2) =
      (∑ j, (load A U j)^2) - (2*d*u)*(∑ j, load A U j) + m*(d*u)^2 := by
    calc
      _ = ∑ j : Y, ((load A U j)^2 - (2*d*u)*(load A U j) + (d*u)^2) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,m]
  have negterm := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2*d*u)
  change (∑ j, (load A U j-d*u)^2) ≤ 3*γ*d^2*m*u^2+(bad.card:ℝ)*m
  rw [expand]
  nlinarith only [moments,negterm]

theorem discrepancy (A : X → Y → Prop) (U : Finset X) (W : Finset Y)
    (bad : Finset (X × X)) (d γ : ℝ) (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (low : ∀ i ∈ U, (1-γ)*d*(Fintype.card Y : ℝ) ≤ degree A i)
    (high : ∀ i ∈ U, ∀ k ∈ U, (i,k) ∉ bad → codegree A i k ≤ (1+γ)*d^2*(Fintype.card Y : ℝ)) :
    (((LeafCuts.edges A U W).card:ℝ)-d*(U.card:ℝ)*(W.card:ℝ))^2 ≤
      (W.card:ℝ)*(3*γ*d^2*(Fintype.card Y:ℝ)*(U.card:ℝ)^2+(bad.card:ℝ)*(Fintype.card Y:ℝ)) := by
  classical
  let z j := load A U j-d*(U.card:ℝ)
  have same : (LeafCuts.edges A U W).card-d*(U.card:ℝ)*(W.card:ℝ) = ∑ j ∈ W, z j := by
    simp only [cuts,z,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ : Y => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cauchy
  have restricted : ∑ j ∈ W, (z j)^2 ≤ ∑ j, (z j)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun j _ _ => sq_nonneg _)
  rw [same]
  exact cauchy.trans (mul_le_mul_of_nonneg_left
    (restricted.trans (variance A U bad d γ hd hγ low high)) (Nat.cast_nonneg _))

end LeafMoments

namespace LeafResilience
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype Y]

lemma deleted_cut (A B : X → Y → Prop) (sub : ∀ i j, B i j → A i j)
    (U : Finset X) (W : Finset Y) (budget : ℝ)
    (loss : ∀ i ∈ U, (((univ : Finset Y).filter fun j => A i j ∧ ¬ B i j).card : ℝ) ≤ budget) :
    ((LeafCuts.edges B U W).card:ℝ) ≤ (LeafCuts.edges A U W).card ∧
    ((LeafCuts.edges A U W).card:ℝ) ≤ (LeafCuts.edges B U W).card + (U.card:ℝ)*budget := by
  classical
  constructor
  · exact_mod_cast (card_le_card (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
      sub _ _ (mem_filter.mp hp).2⟩) : (LeafCuts.edges B U W).card ≤ (LeafCuts.edges A U W).card)
  rw [LeafCuts.row_sum,LeafCuts.row_sum,Nat.cast_sum,Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ U, (((W.filter fun j => B i j).card : ℝ)+budget) := by
      apply sum_le_sum
      intro i hi
      let T := W.filter fun j => A i j
      have part : (T.filter fun j => B i j).card + (T.filter fun j => ¬ B i j).card = T.card :=
        card_filter_add_card_filter_not _
      have ok : (T.filter fun j => B i j) = W.filter fun j => B i j := by
        ext j
        simp only [T,mem_filter]
        exact ⟨fun ⟨⟨w,_⟩,b⟩ => ⟨w,b⟩,fun ⟨w,b⟩ => ⟨⟨w,sub _ _ b⟩,b⟩⟩
      rw [ok] at part
      have edge : (T.filter fun j => ¬ B i j) ⊆ (univ.filter fun j => A i j ∧ ¬ B i j) :=
        fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
      have bound : ((T.filter fun j => ¬ B i j).card : ℝ) ≤ budget :=
        (by exact_mod_cast card_le_card edge : ((T.filter fun j => ¬ B i j).card:ℝ) ≤ _).trans (loss i hi)
      change (T.card : ℝ) ≤ _
      rw [← part,Nat.cast_add]
      linarith
    _ = _ := by simp [sum_add_distrib]

lemma moment_budget {r u w m d γ e η : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ u) (hw : r ≤ w)
    (lin : 3*γ*m ≤ η^2/2*r) (exc : e*m ≤ η^2/2*d^2*r^3) :
    w*(3*γ*d^2*m*u^2 + e*m) ≤ (η*d*u*w)^2 := by
  have w0 := hr.trans hw
  have u0 := hr.trans hu
  have hL : 3*γ*m ≤ η^2/2*w := lin.trans (by gcongr)
  have part1 := mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg d) (sq_nonneg u))
  have rw3 : r^3 ≤ u^2*w := by
    calc
      _ = r*r*r := by ring
      _ ≤ u*u*w := by gcongr
      _ = _ := by ring
  have part2 := exc.trans (mul_le_mul_of_nonneg_left rw3 (by positivity : 0 ≤ η^2/2*d^2))
  have sum : 3*γ*d^2*m*u^2+e*m ≤ η^2*d^2*u^2*w := by nlinarith only [part1,part2]
  have both := mul_le_mul_of_nonneg_left sum w0
  nlinarith only [both]

theorem regular_after_deletions (A B : X → Y → Prop) (sub : ∀ i j, B i j → A i j)
    (bad : Finset (X × X)) (r : ℕ) (d γ : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ γ)
    (low : ∀ i, (1-γ)*d*(Fintype.card Y:ℝ) ≤ LeafMoments.degree A i)
    (codeg : ∀ i k, (i,k) ∉ bad → LeafMoments.codegree A i k ≤ (1+γ)*d^2*(Fintype.card Y:ℝ))
    (lin : 3*γ*(Fintype.card Y:ℝ) ≤ (1/200:ℝ)^2/2*(r:ℝ))
    (exc : (bad.card:ℝ)*(Fintype.card Y:ℝ) ≤ (1/200:ℝ)^2/2*d^2*(r:ℝ)^3)
    (loss : ∀ i, (((univ : Finset Y).filter fun j => A i j ∧ ¬ B i j).card:ℝ) ≤ d*(r:ℝ)/200)
    (U : Finset X) (W : Finset Y) (hU : r ≤ U.card) (hW : r ≤ W.card) :
    99/100*d*(U.card:ℝ)*(W.card:ℝ) ≤ (LeafCuts.edges B U W).card ∧
    ((LeafCuts.edges B U W).card:ℝ) ≤ 101/100*d*(U.card:ℝ)*(W.card:ℝ) := by
  have uR : (r:ℝ) ≤ U.card := by exact_mod_cast hU
  have wR : (r:ℝ) ≤ W.card := by exact_mod_cast hW
  have variance := LeafMoments.discrepancy A U W bad d γ hd hg (fun i _ => low i)
    (fun i _ k _ => codeg i k)
  have hbound := variance.trans (moment_budget (Nat.cast_nonneg r) uR wR lin exc)
  let z := d*(U.card:ℝ)*(W.card:ℝ)
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have finalSq : (((LeafCuts.edges A U W).card:ℝ)-z)^2 ≤ (z/200)^2 := by
    calc
      _ ≤ ((1/200:ℝ)*d*(U.card:ℝ)*(W.card:ℝ))^2 := hbound
      _ = _ := by dsimp only [z]; ring
  have absolute : |((LeafCuts.edges A U W).card:ℝ)-z| ≤ z/200 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ z/200)).mp
    simpa only [sq_abs] using finalSq
  obtain ⟨left,right⟩ := abs_le.mp absolute
  obtain ⟨below,lost⟩ := deleted_cut A B sub U W (d*(r:ℝ)/200) (fun i _ => loss i)
  have wmul := mul_le_mul_of_nonneg_left wR (mul_nonneg hd (Nat.cast_nonneg U.card))
  have damage : (U.card:ℝ)*(d*(r:ℝ)/200) ≤ z/200 := by dsimp [z]; nlinarith only [wmul]
  dsimp [z] at left right damage
  constructor <;> linarith only [left,right,below,lost,damage]

end LeafResilience

namespace LeafLocal
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

lemma degree_count (A : X → Y → Prop) (i : X) :
    LeafMoments.degree A i = ((LeafRegular.row A i).card:ℝ) := by
  simp only [LeafRegular.row,LeafMoments.degree,LeafMoments.mark,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma preserve_degree {V : Type*} [Fintype V] (P Q : V → Prop) (sub : ∀ v, Q v → P v)
    {d γ m r : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (hg : γ ≤ 1/200) (hr : r ≤ m)
    (lo : (1-γ)*d*m ≤ ((univ.filter P).card : ℝ))
    (hi : ((univ.filter P).card : ℝ) ≤ (1+γ)*d*m)
    (loss : ((univ.filter fun j => P j ∧ ¬ Q j).card : ℝ) ≤ d*r/200) :
    99/100*d*m ≤ ((univ.filter Q).card:ℝ) ∧ ((univ.filter Q).card:ℝ) ≤ 101/100*d*m := by
  let T := univ.filter P
  have part := card_filter_add_card_filter_not (fun j => Q j) (s := T)
  have eq1 : T.filter Q = univ.filter Q := by
    ext v
    simp only [T,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨sub v h,h⟩⟩
  have eq2 : (T.filter fun j => ¬ Q j) = (univ.filter fun j => P j ∧ ¬ Q j) := by
    ext v
    simp [T]
  rw [eq1,eq2] at part
  have es : ((univ.filter Q).card:ℝ) + ((univ.filter fun j => P j ∧ ¬ Q j).card:ℝ)
      = ((univ.filter P).card:ℝ) := by exact_mod_cast part
  have d1 := mul_le_mul_of_nonneg_left hr hd
  have d2 := mul_le_mul_of_nonneg_right hg (mul_nonneg hd hm)
  have nn : 0 ≤ d*m := mul_nonneg hd hm
  have lost0 := Nat.cast_nonneg (α:=ℝ) ((univ.filter fun j => P j ∧ ¬ Q j).card)
  constructor <;> nlinarith only [es,lo,hi,loss,d1,d2,nn,lost0]

theorem matching_after_deletions (A B : X → Y → Prop) (sub : ∀ i j, B i j → A i j)
    (bad : Finset (X × X)) (r : ℕ) (d γ : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1/200) (hr : 0 < r) (bal : Fintype.card X = Fintype.card Y)
    (many : 100 ≤ d^2*(Fintype.card X : ℝ)) (small : (r:ℝ) ≤ d*(Fintype.card X:ℝ)/100)
    (row : ∀ i, (1-γ)*d*(Fintype.card X:ℝ) ≤ (LeafRegular.row A i).card ∧
      ((LeafRegular.row A i).card:ℝ) ≤ (1+γ)*d*(Fintype.card X:ℝ))
    (col : ∀ j, (1-γ)*d*(Fintype.card X:ℝ) ≤ (LeafRegular.col A j).card ∧
      ((LeafRegular.col A j).card:ℝ) ≤ (1+γ)*d*(Fintype.card X:ℝ))
    (codeg : ∀ i k, (i,k) ∉ bad → LeafMoments.codegree A i k ≤ (1+γ)*d^2*(Fintype.card X:ℝ))
    (lin : 3*γ*(Fintype.card X:ℝ) ≤ (1/200:ℝ)^2/2*(r:ℝ))
    (exc : (bad.card:ℝ)*(Fintype.card X:ℝ) ≤ (1/200:ℝ)^2/2*d^2*(r:ℝ)^3)
    (dr : ∀ i, ((univ.filter fun j => A i j ∧ ¬ B i j).card:ℝ) ≤ d*(r:ℝ)/200)
    (dc : ∀ j, ((univ.filter fun i => A i j ∧ ¬ B i j).card:ℝ) ≤ d*(r:ℝ)/200) :
    (LeafSwitch.pool B).Nonempty ∧ ∀ i j, d*(Fintype.card X:ℝ)*(LeafSwitch.hit B i j).card ≤
      2*(LeafSwitch.pool B).card := by
  have m0 := Nat.cast_nonneg (α:=ℝ) (Fintype.card X)
  have hrm : (r:ℝ) ≤ Fintype.card X := by
    have h := mul_le_mul_of_nonneg_right hd1 m0
    linarith
  apply LeafUniform.one_edge B d r hd hd1 hr bal many small
  · intro i
    exact preserve_degree (A i) (B i) (sub i) hd.le m0 hg1 hrm (row i).1 (row i).2 (dr i)
  · intro j
    exact preserve_degree (fun i => A i j) (fun i => B i j) (fun i => sub i j)
      hd.le m0 hg1 hrm (col j).1 (col j).2 (dc j)
  · apply LeafResilience.regular_after_deletions A B sub bad r d γ hd.le hg
    · intro i
      rw [←bal,degree_count]
      exact (row i).1
    · simpa only [←bal] using codeg
    · rwa [←bal]
    · rwa [←bal]
    · exact dr

end LeafLocal

namespace LeafLabels
open Finset
open scoped Classical
variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

noncomputable def count (label : X → K) (k : K) := (univ.filter fun x => label x=k).card

lemma by_label (label : X → K) (h : K → ℝ) :
    ∑ x, h (label x) = ∑ k, (count label k:ℝ)*h k := by
  calc
    _ = ∑ x, ∑ k : K, if label x=k then h k else 0 := by
      apply sum_congr rfl
      intro x _
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [←sum_filter]
      simp [count]

lemma same_label_bound (label : X → K) (B : ℝ) (cap : ∀ k, (count label k:ℝ) ≤ B) :
    ((LeafCuts.edges (fun i j => label i=label j) univ univ).card:ℝ) ≤ (Fintype.card X:ℝ)*B := by
  rw [LeafCuts.row_sum,Nat.cast_sum]
  calc
    _ ≤ ∑ _i : X, B := by
      apply sum_le_sum
      intro i _
      simpa only [count,eq_comm] using cap (label i)
    _ = _ := by simp

variable [DecidableEq Y]

lemma row_identity (D : Finset Y) (A : K → Finset Y) (label : X → K) (x : X) :
    (LeafRegular.row (fun i (z : D) => z.val ∈ A (label i)) x).card = (D ∩ A (label x)).card := by
  apply card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_inter.mpr ⟨z.property,by simpa [LeafRegular.row] using hz⟩
  · intro z _ w _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hd,hp⟩ := mem_inter.mp hy
    exact ⟨⟨y,hd⟩,by simpa [LeafRegular.row] using hp,rfl⟩

lemma col_identity (D : Finset Y) (A : K → Finset Y) (label : X → K) (y : D) :
    ((LeafRegular.col (fun i (z:D) => z.val ∈ A (label i)) y).card:ℝ) =
    ∑ k, if y.val ∈ A k then (count label k:ℝ) else 0 := by
  calc
    _ = ∑ i:X, (if y.val ∈ A (label i) then (1:ℝ) else 0) := by
      simp [LeafRegular.col]
    _ = ∑ k, (count label k:ℝ)*(if y.val∈A k then 1 else 0) := by
      exact by_label label (fun k => if y.val ∈ A k then 1 else 0)
    _ = _ := by
      apply sum_congr rfl
      intro k _
      by_cases h : y.val∈A k <;> simp [h]

lemma codeg_identity (D : Finset Y) (A : K → Finset Y) (label : X → K) (i j : X) :
    LeafMoments.codegree (fun x (y:D) => y.val ∈ A (label x)) i j =
    ((D ∩ A (label i) ∩ A (label j)).card:ℝ) := by
  calc
    _ = ∑ y:D, (if y.val∈A (label i) ∧ y.val∈A (label j) then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro y _
      by_cases a : y.val ∈ A (label i) <;> by_cases b : y.val∈ A (label j) <;> simp [LeafMoments.mark,a,b]
    _ = (((univ : Finset D).filter fun y => y.val∈A (label i) ∧ y.val∈A (label j)).card:ℝ) := by simp
    _ = _ := by
      apply congrArg Nat.cast
      apply card_bij (fun z _ => z.val)
      · intro z hz
        obtain ⟨hi,hj⟩ := (mem_filter.mp hz).2
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨z.property,hi⟩,hj⟩
      · intro z _ w _ h
        exact Subtype.ext h
      · intro y hy
        obtain ⟨hd,hj⟩ := mem_inter.mp hy
        obtain ⟨hD,hi⟩ := mem_inter.mp hd
        exact ⟨⟨y,hD⟩,mem_filter.mpr ⟨mem_univ _,hi,hj⟩,rfl⟩

end LeafLabels

namespace LeafColors
open Finset
open scoped Classical
variable {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

noncomputable def choices (D : Finset Y) (label : D → K) (A : K → Finset Y)
    (used : K → Y → Prop) : Finset (Equiv.Perm D) :=
  LeafSwitch.pool (fun i j => j.val∈A (label i) ∧ ¬used (label i) j.val)

lemma valid {D : Finset Y} {label : D → K} {A : K → Finset Y} {used : K → Y → Prop}
    {f : Equiv.Perm D} (hf : f ∈ choices D label A used) (i : D) :
    (f i).val∈A (label i) ∧ ¬used (label i) (f i).val := by
  have support : ∀ j, (f j).val∈A (label j) ∧ ¬used (label j) (f j).val := by
    simpa only [choices,LeafSwitch.pool,mem_filter,mem_univ,true_and] using hf
  exact support i

set_option maxHeartbeats 1200000 in
theorem distribution (D : Finset Y) (label : D → K) (A : K → Finset Y) (used : K → Y → Prop)
    (r : ℕ) (α γ B q : ℝ) (ha : 0 < α) (ha1 : α ≤ 1) (hg : 0 ≤ γ) (hg1 : γ ≤ 1/200)
    (hr : 0 < r) (many : 100 ≤ α^2*(D.card:ℝ)) (small : (r:ℝ) ≤ α*(D.card:ℝ)/100)
    (row : ∀ k, 0 < LeafLabels.count label k →
      (1-γ)*α*(D.card:ℝ) ≤ (D∩A k).card ∧ ((D∩A k).card:ℝ) ≤ (1+γ)*α*(D.card:ℝ))
    (col : ∀ y ∈ D, (1-γ)*α*(D.card:ℝ) ≤ (∑ k, if y∈A k then (LeafLabels.count label k:ℝ) else 0) ∧
      (∑ k, if y∈A k then (LeafLabels.count label k:ℝ) else 0) ≤ (1+γ)*α*(D.card:ℝ))
    (codeg : ∀ k l, k≠l → 0<LeafLabels.count label k → 0<LeafLabels.count label l →
      ((D∩A k∩A l).card:ℝ) ≤ (1+γ)*α^2*(D.card:ℝ))
    (cap : ∀ k, (LeafLabels.count label k:ℝ) ≤ B)
    (lin : 3*γ*(D.card:ℝ) ≤ (1/200:ℝ)^2/2*(r:ℝ))
    (exc : B*(D.card:ℝ)^2 ≤ (1/200:ℝ)^2/2*α^2*(r:ℝ)^3)
    (dr : ∀ k, (((univ : Finset D).filter fun j => used k j.val).card:ℝ) ≤ α*(r:ℝ)/200)
    (dc : ∀ j:D, (((univ : Finset D).filter fun i => used (label i) j.val).card:ℝ) ≤ α*(r:ℝ)/200)
    (qok : 2 ≤ q*α*(D.card:ℝ)) :
    let P := choices D label A used
    P.Nonempty ∧ ∀ i j : D, ((P.filter fun f => f i=j).card:ℝ) ≤ q*(P.card:ℝ) := by
  classical
  let old (i j : D) := j.val∈A (label i)
  let new (i j : D) := old i j ∧ ¬used (label i) j.val
  let bad := LeafCuts.edges (fun (i j:D) => label i=label j) univ univ
  have seen (i:D) : 0 < LeafLabels.count label (label i) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have lrow (i:D) : (1-γ)*α*(Fintype.card D:ℝ) ≤ (LeafRegular.row old i).card ∧
      ((LeafRegular.row old i).card:ℝ) ≤ (1+γ)*α*(Fintype.card D:ℝ) := by
    rw [Fintype.card_coe,LeafLabels.row_identity D A label i]
    exact row _ (seen i)
  have lcol (j:D) : (1-γ)*α*(Fintype.card D:ℝ) ≤ (LeafRegular.col old j).card ∧
      ((LeafRegular.col old j).card:ℝ) ≤ (1+γ)*α*(Fintype.card D:ℝ) := by
    rw [Fintype.card_coe,LeafLabels.col_identity D A label j]
    exact col j.val j.property
  have cod (i k:D) (h : (i,k) ∉ bad) : LeafMoments.codegree old i k ≤
      (1+γ)*α^2*(Fintype.card D:ℝ) := by
    have dif : label i ≠ label k := fun eq => h (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,eq⟩)
    rw [Fintype.card_coe,LeafLabels.codeg_identity D A label i k]
    exact codeg _ _ dif (seen i) (seen k)
  have ex : (bad.card:ℝ)*(Fintype.card D:ℝ) ≤ (1/200:ℝ)^2/2*α^2*(r:ℝ)^3 := by
    have b := LeafLabels.same_label_bound label B cap
    rw [Fintype.card_coe] at b ⊢
    have bound := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg D.card)
    change (bad.card:ℝ)*(D.card:ℝ) ≤ _ at bound
    nlinarith only [bound,exc]
  have deleteR (i:D) : ((univ.filter fun j => old i j ∧ ¬new i j).card:ℝ) ≤ α*(r:ℝ)/200 := by
    apply le_trans _ (dr (label i))
    exact_mod_cast (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _,by
      obtain ⟨good,removed⟩ := (mem_filter.mp hj).2
      by_contra! absent
      exact removed ⟨good,absent⟩⟩) :
      (univ.filter fun j => old i j ∧ ¬new i j).card ≤ (univ.filter fun j:D => used (label i) j.val).card)
  have deleteC (j:D) : ((univ.filter fun i => old i j ∧ ¬new i j).card:ℝ) ≤ α*(r:ℝ)/200 := by
    apply le_trans _ (dc j)
    exact_mod_cast (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,by
      obtain ⟨good,removed⟩ := (mem_filter.mp hi).2
      by_contra! absent
      exact removed ⟨good,absent⟩⟩) :
      (univ.filter fun i => old i j ∧ ¬new i j).card ≤ (univ.filter fun i:D => used (label i) j.val).card)
  obtain ⟨ne,freq⟩ := LeafLocal.matching_after_deletions old new (fun _ _ h => h.1) bad r α γ
    ha ha1 hg hg1 hr rfl (by simpa using many) (by simpa using small) lrow lcol cod
    (by simpa using lin) ex (fun i => by convert deleteR i using 2 <;> congr!)
    (fun j => by convert deleteC j using 2 <;> congr!)
  refine ⟨ne,fun i j => ?_⟩
  have pop : (0:ℝ) < D.card := by
    by_contra! no
    have zero : (D.card:ℝ)=0 := le_antisymm no (Nat.cast_nonneg _)
    rw [zero,mul_zero] at many
    norm_num at many
  have factor := mul_pos ha pop
  have bound := freq i j
  rw [Fintype.card_coe] at bound
  have pool_eq : LeafSwitch.pool new = choices D label A used := by
    ext f
    simp [LeafSwitch.pool,choices,new,old]
  have hit_eq : LeafSwitch.hit new i j = ((choices D label A used).filter fun f => f i=j) := by
    ext f
    simp only [LeafSwitch.hit,mem_filter,pool_eq]
  rw [hit_eq,pool_eq] at bound
  apply le_of_mul_le_mul_left _ factor
  calc
    _ ≤ 2*((choices D label A used).card:ℝ) := bound
    _ ≤ (q*α*(D.card:ℝ))*((choices D label A used).card:ℝ) :=
      mul_le_mul_of_nonneg_right qok (Nat.cast_nonneg _)
    _ = _ := by ring

end LeafColors

namespace LeafMeans
open Finset
open scoped Classical
variable {X Y K : Type*} [Fintype X] [Fintype Y]

lemma mass_at (P : Finset (X ≃ Y)) (i : X) (w : Y → ℝ) :
    ∑ f ∈ P, w (f i) = ∑ y, w y * ((P.filter fun f => f i = y).card:ℝ) := by
  calc
    _ = ∑ f ∈ P, ∑ y : Y, if f i = y then w y else 0 := by
      apply sum_congr rfl
      intro f _
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [←sum_filter]
      simp [mul_comm]

lemma edge_payoff (P : Finset (X ≃ Y)) (A : X → Y → Prop) (q : ℝ)
    (mass : ∀ i y, ((P.filter fun f => f i = y).card:ℝ) ≤ q*(P.card:ℝ))
    (valid : ∀ f ∈ P, ∀ i, A i (f i))
    (w : X → Y → ℝ) (nonnegative : ∀ i y, 0 ≤ w i y) :
    ∑ f ∈ P, ∑ i, w i (f i) ≤ (q*(P.card:ℝ)) * ∑ i, ∑ y, if A i y then w i y else 0 := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mass_at,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases h : A i y
  · simpa [h,mul_comm] using mul_le_mul_of_nonneg_left (mass i y) (nonnegative i y)
  · have no : (P.filter fun f => f i = y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hp,eq⟩ := mem_filter.mp hf
      exact h (eq ▸ valid f hp i)
    simp [h,no]

noncomputable def row_loss (color : X → K) (k : K) (W : Finset Y) (f : X ≃ Y) : ℕ :=
  (univ.filter fun i => color i = k ∧ f i ∈ W).card

lemma row_cap (color : X → K) (k : K) (W : Finset Y) (f : X ≃ Y) :
    row_loss color k W f ≤ (univ.filter fun i => color i=k).card :=
  card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)

lemma row_mean (P : Finset (X ≃ Y)) (color : X → K) (k : K) (W : Finset Y) (q : ℝ)
    (mass : ∀ i y, ((P.filter fun f => f i = y).card:ℝ) ≤ q*(P.card:ℝ)) :
    ∑ f ∈ P, (row_loss color k W f:ℝ) ≤
    q*(P.card:ℝ)*((univ.filter fun i => color i=k).card:ℝ)*(W.card:ℝ) := by
  let pay (i : X) (y : Y) : ℝ := if color i=k ∧ y∈W then 1 else 0
  have nn (i : X) (y : Y) : 0 ≤ pay i y := by dsimp [pay]; split <;> norm_num
  have localMass (f : X ≃ Y) : (row_loss color k W f:ℝ) = ∑ i, pay i (f i) := by
    simp only [row_loss,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    dsimp [pay]
    split <;> norm_num
  have wsum (i:X) : ∑ y, pay i y = if color i=k then (W.card:ℝ) else 0 := by
    by_cases h : color i=k
    · simp [pay,h]
    · simp [pay,h]
  have bound : ∑ f ∈ P, ∑ i, pay i (f i) ≤ (q*(P.card:ℝ))*∑ i, ∑ y, pay i y := by
    simpa using edge_payoff P (fun _ _ => True) q mass (by simp) pay nn
  simp_rw [wsum] at bound
  rw [←sum_filter] at bound
  simp only [sum_const,nsmul_eq_mul] at bound
  simp only [localMass]
  simpa [mul_assoc] using bound

lemma column_mean (P : Finset (X ≃ Y)) (color : X → K) (y : Y) (A : K → Y → Prop)
    (weight : K → ℝ) (nn : ∀ k, 0 ≤ weight k) (q : ℝ)
    (mass : ∀ i z, ((P.filter fun f => f i=z).card:ℝ) ≤ q*(P.card:ℝ))
    (valid : ∀ f ∈ P, ∀ i, A (color i) (f i)) :
    ∑ f ∈ P, weight (color (f.symm y)) ≤
      q*(P.card:ℝ)*∑ i:X, if A (color i) y then weight (color i) else 0 := by
  let pay (i:X) (z:Y) : ℝ := if z=y then weight (color i) else 0
  have pos (i:X) (z:Y) : 0 ≤ pay i z := by dsimp [pay]; split <;> first | exact nn _ | exact le_rfl
  have one (f : X ≃ Y) : ∑ i, pay i (f i) = weight (color (f.symm y)) := by
    simp [pay,←Equiv.eq_symm_apply]
  have col (i:X) : (∑ z, if A (color i) z then pay i z else 0) =
      if A (color i) y then weight (color i) else 0 := by
    rw [sum_eq_single y]
    · simp [pay]
    · intro z _ hz
      simp [pay,hz]
    · simp
  simpa only [one,col] using edge_payoff P (fun i z => A (color i) z) q mass valid pay pos

end LeafMeans

namespace LeafExposure
open Finset Real
open scoped Classical
variable {V K Y : Type*} [Fintype V] [Fintype K]

noncomputable def credit (D : V → Finset Y) (A : K → Finset Y) (w : V → K → ℝ)
    (q overlap : ℝ) (u : V) : (V × K) ⊕ (V × Y) → ℝ
  | .inl (_,k) => q*overlap*w u k
  | .inr (v,y) => if y∈D v ∧ y∈D u then q*∑ k, if y∈A k then w u k*w v k else 0 else 0

lemma credit_nonneg (D : V → Finset Y) (A : K → Finset Y) (w : V → K → ℝ)
    {q overlap : ℝ} (hq : 0 ≤ q) (ho : 0 ≤ overlap) (nn : ∀ u k, 0 ≤ w u k)
    (u : V) (t : (V × K) ⊕ (V × Y)) : 0 ≤ credit D A w q overlap u t := by
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · exact mul_nonneg (mul_nonneg hq ho) (nn _ _)
  · dsimp only [credit]
    split
    · apply mul_nonneg hq
      apply sum_nonneg
      intro k _
      split <;> first | exact mul_nonneg (nn _ _) (nn _ _) | exact le_rfl
    · exact le_rfl

theorem total (D : V → Finset Y) (A : K → Finset Y) (w : V → K → ℝ)
    {q overlap guest incoming row : ℝ} (hq : 0 ≤ q) (ho : 0 ≤ overlap) (nn : ∀ u k, 0 ≤ w u k)
    (totalGuest : ∀ k, ∑ u, w u k ≤ guest)
    (available : ∀ v y, y∈D v → (∑ k, if y∈A k then w v k else 0) ≤ row)
    (inc : ∀ k y, y∈A k → (∑ u, if y∈D u then w u k else 0) ≤ incoming)
    (incoming0 : 0 ≤ incoming) (row0 : 0 ≤ row)
    (t : (V × K) ⊕ (V × Y)) :
    ∑ u, credit D A w q overlap u t ≤ max (q*overlap*guest) (q*incoming*row) := by
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · simp only [credit,←mul_sum]
    exact (mul_le_mul_of_nonneg_left (totalGuest k) (mul_nonneg hq ho)).trans (le_max_left ..)
  · by_cases hy : y∈D v
    · apply le_trans _ (le_max_right ..)
      have rearrange :
        (∑ u, credit D A w q overlap u (.inr (v,y))) =
          q*∑ k, if y∈A k then w v k * ∑ u, if y∈D u then w u k else 0 else 0 := by
        let contribution (u:V) (k:K) := if y∈D u ∧ y∈A k then q*(w v k*w u k) else 0
        calc
          _ = ∑ u, ∑ k, contribution u k := by
            apply sum_congr rfl
            intro u _
            by_cases hu : y∈D u
            · simp [credit,contribution,hy,hu,mul_sum,mul_ite,mul_comm]
            · simp [credit,contribution,hy,hu]
          _ = ∑ k, ∑ u, contribution u k := sum_comm
          _ = _ := by
            rw [mul_sum]
            apply sum_congr rfl
            intro k _
            by_cases hk : y∈A k
            · simp [contribution,hk,mul_sum,mul_ite]
            · simp [contribution,hk]
      rw [rearrange]
      have sumCap :
          (∑ k, if y∈A k then w v k*(∑ u, if y∈D u then w u k else 0) else 0) ≤
          incoming*(∑ k, if y∈A k then w v k else 0) := by
        rw [mul_sum]
        apply sum_le_sum
        intro k _
        by_cases h : y∈A k
        · simpa [h,mul_comm] using mul_le_mul_of_nonneg_left (inc k y h) (nn v k)
        · simp [h]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sumCap.trans (mul_le_mul_of_nonneg_left
        (available v y hy) incoming0)) hq
    · simp [credit,hy]
      exact Or.inr (mul_nonneg (mul_nonneg hq incoming0) row0)

end LeafExposure

namespace LeafPotential
open Finset Real
open scoped Classical

lemma exp_chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + 2*x := by
  have h : exp ((1-x)*0+x*1) ≤ (1-x)*exp 0+x*exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hx (by ring)
  simp only [mul_zero,zero_add,mul_one,Real.exp_zero] at h
  have p := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hx
  linarith

lemma one_budget {V : Type*} (choices : Finset V) (c : V → ℝ) (B a : ℝ) (hB : 0 < B)
    (cap : ∀ v ∈ choices, 0 ≤ c v ∧ c v ≤ B)
    (mean : ∑ v ∈ choices, c v ≤ (choices.card:ℝ)*a) :
    ∑ v ∈ choices, exp ((c v-2*a)/B) ≤ (choices.card:ℝ) := by
  have costs : ∑ v ∈ choices, exp (c v/B) ≤ (choices.card:ℝ)*exp (2*a/B) := by
    calc
      _ ≤ ∑ v ∈ choices, (1+2*(c v/B)) := sum_le_sum (fun v hv =>
        exp_chord (div_nonneg (cap v hv).1 hB.le) ((div_le_one hB).mpr (cap v hv).2))
      _ = (choices.card:ℝ)+(2/B)*(∑ v ∈ choices, c v) := by
        rw [sum_add_distrib,mul_sum]
        simp only [sum_const,nsmul_eq_mul,mul_one]
        congr 1
        apply sum_congr rfl
        intro v _
        ring
      _ ≤ (choices.card:ℝ)*(1+2*a/B) := by
        have e := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2/B)
        calc
          _ ≤ (choices.card:ℝ)+(2/B)*((choices.card:ℝ)*a) := add_le_add le_rfl e
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (2*a/B)])
        (Nat.cast_nonneg _)
  calc
    _ = exp (-(2*a/B)) * ∑ v ∈ choices, exp (c v/B) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [←exp_add]
      congr 1
      ring
    _ ≤ exp (-(2*a/B))*((choices.card:ℝ)*exp (2*a/B)) :=
      mul_le_mul_of_nonneg_left costs (exp_pos _).le
    _ = _ := by rw [mul_left_comm,←exp_add,neg_add_cancel,exp_zero,mul_one]

theorem choose {V T : Type*} (choices : Finset V) (targets : Finset T) (nonempty : choices.Nonempty)
    (cost : V → T → ℝ) (credit mass : T → ℝ) (B : ℝ) (hB : 0 < B)
    (positive : ∀ t ∈ targets, 0 ≤ mass t)
    (cap : ∀ t ∈ targets, ∀ v ∈ choices, 0 ≤ cost v t ∧ cost v t ≤ B)
    (mean : ∀ t ∈ targets, ∑ v ∈ choices, cost v t ≤ (choices.card:ℝ)*credit t) :
    ∃ v ∈ choices, ∑ t ∈ targets, mass t * exp ((cost v t-2*credit t)/B) ≤
      ∑ t ∈ targets, mass t := by
  apply exists_le_of_sum_le nonempty
  calc
    (∑ v ∈ choices, ∑ t ∈ targets, mass t * exp ((cost v t-2*credit t)/B)) =
      ∑ t ∈ targets, mass t * ∑ v ∈ choices, exp ((cost v t-2*credit t)/B) := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t ∈ targets, mass t*(choices.card:ℝ) :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left
        (one_budget choices (fun v => cost v t) B (credit t) hB (cap t ht) (mean t ht)) (positive t ht))
    _ = ∑ _v ∈ choices, ∑ t ∈ targets, mass t := by
      simp [←sum_mul,mul_comm]

theorem avoid_overload {T : Type*} (targets : Finset T) (load credit : T → ℝ) (B : ℝ) (hB : 0 < B)
    (invariant : ∑ t ∈ targets, exp ((load t-2*credit t)/B) ≤ (targets.card:ℝ)) {t} (ht : t ∈ targets) :
    load t ≤ 2*credit t + B*log (targets.card:ℝ) := by
  have ex : exp ((load t-2*credit t)/B) ≤ targets.card :=
    (single_le_sum (f := fun t => exp ((load t-2*credit t)/B)) (fun i _ => (exp_pos _).le) ht).trans invariant
  have pos : (0:ℝ) < targets.card := by exact_mod_cast (card_pos.mpr ⟨t,ht⟩)
  have estimate := (Real.le_log_iff_exp_le pos).mpr ex
  have scaled := (div_le_iff₀ hB).mp estimate
  linarith

end LeafPotential

namespace LeafStages
open Finset Real
open scoped Classical

theorem select {State T : Type*} (Option : ℕ → Type*) (targets : Finset T) (n : ℕ) (B : ℝ) (hB : 0 < B)
    (credit : ℕ → T → ℝ) (load : ℕ → State → T → ℝ)
    (legal : ℕ → State → Prop) (options : (h : ℕ) → State → Finset (Option h)) (next : (h : ℕ) → State → Option h → State)
    (start : State) (init : legal 0 start) (zeroLoad : ∀ t ∈ targets, load 0 start t = 0)
    (step : ∀ h < n, ∀ state, legal h state →
      (∀ t ∈ targets, load h state t ≤ 2*(∑ i ∈ range h, credit i t)+B*log (targets.card:ℝ)) →
      (options h state).Nonempty ∧
      (∀ v ∈ options h state, legal (h+1) (next h state v)) ∧
      (∀ t ∈ targets, ∀ v ∈ options h state,
        0 ≤ load (h+1) (next h state v) t-load h state t ∧ load (h+1) (next h state v) t-load h state t ≤ B) ∧
      (∀ t ∈ targets, ∑ v ∈ options h state, (load (h+1) (next h state v) t-load h state t) ≤
        ((options h state).card:ℝ)*credit h t)) :
    ∃ state, legal n state ∧ ∀ t ∈ targets,
      load n state t ≤ 2*(∑ i ∈ range n, credit i t)+B*log (targets.card:ℝ) := by
  classical
  let paid (h : ℕ) (t : T) := ∑ i ∈ range h, credit i t
  let potential (h : ℕ) (s : State) := ∑ t ∈ targets, exp ((load h s t-2*paid h t)/B)
  have reach (h : ℕ) (hn : h ≤ n) : ∃ s, legal h s ∧ potential h s ≤ (targets.card:ℝ) := by
    induction h with
    | zero =>
      refine ⟨start,init,?_⟩
      dsimp [potential,paid]
      calc
        _ = ∑ _t ∈ targets, (1:ℝ) := by
          apply sum_congr rfl
          intro t ht
          simp [zeroLoad t ht]
        _ ≤ (targets.card:ℝ) := by simp
    | succ h ih =>
      obtain ⟨s,leg,pot⟩ := ih (by omega)
      have control (t) (ht : t ∈ targets) := LeafPotential.avoid_overload targets (load h s) (paid h) B hB pot ht
      obtain ⟨ne,preserve,cap,avg⟩ := step h (by omega) s leg control
      let mass t := exp ((load h s t-2*paid h t)/B)
      let change (v : Option h) (t : T) := load (h+1) (next h s v) t-load h s t
      obtain ⟨v,hv,new⟩ := LeafPotential.choose (options h s) targets ne change (credit h) mass B hB
        (fun t _ => (exp_pos _).le) cap avg
      refine ⟨next h s v,preserve v hv,?_⟩
      calc
        potential (h+1) (next h s v) =
          ∑ t ∈ targets, mass t*exp ((change v t-2*credit h t)/B) := by
            apply sum_congr rfl
            intro t _
            dsimp only [mass,paid,change]
            rw [sum_range_succ,←exp_add]
            congr 1
            ring
        _ ≤ potential h s := new
        _ ≤ _ := pot
  obtain ⟨s,hs,p⟩ := reach n le_rfl
  exact ⟨s,hs,fun t ht => LeafPotential.avoid_overload targets (load n s) (paid n) B hB p ht⟩

end LeafStages

namespace LeafHosts
open Finset
open scoped Classical

def index (n : ℕ) [NeZero n] (h : ℕ) : Fin n :=
  ⟨h%n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

lemma index_val {n h : ℕ} [NeZero n] (hh : h<n) : (index n h).val = h := Nat.mod_eq_of_lt hh

variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

def occupied (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) (k : K) (y : Y) : Prop :=
  ∃ i : D u, label u i=k ∧ (f i).val=y

lemma occupied_at (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) (k : K) (y : D u) :
    occupied D label u f k y.val ↔ label u (f.symm y)=k := by
  constructor
  · rintro ⟨i,hi,hy⟩
    have e : f i=y := Subtype.ext hy
    simpa [← e] using hi
  · intro h
    exact ⟨f.symm y,h,by simp⟩

noncomputable def delta (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) : (Fin n × K) ⊕ (Fin n × Y) → ℝ
  | .inl (v,k) => if u=v then 0 else ((univ : Finset (D v)).filter fun y => occupied D label u f k y.val).card
  | .inr (v,y) => if y∈D v then ((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card else 0

lemma row_transfer (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u v : Fin n)
    (f : Equiv.Perm (D u)) (k : K) :
    ((univ : Finset (D v)).filter fun y => occupied D label u f k y.val).card =
    LeafMeans.row_loss (label u) k (univ.filter fun a : D u => a.val∈D v) f := by
  classical
  symm
  let dest (a:D u) (ha : a ∈ (univ.filter fun i => label u i=k ∧ f i∈(univ.filter fun a:D u => a.val∈D v))) :
      D v := ⟨(f a).val,(mem_filter.mp (mem_filter.mp ha).2.2).2⟩
  have same : LeafMeans.row_loss (label u) k (univ.filter fun a:D u => a.val∈D v) f =
      (univ.filter fun i => label u i=k ∧ f i∈(univ.filter fun a:D u => a.val∈D v)).card := by
    unfold LeafMeans.row_loss
    congr!
  rw [same]
  apply card_bij dest
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨i, (mem_filter.mp hi).2.1,rfl⟩⟩
  · intro a _ b _ he
    apply f.injective
    exact Subtype.ext (congrArg (fun z : D v => z.val) he)
  · intro z hz
    obtain ⟨i,hi,hy⟩ := (mem_filter.mp hz).2
    have inD : (f i).val∈D v := hy ▸ z.property
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi,mem_filter.mpr ⟨mem_univ _,inD⟩⟩,Subtype.ext hy⟩

lemma column_value (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u v : Fin n)
    (f : Equiv.Perm (D u)) (y : Y) (hy : y∈D u) :
    ((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card =
      LeafLabels.count (label v) (label u (f.symm ⟨y,hy⟩)) := by
  apply congrArg Finset.card
  ext i
  simp only [LeafLabels.count,mem_filter,mem_univ,true_and]
  exact (occupied_at D label u f _ ⟨y,hy⟩).trans eq_comm

lemma column_absent (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u v : Fin n)
    (f : Equiv.Perm (D u)) (y : Y) (hy : y∉D u) :
    ((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨a,_,ha⟩ := (mem_filter.mp hi).2
  exact hy (ha ▸ (f a).property)

lemma delta_cap (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) (B : ℝ) (hB : 0 ≤ B)
    (cap : ∀ v k, (LeafLabels.count (label v) k : ℝ) ≤ B)
    (t : (Fin n × K) ⊕ (Fin n × Y)) : 0 ≤ delta D label u f t ∧ delta D label u f t ≤ B := by
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · by_cases h : u=v
    · simp [delta,h,hB]
    · simp only [delta,h,ite_false,row_transfer]
      exact ⟨Nat.cast_nonneg _,(by exact_mod_cast LeafMeans.row_cap (label u) k _ f :
        (LeafMeans.row_loss (label u) k _ f:ℝ) ≤ _).trans (cap u k)⟩
  · by_cases hv : y∈D v
    · simp only [delta,hv,ite_true]
      by_cases hu : y∈D u
      · rw [column_value D label u v f y hu]
        exact ⟨Nat.cast_nonneg _,cap _ _⟩
      · rw [column_absent D label u v f y hu]
        simpa using hB
    · simp [delta,hv,hB]

end LeafHosts

namespace LeafHosts
open Finset
open scoped Classical
variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

lemma intersection_card (D E : Finset Y) :
    ((univ : Finset D).filter fun i => i.val∈E).card = (D∩E).card := by
  apply card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_inter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨d,e⟩ := mem_inter.mp hy
    exact ⟨⟨y,d⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

theorem step_mean (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    (u : Fin n) (P : Finset (Equiv.Perm (D u))) (q overlap : ℝ) (hq : 0 ≤ q) (ho : 0 ≤ overlap)
    (pairBound : ∀ v, u≠v → ((D u∩D v).card:ℝ) ≤ overlap)
    (marg : ∀ i j : D u, ((P.filter fun f => f i=j).card:ℝ) ≤ q*(P.card:ℝ))
    (ok : ∀ f ∈ P, ∀ i, (f i).val∈A (label u i))
    (t : (Fin n × K) ⊕ (Fin n × Y)) :
    ∑ f ∈ P, delta D label u f t ≤ (P.card:ℝ)*
      LeafExposure.credit D A (fun v k => (LeafLabels.count (label v) k:ℝ)) q overlap u t := by
  classical
  let w (v : Fin n) (k : K) : ℝ := LeafLabels.count (label v) k
  have nn (v k) : 0 ≤ w v k := Nat.cast_nonneg _
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · by_cases eq : u=v
    · simp only [delta,eq,ite_true,sum_const_zero,LeafExposure.credit]
      positivity
    · let W := (univ : Finset (D u)).filter fun i => i.val∈D v
      have cardW : (W.card:ℝ) ≤ overlap := by rw [show W.card=(D u∩D v).card from intersection_card ..]; exact pairBound v eq
      have localBound := LeafMeans.row_mean P (label u) k W q
        (fun i j => by convert marg i j using 2 <;> congr!)
      simp only [delta,eq,ite_false,row_transfer,LeafExposure.credit]
      change (∑ f ∈ P, (LeafMeans.row_loss (label u) k W f:ℝ)) ≤ (P.card:ℝ)*(q*overlap*w u k)
      change _ ≤ q*(P.card:ℝ)*w u k*(W.card:ℝ) at localBound
      calc
        _ ≤ _ := localBound
        _ ≤ q*(P.card:ℝ)*w u k*overlap := mul_le_mul_of_nonneg_left cardW (by
          have := nn u k
          positivity)
        _ = _ := by ring
  · by_cases hv : y∈D v
    · by_cases hu : y∈D u
      · let z : D u := ⟨y,hu⟩
        have colmean := LeafMeans.column_mean P (label u) z (fun k (j : D u) => j.val∈A k) (w v)
          (nn v) q (fun i j => by convert marg i j using 2 <;> congr!) ok
        have byColor : (∑ i:D u, if y∈A (label u i) then w v (label u i) else 0) =
              ∑ k, if y∈A k then w u k*w v k else 0 := by
          calc
            _ = ∑ k, w u k*(if y∈A k then w v k else 0) :=
              LeafLabels.by_label (label u) (fun k => if y∈A k then w v k else 0)
            _ = _ := by apply sum_congr rfl; intro k _; split <;> simp_all
        have cm : (∑ f ∈ P, w v (label u (f.symm z))) ≤ q*(P.card:ℝ)*
          (∑ i:D u, if y∈A (label u i) then w v (label u i) else 0) := by
          convert colmean using 2 <;> congr!
        rw [byColor] at cm
        simp only [delta,hv,hu,ite_true,true_and,LeafExposure.credit]
        have vals (f : Equiv.Perm (D u)) :
            (((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card:ℝ)
              = w v (label u (f.symm z)) := by
          exact congrArg (fun a:ℕ => (a:ℝ)) (column_value D label u v f y hu)
        simp_rw [vals]
        calc
          _ ≤ _ := cm
          _ = _ := by change q*(P.card:ℝ)*_ = (P.card:ℝ)*(q*_); ring
      · simp only [delta,LeafExposure.credit,hv,hu,true_and,ite_true,ite_false,mul_zero]
        have emptyVal (f : Equiv.Perm (D u)) :
            (((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card:ℝ) = 0 := by
          exact_mod_cast column_absent D label u v f y hu
        simp_rw [emptyVal]
        simp
    · simp [delta,LeafExposure.credit,hv]

end LeafHosts

namespace LeafHistory
open Finset LeafHosts
open scoped Classical
variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

abbrev State (D : Fin n → Finset Y) := (u : Fin n) → Equiv.Perm (D u)

def used (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (h : ℕ) (s : State D) (k:K) (y:Y) : Prop :=
  ∃ i ∈ range h, occupied D label (index n i) (s (index n i)) k y

def legal (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    (h : ℕ) (s : State D) : Prop :=
  ∀ j ∈ range h, ∀ i : D (index n j), ((s (index n j)) i).val ∈ A (label _ i) ∧
    ¬used D label j s (label _ i) ((s (index n j)) i).val

noncomputable def loads (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K)
    (h : ℕ) (s : State D) (t : (Fin n×K) ⊕ (Fin n×Y)) :=
  ∑ i ∈ range h, delta D label (index n i) (s (index n i)) t

lemma index_ne {j h : ℕ} (hj : j<h) (hn : h<n) : index n j ≠ index n h := by
  intro eq
  have e := congrArg Fin.val eq
  rw [index_val (hj.trans hn),index_val hn] at e
  omega

lemma used_update (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K)
    {j h : ℕ} (hj : j≤h) (hn : h<n) (s : State D) (f : Equiv.Perm (D (index n h))) (k:K) (y:Y) :
    used D label j (Function.update s (index n h) f) k y ↔ used D label j s k y := by
  constructor <;> rintro ⟨i,hi,occ⟩ <;> refine ⟨i,hi,?_⟩
  · simpa [Function.update_of_ne (index_ne ((mem_range.mp hi).trans_le hj) hn)] using occ
  · simpa [Function.update_of_ne (index_ne ((mem_range.mp hi).trans_le hj) hn)] using occ

lemma extend (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    {h : ℕ} (hn : h<n) {s : State D} (good : legal D label A h s)
    {f : Equiv.Perm (D (index n h))}
    (hf : f ∈ LeafColors.choices (D (index n h)) (label _) A (used D label h s)) :
    legal D label A (h+1) (Function.update s (index n h) f) := by
  intro j hj i
  by_cases eq : j=h
  · subst j
    rw [Function.update_self,used_update D label le_rfl hn]
    exact LeafColors.valid hf i
  · have less : j<h := by have := mem_range.mp hj; omega
    rw [Function.update_of_ne (index_ne less hn),used_update D label less.le hn]
    exact good j (mem_range.mpr less) i

lemma one_more (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) {h : ℕ} (hn : h<n)
    (s : State D) (f : Equiv.Perm (D (index n h))) (t : (Fin n×K) ⊕ (Fin n×Y)) :
    loads D label (h+1) (Function.update s (index n h) f) t-loads D label h s t =
      delta D label (index n h) f t := by
  simp only [loads,sum_range_succ,Function.update_self]
  have same : (∑ i ∈ range h, delta D label (index n i) ((Function.update s (index n h) f) (index n i)) t) =
    ∑ i ∈ range h, delta D label (index n i) (s (index n i)) t := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (index_ne (mem_range.mp hi) hn)]
  rw [same]
  ring

lemma covered {U V : Type*} (points : Finset U) (past : Finset V) (test : V → U → Prop) :
    ((points.filter fun p => ∃ v ∈ past, test v p).card:ℝ) ≤
      ∑ v ∈ past, ((points.filter fun p => test v p).card:ℝ) := by
  classical
  have sub : (points.filter fun p => ∃ v ∈ past, test v p) ⊆
      past.biUnion (fun v => points.filter fun p => test v p) := by
    intro p hp
    obtain ⟨hm,v,hv,hvp⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hm,hvp⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le ..)
  exact_mod_cast bound

lemma row_damage (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) {h : ℕ} (hn : h<n)
    (s : State D) (k : K) :
    ((((univ : Finset (D (index n h))).filter fun y => used D label h s k y.val).card):ℝ) ≤
      loads D label h s (.inl (index n h,k)) := by
  let v := index n h
  let test (i : ℕ) (y : D v) := occupied D label (index n i) (s (index n i)) k y.val
  calc
    ((((univ : Finset (D (index n h))).filter fun y => used D label h s k y.val).card):ℝ) ≤
        ∑ j ∈ range h, (((univ : Finset (D v)).filter fun y => test j y).card:ℝ) := by
      convert covered (univ : Finset (D v)) (range h) test using 2 <;> congr!
    _ = loads D label h s (.inl (v,k)) := by
      unfold loads
      apply sum_congr rfl
      intro j hj
      simp only [delta,v,test,index_ne (mem_range.mp hj) hn,ite_false]

lemma column_damage (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (h : ℕ)
    (s : State D) (y : D (index n h)) :
    ((((univ : Finset (D (index n h))).filter fun i => used D label h s (label _ i) y.val).card):ℝ) ≤
      loads D label h s (.inr (index n h,y.val)) := by
  let v := index n h
  let test (j:ℕ) (i:D v) := occupied D label (index n j) (s (index n j)) (label v i) y.val
  calc
    ((((univ : Finset (D (index n h))).filter fun i => used D label h s (label _ i) y.val).card):ℝ) ≤
        ∑ j ∈ range h, (((univ : Finset (D v)).filter fun i => test j i).card:ℝ) := by
      convert covered (univ : Finset (D v)) (range h) test using 2 <;> congr!
    _ = loads D label h s (.inr (v,y.val)) := by
      unfold loads
      apply sum_congr rfl
      intro j _
      simp only [delta,v,test,y.property,ite_true]

end LeafHistory

namespace LeafSchedule
open Finset Real LeafHosts LeafHistory
open scoped Classical
variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

lemma index_self (u : Fin n) : index n u.val=u := Fin.ext (index_val u.isLt)

lemma partial_sum (a : Fin n → ℝ) (nn : ∀ u, 0 ≤ a u) {h : ℕ} (hn : h≤n) :
    ∑ j ∈ range h, a (index n j) ≤ ∑ u, a u := by
  calc
    _ ≤ ∑ j ∈ range n, a (index n j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => nn _)
    _ = ∑ u : Fin n, a (index n u.val) := (Fin.sum_univ_eq_sum_range (fun j => a (index n j)) n).symm
    _ = ∑ u, a u := by simp [index_self]

theorem allocate (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    (q overlap guest incoming row B budget : ℝ) (hq : 0 ≤ q) (ho : 0 ≤ overlap)
    (hi : 0 ≤ incoming) (hr : 0 ≤ row) (hB : 0 < B)
    (pairBound : ∀ u v, u≠v → ((D u∩D v).card:ℝ) ≤ overlap)
    (cap : ∀ u k, (LeafLabels.count (label u) k:ℝ) ≤ B)
    (guests : ∀ k, ∑ u, (LeafLabels.count (label u) k:ℝ) ≤ guest)
    (available : ∀ v y, y∈D v →
      (∑ k, if y∈A k then (LeafLabels.count (label v) k:ℝ) else 0) ≤ row)
    (incomingBound : ∀ k y, y∈A k →
      (∑ u, if y∈D u then (LeafLabels.count (label u) k:ℝ) else 0) ≤ incoming)
    (room : 2*max (q*overlap*guest) (q*incoming*row)+B*log (Fintype.card ((Fin n×K) ⊕ (Fin n×Y)):ℝ) ≤ budget)
    (uniform : ∀ u (used : K → Y → Prop),
      (∀ k, (((univ : Finset (D u)).filter fun y => used k y.val).card:ℝ) ≤ budget) →
      (∀ y:D u, (((univ : Finset (D u)).filter fun i => used (label u i) y.val).card:ℝ) ≤ budget) →
      let P := LeafColors.choices (D u) (label u) A used
      P.Nonempty ∧ ∀ i j:D u, ((P.filter fun f => f i=j).card:ℝ) ≤ q*(P.card:ℝ)) :
    ∃ s : LeafHistory.State D, (∀ u i, (s u i).val∈A (label u i)) ∧
      ∀ u v, u.val<v.val → ∀ i j, label u i=label v j → (s u i).val≠(s v j).val := by
  classical
  let T := (Fin n×K) ⊕ (Fin n×Y)
  let all := (univ : Finset T)
  let w (v : Fin n) (k:K) : ℝ := LeafLabels.count (label v) k
  let charge (u:Fin n) (t:T) := LeafExposure.credit D A w q overlap u t
  let pay (j : ℕ) (t:T) := charge (index n j) t
  let opts (h : ℕ) (s : LeafHistory.State D) :=
    LeafColors.choices (D (index n h)) (label _) A (LeafHistory.used D label h s)
  let update (h:ℕ) (s:LeafHistory.State D) (f:Equiv.Perm (D (index n h))) := Function.update s (index n h) f
  let start : LeafHistory.State D := fun u => Equiv.refl (D u)
  have positive (u t) : 0 ≤ charge u t := LeafExposure.credit_nonneg D A w hq ho
    (fun _ _ => Nat.cast_nonneg _) u t
  have total (t:T) : ∑ u, charge u t ≤ max (q*overlap*guest) (q*incoming*row) :=
    LeafExposure.total D A w hq ho (fun _ _ => Nat.cast_nonneg _) guests
      (fun v y hy => by convert available v y hy using 2 <;> congr!)
      (fun k y hy => by convert incomingBound k y hy using 2 <;> congr!) hi hr t
  have run : ∃ s : LeafHistory.State D, LeafHistory.legal D label A n s ∧ ∀ t ∈ all,
      LeafHistory.loads D label n s t ≤ 2*(∑ j ∈ range n, pay j t)+B*log (all.card:ℝ) := by
    refine LeafStages.select (fun h => Equiv.Perm (D (index n h))) all n B hB pay
      (LeafHistory.loads D label) (LeafHistory.legal D label A) opts update start ?_ ?_ ?_
    · intro i h
      simp at h
    · intro t _
      simp [LeafHistory.loads]
    · intro h hn s leg control
      have bound (t:T) : LeafHistory.loads D label h s t ≤ budget := by
        have hpartial := (partial_sum (fun u => charge u t) (fun u => positive u t) hn.le).trans (total t)
        have usedBound := control t (mem_univ _)
        change (∑ j ∈ range h, pay j t) ≤ _ at hpartial
        have eq : all.card=Fintype.card ((Fin n×K) ⊕ (Fin n×Y)) := card_univ
        rw [eq] at usedBound
        linarith only [usedBound,hpartial,room]
      let v := index n h
      obtain ⟨ne,marg⟩ := uniform v (LeafHistory.used D label h s)
        (fun k => (LeafHistory.row_damage D label hn s k).trans (bound (.inl (v,k))))
        (fun y => (LeafHistory.column_damage D label h s y).trans (bound (.inr (v,y.val))))
      refine ⟨ne,fun f hf => LeafHistory.extend D label A hn leg hf,?_,?_⟩
      · intro t _ f _
        rw [LeafHistory.one_more D label hn]
        exact LeafHosts.delta_cap D label _ f B hB.le cap t
      · intro t _
        have e := LeafHosts.step_mean D label A v (opts h s) q overlap hq ho (pairBound v)
          marg (fun f hf i => (LeafColors.valid hf i).1) t
        dsimp only [update]
        simp_rw [LeafHistory.one_more D label hn]
        exact e
  obtain ⟨s,legal,_⟩ := run
  have allowed (v : Fin n) (i:D v) : (s v i).val∈A (label v i) ∧
      ¬ LeafHistory.used D label v.val s (label v i) (s v i).val := by
    have h := legal v.val (mem_range.mpr v.isLt)
    rw [index_self] at h
    exact h i
  refine ⟨s,fun u i => (allowed u i).1,?_⟩
  intro u v huv i j color same
  apply (allowed v j).2
  refine ⟨u.val,mem_range.mpr huv,?_⟩
  rw [index_self]
  exact ⟨i,color,same⟩

end LeafSchedule

namespace LeafParameters
open Real

lemma nearly {p μ m M x : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 1/4) (hμ : 0 ≤ μ) (hm : 0 ≤ m)
    (host : |M-m| ≤ p*m) (count : |x-μ*m| ≤ p*(μ*m)) :
    (1-4*p)*μ*M ≤ x ∧ x ≤ (1+4*p)*μ*M := by
  obtain ⟨hl,hh⟩ := abs_le.mp host
  obtain ⟨cl,ch⟩ := abs_le.mp count
  have hLo : (1-p)*m ≤ M := by linarith
  have hHi : M ≤ (1+p)*m := by linarith
  have fLo : 0 ≤ (1-4*p)*μ := mul_nonneg (by linarith) hμ
  have fHi : 0 ≤ (1+4*p)*μ := by positivity
  have z := mul_nonneg hμ hm
  have g1 : (1-4*p)*(1+p) ≤ 1-p := by nlinarith only [hp,sq_nonneg p]
  have g2 : 1+p ≤ (1+4*p)*(1-p) := by nlinarith only [mul_nonneg hp (by linarith : 0 ≤ 2-4*p)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hHi fLo,mul_le_mul_of_nonneg_right g1 z,cl]
  · nlinarith only [mul_le_mul_of_nonneg_left hLo fHi,mul_le_mul_of_nonneg_right g2 z,ch]

lemma power_small {μ : ℝ} (hm : 0 ≤ μ) (h1 : μ ≤ 1) {u v : ℕ} (hvu : v≤u) :
    μ^u ≤ μ^v := pow_le_pow_of_le_one hm h1 hvu

lemma host_bounds {p m M : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 1/4) (hm : 0 ≤ m)
    (host : |M-m| ≤ p*m) : m/2 ≤ M ∧ M ≤ 2*m := by
  obtain ⟨lo,hi⟩ := abs_le.mp host
  have q := mul_le_mul_of_nonneg_right hp4 hm
  constructor <;> linarith

theorem local_bounds {μ p N M B : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp : 0 < p)
    (smallp : p ≤ μ^4/10000000000) (hN : 0 ≤ N) (scale : 1600 ≤ μ^2*p*N)
    (bigM : p*N/4 ≤ M) (hB : B ≤ μ^6*p*N/10000000000000000) :
    let r := ⌊μ*M/200⌋₊
    0 < r ∧ 100 ≤ μ^2*M ∧ (r:ℝ) ≤ μ*M/100 ∧ 4*p ≤ 1/200 ∧
      3*(4*p)*M ≤ (1/200:ℝ)^2/2*(r:ℝ) ∧
      B*M^2 ≤ (1/200:ℝ)^2/2*μ^2*(r:ℝ)^3 ∧
      μ^2*p*N/400000 ≤ μ*(r:ℝ)/200 ∧
      2 ≤ (8/(μ*p*N))*μ*M := by
  let r := ⌊μ*M/200⌋₊
  dsimp only
  have hpn : 0 < p*N := by
    by_contra! h
    have e := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) h
    nlinarith only [e,scale]
  have m0 : 0 ≤ M := (div_nonneg hpn.le (by norm_num)).trans bigM
  have square : 400 ≤ μ^2*M := by
    have := mul_le_mul_of_nonneg_left bigM (sq_nonneg μ)
    nlinarith only [this,scale]
  have p41 : μ^4 ≤ 1 := by simpa using power_small hμ.le hμ1 (by decide : 0≤4)
  have p4μ : μ^4 ≤ μ := by simpa using power_small hμ.le hμ1 (by decide : 1≤4)
  have μ2 : μ^2 ≤ μ := by simpa using power_small hμ.le hμ1 (by decide : 1≤2)
  have large : 400 ≤ μ*M := square.trans (mul_le_mul_of_nonneg_right μ2 m0)
  have low : μ*M/400 ≤ (r:ℝ) := by
    have near : μ*M/200 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have high : (r:ℝ) ≤ μ*M/200 := Nat.floor_le (by positivity)
  have posr : 0 < r := by exact_mod_cast (show (0:ℝ) < (r:ℝ) by linarith)
  have little : 12*p ≤ μ/32000000 := by linarith only [smallp,p4μ,hμ.le]
  have c1 := mul_le_mul_of_nonneg_right little m0
  have μ6 : μ^6 ≤ μ^5 := power_small hμ.le hμ1 (by decide)
  have pN : p*N ≤ 4*M := by linarith
  have b1 := mul_le_mul_of_nonneg_left pN (by positivity : 0 ≤ μ^6)
  have b2 := mul_le_mul_of_nonneg_right μ6 m0
  have hb : B ≤ 4/10000000000000000*μ^5*M := by nlinarith only [hB,b1,b2]
  have b3 := mul_le_mul_of_nonneg_right hb (sq_nonneg M)
  have lower3 : (μ*M/400)^3 ≤ (r:ℝ)^3 := by gcongr
  have b4 := mul_le_mul_of_nonneg_left lower3 (by positivity : 0 ≤ (1/200:ℝ)^2/2*μ^2)
  have μ5M3 : 0 ≤ μ^5*M^3 := by positivity
  have b5 := mul_le_mul_of_nonneg_left pN (sq_nonneg μ)
  have b6 := mul_le_mul_of_nonneg_left low hμ.le
  have denom : 0 < μ*p*N := by nlinarith only [mul_pos hμ hpn]
  refine ⟨posr,by linarith,by linarith,by linarith only [smallp,p41],by linarith only [c1,low],
    by nlinarith only [b3,b4,μ5M3],?_,?_⟩
  · have nonneg : 0 ≤ μ^2*M := by positivity
    nlinarith only [b5,b6,nonneg]
  · rw [show (8/(μ*p*N))*μ*M = (8*μ*M)/(μ*p*N) by ring,le_div_iff₀ denom]
    nlinarith only [mul_le_mul_of_nonneg_left pN hμ.le]

lemma logarithms (n : ℕ) (hn : 4 ≤ n) : 1 ≤ log (n:ℝ) ∧ log (2*(n:ℝ)^2) ≤ 3*log (n:ℝ) := by
  have four : (4:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  constructor
  · apply (le_log_iff_exp_le pos).2
    exact Real.exp_one_lt_three.le.trans (by linarith)
  · have two : log 2 ≤ log (n:ℝ) := Real.log_le_log (by norm_num) (by linarith)
    rw [log_mul (by norm_num) (pow_ne_zero _ pos.ne'),log_pow]
    push_cast
    linarith

end LeafParameters

namespace LeafRoom
open Real
open scoped Classical

lemma count_indices (n : ℕ) :
    Fintype.card (Set.Icc 2 n) ≤ n := by
  let encode (k : Set.Icc 2 n) : Fin n := ⟨k.val-1,by have := k.property.1; have := k.property.2; omega⟩
  have inj : Function.Injective encode := by
    intro k l h
    have d := congrArg Fin.val h
    change k.val-1=l.val-1 at d
    apply Subtype.ext
    have := k.property.1
    have := l.property.1
    omega
  simpa using Fintype.card_le_of_injective encode inj

theorem room (n : ℕ) (hn : 4 ≤ n) {μ p : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp : 0 < p)
    (little : p ≤ μ^4/10000000000) :
    let N : ℝ := n
    let q := 8/(μ*p*N)
    let B := (μ^6*p/10000000000000000)*N/log N
    2*max (q*(2*p^2*N)*(p*N/μ)) (q*(10*p^2*N/μ)*(μ*p*N))+
      B*log (Fintype.card ((Fin n×Set.Icc 2 n) ⊕ (Fin n×Fin n)):ℝ) ≤ μ^2*p*N/400000 := by
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have nn : (0:ℝ) < n := hN
  have cs := count_indices n
  have cN : (Fintype.card (Set.Icc 2 n):ℝ) ≤ N := by dsimp [N]; exact_mod_cast cs
  have logs := LeafParameters.logarithms n hn
  change 1 ≤ log N ∧ log (2*N^2) ≤ 3*log N at logs
  have logN : 0 < log N := by linarith only [logs.1]
  have cardinal : log (Fintype.card ((Fin n×Set.Icc 2 n) ⊕ (Fin n×Fin n)):ℝ) ≤ 3*log N := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
    apply le_trans _ logs.2
    apply log_le_log (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left cN hN.le]
  have bpos : 0 ≤ (μ^6*p/10000000000000000)*N/log N := by positivity
  have cost := mul_le_mul_of_nonneg_left cardinal bpos
  have logcancel : ((μ^6*p/10000000000000000)*N/log N)*(3*log N)=3*μ^6*p*N/10000000000000000 := by
    field_simp
  rw [logcancel] at cost
  have term1 : (8/(μ*p*N))*(2*p^2*N)*(p*N/μ)=16*p^2*N/μ^2 := by field_simp; ring
  have term2 : (8/(μ*p*N))*(10*p^2*N/μ)*(μ*p*N)=80*p^2*N/μ := by field_simp; ring
  have second : 80*p^2*N/μ ≤ 80*p^2*N/μ^2 := by
    apply (div_le_div_iff₀ hμ (sq_pos_of_pos hμ)).2
    have t := mul_le_mul_of_nonneg_left hμ1 (by positivity : 0 ≤ 80*p^2*N*μ)
    nlinarith only [t]
  have both : max (16*p^2*N/μ^2) (80*p^2*N/μ) ≤ 80*p^2*N/μ^2 :=
    max_le (div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (sq_nonneg p) hN.le]) (sq_nonneg μ)) second
  have small : 80*p^2*N/μ^2 ≤ 80*μ^2*p*N/10000000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).2
    have z := mul_le_mul_of_nonneg_right little (by positivity : 0 ≤ 80*p*N)
    nlinarith only [z]
  have mu6 : μ^6 ≤ μ^2 := LeafParameters.power_small hμ.le hμ1 (by decide)
  have tail := mul_le_mul_of_nonneg_right mu6 (by positivity : 0 ≤ p*N)
  have posq : 0 ≤ μ^2*p*N := by positivity
  dsimp only
  change 2*max ((8/(μ*p*N))*(2*p^2*N)*(p*N/μ)) ((8/(μ*p*N))*(10*p^2*N/μ)*(μ*p*N))+
    ((μ^6*p/10000000000000000)*N/log N)*log _ ≤ μ^2*p*N/400000
  rw [term1,term2]
  nlinarith only [both.trans small,cost,tail,posq]
end LeafRoom

namespace LeafBridge
open Finset
open scoped Classical
variable {K V Y : Type*} {L : K → Type*}

abbrev Slots (host : (k : K) → L k → V) (u : V) := (k:K) × {a:L k // host k a=u}

def sigma_color (G : K → Type*) (k:K) : {t : Sigma G // t.1=k} ≃ G k where
  toFun t := t.property ▸ t.val.2
  invFun a := ⟨⟨k,a⟩,rfl⟩
  left_inv := by rintro ⟨⟨l,a⟩,h⟩; cases h; rfl
  right_inv _ := rfl

variable [Fintype K] [∀ k, Fintype (L k)] [DecidableEq V]

noncomputable def slots_equiv (host : (k:K) → L k → V) (D : V → Finset Y)
    (bal : ∀ u, ∑ k, Nat.card {a:L k // host k a=u} = (D u).card) (u : V) :
    Slots host u ≃ D u := by
  classical
  apply Fintype.equivOfCardEq
  simpa [Slots,Fintype.card_sigma,Nat.card_eq_fintype_card] using bal u

theorem card_color (host : (k:K) → L k → V) (D : V → Finset Y)
    (e : (u:V) → Slots host u ≃ D u) (u : V) (k:K) :
    LeafLabels.count (fun t : D u => ((e u).symm t).1) k = Nat.card {a:L k // host k a=u} := by
  classical
  let fiber := {z : D u // ((e u).symm z).1=k}
  let transfer := Equiv.subtypeEquiv (e u).symm (p := fun z : D u => ((e u).symm z).1=k)
    (q := fun t : Slots host u => t.1=k) (fun _ => Iff.rfl)
  calc
    _ = Fintype.card fiber := by simp [fiber,LeafLabels.count,Fintype.card_subtype]
    _ = Fintype.card {a:L k // host k a=u} :=
      Fintype.card_congr (transfer.trans (sigma_color (fun i => {a:L i // host i a=u}) k))
    _ = _ := Nat.card_eq_fintype_card.symm

theorem assemble {n : ℕ} (host : (k:K) → L k → Fin n) (D : Fin n → Finset Y) (A : K → Finset Y)
    (e : (u:Fin n) → Slots host u ≃ D u) (s : (u:Fin n) → Equiv.Perm (D u))
    (allowed : ∀ u (i:D u), (s u i).val∈A (((e u).symm i).1))
    (apart : ∀ u v:Fin n, u.val<v.val → ∀ (i:D u) (j:D v), ((e u).symm i).1=((e v).symm j).1 →
      (s u i).val≠(s v j).val) :
    ∃ g : (k:K) → L k ↪ Y,
      (∀ k x, g k x∈D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x=host l y → g k x=g l y → k=l := by
  classical
  let target (k:K) (x:L k) : Y := (s (host k x) (e (host k x) ⟨k,⟨x,rfl⟩⟩)).val
  have at_host (u : Fin n) (k:K) (x:L k) (h : host k x=u) :
      target k x=(s u (e u ⟨k,⟨x,h⟩⟩)).val := by subst u; rfl
  have inject_slot (u:Fin n) (a b:Slots host u) (he : (s u (e u a)).val=(s u (e u b)).val) : a=b :=
    (e u).injective ((s u).injective (Subtype.ext he))
  have different (k l : K) (x:L k) (y:L l) (hl : (host k x).val < (host l y).val) (kl : k=l) :
      target k x≠target l y := by
    apply apart _ _ hl (e _ ⟨k,⟨x,rfl⟩⟩) (e _ ⟨l,⟨y,rfl⟩⟩)
    simpa only [Equiv.symm_apply_apply] using kl
  have inj (k:K) : Function.Injective (target k) := by
    intro x y eq
    by_cases hh : host k x=host k y
    · rw [at_host (host k x) k x rfl,at_host (host k x) k y hh.symm] at eq
      have slots := inject_slot _ _ _ eq
      have same : (⟨x,rfl⟩ : {a:L k // host k a=host k x}) = ⟨y,hh.symm⟩ :=
        eq_of_heq (Sigma.mk.inj slots).2
      exact congrArg Subtype.val same
    · rcases lt_or_gt_of_ne hh with h | h
      · exact (different k k x y h rfl eq).elim
      · exact (different k k y x h rfl eq.symm).elim
  refine ⟨fun k => ⟨target k,inj k⟩,?_,?_⟩
  · intro k x
    have h := allowed (host k x) (e (host k x) ⟨k,⟨x,rfl⟩⟩)
    simp only [Equiv.symm_apply_apply] at h
    exact mem_inter.mpr ⟨(s (host k x) (e (host k x) ⟨k,⟨x,rfl⟩⟩)).property,h⟩
  · intro k l x y hh eq
    change target k x=target l y at eq
    rw [at_host (host k x) k x rfl,at_host (host k x) l y hh.symm] at eq
    exact congrArg Sigma.fst (inject_slot _ _ _ eq)

end LeafBridge

open Finset Filter Real
open scoped Classical

set_option maxHeartbeats 1600000 in
theorem TierATargets.LeafMatching.match_remaining_leaves : TierATargets.LeafMatching.H2 := by
  classical
  intro μ hμ hμ1
  refine ⟨μ^4/10000000000, by positivity, ?_⟩
  intro p hpq
  obtain ⟨hp,little⟩ := hpq
  have μ4 : μ^4 ≤ 1 := by simpa using LeafParameters.power_small hμ.le hμ1 (by decide : 0≤4)
  have hp4 : p ≤ 1/4 := by linarith only [little.le,μ4]
  let d := μ^6*p/10000000000000000
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,hd, Filter.eventually_atTop.2 ⟨max 4 ⌈1600/(μ^2*p)⌉₊,?_⟩⟩
  intro n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have np : 0 < n := by omega
  have : NeZero n := ⟨np.ne'⟩
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast np
  have large : 1600 ≤ μ^2*p*N := by
    have ceilLe : ⌈1600/(μ^2*p)⌉₊ ≤ n := (le_max_right _ _).trans hn
    have rl : (⌈1600/(μ^2*p)⌉₊:ℝ) ≤ N := by dsimp [N]; exact_mod_cast ceilLe
    have raw := (div_le_iff₀ (by positivity : 0 < μ^2*p)).mp ((Nat.le_ceil _).trans rl)
    nlinarith only [raw]
  intro S C host D A weights
  let L (k:S) := {v:Fin k // v∉C k}
  let w (u:Fin n) (k:S) := Nat.card {x:L k // host k x=u}
  let m := p*N/2
  let B := d*N/log N
  let budget := μ^2*p*N/400000
  let Q := 8/(μ*p*N)
  have hg : 0 ≤ 4*p := by positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM0 : 0 ≤ m := by dsimp [m]; positivity
  have logs := LeafParameters.logarithms n hn4
  change 1 ≤ log N ∧ _ at logs
  have lg : 0 < log N := by linarith only [logs.1]
  have hB : 0 < B := by dsimp [B]; positivity
  have Bupper : B ≤ μ^6*p*N/10000000000000000 := by
    change d*N/log N ≤ _
    have denom := mul_le_mul_of_nonneg_left logs.1 (by positivity : 0 ≤ d*N)
    apply (div_le_iff₀ lg).2
    dsimp [d] at denom ⊢
    nlinarith only [denom]
  rintro ⟨balance,nearD,weightCap,rows,cols,codegrees,pairs,guestMass,inMass⟩
  let e := LeafBridge.slots_equiv host D balance
  let label (u:Fin n) (z:D u) : S := ((e u).symm z).1
  have counts (u:Fin n) (k:S) : LeafLabels.count (label u) k=w u k :=
    LeafBridge.card_color host D e u k
  have cap (u:Fin n) (k:S) : (LeafLabels.count (label u) k:ℝ) ≤ B := by
    rw [counts]
    exact weightCap u k
  have guests (k:S) : ∑ u, (LeafLabels.count (label u) k:ℝ) ≤ p*N/μ := by
    simp_rw [counts]
    exact guestMass k
  have incoming (k:S) (y:Fin n) (hy:y∈A k) :
      (∑ u, if y∈D u then (LeafLabels.count (label u) k:ℝ) else 0) ≤ 10*p^2*N/μ := by
    simp_rw [counts]
    convert inMass k y hy using 2
  have column (u:Fin n) (y:Fin n) (hy:y∈D u) :
      |(∑ k, if y∈A k then (LeafLabels.count (label u) k:ℝ) else 0)-μ*m| ≤ p*(μ*m) := by
    simp_rw [counts]
    convert cols u y hy using 2
  have available (u:Fin n) (y:Fin n) (hy:y∈D u) :
      (∑ k, if y∈A k then (LeafLabels.count (label u) k:ℝ) else 0) ≤ μ*p*N := by
    have upper := (abs_le.mp (column u y hy)).2
    have hpm := mul_le_mul_of_nonneg_right (show p ≤ 1 by linarith only [hp4])
      (by positivity : 0 ≤ μ*m)
    dsimp [m] at upper hpm
    nlinarith only [upper,hpm]
  have room := LeafRoom.room n hn4 hμ hμ1 hp little.le
  have uniform (u:Fin n) (used:S → Fin n → Prop)
      (dr : ∀ k, (((univ : Finset (D u)).filter fun y => used k y.val).card:ℝ) ≤ budget)
      (dc : ∀ y:D u, (((univ : Finset (D u)).filter fun i => used (label u i) y.val).card:ℝ) ≤ budget) :
      let P := LeafColors.choices (D u) (label u) A used
      P.Nonempty ∧ ∀ i j:D u, ((P.filter fun f => f i=j).card:ℝ) ≤ Q*(P.card:ℝ) := by
    let M : ℝ := (D u).card
    have nearM : |M-m| ≤ p*m := nearD u
    have bigM : p*N/4 ≤ M := by
      have h := (LeafParameters.host_bounds hp.le hp4 hM0 nearM).1
      dsimp [m] at h
      linarith
    let r := ⌊μ*M/200⌋₊
    obtain ⟨rpos,many,small,gmax,lin,exc,damage,qok⟩ :=
      LeafParameters.local_bounds hμ hμ1 hp little.le hN.le large bigM Bupper
    apply LeafColors.distribution (D u) (label u) A used r μ (4*p) B Q hμ hμ1 hg gmax rpos many small
    · intro k hk
      rw [counts] at hk
      exact LeafParameters.nearly hp.le hp4 hμ.le hM0 nearM (rows u k hk)
    · intro y hy
      have h := LeafParameters.nearly hp.le hp4 hμ.le hM0 nearM (column u y hy)
      convert h using 2
    · intro k l hkl hk hl
      rw [counts] at hk hl
      exact (LeafParameters.nearly hp.le hp4 (sq_nonneg μ) hM0 nearM (codegrees u k l hkl hk hl)).2
    · exact cap u
    · exact lin
    · exact exc
    · intro k
      exact (dr k).trans damage
    · intro j
      exact (dc j).trans damage
    · exact qok
  obtain ⟨perm,allowed,apart⟩ := LeafSchedule.allocate D label A Q (2*p^2*N) (p*N/μ)
    (10*p^2*N/μ) (μ*p*N) B budget hQ (by positivity) (by positivity) (by positivity) hB
    pairs cap guests (fun u y hy => by convert available u y hy using 2)
    (fun k y hy => by convert incoming k y hy using 2) room uniform
  obtain ⟨g,members,sep⟩ := LeafBridge.assemble host D A e perm allowed apart
  refine ⟨g,?_,sep⟩
  intro k x
  simpa only [Finset.mem_inter] using members k x

end

section

namespace E743H2
open Finset
open scoped Classical

variable {n : ℕ}

/-- Vertices whose edge with `v` changed between `D` and `E`. -/
def ch (D E : Fin n → Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)

/-- Reverse the arc `a → c`. -/
def rev (E : Fin n → Finset (Fin n)) (a c : Fin n) : Fin n → Finset (Fin n) :=
  fun u => if u = a then (E a).erase c else if u = c then insert a (E c) else E u

theorem mem_rev (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (u v : Fin n) :
    v ∈ rev E a c u ↔ (v ∈ E u ∧ ¬(u = a ∧ v = c)) ∨ (u = c ∧ v = a) := by
  unfold rev
  by_cases hua : u = a
  · subst hua
    simp only [if_true, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, fun h => h1 h.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h => h2 ⟨trivial, h⟩, h1⟩
      · exact absurd h1 hac
  · by_cases huc : u = c
    · subst huc
      simp only [if_neg hua, if_true, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨trivial, h⟩
        · exact Or.inl ⟨h, fun h' => hua h'.1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl h2
    · simp only [if_neg hua, if_neg huc]
      constructor
      · intro h; exact Or.inl ⟨h, fun h' => hua h'.1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h1
        · exact absurd h1 huc

theorem rev_asym {E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → u ∉ rev E a c v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1 h2
  rw [mem_rev E hac] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1a, h1b⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact has _ _ h1 h2
    · exact h1' ⟨h2b, h2a⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact h2' ⟨h1b, h1a⟩
    · exact hac (h1b.symm.trans h2a)

theorem rev_sub {D E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hsub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → v∈D u ∨ u∈D v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1
  rw [mem_rev E hac] at h1
  rcases h1 with ⟨h1, _⟩ | ⟨h1a, h1b⟩
  · exact hsub _ _ h1
  · subst h1a; subst h1b; exact (hsub _ _ hc).symm

theorem rev_card (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c)
    (hc : c ∈ E a) (ha : a ∉ E c) (v : Fin n) :
    (rev E a c v).card + (if v = a then 1 else 0) = (E v).card + (if v = c then 1 else 0) := by
  unfold rev
  by_cases hva : v = a
  · subst hva
    have := Finset.card_pos.mpr ⟨c, hc⟩
    simp only [if_true, if_neg hac, Finset.card_erase_of_mem hc]
    omega
  · by_cases hvc : v = c
    · subst hvc
      simp only [if_neg hva, if_true, Finset.card_insert_of_notMem ha]
    · simp only [if_neg hva, if_neg hvc]

theorem ch_rev (D E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (v : Fin n) :
    (ch D (rev E a c) v).card ≤
      (ch D E v).card + (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    have hs : ch D (rev E v c) v ⊆ insert c (ch D E v) := by
      intro t ht
      rw [mem_insert]
      by_cases htc : t = c
      · exact Or.inl htc
      · right
        have e1 : t ∈ rev E v c v ↔ t ∈ E v := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.1 hac
          · intro h; exact Or.inl ⟨h, fun h' => htc h'.2⟩
        have e2 : v ∈ rev E v c t ↔ v ∈ E t := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.1 htc
          · intro h; exact Or.inl ⟨h, fun h' => hac h'.2⟩
        simp only [ch, mem_filter, mem_univ, true_and, e1, e2] at ht ⊢
        exact ht
    have := (card_le_card hs).trans (card_insert_le _ _)
    simp only [if_true, if_neg hac]
    omega
  · by_cases hvc : v = c
    · subst hvc
      have hs : ch D (rev E a v) v ⊆ insert a (ch D E v) := by
        intro t ht
        rw [mem_insert]
        by_cases hta : t = a
        · exact Or.inl hta
        · right
          have e1 : t ∈ rev E a v v ↔ t ∈ E v := by
            rw [mem_rev E hac]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact absurd h.2 hta
            · intro h; exact Or.inl ⟨h, fun h' => hva h'.1⟩
          have e2 : v ∈ rev E a v t ↔ v ∈ E t := by
            rw [mem_rev E hac]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact absurd h.2 hva
            · intro h; exact Or.inl ⟨h, fun h' => hta h'.1⟩
          simp only [ch, mem_filter, mem_univ, true_and, e1, e2] at ht ⊢
          exact ht
      have := (card_le_card hs).trans (card_insert_le _ _)
      simp only [if_true, if_neg hva]
      omega
    · have hs : ch D (rev E a c) v ⊆ ch D E v := by
        intro t ht
        have e1 : t ∈ rev E a c v ↔ t ∈ E v := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.1 hvc
          · intro h; exact Or.inl ⟨h, fun h' => hva h'.1⟩
        have e2 : v ∈ rev E a c t ↔ v ∈ E t := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.2 hva
          · intro h; exact Or.inl ⟨h, fun h' => hvc h'.2⟩
        simp only [ch, mem_filter, mem_univ, true_and, e1, e2] at ht ⊢
        exact ht
      have := card_le_card hs
      simp only [if_neg hva, if_neg hvc]
      omega

theorem step (D E : Fin n → Finset (Fin n)) {x y z : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hsub : ∀ u v, v∈E u → v∈D u ∨ u∈D v)
    (hxz : z ∈ E x) (hzy : y ∈ E z) :
    ∃ E' : Fin n → Finset (Fin n),
      (∀ u v, v∈E' u → u∉E' v) ∧ (∀ u v, v∈E' u → v∈D u ∨ u∈D v) ∧
      (∀ v, (E' v).card + (if v = x then 1 else 0) = (E v).card + (if v = y then 1 else 0)) ∧
      (∀ v, (ch D E' v).card ≤ (ch D E v).card + (if v = x then 1 else 0)
        + (if v = y then 1 else 0) + (if v = z then 2 else 0)) := by
  have hxz' : x ≠ z := by rintro rfl; exact has _ _ hxz hxz
  have hzy' : z ≠ y := by rintro rfl; exact has _ _ hzy hzy
  have h1as := rev_asym has hxz
  have h1sub := rev_sub (D := D) has hsub hxz
  have hzy1 : y ∈ rev E x z z :=
    (mem_rev E hxz' z y).mpr (Or.inl ⟨hzy, fun h => hxz' h.1.symm⟩)
  refine ⟨rev (rev E x z) z y, rev_asym h1as hzy1, rev_sub h1as h1sub hzy1, ?_, ?_⟩
  · intro v
    have e1 := rev_card E hxz' hxz (has _ _ hxz) v
    have e2 := rev_card (rev E x z) hzy' hzy1 (h1as _ _ hzy1) v
    omega
  · intro v
    have c1 := ch_rev D E hxz' v
    have c2 := ch_rev D (rev E x z) hzy' v
    split_ifs at c1 c2 ⊢ <;> omega

theorem main_ind (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ) (hM : 0 < M)
    (hp : ∀ x y, x≠y → 2*(b+2*M)+n*b/M < (univ.filter fun z => z∈D x ∧ y∈D z).card) :
    ∀ (k : ℕ) (E : Fin n → Finset (Fin n)) (m : Fin n → ℕ),
      (∑ v, ((E v).card - w v)) = k →
      (∀ u v, v∈E u → u∉E v) → (∀ u v, v∈E u → v∈D u ∨ u∈D v) →
      (∑ u, (E u).card) = ∑ u, w u →
      (∀ v, (ch D E v).card + ((E v).card - w v) + (w v - (E v).card) ≤ b + 2 * m v) →
      (∀ v, m v ≤ M) →
      (∑ v, m v) + (∑ v, ((E v).card - w v)) ≤ n * b →
      ∃ E' : Fin n → Finset (Fin n),
        (∀ u v, v∈E' u → u∉E' v) ∧ (∀ u v, v∈E' u → v∈D u ∨ u∈D v) ∧
        (∀ v, (E' v).card = w v) ∧ (∀ v, (ch D E' v).card ≤ b+2*M) := by
  intro k
  induction k with
  | zero =>
    intro E m hk has hsub htot hinv hm _
    have h0 : ∀ v, (E v).card - w v = 0 := by
      intro v
      exact (Finset.sum_eq_zero_iff.mp hk) v (mem_univ v)
    have hle : ∀ v ∈ (univ : Finset (Fin n)), (E v).card ≤ w v := fun v _ => by
      have := h0 v; omega
    have heq : ∀ v, (E v).card = w v := fun v =>
      (Finset.sum_eq_sum_iff_of_le hle).mp htot v (mem_univ v)
    refine ⟨E, has, hsub, heq, ?_⟩
    intro v
    have := hinv v
    have := hm v
    omega
  | succ k ih =>
    intro E m hk has hsub htot hinv hm hbud
    -- a vertex with surplus
    obtain ⟨x, hx⟩ : ∃ x, w x < (E x).card := by
      by_contra hno
      push Not at hno
      have : (∑ v, ((E v).card - w v)) = 0 :=
        Finset.sum_eq_zero (fun v _ => by have := hno v; omega)
      omega
    -- a vertex with deficit
    obtain ⟨y, hy⟩ : ∃ y, (E y).card < w y := by
      by_contra hno
      push Not at hno
      have : (∑ u, w u) < ∑ u, (E u).card :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨x, mem_univ x, hx⟩
      omega
    have hxy : x ≠ y := by rintro rfl; omega
    -- a usable middle vertex
    obtain ⟨z, hzx, hzy, hzcx, hzcy, hzm⟩ :
        ∃ z, z ∈ D x ∧ y ∈ D z ∧ z ∉ ch D E x ∧ z ∉ ch D E y ∧ m z < M := by
      by_contra hno
      push Not at hno
      have hsubset : (univ.filter fun z => z∈D x ∧ y∈D z) ⊆
          ch D E x ∪ ch D E y ∪ (univ.filter fun z => M ≤ m z) := by
        intro z hz
        rw [mem_filter] at hz
        by_cases h1 : z ∈ ch D E x
        · exact mem_union_left _ (mem_union_left _ h1)
        · by_cases h2 : z ∈ ch D E y
          · exact mem_union_left _ (mem_union_right _ h2)
          · exact mem_union_right _
              (mem_filter.mpr ⟨mem_univ z, hno z hz.2.1 hz.2.2 h1 h2⟩)
      have hc1 := card_le_card hsubset
      have hc2 := card_union_le (ch D E x ∪ ch D E y) (univ.filter fun z => M ≤ m z)
      have hc3 := card_union_le (ch D E x) (ch D E y)
      have hsat : (univ.filter fun z => M ≤ m z).card ≤ n * b / M := by
        rw [Nat.le_div_iff_mul_le hM]
        have h1 : (univ.filter fun z => M ≤ m z).card • M ≤
            ∑ z ∈ (univ.filter fun z => M ≤ m z), m z :=
          Finset.card_nsmul_le_sum _ _ _ (fun z hz => (mem_filter.mp hz).2)
        have h2 : (∑ z ∈ (univ.filter fun z => M ≤ m z), m z) ≤ ∑ z, m z :=
          Finset.sum_le_sum_of_subset (subset_univ _)
        rw [smul_eq_mul] at h1
        omega
      have := hp x y hxy
      have := hinv x
      have := hinv y
      have := hm x
      have := hm y
      omega
    have hzEx : z ∈ E x := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcx
      by_contra h
      exact hzcx.1 ⟨fun _ => h, fun _ => hzx⟩
    have hyEz : y ∈ E z := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcy
      by_contra h
      exact hzcy.2 ⟨fun _ => h, fun _ => hzy⟩
    have hxz' : x ≠ z := by rintro rfl; exact has _ _ hzEx hzEx
    have hzy' : z ≠ y := by rintro rfl; exact has _ _ hyEz hyEz
    obtain ⟨E', has', hsub', hcard, hch⟩ := step D E has hsub hzEx hyEz
    -- pointwise bookkeeping
    have hpt : ∀ v, ((E' v).card - w v) + (if v = x then 1 else 0) = ((E v).card - w v) := by
      intro v
      have := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy] at this
        rw [if_pos rfl]
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl] at this
          rw [if_neg hvx]
          omega
        · rw [if_neg hvx, if_neg hvy] at this
          rw [if_neg hvx]
          omega
    have hsum1 : (∑ v, ((E' v).card - w v)) + 1 = ∑ v, ((E v).card - w v) := by
      rw [← Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib]
      simp
    have hsumc : (∑ v, (E' v).card) + 1 = (∑ v, (E v).card) + 1 := by
      have := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => hcard v)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
      simpa using this
    have hsumm : (∑ v, (if v = z then m v + 1 else m v)) = (∑ v, m v) + 1 := by
      have : ∀ v, (if v = z then m v + 1 else m v) = m v + (if v = z then 1 else 0) := by
        intro v; split_ifs <;> rfl
      rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib]
      simp
    refine ih E' (fun v => if v = z then m v + 1 else m v) (by omega) has' hsub' (by omega)
      ?_ ?_ (by omega)
    · intro v
      have h1 := hch v
      have h2 := hinv v
      have h3 := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy, if_neg hxz'] at h1
        rw [if_pos rfl, if_neg hxy] at h3
        simp only [if_neg hxz']
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl, if_neg (Ne.symm hzy')] at h1
          rw [if_neg hvx, if_pos rfl] at h3
          simp only [if_neg (Ne.symm hzy')]
          omega
        · by_cases hvz : v = z
          · subst hvz
            rw [if_neg hvx, if_neg hvy, if_pos rfl] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_true]
            omega
          · rw [if_neg hvx, if_neg hvy, if_neg hvz] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_neg hvz]
            omega
    · intro v
      have := hm v
      show (if v = z then m v + 1 else m v) ≤ M
      split_ifs with h
      · subst h; omega
      · exact this

end E743H2

theorem TierATargets.OutdegreePreparation.repair_outdegrees : TierATargets.OutdegreePreparation.H2 := by
  intro n D w b M hM hasD htot hcl hp
  have hch0 : ∀ v, (E743H2.ch D D v).card = 0 := by
    intro v
    rw [Finset.card_eq_zero]
    ext t
    simp [E743H2.ch]
  have hbud : (∑ v : Fin n, (0:ℕ)) + (∑ v, ((D v).card - w v)) ≤ n * b := by
    have : (∑ v, ((D v).card - w v)) ≤ ∑ _v : Fin n, b :=
      Finset.sum_le_sum (fun v _ => by have := hcl v; omega)
    simp at this ⊢
    exact this
  exact E743H2.main_ind D w b M hM hp _ D (fun _ => 0) rfl hasD
    (fun u v h => Or.inl h) htot
    (fun v => by have := hch0 v; have := hcl v; omega) (fun _ => Nat.zero_le _) hbud

end

namespace TierATargets

/-- The unproved leaf-side input now ends with disjoint core embeddings and the
near-balanced orientation of the leftover graph. Both the prescribed-degree
repair and the final leaf assignments are supplied by the archived proofs. -/
theorem from_core_preparation_and_bare_path_packing
    (cores : OutdegreePreparation.H1) (paths : TreeDichotomy.H2) : almostLinearDegree :=
  TreeDichotomy.from_leaf_and_bare_path_packing
    (LeafMatching.main
      (OutdegreePreparation.main cores OutdegreePreparation.repair_outdegrees)
      LeafMatching.match_remaining_leaves LeafMatching.uniform_family_exists) paths

#print axioms LeafMatching.match_remaining_leaves
#print axioms OutdegreePreparation.repair_outdegrees
#print axioms from_core_preparation_and_bare_path_packing
end TierATargets


/-! The undirected core-packing reduction was formalized by @evstki in
https://github.com/lefttosolve2/open-math-agents/pull/138195 .
The finite random-orientation proof below was contributed by @deronekokitakami-sudo in
https://github.com/lefttosolve2/open-math-agents/pull/203513
(commit 42e454ab263d9b1ab48f9dd47a48589e85d16d71).
The original declarations are retained with local namespaces. -/

/-! Separate the undirected almost-perfect packing from random orientation.
The test sets for guests are required only at positive parent weight.
The undirected degree and codegree estimates leave explicit room for
sampling and for the subsequent edge reversals. -/
namespace TierATargets.UndirectedCorePacking
open Filter Finset SimpleGraph Real
open scoped Classical

theorem count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → Finset V) (asym : ∀ u v,v∈D u → u∉D v) (cover : ∀ u v,(v∈D u ∨ u∈D v) ↔ G.Adj u v) :
    ∑ u,(D u).card=G.edgeFinset.card := by
  classical
  let incoming (v : V) := univ.filter (fun u => v∈D u)
  have degree (u : V) : G.degree u=(D u).card+(incoming u).card := by
    have eq : G.neighborFinset u=D u ∪ incoming u := by ext v; simp [incoming,cover]
    have dis : Disjoint (D u) (incoming u) := Finset.disjoint_left.mpr fun v hv hi => asym u v hv (mem_filter.mp hi).2
    rw [←G.card_neighborFinset_eq_degree,eq,Finset.card_union_of_disjoint dis]
  have swap : (∑ v,(incoming v).card)=∑ u,(D u).card := by
    have per (v : V) : (incoming v).card=∑ u : V,if v∈D u then 1 else 0 := by simp [incoming,Finset.sum_boole]
    simp_rw [per]
    rw [Finset.sum_comm]
    simp [Finset.sum_boole]
  have eq := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree] at eq
  rw [Finset.sum_add_distrib,swap] at eq
  omega

def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  J ⊆ Icc ((n+3)/4) (n/2) → J.card = n/8000000 →
  (∀ k ∈ J, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (H : SimpleGraph V) (A : S → Finset V) (b M : ℕ) (t : ℝ),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k,w u k
  let B := b+2*M
  let m := p*n/2
  let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
  (∀ k x y,(T (k:S)).Adj x.val y → y=(par k x).val) ∧
  (∀ k l:S,k.val<l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ k u v,H.Adj u v → ¬(G k).Adj u v) ∧ (∀ k y,f k y ∉ A k) ∧
  0<M ∧ H.edgeFinset.card = ∑ u,a u ∧ 0≤t ∧
  ((n*sets+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 ∧
  (∀ u, |((H.degree u:ℝ)/2)-(a u:ℝ)|+t ≤ b) ∧
  (∀ x y,x≠y → ((2*B+n*b/M:ℕ):ℝ)+t <
    ((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ)/4) ∧
  (∀ u, |((H.degree u:ℝ)/2)-m|+t+B ≤ p*m) ∧
  (∀ u k,(w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k,0<w u k → |((H.neighborFinset u ∩ A k).card:ℝ)/2-μ*m|+t+B ≤ p*(μ*m)) ∧
  (∀ u,∀ y∈H.neighborFinset u, |(∑ k,if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
  (∀ u k l,k≠l → 0<w u k → 0<w u l →
    |((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2-μ^2*m|+t+B ≤ p*(μ^2*m)) ∧
  (∀ u v,u≠v → ((H.neighborFinset u ∩ H.neighborFinset v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k,(∑ u,(w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k,∀ y∈A k,(∑ u,if u∈H.neighborFinset y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0≤t → ((n*Fintype.card I+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v,v∈D u → u∉D v) ∧
      (∀ u v,(v∈D u ∨ u∈D v) ↔ G.Adj u v) ∧
      (∀ u i,|((D u ∩ L i).card:ℝ)-((G.neighborFinset u ∩ L i).card:ℝ)/2| < t) ∧
      ∀ x y,x≠y → |((univ.filter fun z => z∈D x ∧ y∈D z).card:ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card:ℝ)/4| < t

theorem main : H1 → H2 → TierATargets.OutdegreePreparation.H1 := by
  classical
  rintro ⟨μ,hμ,mu1,pack⟩ orient
  refine ⟨μ,hμ,mu1,?_⟩
  intro q hq
  obtain ⟨p,hp,pack⟩ := pack q hq
  refine ⟨p,hp,?_⟩
  intro d hd
  obtain ⟨c,hc,pack⟩ := pack d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [pack] with n hn
  intro T J ht hj hjn leaves
  obtain ⟨C,par,f,H,A,b,M,t,hpar,hdis,hfree,hA,hM,hedges,nt,budget,
    err,paths,degrees,cap,one,weight,two,codeg,mass,incoming⟩ := hn T J ht hj hjn leaves
  let S := Set.Icc 2 n
  let I := Unit ⊕ (S ⊕ S × S)
  let L : I → Finset (Fin n) := Sum.elim (fun _ => univ)
    (Sum.elim (fun k => A k) (fun pair => A pair.1 ∩ A pair.2))
  obtain ⟨D,asym,cover,localEst,pathEst⟩ := orient n I H L t nt budget
  have underlying (u : Fin n) : (univ.filter fun v => v∈D u ∨ u∈D v)=H.neighborFinset u := by
    ext v; simp [cover]
  have all (u : Fin n) : |((D u).card:ℝ)-(H.degree u:ℝ)/2|<t := by
    simpa [L] using localEst u (Sum.inl ())
  have member (u : Fin n) (k : S) := localEst u (Sum.inr (Sum.inl k))
  have pair (u : Fin n) (k l : S) := localEst u (Sum.inr (Sum.inr (k,l)))
  refine ⟨C,par,f,D,A,b,M,hpar,hdis,asym,?_,hA,hM,(count H D asym cover).trans hedges,
    ?_,?_,?_,cap,?_,?_,?_,?_,mass,?_⟩
  · exact fun k u v hv => hfree k u v ((cover u v).mp (Or.inl hv))
  · intro u
    let w := ∑ k : Set.Icc 2 n,Nat.card {x : {v // v ∉ C k} // f k (par k x)=u}
    have ed : |(H.degree u:ℝ)/2-(w:ℝ)|+t≤b := err u
    have tr := abs_sub_le ((D u).card:ℝ) ((H.degree u:ℝ)/2) (w:ℝ)
    have zz : |((D u).card:ℝ)-(w:ℝ)| ≤ b := by linarith only [tr,all u,ed]
    obtain ⟨left,right⟩ := abs_le.mp zz
    change (D u).card≤w+b ∧ w≤(D u).card+b
    constructor
    · exact_mod_cast (by linarith only [right] : ((D u).card:ℝ)≤(w:ℝ)+(b:ℝ))
    · exact_mod_cast (by linarith only [left] : (w:ℝ)≤((D u).card:ℝ)+(b:ℝ))
  · intro x y ne
    have low := (abs_lt.mp (pathEst x y ne)).1
    exact_mod_cast (by linarith only [low,paths x y ne] :
      ((2*(b+2*M)+n*b/M:ℕ):ℝ) < ((univ.filter fun z => z∈D x ∧ y∈D z).card:ℝ))
  · intro u
    have tr := abs_sub_le ((D u).card:ℝ) ((H.degree u:ℝ)/2) (p*n/2)
    linarith only [tr,all u,degrees u]
  · intro u k pos
    have h := member u k
    change |((D u ∩ A k).card:ℝ)-((H.neighborFinset u ∩ A k).card:ℝ)/2|<t at h
    have tr := abs_sub_le ((D u ∩ A k).card:ℝ) (((H.neighborFinset u ∩ A k).card:ℝ)/2) (μ*(p*n/2))
    linarith only [tr,h,one u k pos]
  · intro u y hy
    have hz := (Finset.mem_filter.mp hy).2
    exact weight u y (by simpa using (cover u y).mp hz)
  · intro u k l diff pk pl
    have h := pair u k l
    change |((D u ∩ (A k ∩ A l)).card:ℝ)-((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2|<t at h
    rw [Finset.inter_assoc]
    have tr := abs_sub_le ((D u ∩ (A k ∩ A l)).card:ℝ) (((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2) (μ^2*(p*n/2))
    linarith only [tr,h,two u k l diff pk pl]
  · intro u v ne
    simp only [underlying]; exact codeg u v ne
  · intro k y hy
    simp only [underlying]; exact incoming k y hy

end TierATargets.UndirectedCorePacking


-- Random orientation of a graph: each edge is oriented by an independent fair coin
-- (product measure on Sym2 (Fin n) -> Bool). Out-degrees into test sets and directed
-- 2-path counts are sums of independent indicators; Hoeffding (Mathlib,
-- HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun, hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero)
-- and a union bound give one orientation meeting all estimates. Only Mathlib is reused.

namespace TierATargets.SampleOrientation
open MeasureTheory ProbabilityTheory Real Finset
open scoped Classical ENNReal NNReal

noncomputable def nu : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure nu := by unfold nu; infer_instance

lemma nu_single (b : Bool) : nu {b} = 2⁻¹ := by
  unfold nu
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma mean {K : Type} [Fintype K] (c : K → Bool) :
    ∫ r, (if ∀ k, r k = c k then (1:ℝ) else 0) ∂(Measure.infinitePi fun _ : K => nu)
      = (1/2:ℝ)^(Fintype.card K) := by
  have e : (fun r : K → Bool => if ∀ k, r k = c k then (1:ℝ) else 0)
      = (Set.pi (↑(Finset.univ : Finset K)) fun k => ({c k} : Set Bool)).indicator 1 := by
    ext r; simp [Set.indicator, Set.mem_pi]
  rw [e, integral_indicator_one (Set.toFinite _).measurableSet, measureReal_def,
    Measure.infinitePi_pi _ (fun k _ => measurableSet_singleton _)]
  simp [nu_single]

lemma tail {E Z K : Type} [Fintype E] [Fintype Z] [Fintype K] (f : Z × K → E)
    (hf : f.Injective) (c : Z → K → Bool) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : Fintype.card Z ≤ N) :
    (Measure.infinitePi fun _ : E => nu).real {ω | t ≤ |∑ z, ((if ∀ k, ω (f (z,k)) = c z k
      then (1:ℝ) else 0) - (1/2)^(Fintype.card K))|} ≤ 2 * exp (-t^2/((N:ℝ)/2)) := by
  set p : ℝ := (1/2)^(Fintype.card K)
  set Q := Measure.infinitePi fun _ : Z => Measure.infinitePi fun _ : K => nu
  let g : Z → (K → Bool) → ℝ := fun z r => if ∀ k, r k = c z k then (1:ℝ) else 0
  let T : (E → Bool) → (Z → K → Bool) := fun ω z k => ω (f (z,k))
  have hT : (Measure.infinitePi fun _ : E => nu).map T = Q := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : E => nu) hf
    have h2 := Measure.infinitePi_map_curry (fun (_ : Z) (_ : K) => nu)
    have : T = (MeasurableEquiv.curry Z K Bool) ∘ (fun ω p => ω (f p)) := by
      ext ω z k; rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
    exact h2
  let B : Set (Z → K → Bool) := {ψ | t ≤ |∑ z, (g z (ψ z) - p)|}
  have hset : {ω : E → Bool | t ≤ |∑ z, ((if ∀ k, ω (f (z,k)) = c z k
      then (1:ℝ) else 0) - p)|} = T ⁻¹' B := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet,
    hT, ← measureReal_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Z) with h0 | hpos
  · have : IsEmpty Z := Fintype.card_eq_zero_iff.mp h0
    have : B = ∅ := by
      ext ψ; simp [B, not_le.mpr ht]
    rw [this]; simp; positivity
  -- Hoeffding on Q
  have meanz (z : Z) : ∫ ψ, g z (ψ z) ∂Q = p := by
    have := integral_map (μ := Q) (φ := fun ψ : Z → K → Bool => ψ z)
      (f := g z) (measurable_pi_apply z).aemeasurable (measurable_of_finite _).aestronglyMeasurable
    rw [← this, Measure.infinitePi_map_eval]
    exact mean (c z)
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have g01 (z : Z) (r : K → Bool) : g z r = 0 ∨ g z r = 1 := by
    simp only [g]; split_ifs <;> simp
  have sub (z : Z) : HasSubgaussianMGF (fun ψ : Z → K → Bool => g z (ψ z) - p) (1/4) Q := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := Q)
      (X := fun ψ : Z → K → Bool => g z (ψ z) - p) (a := -p) (b := 1 - p)
      (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun ψ => by
        rcases g01 z (ψ z) with h | h <;> simp only [h] <;> constructor <;> linarith)
      (by rw [integral_sub (Integrable.of_finite) (integrable_const _), meanz]; simp)
    have e : ((‖1 - p - -p‖₊ / 2) ^ 2 : ℝ≥0) = 1/4 := by
      have : (1 - p - -p) = 1 := by ring
      rw [this, nnnorm_one]; norm_num
    rwa [e] at h
  have ind1 := iIndepFun_infinitePi (P := fun _ : Z => Measure.infinitePi fun _ : K => nu)
    (X := fun z r => g z r - p) (fun z => measurable_of_finite _)
  have ind2 := iIndepFun_infinitePi (P := fun _ : Z => Measure.infinitePi fun _ : K => nu)
    (X := fun z r => -(g z r - p)) (fun z => measurable_of_finite _)
  have H1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind1 (c := fun _ => 1/4) (s := Finset.univ)
    (fun z _ => sub z) ht.le
  have H2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind2 (c := fun _ => 1/4) (s := Finset.univ)
    (fun z _ => (sub z).neg) ht.le
  have hc : ((∑ _z : Z, (1/4 : ℝ≥0) : ℝ≥0) : ℝ) = (Fintype.card Z : ℝ) / 4 := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  rw [hc] at H1 H2
  have hexp : exp (-t ^ 2 / (2 * ((Fintype.card Z : ℝ) / 4))) ≤ exp (-t^2/((N:ℝ)/2)) := by
    apply exp_le_exp.mpr
    have hZ : (0:ℝ) < Fintype.card Z := by exact_mod_cast hpos
    have hZN : (Fintype.card Z : ℝ) ≤ N := by exact_mod_cast hN
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have hsub : B ⊆ {ψ | t ≤ ∑ z, (g z (ψ z) - p)} ∪ {ψ | t ≤ ∑ z, -(g z (ψ z) - p)} := by
    intro ψ hψ
    simp only [B, Set.mem_setOf_eq] at hψ
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib]
    rcases le_abs'.mp hψ with h | h
    · right; linarith
    · left; exact h
  calc Q.real B ≤ Q.real ({ψ | t ≤ ∑ z, (g z (ψ z) - p)} ∪ {ψ | t ≤ ∑ z, -(g z (ψ z) - p)}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ exp (-t^2/((N:ℝ)/2)) + exp (-t^2/((N:ℝ)/2)) := add_le_add (H1.trans hexp) (H2.trans hexp)
    _ = _ := by ring

lemma cnt {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] (q : ℝ) :
    ((S.filter P).card : ℝ) - S.card * q = ∑ v : S, ((if P v.1 then (1:ℝ) else 0) - q) := by
  rw [Finset.sum_sub_distrib, Finset.sum_coe_sort S (fun v => if P v then (1:ℝ) else 0),
    Finset.sum_boole]
  simp

variable {n : ℕ}

def dir (ω : Sym2 (Fin n) → Bool) (u v : Fin n) : Prop := ω s(u, v) = decide (u < v)

noncomputable def Dor (G : SimpleGraph (Fin n)) (ω : Sym2 (Fin n) → Bool) (u : Fin n) :
    Finset (Fin n) := univ.filter fun v => G.Adj u v ∧ dir ω u v

lemma mem_Dor (G : SimpleGraph (Fin n)) (ω : Sym2 (Fin n) → Bool) (u v : Fin n) :
    v ∈ Dor G ω u ↔ G.Adj u v ∧ dir ω u v := by
  unfold Dor; rw [Finset.mem_filter]; simp

lemma dir_xor (ω : Sym2 (Fin n) → Bool) {u v : Fin n} (h : u ≠ v) :
    dir ω u v ↔ ¬ dir ω v u := by
  unfold dir
  rw [Sym2.eq_swap]
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

lemma deg (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (u : Fin n) {t : ℝ} (ht : 0 < t) :
    (Measure.infinitePi fun _ : Sym2 (Fin n) => nu).real
      {ω | t ≤ |((Dor G ω u ∩ L).card : ℝ) - ((G.neighborFinset u ∩ L).card : ℝ) / 2|}
      ≤ 2 * exp (-t^2/((n:ℝ)/2)) := by
  set S0 := G.neighborFinset u ∩ L
  have inj : Function.Injective (fun p : S0 × Unit => s(u, p.1.1)) := by
    rintro ⟨a, _⟩ ⟨b, _⟩ h
    have := Sym2.congr_right.mp h
    simp only [Prod.mk.injEq, and_true]
    exact Subtype.ext this
  have hN : Fintype.card S0 ≤ n := by
    simpa using Finset.card_le_univ S0
  have := tail (fun p : S0 × Unit => s(u, p.1.1)) inj (fun v _ => decide (u < v.1)) ht hN
  refine le_trans (le_of_eq ?_) this
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  have e : Dor G ω u ∩ L = S0.filter (fun v => ω s(u, v) = decide (u < v)) := by
    ext v; simp only [mem_Dor, S0, dir, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, Finset.mem_filter_univ, Set.mem_setOf_eq]; tauto
  rw [e, div_eq_mul_inv, cnt]
  simp [Fintype.card_unit]

lemma codeg (G : SimpleGraph (Fin n)) (x y : Fin n) (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) :
    (Measure.infinitePi fun _ : Sym2 (Fin n) => nu).real
      {ω | t ≤ |((univ.filter fun z => z ∈ Dor G ω x ∧ y ∈ Dor G ω z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4|}
      ≤ 2 * exp (-t^2/((n:ℝ)/2)) := by
  set S0 := G.neighborFinset x ∩ G.neighborFinset y
  let f : S0 × Bool → Sym2 (Fin n) := fun p => if p.2 then s(x, p.1.1) else s(p.1.1, y)
  have inj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, k⟩ ⟨⟨b, hb⟩, k'⟩ h
    simp only [S0, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
    have ax := ha.1.ne'; have ay := ha.2.ne'; have bx := hb.1.ne'; have b_y := hb.2.ne'
    cases k <;> cases k' <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at h
    · have := Sym2.congr_left.mp h; subst this; rfl
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 ax
      · exact absurd h2.symm hxy
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1.symm bx
      · exact absurd h1 hxy
    · have := Sym2.congr_right.mp h; subst this; rfl
  have hN : Fintype.card S0 ≤ n := by
    simpa using Finset.card_le_univ S0
  have := tail f inj (fun v k => if k then decide (x < v.1) else decide (v.1 < y)) ht hN
  refine le_trans (le_of_eq ?_) this
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  have e : (univ.filter fun z => z ∈ Dor G ω x ∧ y ∈ Dor G ω z) =
      S0.filter (fun z => ω s(z, y) = decide (z < y) ∧ ω s(x, z) = decide (x < z)) := by
    ext v; simp only [mem_Dor, S0, dir, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, Finset.mem_filter_univ, Set.mem_setOf_eq, G.adj_comm y v]; tauto
  rw [e, div_eq_mul_inv, cnt]
  simp [f, Bool.forall_bool]
  norm_num

theorem main_orient :
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0≤t → ((n*Fintype.card I+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v,v∈D u → u∉D v) ∧
      (∀ u v,(v∈D u ∨ u∈D v) ↔ G.Adj u v) ∧
      (∀ u i,|((D u ∩ L i).card:ℝ)-((G.neighborFinset u ∩ L i).card:ℝ)/2| < t) ∧
      ∀ x y,x≠y → |((univ.filter fun z => z∈D x ∧ y∈D z).card:ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card:ℝ)/4| < t := by
  intro n I _ G L t ht0 hb
  have tpos (u : Fin n) : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    exfalso
    subst h
    have h1 : (1:ℝ) ≤ ((n*Fintype.card I+n*n:ℕ):ℝ) := by
      have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos u).ne'
      exact_mod_cast le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) (Nat.le_add_left _ _)
    rw [show (-(0:ℝ)^2/((n:ℝ)/2)) = 0 by simp, exp_zero] at hb
    linarith
  set e := exp (-t^2/((n:ℝ)/2))
  set P := Measure.infinitePi fun _ : Sym2 (Fin n) => nu
  let A : Fin n × I → Set (Sym2 (Fin n) → Bool) := fun q =>
    {ω | t ≤ |((Dor G ω q.1 ∩ L q.2).card : ℝ) - ((G.neighborFinset q.1 ∩ L q.2).card : ℝ) / 2|}
  let B : Fin n × Fin n → Set (Sym2 (Fin n) → Bool) := fun q =>
    {ω | q.1 ≠ q.2 ∧ t ≤ |((univ.filter fun z => z ∈ Dor G ω q.1 ∧ q.2 ∈ Dor G ω z).card : ℝ) -
        ((G.neighborFinset q.1 ∩ G.neighborFinset q.2).card : ℝ) / 4|}
  have hA (q : Fin n × I) : P.real (A q) ≤ 2 * e := deg G (L q.2) q.1 (tpos q.1)
  have hB (q : Fin n × Fin n) : P.real (B q) ≤ 2 * e := by
    by_cases hq : q.1 = q.2
    · have : B q = ∅ := by ext ω; simp [B, hq]
      rw [this]; simp; positivity
    · refine le_trans (measureReal_mono ?_) (codeg G q.1 q.2 hq (tpos q.1))
      intro ω hω; exact hω.2
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ (⋃ q, A q) ∪ (⋃ q, B q) := by
    by_contra h
    push Not at h
    have hu : (⋃ q, A q) ∪ (⋃ q, B q) = Set.univ := Set.eq_univ_of_forall h
    have h1 : P.real Set.univ ≤ ∑ q, P.real (A q) + ∑ q, P.real (B q) := by
      rw [← hu]
      exact (measureReal_union_le _ _).trans
        (add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _))
    have h2 : ∑ q, P.real (A q) + ∑ q, P.real (B q) ≤
        ((n*Fintype.card I+n*n:ℕ):ℝ)*2*e := by
      have s1 := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hA q)
      have s2 := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hB q)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul] at s1 s2
      push_cast at s1 s2 ⊢
      linarith
    have h3 : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [h3] at h1
    linarith
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  refine ⟨Dor G ω, ?_, ?_, ?_, ?_⟩
  · intro u v hv hu
    rw [mem_Dor] at hv hu
    exact (dir_xor ω (G.ne_of_adj hv.1)).mp hv.2 hu.2
  · intro u v
    rw [mem_Dor, mem_Dor]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1.symm
    · intro h
      by_cases hd : dir ω u v
      · exact Or.inl ⟨h, hd⟩
      · exact Or.inr ⟨h.symm, (dir_xor ω (G.ne_of_adj h).symm).mpr hd⟩
  · intro u i
    exact not_le.mp (hω.1 (u, i))
  · intro x y hxy
    have := hω.2 (x, y)
    simp only [B, Set.mem_setOf_eq, not_and, not_le] at this
    exact this hxy

end TierATargets.SampleOrientation

theorem TierATargets.UndirectedCorePacking.orient_with_estimates : TierATargets.UndirectedCorePacking.H2 :=
  TierATargets.SampleOrientation.main_orient


namespace TierATargets

/-- The remaining hypotheses are undirected, almost-perfect core packing with
quantitative leftover estimates, and packing in the bare-path case. -/
theorem from_undirected_core_and_bare_path_packing
    (cores : UndirectedCorePacking.H1) (paths : TreeDichotomy.H2) : almostLinearDegree :=
  from_core_preparation_and_bare_path_packing
    (UndirectedCorePacking.main cores UndirectedCorePacking.orient_with_estimates) paths

#print axioms UndirectedCorePacking.orient_with_estimates
#print axioms from_undirected_core_and_bare_path_packing
end TierATargets
