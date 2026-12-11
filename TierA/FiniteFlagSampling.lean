import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Sampling rooted configurations in seven of twenty-five vertices

The count of seven-sets containing a fixed configuration depends only on its
vertex support.  The reweighting below is the ratio of falling factorials
used in `FlagCertificates/graph_tables.py`. -/

namespace FiniteFlagSampling
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Number of seven-vertex samples containing all `r` fixed roots. -/
def rootCopies (r : ℕ) : ℕ := (25 - r).choose (7 - r)

/-- Inverse probability of seeing the prescribed `t` additional vertices
conditional on seeing all `r` roots. -/
def liftFactor (r t : ℕ) : ℚ :=
  ((25 - r).descFactorial t : ℚ) / ((7 - r).descFactorial t : ℚ)

theorem copies_mul_liftFactor (r t : ℕ) (h : r + t ≤ 7) :
    (rootCopies (r + t) : ℚ) * liftFactor r t = rootCopies r := by
  have table : ∀ (i j : Fin 8), i.val + j.val ≤ 7 →
      (rootCopies (i.val + j.val) : ℚ) * liftFactor i.val j.val = rootCopies i.val := by
    decide +kernel
  exact table ⟨r, by omega⟩ ⟨t, by omega⟩ h

/-- Sum a fixed contribution over all seven-sets containing its support. -/
theorem sample_support (vertices S : Finset V) (hV : vertices.card = 25)
    (hS : S ⊆ vertices) (hsize : S.card ≤ 7) (x : ℚ) :
    (∑ W ∈ vertices.powersetCard 7, if S ⊆ W then x else 0) =
      (rootCopies S.card : ℚ) * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_powersetCard_subset S vertices 7 hS hsize, hV, rootCopies]

/-- A rooted configuration, scaled by the inverse inclusion probability,
contributes the same total as its value repeated once for each root sample. -/
theorem sample_rooted_support (vertices R T : Finset V) (hV : vertices.card = 25)
    (hR : R ⊆ vertices) (hT : T ⊆ vertices) (hd : Disjoint R T)
    (hsize : R.card + T.card ≤ 7) (x : ℚ) :
    (∑ W ∈ vertices.powersetCard 7,
      if R ∪ T ⊆ W then liftFactor R.card T.card * x else 0) =
      (rootCopies R.card : ℚ) * x := by
  have hs := card_union_of_disjoint hd
  rw [sample_support vertices (R ∪ T) hV (union_subset hR hT) (hs ▸ hsize),
    hs, ← mul_assoc, copies_mul_liftFactor _ _ hsize]

/-- The ordered pair of flags A and B uses all the vertices of their union.
The sets may overlap, including the case A = B. -/
def jointObservation (W R A B : Finset V) (x : ℚ) : ℚ :=
  if R ∪ (A ∪ B) ⊆ W then liftFactor R.card (A ∪ B).card * x else 0

/-- Sum of all reweighted products of two flags, for fixed roots. -/
theorem sampled_flag_product (vertices R : Finset V) (hV : vertices.card = 25)
    (hR : R ⊆ vertices) (s : ℕ) (hsize : R.card + 2 * s ≤ 7)
    (f g : Finset V → ℚ) :
    (∑ W ∈ vertices.powersetCard 7,
      ∑ A ∈ (vertices \ R).powersetCard s,
      ∑ B ∈ (vertices \ R).powersetCard s, jointObservation W R A B (f A * g B)) =
    (rootCopies R.card : ℚ) *
      (∑ A ∈ (vertices \ R).powersetCard s, f A) *
      (∑ B ∈ (vertices \ R).powersetCard s, g B) := by
  let flags := (vertices \ R).powersetCard s
  change (∑ W ∈ vertices.powersetCard 7, ∑ A ∈ flags, ∑ B ∈ flags,
    jointObservation W R A B (f A * g B)) = _
  rw [sum_comm]
  simp_rw [sum_comm (s := vertices.powersetCard 7) (t := flags)]
  rw [mul_sum]
  -- Expand the product in the same order as the sampled pair.
  calc
    _ = ∑ A ∈ flags, ∑ B ∈ flags, (rootCopies R.card : ℚ) * (f A * g B) := by
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro B hB
      obtain ⟨ha, ca⟩ := mem_powersetCard.mp hA
      obtain ⟨hb, cb⟩ := mem_powersetCard.mp hB
      have hab := union_subset ha hb
      have cardBound := card_union_le A B
      apply sample_rooted_support vertices R (A ∪ B) hV hR (hab.trans sdiff_subset)
        (disjoint_sdiff_self_right.mono_right hab)
      omega
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_assoc, ← sum_mul, ← mul_sum]
      rfl

private theorem restrict_flags (vertices W R : Finset V) (s : ℕ) (hw : W ⊆ vertices) :
    ((vertices \ R).powersetCard s).filter (fun A => A ⊆ W) = (W \ R).powersetCard s := by
  ext A
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨ha, hc⟩, hW⟩
    exact ⟨fun x hx => mem_sdiff.mpr ⟨hW hx, (mem_sdiff.mp (ha hx)).2⟩, hc⟩
  · rintro ⟨ha, hc⟩
    exact ⟨⟨fun x hx => mem_sdiff.mpr ⟨hw (mem_sdiff.mp (ha hx)).1,
      (mem_sdiff.mp (ha hx)).2⟩, hc⟩, ha.trans sdiff_subset⟩

/-- A sample contribution computed using only the `s`-subsets outside the
fixed roots that actually occur in the sampled seven-set. -/
def sampledMoment (W R : Finset V) (s : ℕ) (f g : Finset V → ℚ) : ℚ :=
  if R ⊆ W then
    ∑ A ∈ (W \ R).powersetCard s, ∑ B ∈ (W \ R).powersetCard s,
      liftFactor R.card (A ∪ B).card * (f A * g B)
  else 0

theorem sampledMoment_total (vertices R : Finset V) (hV : vertices.card = 25)
    (hR : R ⊆ vertices) (s : ℕ) (hsize : R.card + 2 * s ≤ 7)
    (f g : Finset V → ℚ) :
    (∑ W ∈ vertices.powersetCard 7, sampledMoment W R s f g) =
      (rootCopies R.card : ℚ) * (∑ A ∈ (vertices \ R).powersetCard s, f A) *
        (∑ B ∈ (vertices \ R).powersetCard s, g B) := by
  rw [← sampled_flag_product vertices R hV hR s hsize f g]
  apply sum_congr rfl
  intro W hW
  unfold sampledMoment jointObservation
  by_cases hr : R ⊆ W
  · rw [if_pos hr, ← restrict_flags vertices W R s (mem_powersetCard.mp hW).1]
    simp only [sum_filter, union_subset_iff, hr, true_and]
    apply sum_congr rfl
    intro A _
    by_cases ha : A ⊆ W <;> simp [ha]
  · simp [hr, union_subset_iff]

/-- Count extensions of the fixed roots that have a prescribed flag type. -/
def flagCount {F : Type*} [DecidableEq F] (vertices R : Finset V) (s : ℕ)
    (tag : Finset V → F) (j : F) : ℕ :=
  (((vertices \ R).powersetCard s).filter (fun A => tag A = j)).card

private theorem sum_by_flag {F : Type*} [Fintype F] [DecidableEq F]
    (vertices R : Finset V) (s : ℕ) (tag : Finset V → F) (v : F → ℚ) :
    (∑ A ∈ (vertices \ R).powersetCard s, v (tag A)) =
      ∑ j : F, v j * (flagCount vertices R s tag j : ℚ) := by
  calc
    _ = ∑ A ∈ (vertices \ R).powersetCard s, ∑ j : F, if tag A = j then v j else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, flagCount]

/-- The weighted flag-pair row is the square of the weighted counts of genuine
extensions in the 25-vertex graph, times the number of samples of the roots. -/
theorem sampled_square {F : Type*} [Fintype F] [DecidableEq F]
    (vertices R : Finset V) (hV : vertices.card = 25) (hR : R ⊆ vertices)
    (s : ℕ) (hsize : R.card + 2 * s ≤ 7) (tag : Finset V → F) (v : F → ℤ) :
    (∑ W ∈ vertices.powersetCard 7, sampledMoment W R s
      (fun A => (v (tag A) : ℚ)) (fun A => (v (tag A) : ℚ))) =
      (rootCopies R.card : ℚ) *
        (∑ j : F, (v j : ℚ) * (flagCount vertices R s tag j : ℚ)) ^ 2 := by
  rw [sampledMoment_total vertices R hV hR s hsize, sum_by_flag vertices R s tag (fun j => (v j : ℚ))]
  ring

/-- Clearing the falling-factorial denominators by any natural factor preserves
the sign used by the `psd` rows in the checker. -/
theorem psd_row_nonpositive {F : Type*} [Fintype F] [DecidableEq F]
    (vertices R : Finset V) (hV : vertices.card = 25) (hR : R ⊆ vertices)
    (s : ℕ) (hsize : R.card + 2 * s ≤ 7) (tag : Finset V → F) (v : F → ℤ)
    (common : ℕ) :
    -(common : ℚ) * (∑ W ∈ vertices.powersetCard 7, sampledMoment W R s
      (fun A => (v (tag A) : ℚ)) (fun A => (v (tag A) : ℚ))) ≤ 0 := by
  rw [sampled_square vertices R hV hR s hsize tag v]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)

/-- The two factors use coefficients `full * 1_F - a` and
`full * 1_F - (a+1)`, as in the integer rows of `check.py`. -/
def centeredFlag {F : Type*} [DecidableEq F] (full : ℕ) (tag : Finset V → F)
    (j : F) (a : ℤ) (A : Finset V) : ℚ := (if tag A = j then (full : ℚ) else 0) - a

private theorem centeredFlag_total {F : Type*} [DecidableEq F]
    (vertices R : Finset V) (s : ℕ) (hR : R ⊆ vertices) (hV : vertices.card = 25)
    (tag : Finset V → F) (j : F) (a : ℤ) :
    let full := (25 - R.card).choose s
    (∑ A ∈ (vertices \ R).powersetCard s, centeredFlag full tag j a A) =
      (full : ℚ) * ((flagCount vertices R s tag j : ℚ) - a) := by
  dsimp only
  simp only [centeredFlag, sum_sub_distrib]
  rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_powersetCard, card_sdiff_of_subset hR, hV, flagCount]
  ring

private theorem consecutive_nonneg (n : ℕ) (a : ℤ) :
    0 ≤ ((n : ℤ) - a) * ((n : ℤ) - (a + 1)) := by
  by_cases h : (n : ℤ) ≤ a
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- The sign used by the checker's consecutive-integer inequalities, for a
flag type `j` and any integer threshold `a`. -/
theorem integer_row_nonpositive {F : Type*} [DecidableEq F]
    (vertices R : Finset V) (hV : vertices.card = 25) (hR : R ⊆ vertices)
    (s : ℕ) (hsize : R.card + 2 * s ≤ 7) (tag : Finset V → F) (j : F)
    (a : ℤ) (common : ℕ) :
    let full := (25 - R.card).choose s;
    -(common : ℚ) * (∑ W ∈ vertices.powersetCard 7, sampledMoment W R s
      (centeredFlag full tag j a) (centeredFlag full tag j (a+1))) ≤ 0 := by
  dsimp only
  rw [sampledMoment_total vertices R hV hR s hsize,
      centeredFlag_total vertices R s hR hV tag j,
      centeredFlag_total vertices R s hR hV tag j]
  have hi := consecutive_nonneg (flagCount vertices R s tag j) a
  have hq : 0 ≤ ((flagCount vertices R s tag j : ℚ) - (a : ℚ)) *
    ((flagCount vertices R s tag j : ℚ) - ((a + 1 : ℤ) : ℚ)) := by exact_mod_cast hi
  have hfactor : 0 ≤ (common : ℚ) * (rootCopies R.card : ℚ) *
      (((25 - R.card).choose s : ℚ)) ^ 2 := by positivity
  nlinarith only [mul_nonneg hfactor hq]

/-- A sampled edge row on a labelled graph. The three possible numbers of
nonroot endpoints recover the factors for internal, incident and external
edges in `edge_counts`. -/
def sampledEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (R W : Finset (Fin 25))
    (cost : Sym2 (Fin 25) → ℚ) : ℚ :=
  if R ⊆ W then ∑ e ∈ G.edgeFinset.filter (fun e => e.toFinset ⊆ W),
    liftFactor R.card (e.toFinset \ R).card * cost e
  else 0

theorem sampledEdges_total (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (hr : R.card ≤ 5) (cost : Sym2 (Fin 25) → ℚ) :
    (∑ W ∈ (univ : Finset (Fin 25)).powersetCard 7, sampledEdges G R W cost) =
      (rootCopies R.card : ℚ) * (∑ e ∈ G.edgeFinset, cost e) := by
  let U : Finset (Fin 25) := univ
  have recover (e : Sym2 (Fin 25)) : R ∪ (e.toFinset \ R) = R ∪ e.toFinset := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  calc
    _ = ∑ W ∈ U.powersetCard 7, ∑ e ∈ G.edgeFinset,
          if R ∪ (e.toFinset \ R) ⊆ W then
            liftFactor R.card (e.toFinset \ R).card * cost e else 0 := by
      apply sum_congr rfl
      intro W _
      simp only [sampledEdges, sum_filter, recover, union_subset_iff]
      by_cases subset : R ⊆ W <;> simp [subset]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro e _
      apply sample_rooted_support U R (e.toFinset \ R) (by simp [U]) (subset_univ _) (subset_univ _)
        disjoint_sdiff_self_right
      have he := card_le_card (sdiff_subset : e.toFinset \ R ⊆ e.toFinset)
      have hpair : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
      omega

/-- The edge-count code stores `60 * liftFactor r t` as an integer. -/
theorem edge_scale_60 (r t : ℕ) (hpos : 1 ≤ r) (hr : r ≤ 5) (ht : t ≤ 2) :
    60 * liftFactor r t =
      (↑(60 * (25 - r).descFactorial t / (7 - r).descFactorial t) : ℚ) := by
  have table : ∀ i : Fin 6, ∀ j : Fin 3, 1 ≤ i.val →
      60 * liftFactor i.val j.val =
        (↑(60 * (25 - i.val).descFactorial j.val / (7 - i.val).descFactorial j.val) : ℚ) := by
    decide +kernel
  exact table ⟨r, by omega⟩ ⟨t, by omega⟩ hpos

/-- Subtracting the lifted cost from the assumed lower bound gives the
pointwise certificate row, summed over all seven-sets for these roots. -/
theorem edge_row_total (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (hr : R.card ≤ 5) (cost : Sym2 (Fin 25) → ℚ) (threshold : ℚ) :
    (∑ W ∈ (univ : Finset (Fin 25)).powersetCard 7,
      ((if R ⊆ W then threshold else 0) - sampledEdges G R W cost)) =
      (rootCopies R.card : ℚ) * (threshold - ∑ e ∈ G.edgeFinset, cost e) := by
  rw [sum_sub_distrib, sampledEdges_total G R hr,
    sample_support univ R (by simp) (subset_univ _) (by omega), mul_sub]

theorem cut_row_nonpositive (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (hr : R.card ≤ 5) (cost : Sym2 (Fin 25) → ℚ) (threshold : ℚ)
    (hard : threshold ≤ ∑ e ∈ G.edgeFinset, cost e) :
    (∑ W ∈ (univ : Finset (Fin 25)).powersetCard 7,
      ((if R ⊆ W then threshold else 0) - sampledEdges G R W cost)) ≤ 0 := by
  rw [edge_row_total G R hr]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hard)

theorem fixed_edge_row_zero (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (hr : R.card ≤ 5) :
    (∑ W ∈ (univ : Finset (Fin 25)).powersetCard 7,
      (sampledEdges G R W (fun _ => 1) - (if R ⊆ W then (G.edgeFinset.card : ℚ) else 0))) = 0 := by
  rw [sum_sub_distrib, sampledEdges_total G R hr,
    sample_support univ R (by simp) (subset_univ _) (by omega)]
  simp

private def oneFlag {F : Type*} [DecidableEq F] (tag : Finset V → F) (i : F)
    (A : Finset V) : ℚ := if tag A = i then 1 else 0

/-- The (i,j)-entry in the sampled moment table, summed over seven-sets for
the specified roots. Each ordered pair of outside flags contributes once. -/
def jointFlagTotal {F : Type*} [DecidableEq F] (vertices R : Finset V) (s : ℕ)
    (tag : Finset V → F) (i j : F) : ℚ :=
  ∑ W ∈ vertices.powersetCard 7, sampledMoment W R s (oneFlag tag i) (oneFlag tag j)

theorem jointFlagTotal_eq {F : Type*} [DecidableEq F] (vertices R : Finset V)
    (hV : vertices.card = 25) (hR : R ⊆ vertices) (s : ℕ) (hsize : R.card + 2*s ≤ 7)
    (tag : Finset V → F) (i j : F) :
    jointFlagTotal vertices R s tag i j =
      (rootCopies R.card : ℚ) * (flagCount vertices R s tag i : ℚ) *
        (flagCount vertices R s tag j : ℚ) := by
  rw [jointFlagTotal, sampledMoment_total vertices R hV hR s hsize]
  simp only [oneFlag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, flagCount]

private theorem total_flag_counts {F : Type*} [Fintype F] [DecidableEq F]
    (vertices R : Finset V) (hV : vertices.card = 25) (hR : R ⊆ vertices)
    (s : ℕ) (tag : Finset V → F) :
    (∑ i : F, (flagCount vertices R s tag i : ℚ)) = (25 - R.card).choose s := by
  simpa [card_powersetCard, card_sdiff_of_subset hR, hV] using
    (sum_by_flag vertices R s tag (fun _ => (1 : ℚ))).symm

/-- The three terms in the checker's consecutive-integer formula are the
diagonal entry, its row sum and the sum of all entries of the moment table. -/
theorem integer_matrix_row_nonpositive {F : Type*} [Fintype F] [DecidableEq F]
    (vertices R : Finset V) (hV : vertices.card = 25) (hR : R ⊆ vertices)
    (s : ℕ) (hsize : R.card + 2*s ≤ 7) (tag : Finset V → F) (j : F) (a : ℤ)
    (common : ℕ) :
    let N : ℚ := (25 - R.card).choose s
    let M := jointFlagTotal vertices R s tag
    (common : ℚ) * (-N^2 * M j j + (2*(a : ℚ)+1)*N * (∑ i : F, M j i) -
      (a : ℚ)*((a : ℚ)+1) * ∑ i : F, ∑ l : F, M i l) ≤ 0 := by
  dsimp only
  let N : ℚ := (25 - R.card).choose s
  let q : F → ℚ := fun i => flagCount vertices R s tag i
  have hN : ∑ i, q i = N := total_flag_counts vertices R hV hR s tag
  have hr (i : F) : (∑ l : F, jointFlagTotal vertices R s tag i l) =
      (rootCopies R.card : ℚ) * q i * N := by
    simp_rw [jointFlagTotal_eq vertices R hV hR s hsize]
    rw [← mul_sum]
    rw [← hN]
  simp_rw [hr]
  rw [← sum_mul, ← mul_sum, hN, jointFlagTotal_eq vertices R hV hR s hsize]
  change (common : ℚ) * (-N^2 * ((rootCopies R.card : ℚ) * q j * q j) +
    (2*(a : ℚ)+1)*N * ((rootCopies R.card : ℚ) * q j * N) -
    (a : ℚ)*((a : ℚ)+1) * ((rootCopies R.card : ℚ) * N * N)) ≤ 0
  have hi : 0 ≤ (q j - (a : ℚ)) * (q j - ((a : ℚ)+1)) := by
    dsimp [q]
    exact_mod_cast consecutive_nonneg (flagCount vertices R s tag j) a
  have nonnegative : 0 ≤ (common : ℚ) * (rootCopies R.card : ℚ) * N^2 := by positivity
  nlinarith only [mul_nonneg nonnegative hi]

/-- Direct contraction of the moment table by the integer coefficient vector
in a square row. -/
theorem psd_matrix_row_nonpositive {F : Type*} [Fintype F] [DecidableEq F]
    (vertices R : Finset V) (hV : vertices.card = 25) (hR : R ⊆ vertices)
    (s : ℕ) (hsize : R.card + 2*s ≤ 7) (tag : Finset V → F) (v : F → ℤ)
    (common : ℕ) :
    -(common : ℚ) * (∑ i : F, ∑ j : F,
      (v i : ℚ) * jointFlagTotal vertices R s tag i j * (v j : ℚ)) ≤ 0 := by
  let q (i : F) : ℚ := (v i : ℚ) * (flagCount vertices R s tag i : ℚ)
  have entry (i j : F) :
      (v i : ℚ) * jointFlagTotal vertices R s tag i j * (v j : ℚ) =
        (rootCopies R.card : ℚ) * q i * q j := by
    rw [jointFlagTotal_eq vertices R hV hR s hsize]
    dsimp [q]
    ring
  simp_rw [entry, ← mul_sum]
  rw [← sum_mul, ← mul_sum]
  rw [mul_assoc, ← sq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)

#print axioms jointFlagTotal_eq
#print axioms integer_matrix_row_nonpositive
#print axioms psd_matrix_row_nonpositive

#print axioms cut_row_nonpositive
#print axioms fixed_edge_row_zero
#print axioms sampledEdges_total
#print axioms edge_scale_60
#print axioms sample_rooted_support
#print axioms sampled_flag_product
#print axioms psd_row_nonpositive
#print axioms integer_row_nonpositive

end FiniteFlagSampling
