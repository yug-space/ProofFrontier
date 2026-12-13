import Polygons.ResultVertices

/-! Compare the real coordinate representation of A399147 with the same complex chords as
A399145. The source formulas are preserved in both namespaces. -/

namespace OMA.S_oeis_a399147
open Polygons

theorem vertex_eq_pt (m i : ℕ) :
    vertex m i = Complex.equivRealProdCLM (pt (start (1/2) m i)) := by
  change vertex m i =
    ((pt (start (1/2) m i)).re, (pt (start (1/2) m i)).im)
  rw [pt_re, pt_im, show 2 * Real.pi * start (1/2) m i =
    (2 * (i : ℝ) + 1) * Real.pi / m by unfold start; ring]
  rfl

private theorem segment_iff {p u v : ℂ} :
    Complex.equivRealProdCLM p ∈ openSegment ℝ
      (Complex.equivRealProdCLM u) (Complex.equivRealProdCLM v) ↔
      p ∈ openSegment ℝ u v := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hp⟩
    refine ⟨a, b, ha, hb, hab, Complex.equivRealProdCLM.injective ?_⟩
    rwa [map_add, map_smul, map_smul]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, by rw [map_add, map_smul, map_smul]⟩

theorem incident_iff {m n : ℕ} {p : ℂ} :
    m ∈ incidentOrders n (Complex.equivRealProdCLM p) ↔
      3 ≤ m ∧ m ≤ n ∧ p ∈ boundary (1/2) m := by
  simp only [incidentOrders, Set.mem_ofPred_eq, vertex_eq_pt, start_succ, segment_iff,
    boundary, edge]

theorem incident_le_two_iff :
    (∀ n : ℕ, 3 ≤ n → ∀ p : ℝ × ℝ, (incidentOrders n p).encard ≤ 2) ↔ Clear (1/2) := by
  constructor
  · intro h m k l hm hmk hkl p hpm hpk hpl
    have hs : ({m,k,l} : Set ℕ) ⊆ incidentOrders l (Complex.equivRealProdCLM p) := by
      intro i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl
      · exact incident_iff.mpr ⟨hm, by omega, hpm⟩
      · exact incident_iff.mpr ⟨by omega, by omega, hpk⟩
      · exact incident_iff.mpr ⟨by omega, by omega, hpl⟩
    have he := (Set.encard_le_encard hs).trans (h l (by omega) _)
    have hn : m ∉ ({k,l} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [Set.encard_insert_of_notMem hn, Set.encard_pair hkl.ne] at he
    exact (by norm_num : ¬ (2 : ℕ∞) + 1 ≤ 2) he
  · intro hc n _ q
    obtain ⟨p, rfl⟩ := Complex.equivRealProdCLM.surjective q
    by_contra! hcard
    have h1 : (1 : ℕ∞) < (incidentOrders n (Complex.equivRealProdCLM p)).encard :=
      lt_trans (by norm_num) hcard
    obtain ⟨i, j, hi, hj, hij⟩ := Set.one_lt_encard_iff.mp h1
    obtain ⟨m, k, hm, hk, hmk⟩ :
        ∃ m k : ℕ, m ∈ incidentOrders n (Complex.equivRealProdCLM p) ∧
          k ∈ incidentOrders n (Complex.equivRealProdCLM p) ∧ m < k := by
      rcases lt_or_gt_of_ne hij with lt | gt
      · exact ⟨i, j, hi, hj, lt⟩
      · exact ⟨j, i, hj, hi, gt⟩
    obtain ⟨hm', _, hpm⟩ := incident_iff.mp hm
    obtain ⟨_, _, hpk⟩ := incident_iff.mp hk
    have hs : incidentOrders n (Complex.equivRealProdCLM p) ⊆ ({m,k} : Set ℕ) := by
      intro l hl
      obtain ⟨hl', _, hpl⟩ := incident_iff.mp hl
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        hc.only_two hm' hmk hl' hpm hpk hpl
    exact hcard.not_ge ((Set.encard_le_encard hs).trans_eq (Set.encard_pair hmk.ne))

theorem crossingPoints_eq_image (n : ℕ) :
    crossingPoints n = Complex.equivRealProdCLM '' total (1/2) n := by
  ext q
  obtain ⟨p, rfl⟩ := Complex.equivRealProdCLM.surjective q
  rw [Complex.equivRealProdCLM.injective.mem_set_image]
  constructor
  · intro h
    change 2 ≤ (incidentOrders n (Complex.equivRealProdCLM p)).encard at h
    obtain ⟨i, j, hi, hj, hij⟩ := Set.one_lt_encard_iff.mp
      (lt_of_lt_of_le (show (1 : ℕ∞) < 2 by norm_num) h)
    obtain ⟨hi', hin, hpi⟩ := incident_iff.mp hi
    obtain ⟨hj', hjn, hpj⟩ := incident_iff.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hi', hlt, hjn, hpi, hpj⟩
    · exact ⟨j, i, hj', hgt, hin, hpj, hpi⟩
  · rintro ⟨m, k, hm, hmk, hk, hpm, hpk⟩
    have hsub : ({m,k} : Set ℕ) ⊆ incidentOrders n (Complex.equivRealProdCLM p) := by
      intro i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · exact incident_iff.mpr ⟨hm, by omega, hpm⟩
      · exact incident_iff.mpr ⟨by omega, hk, hpk⟩
    exact (Set.encard_pair hmk.ne).symm.trans_le (Set.encard_le_encard hsub)

/-- No three distinct polygons have a common proper crossing, and the distinct
crossing points obey the conjectured counting formula. -/
theorem main_of_clear (hc : Clear (1/2)) (pairs : PairFormula) : ∀ n : ℕ, 3 ≤ n →
    (∀ p : ℝ × ℝ, (incidentOrders n p).encard ≤ 2) ∧
    (crossingPoints n).encard = (conjecturedCount n : ℕ∞) := by
  intro n hn
  refine ⟨incident_le_two_iff.mpr hc n hn, ?_⟩
  obtain ⟨hf, hu⟩ := total_count (Or.inr rfl) hc pairs n
  rw [crossingPoints_eq_image, Complex.equivRealProdCLM.injective.encard_image,
    ← hf.cast_ncard_eq, hu, sum_orderPairs]
  have hnz : (1/2 : ℝ) ≠ 0 := by norm_num
  simp only [shared, hnz, false_or, conjecturedCount]

end OMA.S_oeis_a399147
