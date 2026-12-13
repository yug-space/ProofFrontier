import Polygons.ResultPairs

/-! Compare periodic complex vertices and successive turns, including the last side. -/

namespace Polygons

theorem start_succ (s : ℝ) (m i : ℕ) :
    start s m (i+1) = start s m i + 1 / (m : ℝ) := by
  simp only [start, Nat.cast_add, Nat.cast_one]
  ring

end Polygons

namespace OMA.S_oeis_a399145
open Polygons

theorem vertex_eq_pt (m i : ℕ) : vertex 1 m i = pt (start 0 m i) := by
  simp only [vertex, one_mul, marker, if_neg (show (1 : ℕ) ≠ 2 by decide), root,
    ← Complex.exp_nat_mul, pt, start, add_zero]
  push_cast
  congr 1
  ring

theorem side_iff {m i : ℕ} (hi : i < m) (p : ℂ) :
    side 1 m i p ↔ p ∈ edge (start 0 m i) (1 / (m : ℝ)) := by
  have he : vertex 1 m (nextV m i) = pt (start 0 m (i+1)) := by
    rw [vertex_eq_pt]
    unfold nextV
    split
    · rfl
    · have hlast : i + 1 = m := by omega
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [hlast]
      simp only [start, Nat.cast_zero, add_zero, zero_div, div_self hm]
      simpa using (pt_add_int 0 1).symm
  rw [side, vertex_eq_pt, he, start_succ, edge]

theorem noTriple_iff_clear : noTriple 1 ↔ Clear 0 := by
  constructor
  · intro hn m k l hm hmk hkl p
    rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨t, ht⟩
    exact hn m k l i j t hm hmk hkl i.isLt j.isLt t.isLt p
      ((side_iff i.isLt p).mpr hi) ((side_iff j.isLt p).mpr hj)
      ((side_iff t.isLt p).mpr ht)
  · intro hc m k l i j t hm hmk hkl hi hj ht p hpi hpj hpt
    exact hc m k l hm hmk hkl p ⟨⟨i, hi⟩, (side_iff hi p).mp hpi⟩
      ⟨⟨j, hj⟩, (side_iff hj p).mp hpj⟩ ⟨⟨t, ht⟩, (side_iff ht p).mp hpt⟩

theorem crossingSet_eq_total (N : ℕ) : crossingSet 1 N = total 0 N := by
  ext p
  constructor
  · rintro ⟨m, k, i, j, hm, hmk, hk, hi, hj, hpi, hpj⟩
    exact ⟨m, k, hm, hmk, hk, ⟨⟨i, hi⟩, (side_iff hi p).mp hpi⟩,
      ⟨⟨j, hj⟩, (side_iff hj p).mp hpj⟩⟩
  · rintro ⟨m, k, hm, hmk, hk, ⟨i, hpi⟩, ⟨j, hpj⟩⟩
    exact ⟨m, k, i, j, hm, hmk, hk, i.isLt, j.isLt,
      (side_iff i.isLt p).mpr hpi, (side_iff j.isLt p).mpr hpj⟩

/-- Eddie Lin Rui's A399145, reduced to the common geometry statements. -/
theorem main_of_clear (hc : Clear 0) (pairs : PairFormula) : Statement := by
  refine ⟨noTriple_iff_clear.mpr hc, ?_⟩
  intro N _
  rw [crossingSet_eq_total]
  simpa only [shared, true_or, if_true] using (total_count (Or.inl rfl) hc pairs N).2

end OMA.S_oeis_a399145
