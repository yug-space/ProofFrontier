import TierA.FlagCertificates.Edge77.All
import TierA.FlagEdgeTransport
import TierA.FlagRowRealization
import TierA.Reduced77Fixed

/-! The 77-edge certificate applied to an arbitrary triangle-free graph on 25 vertices. -/
namespace Flag77Graph
open Finset SimpleGraph FlagDual FlagEdgeTransport
open scoped Classical

private theorem realize_cut (G : FlagHistogram.Graph) (ht : G.CliqueFree 3) (k : Fin 8) :
    ∃ recipe, FlagRange.Realizes G ht (Flag77Cut.row k) recipe := by
  have lo : 1 ≤ (Flag77Data.spec k).r := by fin_cases k <;> decide
  have hi : (Flag77Data.spec k).r ≤ 5 := by fin_cases k <;> decide
  let s := Flag77Data.spec k
  refine ⟨cutRecipe G s.r s.mask s.signs hi, ?_, ?_⟩
  · fin_cases k <;> rfl
  · intro W hW
    let j := FlagHistogram.index G ht W
    obtain ⟨iso⟩ := FlagHistogram.index_iso G ht hW
    change (((Flag77Cut.row k).coefficients.value j : ℤ) : ℚ) = _
    rw [Flag77Cut.all_rows k j]
    exact cut_transport iso _ _ _ lo hi

private theorem realize_fixed (G : FlagHistogram.Graph) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 77) (row : Row) (r mask : ℕ) (lo : 1 ≤ r) (hi : r ≤ 5)
    (eq : row.descriptor.isEquality = true)
    (cells : ∀ j : Fin 107, row.coefficients.value j =
      FlagEdgeRows.fixed (FiniteFlagAtlas.representative j) r mask 77) :
    ∃ recipe, FlagRange.Realizes G ht row recipe := by
  refine ⟨fixedRecipe G r mask hi, eq, ?_⟩
  intro W hW
  obtain ⟨iso⟩ := FlagHistogram.index_iso G ht hW
  rw [cells, ← hm]
  exact fixed_transport iso r mask lo hi

theorem cut_of_77_edges (G : FlagHistogram.Graph) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 77) : FlagHistogram.Cut25 G := by
  apply FlagRange.cut_of_certificate G ht Reduced77.certificate Reduced77.valid
  intro t htmem
  change t ∈ Reduced77.certificate.terms at htmem
  simp only [Reduced77.certificate, List.mem_cons, List.not_mem_nil, or_false] at htmem
  rcases htmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact realize_cut G ht 0
  · exact realize_cut G ht 1
  · exact realize_cut G ht 2
  · exact realize_cut G ht 3
  · exact realize_cut G ht 4
  · exact realize_cut G ht 5
  · exact realize_cut G ht 6
  · exact realize_cut G ht 7
  · exact realize_fixed G ht hm _ 1 0 (by decide) (by decide) rfl (fun j => Reduced77Fixed.row8 j)
  · exact realize_fixed G ht hm _ 2 0 (by decide) (by decide) rfl (fun j => Reduced77Fixed.row9 j)
  · exact realize_fixed G ht hm _ 3 3 (by decide) (by decide) rfl (fun j => Reduced77Fixed.row10 j)
  · exact realize_fixed G ht hm _ 4 0 (by decide) (by decide) rfl (fun j => Reduced77Fixed.row11 j)
  · exact realize_fixed G ht hm _ 4 7 (by decide) (by decide) rfl (fun j => Reduced77Fixed.row12 j)

#print axioms cut_of_77_edges
end Flag77Graph
