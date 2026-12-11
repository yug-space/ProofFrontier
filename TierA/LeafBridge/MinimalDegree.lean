import SaturatedPeak
import PeakDegree

/-! Quantitative vertex-deletion constraints for a minimum-order weighted obstruction. -/
open Finset
open scoped Classical
namespace Erdos23.MinimalDegree
open IndependentFace WeightedExtremum SaturatedPeak

private theorem attained {V : Type} [Fintype V] (G : SimpleGraph V) (y : V → ℝ) :
    ∃ c, value G y = form G c y y := by
  obtain ⟨c,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c y y)
  exact ⟨c,eq⟩

theorem deletion_bound {t : ℝ} {N : ℕ} (H : Witness t N) (small : SmallerSafe H)
    (i : H.V) (lt : H.w i < 1) :
    H.b ≤ t*(1-H.w i)^2 + H.w i * @PeakDegree.degree H.V H.fintype H.graph H.w i := by
  classical
  let := H.fintype
  let S := (univ : Finset H.V).erase i
  let K := H.graph.comap (fun j : S ↦ j.val)
  let m := 1-H.w i
  have pos : 0 < m := sub_pos.mpr lt
  have sumw : ∑ j : S, H.w j.val = m := by
    rw [← sum_subtype S (fun _ ↦ Iff.rfl)]
    have eq := univ.sum_erase_add H.w (mem_univ i)
    rw [H.peak.1.1.2] at eq
    dsimp [S,m]
    linarith
  let y := fun j : S ↦ H.w j / m
  have hy : y ∈ stdSimplex ℝ S := ⟨fun j ↦ div_nonneg (H.positive j).le pos.le, by
    change (∑ j : S, H.w j.val / m) = 1
    rw [← sum_div,sumw,div_self pos.ne']⟩
  have order : Fintype.card S < Fintype.card H.V := by
    rw [Fintype.card_coe]
    exact (card_lt_card (erase_ssubset (mem_univ i))).trans_eq card_univ
  have tf : K.CliqueFree 3 := H.triangleFree.comap
    (SimpleGraph.Embedding.induce (G := H.graph) (S : Set H.V)).isContained
  have prior := small S K order tf y hy
  obtain ⟨c,best⟩ := attained K y
  rw [best] at prior
  let x := fun j ↦ if j=i then 0 else H.w j
  have outside (j : H.V) (miss : j ∉ S) : x j = 0 := by
    have eq : j = i := by simpa [S] using miss
    simp [x,eq]
  have inside (j : S) : x j.val = m*y j := by
    have ne : j.val ≠ i := (mem_erase.mp j.property).1
    simp only [x,if_neg ne,y]
    field_simp
  have scale : form K c (fun j : S ↦ x j.val) (fun j : S ↦ x j.val) =
      m^2 * form K c y y := by
    unfold form
    simp only [inside,mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intros
    ring
  have low : value H.graph x ≤ m^2 * t := by
    rw [PositiveSupport.value_restrict H.graph S x outside]
    exact ((value_le K _ c).trans_eq scale).trans (mul_le_mul_of_nonneg_left prior (sq_nonneg m))
  have recut := PeakDegree.delete_vertex H.graph H.w i
  rw [H.peak.2.1] at recut
  change H.b ≤ value H.graph x + _ at recut
  dsimp [m] at low
  linarith

#print axioms deletion_bound
end Erdos23.MinimalDegree
