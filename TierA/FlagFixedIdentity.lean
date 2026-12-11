import TierA.FlagFixedOne
import TierA.FlagEdgeRows
namespace FlagFixedOne
open Finset SimpleGraph FlagRoots FlagEdgeRows
open scoped Classical

private def singletonRoot (v : Fin 7) : Tuple 1 (Fin 7) where
  toFun _ := v
  inj' := fun _ _ _ => Subsingleton.elim ..

private theorem singletonRoots (G : Graph) [DecidableRel G.Adj] :
    validRoots G 1 0 = univ := by
  ext ρ
  simp [validRoots, rootCode]

private theorem singletonScale {G : Graph} [DecidableRel G.Adj] (v : Fin 7) (e : Sym2 (Fin 7))
    (he : e ∈ G.edgeFinset) :
    (edgeScale 1 (e.toFinset \ {v}).card : ℤ) = if v ∈ e.toFinset then 240 else 1104 := by
  have two : e.toFinset.card = 2 := by
    rw [Sym2.card_toFinset, if_neg (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))]
  rw [sdiff_singleton_eq_erase]
  by_cases hv : v ∈ e.toFinset
  · rw [card_erase_of_mem hv, if_pos hv, two]
    decide
  · rw [erase_eq_of_notMem hv, if_neg hv, two]
    decide

theorem fixed_eq_rootedSum (G : Graph) [DecidableRel G.Adj] (m : ℕ) :
    FlagEdgeRows.fixed G 1 0 m = rootedSum G m := by
  rw [FlagEdgeRows.fixed, singletonRoots, rootedSum]
  apply sum_bij (fun (ρ : Tuple 1 (Fin 7)) _ => ρ 0)
  · simp
  · intro a _ b _ h
    apply DFunLike.ext _ _
    intro i
    have eq : i = 0 := Subsingleton.elim _ _
    simpa [eq] using h
  · intro v _
    exact ⟨singletonRoot v, mem_univ _, rfl⟩
  · intro ρ _
    have eq : rootSet ρ = {ρ 0} := by
      ext v
      simp [rootSet]
    rw [eq]
    congr 1
    exact sum_congr rfl (fun e he => singletonScale (ρ 0) e he)

theorem coefficient_eq_fixed (x : ℕ × FlagDual.Row) (hx : x ∈ fixedRows) (i : Fin 107) :
    x.2.coefficients.value i = FlagEdgeRows.fixed (FiniteFlagAtlas.representative i) 1 0 x.1 := by
  rw [fixed_eq_rootedSum]
  exact coefficient_eq x hx i

#print axioms coefficient_eq_fixed
#print axioms fixed_eq_rootedSum
end FlagFixedOne
