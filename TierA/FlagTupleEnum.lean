import TierA.FlagRoots
import Mathlib.Data.List.FinRange

/-! Executable enumeration of ordered roots on a seven-vertex representative. -/
namespace FlagTupleEnum
open Finset
open FlagRoots

/-- Enumerate all functions by choosing the first vertex and recursing on the tail. -/
def enumerate : (r : ℕ) → ((Fin r → Fin 7) → ℤ) → ℤ
  | 0, F => F Fin.elim0
  | r+1, F => (List.ofFn (fun v : Fin 7 => enumerate r (fun t => F (Fin.cons v t)))).sum

/-- Only injective vertex choices contribute. This check uses the short explicit root list. -/
def enumerateDistinct (r : ℕ) (F : (Fin r → Fin 7) → ℤ) : ℤ :=
  enumerate r (fun t => if (List.ofFn t).Nodup then F t else 0)

private def split (r : ℕ) : Fin 7 × (Fin r → Fin 7) ≃ (Fin (r+1) → Fin 7) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by ext i <;> simp
  right_inv f := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem enumerate_eq (r : ℕ) (F : (Fin r → Fin 7) → ℤ) :
    enumerate r F = ∑ t : Fin r → Fin 7, F t := by
  induction r with
  | zero =>
    simp only [enumerate, Fintype.sum_unique]
    congr 1
  | succ r ih =>
    simp only [enumerate, ih, List.sum_ofFn]
    rw [← (split r).sum_comp F, Fintype.sum_prod_type]
    rfl

theorem sum_embeddings (r : ℕ) (F : (Fin r → Fin 7) → ℤ) :
    (∑ ρ : Tuple r (Fin 7), F ρ) = enumerateDistinct r F := by
  classical
  rw [enumerateDistinct, enumerate_eq, ← sum_filter]
  refine sum_bij (fun ρ _ => (ρ : Fin r → Fin 7)) ?_ ?_ ?_ (by simp)
  · intro ρ _
    exact mem_filter.mpr ⟨mem_univ _, List.nodup_ofFn.mpr ρ.injective⟩
  · intro ρ _ σ _ h
    exact Function.Embedding.ext (congrFun h)
  · intro t ht
    exact ⟨⟨t, List.nodup_ofFn.mp (mem_filter.mp ht).2⟩, mem_univ _, rfl⟩

/-- Allows any executable root-code implementation equal to the mathematical root code. -/
theorem sum_validRoots (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (r mask : ℕ) (code : (Fin r → Fin 7) → ℕ)
    (hcode : ∀ ρ : Tuple r (Fin 7), code ρ = rootCode G ρ)
    (F : (Fin r → Fin 7) → ℤ) :
    (∑ ρ ∈ validRoots G r mask, F ρ) =
      enumerateDistinct r (fun t => if code t = mask then F t else 0) := by
  classical
  rw [← sum_embeddings]
  simp only [validRoots, sum_filter, hcode]

#print axioms sum_embeddings
#print axioms sum_validRoots
end FlagTupleEnum
