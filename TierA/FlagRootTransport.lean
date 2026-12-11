import TierA.FlagRoots

/-! Transport ordered roots between a sampled induced graph and its host. -/
namespace FlagRoots
open Finset SimpleGraph
open scoped Classical

variable {V U : Type*} {r : ℕ}

/-- Forget the membership witnesses of an ordered tuple in a sample. -/
def extendRoot (W : Finset V) (σ : Tuple r W) : Tuple r V :=
  σ.trans (Function.Embedding.subtype _)

@[simp] theorem extendRoot_apply (W : Finset V) (σ : Tuple r W) (i : Fin r) :
    extendRoot W σ i = (σ i : V) := rfl

theorem extendRoot_subset (W : Finset V) (σ : Tuple r W) : rootSet (extendRoot W σ) ⊆ W := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_map.mp hv
  exact (σ i).property

def restrictRoot (W : Finset V) (ρ : Tuple r V) (h : rootSet ρ ⊆ W) : Tuple r W where
  toFun i := ⟨ρ i, h (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
  inj' _ _ eq := ρ.injective (congrArg Subtype.val eq)

@[simp] theorem extend_restrict (W : Finset V) (ρ : Tuple r V) (h : rootSet ρ ⊆ W) :
    extendRoot W (restrictRoot W ρ h) = ρ := by ext; rfl

theorem rootCode_induce (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (σ : Tuple r W) :
    rootCode (G.induce (W : Set V)) σ = rootCode G (extendRoot W σ) := by
  unfold rootCode
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i < j ∧ G.Adj (σ i) (σ j) <;> simp [h]

theorem neighborMask_induce (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (σ : Tuple r W) (u : W) :
    neighborMask (G.induce (W : Set V)) σ u = neighborMask G (extendRoot W σ) u := by
  unfold neighborMask
  apply sum_congr rfl
  intro i _
  by_cases h : G.Adj u (σ i) <;> simp [h]

theorem sum_induced_roots [Fintype V] {A : Type*} [AddCommMonoid A] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (r mask : ℕ) (f : Tuple r V → A) :
    ∑ σ ∈ validRoots (G.induce (W : Set V)) r mask, f (extendRoot W σ) =
      ∑ ρ ∈ (validRoots G r mask).filter (fun ρ => rootSet ρ ⊆ W), f ρ := by
  classical
  refine sum_bij (fun σ _ => extendRoot W σ) ?_ ?_ ?_ (by simp)
  · intro σ hσ
    simp only [validRoots, mem_filter, mem_univ, true_and] at hσ ⊢
    exact ⟨(rootCode_induce G W σ).symm.trans hσ, extendRoot_subset W σ⟩
  · intro x _ y _ h
    ext i
    exact congrArg (fun t : Tuple r V => t i) h
  · intro ρ hρ
    obtain ⟨hr, hw⟩ := mem_filter.mp hρ
    refine ⟨restrictRoot W ρ hw, ?_, extend_restrict W ρ hw⟩
    simp only [validRoots, mem_filter, mem_univ, true_and] at hr ⊢
    simpa only [rootCode_induce, extend_restrict] using hr

def isoRoot {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H) (ρ : Tuple r V) :
    Tuple r U := ρ.trans e.toEquiv.toEmbedding

@[simp] theorem isoRoot_apply {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H)
    (ρ : Tuple r V) (i : Fin r) : isoRoot e ρ i = e (ρ i) := rfl

@[simp] theorem rootCode_iso {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (ρ : Tuple r V) :
    rootCode H (isoRoot e ρ) = rootCode G ρ := by simp [rootCode, e.map_rel_iff]

@[simp] theorem neighborMask_iso {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (ρ : Tuple r V) (v : V) :
    neighborMask H (isoRoot e ρ) (e v) = neighborMask G ρ v := by simp [neighborMask, e.map_rel_iff]

theorem sum_iso_roots [Fintype V] [Fintype U] {A : Type*} [AddCommMonoid A]
    {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (r mask : ℕ) (f : Tuple r U → A) :
    ∑ ρ ∈ validRoots G r mask, f (isoRoot e ρ) = ∑ σ ∈ validRoots H r mask, f σ := by
  classical
  refine sum_bij (fun ρ _ => isoRoot e ρ) ?_ ?_ ?_ (by simp)
  · intro ρ h
    simpa [validRoots] using h
  · intro x _ y _ h
    ext i
    exact e.injective (congrArg (fun t : Tuple r U => t i) h)
  · intro σ h
    refine ⟨isoRoot e.symm σ, ?_, ?_⟩
    · simpa [validRoots] using h
    · ext i
      simp

#print axioms sum_induced_roots
#print axioms sum_iso_roots
end FlagRoots
