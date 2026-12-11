import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-184230
-- mojtaba · https://mathoverflow.net/questions/184230
section

namespace OMA.S_mo_184230

def Edge {V : Type*} (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

def rev {V : Type*} {G : SimpleGraph V} (e : Edge G) : Edge G :=
  ⟨(e.val.2, e.val.1), e.property.symm⟩

abbrev Raw {V : Type*} (G : SimpleGraph V) := V ⊕ (Σ _ : Edge G, unitInterval)

inductive Glue {V : Type*} (G : SimpleGraph V) : Raw G → Raw G → Prop
  | left (e : Edge G) : Glue G (.inr ⟨e, 0⟩) (.inl e.val.1)
  | right (e : Edge G) : Glue G (.inr ⟨e, 1⟩) (.inl e.val.2)
  | flip (e : Edge G) (t : unitInterval) : Glue G (.inr ⟨e, t⟩) (.inr ⟨rev e, unitInterval.symm t⟩)

abbrev Complex {V : Type*} (G : SimpleGraph V) := Quot (Glue G)

@[instance_reducible] noncomputable def complexTopology {V : Type*} (G : SimpleGraph V) : TopologicalSpace (Complex G) :=
  letI : TopologicalSpace V := ⊥
  inferInstanceAs (TopologicalSpace (Quot (Glue G)))

theorem main : ∀ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite], G.Connected →
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    letI := complexTopology G
    ∀ (i : Complex G → X), Topology.IsEmbedding i → DenseRange i → ConnectedSpace X := by
  intro V G _ conn X _ _ _ i hi hd
  let : TopologicalSpace V := ⊥
  let : TopologicalSpace (Complex G) := complexTopology G
  let q := Quot.mk (Glue G)
  let v := fun a ↦ q (Sum.inl a)
  let edge := fun (e : Edge G) (t : unitInterval) ↦ q (Sum.inr ⟨e,t⟩)
  let : Nonempty V := conn.nonempty
  let : Nonempty (Complex G) := ⟨v (Classical.arbitrary V)⟩
  have : PreconnectedSpace (Complex G) := by
    apply preconnectedSpace_of_forall_constant
    intro f hf
    have onEdge (e : Edge G) (t : unitInterval) : f (edge e t) = f (v e.val.1) := by
      have ce : Continuous (edge e) :=
        continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)
      have z : edge e 0 = v e.val.1 := Quot.sound (Glue.left e)
      rw [← z]
      exact isPreconnected_univ.constant (hf.comp ce).continuousOn
        (Set.mem_univ t) (Set.mem_univ 0)
    have onV (a b : V) : f (v a) = f (v b) := by
      obtain ⟨w⟩ := conn.preconnected a b
      induction w with
      | nil => rfl
      | @cons a b c e w ih =>
        let E : Edge G := ⟨(a,b),e⟩
        have h : edge E 1 = v b := Quot.sound (Glue.right E)
        exact (onEdge E 1).symm.trans ((congrArg f h).trans ih)
    let a := Classical.arbitrary V
    have all (x : Complex G) : f x = f (v a) := by
      induction x using Quot.inductionOn with
      | _ r =>
        rcases r with b|⟨e,t⟩
        · exact onV b a
        · exact (onEdge e t).trans (onV _ a)
    exact fun x y ↦ (all x).trans (all y).symm
  have : ConnectedSpace (Complex G) := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  apply connectedSpace_iff_univ.mpr
  rw [← hd.closure_range]
  exact (isConnected_range hi.continuous).closure

#print axioms main
end OMA.S_mo_184230
end
