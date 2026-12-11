import ThreeColorCuts

/-! Individual coordinates of the three-cut independent-pair construction. -/
namespace Erdos23.IndividualPair
variable {V : Type}

/-- Proper coloring on the induced subgraph on X. Labels off X may be arbitrary. -/
def ProperOn {L : Type} (G : SimpleGraph V) (X : Set V) (f : V → L) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, G.Adj i j → f i ≠ f j

def Independent (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ¬G.Adj i j

def Shares (S T X : Set V) (f : V → Fin 3) (h : Fin 3) : Prop :=
  ∀ i, i ∈ X ↔ i ∈ T ∨ (i ∉ S ∧ i ∉ T ∧ f i = h)

/-- The xor and four-label bit table used in PrismCuts has this true shore. -/
theorem coordinate_table : ∀ (s t : Bool) (l h : Fin 3), ¬(s = true ∧ t = true) →
    (xor s (decide (((if s || t then 3 else l.val) = h.val) ∨
      (if s || t then 3 else l.val) = 3)) = true ↔
      t = true ∨ (s = false ∧ t = false ∧ l = h)) := by decide +kernel

def Residual (G : SimpleGraph V) (X : Set V) : Prop :=
  ∃ (S T : Set V) (f : V → Fin 3) (h : Fin 3),
    Independent G S ∧ Independent G T ∧ (∀ i ∈ S, i ∉ T) ∧
    ProperOn G (S ∪ T)ᶜ f ∧ Shares S T X f h

def Global (G : SimpleGraph V) (X : Set V) (f : V → Fin 3) : Prop :=
  ∃ (S T : Set V) (h : Fin 3), Independent G S ∧ Independent G T ∧
    (∀ i ∈ S, i ∉ T) ∧ Shares S T X f h

/-- With globally proper labels, the shore outside one color class must be independent. -/
theorem global_iff {G : SimpleGraph V} {X : Set V} {f : V → Fin 3}
    (proper : ∀ i j, G.Adj i j → f i ≠ f j) :
    Global G X f ↔ ∃ h, Independent G {i | i ∈ X ∧ f i ≠ h} := by
  constructor
  · rintro ⟨S,T,h,_,ind,_,shore⟩
    refine ⟨h,?_⟩
    have inT {i} (hi : i ∈ X ∧ f i ≠ h) : i ∈ T := by
      rcases (shore i).mp hi.1 with inside|res
      · exact inside
      · exact (hi.2 res.2.2).elim
    exact fun i hi j hj ↦ ind i (inT hi) j (inT hj)
  · rintro ⟨h,ind⟩
    let S := {i | i ∉ X ∧ f i = h}
    let T := {i | i ∈ X ∧ f i ≠ h}
    refine ⟨S,T,h,?_,ind,?_,?_⟩
    · intro i hi j hj ij
      exact proper i j ij (hi.2.trans hj.2.symm)
    · exact fun _ hi ht ↦ hi.1 ht.1
    · intro i
      by_cases hx : i ∈ X <;> by_cases eq : f i = h <;> simp [S,T,hx,eq]

/-- Free residual labels produce precisely those oriented cuts whose true shore
is bipartite and whose false shore is three-colorable. -/
theorem residual_iff {G : SimpleGraph V} {X : Set V} :
    Residual G X ↔ (∃ f : V → Bool, ProperOn G X f) ∧ (∃ f : V → Fin 3, ProperOn G Xᶜ f) := by
  classical
  constructor
  · rintro ⟨S,T,f,h,indS,indT,_,proper,shore⟩
    have tX (i) (ti : i ∈ T) : i ∈ X := (shore i).mpr (Or.inl ti)
    have leftover {i} (xi : i ∈ X) (ti : i ∉ T) : i ∈ (S ∪ T)ᶜ ∧ f i = h := by
      rcases (shore i).mp xi with inside|⟨si,_,eq⟩
      · exact (ti inside).elim
      · exact ⟨fun q ↦ q.elim si ti,eq⟩
    have other {i} (xi : i ∉ X) (si : i ∉ S) : i ∈ (S ∪ T)ᶜ ∧ f i ≠ h := by
      have ti : i ∉ T := fun q ↦ xi (tX i q)
      exact ⟨fun q ↦ q.elim si ti,fun eq ↦ xi ((shore i).mpr (Or.inr ⟨si,ti,eq⟩))⟩
    constructor
    · refine ⟨fun i ↦ decide (i ∈ T),?_⟩
      intro i xi j xj ij
      by_cases ti : i ∈ T <;> by_cases tj : j ∈ T
      · exact (indT i ti j tj ij).elim
      · simp [ti,tj]
      · simp [ti,tj]
      · obtain ⟨ri,hi⟩ := leftover xi ti
        obtain ⟨rj,hj⟩ := leftover xj tj
        exact (proper i ri j rj ij (hi.trans hj.symm)).elim
    · refine ⟨fun i ↦ if i ∈ S then h else f i,?_⟩
      intro i xi j xj ij
      by_cases si : i ∈ S <;> by_cases sj : j ∈ S
      · exact (indS i si j sj ij).elim
      · simpa [si,sj] using (other xj sj).2.symm
      · simpa [si,sj] using (other xi si).2
      · simpa [si,sj] using proper i (other xi si).1 j (other xj sj).1 ij
  · rintro ⟨⟨a,ap⟩,⟨b,bp⟩⟩
    let S := {i | i ∉ X ∧ b i = 0}
    let T := {i | i ∈ X ∧ a i = true}
    let f := fun i ↦ if i ∈ X then (0 : Fin 3) else b i
    refine ⟨S,T,f,0,?_,?_,?_,?_,?_⟩
    · exact fun i hi j hj ij ↦ bp i hi.1 j hj.1 ij (hi.2.trans hj.2.symm)
    · exact fun i hi j hj ij ↦ ap i hi.1 j hj.1 ij (hi.2.trans hj.2.symm)
    · exact fun _ si ti ↦ si.1 ti.1
    · intro i ri j rj ij
      have side₁ {v} (rv : v ∈ (S ∪ T)ᶜ) (xv : v ∈ X) : a v = false := by
        cases e : a v
        · rfl
        · exact (rv (Or.inr ⟨xv,e⟩)).elim
      have side₂ {v} (rv : v ∈ (S ∪ T)ᶜ) (xv : v ∉ X) : b v ≠ 0 :=
        fun e ↦ rv (Or.inl ⟨xv,e⟩)
      by_cases xi : i ∈ X <;> by_cases xj : j ∈ X
      · exact (ap i xi j xj ij ((side₁ ri xi).trans (side₁ rj xj).symm)).elim
      · simpa [f,xi,xj] using (side₂ rj xj).symm
      · simpa [f,xi,xj] using side₂ ri xi
      · simpa [f,xi,xj] using bp i xi j xj ij
    · intro i
      by_cases xi : i ∈ X <;> cases ai : a i <;> by_cases bi : b i = 0 <;> simp [S,T,f,xi,ai,bi]

#print axioms residual_iff
#print axioms global_iff
end Erdos23.IndividualPair
