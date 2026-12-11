import PentagonPackingDensity
import TripartiteProfiles

/-! Counting incidences with an embedded pentagon at unit weights. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.SmallPentagonGraph
open IndependentFace WeightedExtremum PentagonPackingDensity
variable {V : Type} [Fintype V]

inductive Profile
  | regular (i : Fin 5)
  | single (i : Fin 5)
  | blank
deriving Fintype, DecidableEq, Repr

def sees : Profile → Fin 5 → Bool
  | .regular i,j => decide (i+1=j ∨ j+1=i)
  | .single i,j => decide (i=j)
  | .blank,_ => false

def decode (mask : Fin 32) : Profile :=
  match mask.val with
  | 18 => .regular 0 | 5 => .regular 1 | 10 => .regular 2 | 20 => .regular 3 | 9 => .regular 4
  | 1 => .single 0 | 2 => .single 1 | 4 => .single 2 | 8 => .single 3 | 16 => .single 4
  | _ => .blank

private theorem decode_bits : ∀ m : Fin 32, (∀ i : Fin 5, ¬(m.val.testBit i.val=true ∧
    m.val.testBit (i+1 : Fin 5).val=true)) → ∀ j : Fin 5, sees (decode m) j = m.val.testBit j.val := by
  decide +kernel

def arity : Profile → ℕ | .regular _ => 2 | .single _ => 1 | .blank => 0

private theorem degree_table : ∀ c : Profile, (∑ i : Fin 5, if sees c i = true then 1 else 0 : ℕ) =
    arity c := by decide +kernel

private theorem sameProfile : ∀ x y : Profile, (∀ i, sees x i = sees y i) → x=y := by decide +kernel

noncomputable def signature (G : SimpleGraph V) (a : Fin 5 → V) (v : V) : Profile :=
  decode (TripartiteProfiles.encode (fun i ↦ decide (G.Adj (a i) v)))

omit [Fintype V] in
theorem signature_spec (G : SimpleGraph V) (tf : G.CliqueFree 3) (a : Fin 5 → V)
    (cycle : ∀ i, G.Adj (a i) (a (i+1))) (v : V) (i : Fin 5) :
    sees (signature G a v) i = decide (G.Adj (a i) v) := by
  let f := fun h ↦ decide (G.Adj (a h) v)
  have bit (j : Fin 5) : (TripartiteProfiles.encode f).val.testBit j.val = f j :=
    TripartiteProfiles.bit f j
  refine (decode_bits (TripartiteProfiles.encode f) ?_ i).trans (bit i)
  intro j
  rw [bit,bit]
  simpa only [f,decide_eq_true_eq] using
    (show ¬(G.Adj (a j) v ∧ G.Adj (a (j+1)) v) from fun h ↦ OMA.R_Erdos23_erdos_23_R2.tri tf (cycle j) h.1 h.2)

omit [Fintype V] in
theorem anchor_profile (G : SimpleGraph V) (tf : G.CliqueFree 3) (a : Fin 5 → V)
    (cycle : ∀ i, G.Adj (a i) (a (i+1))) (i : Fin 5) : signature G a (a i) = .regular i := by
  apply sameProfile
  intro j
  rw [signature_spec G tf a cycle]
  change decide (G.Adj (a j) (a i)) = decide (i+1=j ∨ j+1=i)
  rw [PentagonPackingDensity.induced tf a cycle]
  simp only [around,or_comm]

noncomputable def incidences (G : SimpleGraph V) (S : Finset V) (p : Fin 5 ≃ S) : ℕ :=
  ∑ v : ↥(Sᶜ), arity (signature G (fun i ↦ (p i).val) v.val)

/-- Low incidence gives the integer target even when the average is halfway between losses. -/
theorem low (G : SimpleGraph V) (tf : G.CliqueFree 3) (S : Finset V) (p : Fin 5 ≃ S)
    (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val)
    (d : ↥(Sᶜ) → Bool) (proper : ∀ i j : ↥(Sᶜ), G.Adj i.val j.val → d i≠d j)
    (n : ℕ) (small : incidences G S p < 2*n^2) : LeafBridge.Good G n := by
  let a : Fin 5 → V := fun i ↦ (p i).val
  let c := fun i : S ↦ color (p.symm i)
  have inn : form (G.comap (fun i : S ↦ i.val)) c (fun _ ↦ 1) (fun _ ↦ 1) = 2 := by
    simp only [form,mul_one]
    let K := G.comap (fun i : S ↦ i.val)
    change (∑ i : S, ∑ j : S, kernel K c i j)=2
    have cell (i j : Fin 5) : kernel K c (p i) (p j) =
        if around i j ∧ color i=color j then 1 else 0 := by
      have eq := PentagonPackingDensity.induced tf a cycle i j
      change G.Adj (p i).val (p j).val ↔ around i j at eq
      by_cases g : G.Adj (p i).val (p j).val <;> simp_all [K,kernel,c]
    calc
      _ = ∑ i : Fin 5, ∑ j : S, kernel K c (p i) j :=
        (p.sum_comp (fun i : S ↦ ∑ j : S, kernel K c i j)).symm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, kernel K c (p i) (p j) :=
        sum_congr rfl fun i _ ↦ (p.sum_comp (fun j : S ↦ kernel K c (p i) j)).symm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, (if around i j ∧ color i=color j then (1:ℝ) else 0) := by
        simp only [cell]
      _ = 2 := by exact_mod_cast internal
  have cross : MinimalExpansion.cross G S Sᶜ (fun _ ↦ 1) = (incidences G S p : ℝ) := by
    unfold MinimalExpansion.cross incidences
    rw [sum_comm]
    push_cast
    apply sum_congr rfl
    intro v _
    rw [←p.sum_comp (g := fun i : S ↦ if G.Adj i.val v.val then (1:ℝ)*1 else 0)]
    have h := degree_table (signature G a v.val)
    simp only [signature_spec G tf a cycle,decide_eq_true_eq] at h
    simpa [a] using (show (∑ i : Fin 5, if G.Adj (a i) v.val then (1:ℝ) else 0) =
      (arity (signature G a v.val) : ℝ) by exact_mod_cast h)
  have out : form (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) d (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    have off (u v : ↥(Sᶜ)) : kernel (G.comap (fun j : ↥(Sᶜ) ↦ j.val)) d u v = 0 := by
      by_cases g : G.Adj u.val v.val <;> simp [kernel,g,proper u v]
    simp [form,off]
  have cuts := MinimalExpansion.two_cuts G S (fun _ ↦ 1) c d
  rw [inn,out,cross] at cuts
  obtain ⟨f,_,hits⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun f ↦ form G f (fun _ ↦ 1) (fun _ ↦ 1))
  change value G (fun _ ↦ 1) = form G f (fun _ ↦ 1) (fun _ ↦ 1) at hits
  have unit : form G f (fun _ ↦ 1) (fun _ ↦ 1) = (Blowup.loss G f : ℝ) := by
    unfold form kernel Blowup.loss; push_cast; simp
  rw [hits,unit] at cuts
  have raw : Blowup.loss G f ≤ 2+incidences G S p := by
    exact_mod_cast (show (Blowup.loss G f:ℝ) ≤ 2+(incidences G S p:ℝ) by
      linarith only [cuts,abs_nonneg (2*MinimalExpansion.same G S Sᶜ (fun _ ↦ 1) c d - (incidences G S p:ℝ))])
  apply (LeafBridge.good_iff G n).2
  refine ⟨f,?_⟩
  have even := Blowup.twice_edges G f
  omega

noncomputable def rest (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  Sᶜ.filter (fun v ↦ v ≠ x ∧ ¬ G.Adj x v)

/-- A blank vertex with at most one other nonneighbor away from the five anchors
has a neighborhood cut losing at most seven unordered edges. -/
theorem high_blank (G : SimpleGraph V) (tf : G.CliqueFree 3) (S : Finset V) (p : Fin 5 ≃ S)
    (cycle : ∀ i, G.Adj (p i).val (p (i+1)).val) (x : V)
    (one : (rest G S x).card ≤ 1) :
    LeafBridge.Good G 3 := by
  let c := fun i ↦ decide (G.Adj x i)
  let A := S
  let B := rest G S x
  let e := fun (i j : V) ↦ if G.Adj i j then 1 else 0
  let box := fun (L R : Finset V) (i j : V) ↦ if i ∈ L then (if j ∈ R then e i j else 0) else 0
  have boxsum (L R : Finset V) : (∑ i, ∑ j, box L R i j) = ∑ i : L, ∑ j : R, e i.val j.val := by
    simp [box,sum_ite_irrel,sum_ite_mem,Finset.sum_attach]
    exact (Finset.sum_attach L (fun v ↦ ∑ j ∈ R, e v j)).symm
  have which {i} (non : ¬G.Adj x i) (ne : i ≠ x) : i ∈ A ∨ i ∈ B := by
    by_cases h : i ∈ S
    · exact Or.inl h
    · exact Or.inr (by simp [B,rest,h,ne,non])
  have cell (i j : V) : (if G.Adj i j ∧ c i=c j then 1 else 0 : ℕ) ≤
      box A A i j + box B A i j + box B A j i := by
    by_cases ij : G.Adj i j
    · by_cases xi : G.Adj x i <;> by_cases xj : G.Adj x j
      · exact False.elim (OMA.R_Erdos23_erdos_23_R2.tri tf xi xj ij)
      · simp [c,xi,xj]
      · simp [c,xi,xj]
      have ix : i ≠ x := fun eq ↦ xj (eq ▸ ij)
      have jx : j ≠ x := fun eq ↦ xi (eq ▸ ij.symm)
      rcases which xi ix with ha|ha <;> rcases which xj jx with hb|hb
      · simp [box,e,c,xi,xj,ha,hb,ij]; omega
      · simp [box,e,c,xi,xj,ha,hb,ij,ij.symm]
      · simp [box,e,c,xi,xj,ha,hb,ij]; omega
      · exact (ij.ne (card_le_one.mp one i ha j hb)).elim
    · simp [ij]
  have main : (∑ i : A, ∑ j : A, e i.val j.val) = 10 := by
    change (∑ i : S, ∑ j : S, e i.val j.val) = _
    rw [←p.sum_comp]
    simp_rw [←p.sum_comp (g := fun j : S ↦ e _ j.val)]
    simp only [e,PentagonPackingDensity.induced tf (fun i ↦ (p i).val) cycle]
    decide +kernel
  have cross : (∑ i : B, ∑ j : A, e i.val j.val) ≤ 2 := by
    calc
      _ ≤ ∑ _ : B, 2 := by
        apply sum_le_sum
        intro i _
        change (∑ j : S, e i.val j.val) ≤ 2
        rw [←p.sum_comp]
        have h := degree_table (signature G (fun r ↦ (p r).val) i.val)
        simp only [signature_spec G tf (fun r ↦ (p r).val) cycle, decide_eq_true_eq] at h
        have bound : arity (signature G (fun r ↦ (p r).val) i.val) ≤ 2 := by
          cases signature G (fun r ↦ (p r).val) i.val <;> simp [arity]
        simpa only [e,G.adj_comm i.val] using h.le.trans bound
      _ ≤ 2 := by simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]; change B.card ≤ 1 at one; omega
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ cell i j))
  have rev : (∑ i, ∑ j, box B A j i) = ∑ i, ∑ j, box B A i j := sum_comm
  simp only [sum_add_distrib,rev,boxsum,main] at h
  apply (LeafBridge.good_iff G 3).2
  exact ⟨c,by change (∑ i, ∑ j, if G.Adj i j ∧ c i=c j then 1 else 0) ≤ 2*3^2; omega⟩

/-- Equalities in the two-neighbor incidence cap force a map to the pentagon. -/
theorem regular (G : SimpleGraph V) (tf : G.CliqueFree 3) (a : Fin 5 → V)
    (cycle : ∀ i, G.Adj (a i) (a (i+1))) (reg : ∀ v, ∃ i, signature G a v = .regular i)
    (n : ℕ) (order : Fintype.card V = 5*n) : LeafBridge.Good G n := by
  let f := fun v ↦ (reg v).choose
  apply OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1.pentagon_cut n order G f
  intro v w edge
  have sep : ∀ i j : Fin 5, (∀ t, ¬(sees (.regular i) t = true ∧
      sees (.regular j) t = true)) → i+1=j ∨ j+1=i := by decide +kernel
  apply sep
  intro t both
  have left := signature_spec G tf a cycle v t
  have right := signature_spec G tf a cycle w t
  rw [(reg v).choose_spec] at left
  rw [(reg w).choose_spec] at right
  exact OMA.R_Erdos23_erdos_23_R2.tri tf
    (of_decide_eq_true (left.symm.trans both.1)) (of_decide_eq_true (right.symm.trans both.2)) edge

def singleCount : Profile → ℕ | .single _ => 1 | _ => 0
def blankCount : Profile → ℕ | .blank => 1 | _ => 0

/-- In the high-incidence cases at orders ten and fifteen a blank costs two
units and a singleton one. At most two units occur outside the pentagon. -/
theorem deficit (G : SimpleGraph V) (S : Finset V) (p : Fin 5 ≃ S) (n : ℕ)
    (small : n=2 ∨ n=3) (order : Fintype.card V=5*n) (dense : 2*n^2 ≤ incidences G S p) :
    (∑ v : ↥(Sᶜ), singleCount (signature G (fun i ↦ (p i).val) v.val)) +
    2*(∑ v : ↥(Sᶜ), blankCount (signature G (fun i ↦ (p i).val) v.val)) ≤ 2 := by
  let sig := fun v : ↥(Sᶜ) ↦ signature G (fun i ↦ (p i).val) v.val
  have point (v : ↥(Sᶜ)) : singleCount (sig v)+2*blankCount (sig v)+arity (sig v)=2 := by
    cases sig v <;> rfl
  have all := sum_congr (s₁ := (univ : Finset ↥(Sᶜ))) rfl (fun v _ ↦ point v)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at all
  have ac : S.card=5 := by simpa using (Fintype.card_congr p).symm
  simp only [sum_const,card_univ,Fintype.card_coe,card_compl,order,ac,smul_eq_mul] at all
  change 2*n^2 ≤ ∑ v, arity (sig v) at dense
  change (∑ v, singleCount (sig v))+2*(∑ v, blankCount (sig v)) ≤ 2
  rcases small with rfl|rfl <;> omega

#print axioms regular
#print axioms deficit
#print axioms high_blank
#print axioms low
end Erdos23.SmallPentagonGraph
