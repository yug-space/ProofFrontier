import IntegralBlowup

/-! A triangle-free template on three pentagons. Forcing even two of the pentagons
to alternate can cost more than the absolute Erdős allowance for vertex-product weights. -/
open Finset SimpleGraph
namespace Erdos23.PentagonAlternationBarrier

abbrev V := Fin 15
abbrev E := V × V

private def core : List E := [
  (1,6),(1,11), (5,6),(6,7),(10,11),(11,12), (5,10),(5,12),(7,10),(7,12)]

def edges : List E := core ++ [
  (0,1),(1,2),(2,3),(3,4),(0,4), (7,8),(8,9),(5,9), (12,13),(13,14),(10,14)]

def graph : SimpleGraph V where
  Adj u v := (u,v) ∈ edges ∨ (v,u) ∈ edges
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide +kernel⟩

theorem triangleFree : graph.CliqueFree 3 := by
  intro s clique
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp clique
  have check : ∀ a b c : V, ((a,b) ∈ edges ∨ (b,a) ∈ edges) →
      ((a,c) ∈ edges ∨ (c,a) ∈ edges) → ¬((b,c) ∈ edges ∨ (c,b) ∈ edges) := by decide +kernel
  exact check a b c ab ac bc

def tile (t : Fin 3) (i : Fin 5) : V := ⟨5*t.val+i.val, by omega⟩

theorem cyclic : ∀ t i, (tile t i,tile t (i+1)) ∈ edges ∨ (tile t (i+1),tile t i) ∈ edges := by
  decide +kernel

def alternating (c : V → Bool) (t : Fin 3) : Prop :=
  (∑ i : Fin 5, if c (tile t i)=c (tile t (i+1)) then 1 else 0 : ℕ) = 1

def loss (w : V → ℕ) (c : V → Bool) : ℕ :=
  (edges.map (fun e ↦ if c e.1=c e.2 then w e.1*w e.2 else 0)).sum

def weights (x y z : ℕ) : V → ℕ :=
  ![1,x,1,1,1,z,y,z,1,1,z,y,z,1,1]

private def hit (a b : Bool) : ℕ := if a=b then 1 else 0

private theorem patterns : ∀ a b c d e f g : Bool,
    ¬(b=c ∧ c=d) → ¬(e=f ∧ f=g) →
    (1 ≤ hit a c + hit a f) ∨
    (1 ≤ hit b c + hit c d + hit e f + hit f g ∧ 2 ≤ hit b e + hit b g + hit d e + hit d g) ∨
    (4 ≤ hit b e + hit b g + hit d e + hit d g) := by decide +kernel

private theorem path : ∀ c : Fin 5 → Bool, (∑ i, if c i=c (i+1) then 1 else 0 : ℕ)=1 →
    ¬(c 0=c 1 ∧ c 1=c 2) := by decide +kernel

/-- The three lower bounds come from the two edges at the first heavy vertex,
the two three-vertex paths, and the complete bipartite graph on their four ends. -/
theorem lower (c : V → Bool) (one : alternating c 1) (two : alternating c 2) (x y z : ℕ) :
    min (x*y) (min (y*z+2*z*z) (4*z*z)) ≤ loss (weights x y z) c := by
  let a := c 1
  let b := c 5
  let d := c 7
  let e := c 10
  let g := c 12
  let m := c 6
  let f := c 11
  let xCount := hit a m + hit a f
  let yCount := hit b m + hit m d + hit e f + hit f g
  let zCount := hit b e + hit b g + hit d e + hit d g
  have p := patterns a b m d e f g (path (fun i ↦ c (tile 1 i)) one) (path (fun i ↦ c (tile 2 i)) two)
  change 1≤xCount ∨ (1≤yCount ∧ 2≤zCount) ∨ 4≤zCount at p
  have contrib : xCount*(x*y) + yCount*(y*z) + zCount*(z*z) ≤ loss (weights x y z) c := by
    let w := weights x y z
    let term (e : E) := hit (c e.1) (c e.2)*(w e.1*w e.2)
    have total : loss w c = (edges.map term).sum := by
      unfold loss
      congr 1
      apply List.map_congr_left
      intro ⟨i,j⟩ _
      by_cases eq : c i=c j <;> simp [term,hit,eq]
    have part : (core.map term).sum = xCount*(x*y) + yCount*(y*z) + zCount*(z*z) := by
      change hit a m*(x*y) + (hit a f*(x*y) + (hit b m*(z*y) + (hit m d*(y*z) +
        (hit e f*(z*y) + (hit f g*(y*z) + (hit b e*(z*z) + (hit b g*(z*z) +
        (hit d e*(z*z) + (hit d g*(z*z) + 0))))))))) = _
      dsimp only [xCount,yCount,zCount]
      ring
    rw [←part,total,edges,List.map_append,List.sum_append]
    omega
  apply le_trans _ contrib
  rcases p with px | ⟨py,pz⟩ | pz
  · apply (min_le_left _ _).trans
    have lo := Nat.mul_le_mul_right (x*y) px
    simp only [one_mul] at lo
    omega
  · apply ((min_le_right _ _).trans (min_le_left _ _)).trans
    have lo := Nat.mul_le_mul_right (y*z) py
    have hi := Nat.mul_le_mul_right (z*z) pz
    simp only [one_mul] at lo
    rw [Nat.mul_assoc 2 z z]
    omega
  · apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    have hi := Nat.mul_le_mul_right (z*z) pz
    rw [Nat.mul_assoc 4 z z]
    omega

def w := weights 426 339 197

theorem order : (∑ i, w i) = 1900 := by decide +kernel

theorem restricted (c : V → Bool) (one : alternating c 1) (two : alternating c 2) :
    (∑ i, w i)^2 < 25*loss w c := by
  have h := lower c one two 426 339 197
  change 144401 ≤ loss w c at h
  rw [order]
  omega

theorem unrestricted : 25*loss w (fun i ↦ (5898:ℕ).testBit i.val) ≤ (∑ i, w i)^2 := by
  decide +kernel

/-- The list cost is exactly the number of ordinary monochromatic edges in the
integer blowup for a cut pulled back from the template. -/
theorem blowup_loss (z : V → ℕ) (c : V → Bool) :
    Blowup.loss (IntegralBlowup.graph graph z) (c ∘ Sigma.fst) = 2*loss z c := by
  classical
  let term (e : E) := if c e.1=c e.2 then z e.1*z e.2 else 0
  let a (u v : V) := if (u,v) ∈ edges then term (u,v) else 0
  have half : (∑ u, ∑ v, a u v) = loss z c := by
    rw [← Fintype.sum_prod_type (f := fun e : E ↦ a e.1 e.2)]
    change (∑ e : E, if e ∈ edges then term e else 0) = _
    rw [← sum_filter]
    have sets : univ.filter (fun e : E ↦ e ∈ edges) = edges.toFinset := by ext; simp
    rw [sets,List.sum_toFinset term (show edges.Nodup by decide +kernel)]
    rfl
  have disjoint : ∀ u v : V, ¬((u,v) ∈ edges ∧ (v,u) ∈ edges) := by decide +kernel
  have cell (u v : V) : (if graph.Adj u v ∧ c u=c v then z u*z v else 0) = a u v + a v u := by
    have adjacent : graph.Adj u v ↔ ((u,v) ∈ edges ∨ (v,u) ∈ edges) := Iff.rfl
    simp only [adjacent]
    by_cases uv : (u,v) ∈ edges <;> by_cases vu : (v,u) ∈ edges <;> by_cases col : c u=c v
    all_goals first | exact (disjoint u v ⟨uv,vu⟩).elim | simp_all [a,term,Nat.mul_comm,eq_comm]
  have both : (∑ u, ∑ v, if graph.Adj u v ∧ c u=c v then z u*z v else 0) = 2*loss z c := by
    simp only [cell,sum_add_distrib]
    rw [sum_comm (f := fun u v ↦ a v u),half]
    omega
  have eq := IntegralBlowup.constant_loss graph z c
  have convert (u v : V) : IndependentFace.kernel graph c u v*(z u : ℝ)*z v =
      ((if graph.Adj u v ∧ c u=c v then z u*z v else 0 : ℕ) : ℝ) := by
    by_cases e : graph.Adj u v ∧ c u=c v <;> simp [IndependentFace.kernel,e]
  simp only [IndependentFace.form,convert,←Nat.cast_sum,both] at eq
  exact_mod_cast eq

/-- An actual graph on 5·380 vertices. Each template-respecting alternating cut
exceeds 380² deletions; the displayed ordinary cut stays below it. -/
theorem finite_witness :
    (IntegralBlowup.graph graph w).CliqueFree 3 ∧ Fintype.card (IntegralBlowup.Clone w) = 5*380 ∧
    (∀ c : V → Bool, alternating c 1 → alternating c 2 →
      2*380^2 < Blowup.loss (IntegralBlowup.graph graph w) (c ∘ Sigma.fst)) ∧
    Blowup.loss (IntegralBlowup.graph graph w) ((fun i : V ↦ (5898:ℕ).testBit i.val) ∘ Sigma.fst)
      = 2*133569 := by
  refine ⟨?_,by simpa [IntegralBlowup.Clone] using order,?_,?_⟩
  · intro s clique
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp clique
    exact triangleFree {a.1,b.1,c.1} (is3Clique_iff.mpr ⟨_,_,_,ab,ac,bc,rfl⟩)
  · intro c h₁ h₂
    rw [blowup_loss]
    have h := restricted c h₁ h₂
    rw [order] at h
    omega
  · rw [blowup_loss]
    decide +kernel

#print axioms blowup_loss
#print axioms finite_witness
#print axioms triangleFree
#print axioms lower
#print axioms restricted
#print axioms unrestricted
end Erdos23.PentagonAlternationBarrier
