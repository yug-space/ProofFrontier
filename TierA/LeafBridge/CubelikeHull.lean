import WeightedCover
import BinaryWalsh

/-! The binary Cayley construction of the cubelike hull. We use the whole
binary cube. Translating by a basis vector identifies its two parity classes
when the dimension is positive. See Brouwer, *Cube-like graphs*,
https://aeb.win.tue.nl/drg/graphs/cubelike.html . -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.CubelikeHull
open BinaryWalsh IndependentFace WeightedExtremum WeightedTransfer
variable {V : Type} [Fintype V]

private noncomputable def coord (v : V) : Fin (Fintype.card V) := Fintype.equivFin V v

noncomputable def basis (v : V) (i : Fin (Fintype.card V)) : ZMod 2 :=
  if coord v = i then 1 else 0

private theorem at_coord (i j : V) : basis i (coord j) = if i=j then 1 else 0 := by
  simp [basis,coord]

private theorem twice_zero {r : ℕ} (x : Cube r) : x+x=0 := by
  ext i
  exact (show ∀ a : ZMod 2, a+a=0 by decide) (x i)

private theorem cancel_middle {r : ℕ} (x y z : Cube r) : (x+y)+(y+z)=x+z := by
  calc
    _ = (x+z)+(y+y) := by abel
    _ = _ := by rw [twice_zero,add_zero]

/-- The connection vectors are exactly the two-element supports belonging to edges of the input. -/
def Generator (G : SimpleGraph V) (x : Cube (Fintype.card V)) : Prop :=
  ∃ i j, G.Adj i j ∧ x = basis i+basis j

private theorem nonzero_generator (G : SimpleGraph V) : ¬Generator G 0 := by
  rintro ⟨i,j,e,h⟩
  have atI := congrFun h (coord i)
  simp [at_coord,e.ne.symm] at atI

private theorem coordinate_endpoint {i j u v : V} (ij : i≠j)
    (h : basis i+basis j=basis u+basis v) : i=u ∨ i=v := by
  by_contra! no
  have atI := congrFun h (coord i)
  simp [at_coord,Ne.symm ij,Ne.symm no.1,Ne.symm no.2] at atI

theorem generator_basis (G : SimpleGraph V) (i j : V) :
    Generator G (basis i+basis j) ↔ G.Adj i j := by
  refine ⟨?_,fun e ↦ ⟨i,j,e,rfl⟩⟩
  intro gen
  by_cases same : i=j
  · subst j
    rw [twice_zero] at gen
    exact (nonzero_generator G gen).elim
  obtain ⟨u,v,e,h⟩ := gen
  have left := coordinate_endpoint same h
  have right := coordinate_endpoint (Ne.symm same) ((add_comm _ _).trans h)
  rcases left with rfl|rfl <;> rcases right with rfl|rfl <;> first | contradiction | exact e | exact e.symm

private theorem intersect_pairs (G : SimpleGraph V) {a b c d : V} (ab : G.Adj a b)
    (cd : G.Adj c d) (third : Generator G ((basis a+basis b)+(basis c+basis d))) :
    a=c ∨ a=d ∨ b=c ∨ b=d := by
  obtain ⟨u,v,_,h⟩ := third
  by_contra! no
  have val (i : V) (hi : i≠u ∧ i≠v) := congrFun h (coord i)
  have au : a=u ∨ a=v := by
    by_contra! off
    have ha := val _ off
    simp [at_coord,ab.ne.symm,Ne.symm no.1,Ne.symm no.2.1,Ne.symm off.1,Ne.symm off.2] at ha
  have bu : b=u ∨ b=v := by
    by_contra! off
    have hb := val _ off
    simp [at_coord,ab.ne,Ne.symm no.2.2.1,Ne.symm no.2.2.2,Ne.symm off.1,Ne.symm off.2] at hb
  have cu : c=u ∨ c=v := by
    by_contra! off
    have hc := val _ off
    simp [at_coord,cd.ne.symm,no.1,no.2.2.1,Ne.symm off.1,Ne.symm off.2] at hc
  have nab := ab.ne
  grind

private theorem no_triangle_sums (G : SimpleGraph V) (tf : G.CliqueFree 3)
    {x y : Cube (Fintype.card V)} (hx : Generator G x) (hy : Generator G y) :
    ¬Generator G (x+y) := by
  obtain ⟨a,b,ab,rfl⟩ := hx
  obtain ⟨c,d,cd,rfl⟩ := hy
  intro hz
  have path {i j k : V} (ij : G.Adj i j) (jk : G.Adj j k)
      (h : Generator G ((basis i+basis j)+(basis j+basis k))) : False := by
    rw [cancel_middle,generator_basis] at h
    exact @OMA.R_Erdos23_erdos_23_R2.tri _ G tf i j k ij h jk
  rcases intersect_pairs G ab cd hz with eq|eq|eq|eq
  · subst c
    exact path ab.symm cd (by rwa [add_comm (basis b) (basis a)])
  · subst d
    apply path ab.symm cd.symm
    rwa [add_comm (basis b) (basis a),add_comm (basis a) (basis c)]
  · subst c
    exact path ab cd hz
  · subst d
    exact path ab cd.symm (by rwa [add_comm (basis b) (basis c)])

def graph (G : SimpleGraph V) : SimpleGraph (Cube (Fintype.card V)) where
  Adj x y := Generator G (x+y)
  symm := ⟨fun x y h ↦ (add_comm x y).symm ▸ h⟩
  loopless := ⟨fun x h ↦ nonzero_generator G ((twice_zero x) ▸ h)⟩

theorem basis_adj (G : SimpleGraph V) (i j : V) :
    (graph G).Adj (basis i) (basis j) ↔ G.Adj i j := generator_basis G i j

theorem triangle_free (G : SimpleGraph V) (tf : G.CliqueFree 3) : (graph G).CliqueFree 3 := by
  intro clique h
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp h
  exact no_triangle_sums G tf xy yz ((cancel_middle x y z).symm ▸ xz)

noncomputable def generators (G : SimpleGraph V) := univ.filter (Generator G)

theorem cayley (G : SimpleGraph V) (x y : Cube (Fintype.card V)) :
    (graph G).Adj x y ↔ x+y ∈ generators G := by simp [graph,generators]

/-- Arbitrarily weighted triangle-free cubelike graphs suffice in every dimension. -/
theorem general_iff_weighted_cubelike : Erdos23.Statements.general ↔
    ∀ (r : ℕ) (K : SimpleGraph (Cube r)) (S : Finset (Cube r)),
      (∀ x y, K.Adj x y ↔ x+y ∈ S) → K.CliqueFree 3 →
      ∀ w : Cube r → ℝ, (∀ x, 0≤w x) → Bounded K w := by
  rw [general_iff_weighted]
  refine ⟨fun h r K _ _ ↦ h (Cube r) K,?_⟩
  intro all V inst G tf w nn
  exact WeightedCover.hom_bound G (graph G) basis (fun i j ↦ (basis_adj G i j).2)
    (all _ _ (generators G) (cayley G) (triangle_free G tf)) w nn

theorem basis_injective : Function.Injective (basis : V → Cube (Fintype.card V)) := by
  intro i j eq
  by_contra different
  have h := congrFun eq (coord i)
  simp [at_coord,Ne.symm different] at h

/-- A linear cut of the ambient binary space. -/
def characterCut {r : ℕ} (k x : Cube r) : Bool := decide (dot k x ≠ 0)

private noncomputable def extend (c : V → Bool) : Cube (Fintype.card V) :=
  fun i ↦ if c ((Fintype.equivFin V).symm i) then 1 else 0

theorem extends_cut (c : V → Bool) : ∃ k : Cube (Fintype.card V),
    ∀ i : V, characterCut k (basis i) = c i := by
  refine ⟨extend c,fun i ↦ ?_⟩
  have cell (k : Cube (Fintype.card V)) : dot k (basis i)=k (coord i) := by
    simp [dot,basis,mul_ite]
  unfold characterCut
  rw [cell]
  cases eq : c i <;> simp [extend,coord,eq]

/-- Every cut on the hull with its weights supported on the original vertices
has exactly the loss of its restriction. -/
theorem form_on_basis (G : SimpleGraph V) (w : V → ℝ) (c : Cube (Fintype.card V) → Bool) :
    form (graph G) c (HomDefect.load basis w) (HomDefect.load basis w) =
      form G (c ∘ basis) w w := by
  rw [HomDefect.row_form,HomDefect.sum_load,HomDefect.row_form]
  simp_rw [HomDefect.sum_load]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [kernel,basis_adj,Function.comp_apply]

/-- Some linear character exactly attains the original weighted minimum. -/
theorem optimal_character (G : SimpleGraph V) (w : V → ℝ) :
    ∃ k : Cube (Fintype.card V),
      form (graph G) (characterCut k) (HomDefect.load basis w) (HomDefect.load basis w) =
        value G w := by
  obtain ⟨c,_,hit⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c w w)
  obtain ⟨k,agree⟩ := extends_cut c
  rw [←show (characterCut k ∘ basis) = c from funext agree] at hit
  exact ⟨k,(form_on_basis G w _).trans hit.symm⟩

theorem value_on_basis (G : SimpleGraph V) (w : V → ℝ) :
    value (graph G) (HomDefect.load basis w) = value G w := by
  obtain ⟨k,upper⟩ := optimal_character G w
  refine le_antisymm ((value_le _ _ (characterCut k)).trans_eq upper) ?_
  unfold value
  apply (le_inf'_iff _ _).2
  intro c _
  rw [form_on_basis]
  exact value_le G w (c ∘ basis)

theorem mass_on_basis (w : V → ℝ) :
    (∑ x, HomDefect.load basis w x) = ∑ i, w i := by
  simpa using HomDefect.sum_load basis w (fun _ ↦ (1 : ℝ))

theorem density_on_basis (G : SimpleGraph V) (w : V → ℝ) :
    WeightedNeighborhood.density (graph G) (HomDefect.load basis w) =
      WeightedNeighborhood.density G w := by
  simpa only [WeightApproximation.density_eq,Function.comp_def] using form_on_basis G w (fun _ ↦ false)

/-- The ambient graph, with weights carried by the embedded basis, has exactly the
same normalized target and density band as the input. -/
theorem bound_and_band (G : SimpleGraph V) (w : V → ℝ) :
    (Bounded (graph G) (HomDefect.load basis w) ↔ Bounded G w) ∧
    (InBand (graph G) (HomDefect.load basis w) ↔ InBand G w) := by
  simp only [Bounded,InBand,value_on_basis,density_on_basis,mass_on_basis,and_self,iff_self]

/-- Restricting both the hull and the weights to the images of ordinary graphs
still gives an exact reformulation. These basis-supported weights have a
minimizing linear character. -/
theorem general_iff_basis_character : Erdos23.Statements.general ↔
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ w : V → ℝ, (∀ i, 0≤w i) → ∃ k : Cube (Fintype.card V),
        25*form (graph G) (characterCut k) (HomDefect.load basis w) (HomDefect.load basis w) ≤
          2*(∑ i, w i)^2 := by
  rw [general_iff_weighted]
  constructor
  · intro all V _ G tf w nn
    obtain ⟨k,h⟩ := optimal_character G w
    exact ⟨k,h ▸ all V G tf w nn⟩
  · intro all V _ G tf w nn
    obtain ⟨k,h⟩ := all V G tf w nn
    rw [form_on_basis] at h
    unfold Bounded
    linarith only [h,value_le G w (characterCut k ∘ basis)]

#print axioms bound_and_band
#print axioms general_iff_basis_character
#print axioms optimal_character
#print axioms value_on_basis
#print axioms triangle_free
#print axioms general_iff_weighted_cubelike
end Erdos23.CubelikeHull
