import IndependentPairTransfer
import Mathlib.Analysis.Convex.Radon

/-! Along a transfer between any two vertices, a cut has concave quadratic cost.
Helly's theorem on the line selects two fixed cuts covering the entire interval. -/
open Finset
open scoped Classical
namespace Erdos23.PairHelly
open IndependentFace WeightedExtremum CutInterpolation IndependentPairTransfer
variable {V : Type} [Fintype V]

private theorem two_witnesses {C : Type} [Fintype C] [Nonempty C] (f : C → ℝ → ℝ)
    (conc : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (f c)) (K : ℝ)
    (cover : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ c, f c t ≤ K) :
    ∃ c d, ∀ t ∈ Set.Icc (0:ℝ) 1, f c t ≤ K ∨ f d t ≤ K := by
  classical
  by_contra! bad
  let F (c : C) := {t ∈ Set.Icc (0:ℝ) 1 | K < f c t}
  have all := Convex.helly_theorem' (s := (univ : Finset C)) (F := F) (fun c _ ↦ (conc c).convex_gt K)
  have point : (⋂ i ∈ (univ : Finset C), F i).Nonempty := by
    apply all
    intro I _ size
    have card : I.card ≤ 2 := by simpa using size
    rcases Nat.lt_or_ge I.card 1 with z|nz
    · have empty : I=∅ := card_eq_zero.mp (by omega)
      simp [empty]
    by_cases one : I.card=1
    · obtain ⟨c,rfl⟩ := card_eq_one.mp one
      obtain ⟨t,ht,h,_⟩ := bad c c
      exact ⟨t,by simpa using (show t ∈ F c from ⟨ht,h⟩)⟩
    · obtain ⟨c,d,_,rfl⟩ := card_eq_two.mp (show I.card=2 by omega)
      obtain ⟨t,ht,h,g⟩ := bad c d
      exact ⟨t,by simpa using (show t ∈ F c ∧ t ∈ F d from ⟨⟨ht,h⟩,⟨ht,g⟩⟩)⟩
  obtain ⟨t,ht⟩ := point
  have every : ∀ c, t ∈ F c := by simpa using ht
  obtain ⟨c,h⟩ := cover t (every (Classical.arbitrary C)).1
  exact (every c).2.not_ge h

/-- Both endpoints of an edge change in opposite directions in a pair transfer,
so the quadratic form of that direction is nonpositive for every cut. -/
theorem direction_nonpos (G : SimpleGraph V) (w : V → ℝ) {a b : V} (ne : a≠b)
    (c : V → Bool) :
    let h := collapse w a b - collapse w b a
    form G c h h ≤ 0 := by
  intro h
  have ha : h a = -(w a+w b) := by simp [h,collapse,ne.symm]
  have hb : h b = w a+w b := by simp [h,collapse,ne,add_comm]
  have zero (i : V) (ai : a≠i) (bi : b≠i) : h i=0 := by simp [h,collapse,ai,bi]
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro j _
  by_cases hit : G.Adj i j ∧ c i=c j
  · simp only [kernel,if_pos hit,one_mul]
    by_cases ai : a=i
    · subst i
      have aj := hit.1.ne
      by_cases bj : b=j
      · subst j
        rw [ha,hb]
        nlinarith only [sq_nonneg (w a+w b)]
      · simp [zero j aj bj]
    by_cases bi : b=i
    · subst i
      have bj := hit.1.ne
      by_cases aj : a=j
      · subst j
        rw [ha,hb]
        nlinarith only [sq_nonneg (w a+w b)]
      · simp [zero j aj bj]
    · simp [zero i ai bi]
  · simp [kernel,hit]

/-- The two cuts can be chosen once for every split even when a and b are adjacent.
A different one of those cuts may meet the budget at each split. -/
theorem all_pairs (G : SimpleGraph V) (w : V → ℝ) {a b : V} (ne : a≠b) (K : ℝ) :
    let z := mix (collapse w a b) (collapse w b a)
    (∀ t ∈ Set.Icc 0 1, value G (z t) ≤ K) ↔
      ∃ c d, ∀ t ∈ Set.Icc 0 1, form G c (z t) (z t) ≤ K ∨ form G d (z t) (z t) ≤ K := by
  intro z
  constructor
  · intro covered
    refine two_witnesses (fun c t ↦ form G c (z t) (z t)) ?_ K ?_
    · intro c
      let x := collapse w a b
      let y := collapse w b a
      let A := form G c x x
      let B := form G c y y
      let Q := form G c (x-y) (x-y)
      have eq (t : ℝ) : form G c (z t) (z t) = (1-t)*A+t*B-t*(1-t)*Q := by
        linarith only [interpolation G c x y t]
      have sign : Q≤0 := direction_nonpos G w ne c
      refine ⟨convex_Icc _ _,?_⟩
      intro u _ v _ p q hp hq sum
      simp only [smul_eq_mul,eq]
      have subs : q=1-p := by linarith
      have square := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hp hq) (sq_nonneg (u-v))) sign
      rw [subs] at square ⊢
      linarith only [square]
    · intro t ht
      obtain ⟨c,_,hc⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
        (fun c ↦ form G c (z t) (z t))
      exact ⟨c,hc ▸ covered t ht⟩
  · rintro ⟨c,d,h⟩ t ht
    exact (h t ht).elim ((value_le G _ c).trans) ((value_le G _ d).trans)

#print axioms direction_nonpos
#print axioms all_pairs
end Erdos23.PairHelly
