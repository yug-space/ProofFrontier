import PrismGrid

/-! The additive price of replacing an optimal two-vertex split by at most one split. -/
open Finset
open scoped Classical
namespace Erdos23.PrismGap
open PrismRounding IndependentFace FractionalPrism
variable {V : Type} [Fintype V]

private theorem chord (s t B k cap : ℝ) (hs : 0<s) (ht : 0<t) (hk : k≤4)
    (span : s+t ≤ cap) : t*B+t^2*k ≤ cap^2 ∨ (-s)*B+(-s)^2*k ≤ cap^2 := by
  have width : 4*(s*t) ≤ cap^2 := by
    have h := mul_nonneg (sub_nonneg.mpr span) (show 0 ≤ cap+(s+t) by linarith)
    nlinarith [sq_nonneg (s-t)]
  have maxQ := mul_le_mul_of_nonneg_left hk (mul_nonneg hs.le ht.le)
  have gap : s*t*k ≤ cap^2 := by linarith
  by_contra! bad
  have a := mul_lt_mul_of_pos_left bad.1 hs
  have b := mul_lt_mul_of_pos_left bad.2 ht
  nlinarith only [a,b,mul_le_mul_of_nonneg_left gap (add_nonneg hs.le ht.le)]

/-- The cost penalty in ordered units is at most the square of the lighter endpoint
weight. Either endpoint breaks up the pair and preserves the shore mass. -/
theorem endpoint {G : SimpleGraph V} (w x : V → ℝ) (l r : V → Fin 4) {m : ℝ}
    (feas : feasible w m x) {p q : V} (ne : p ≠ q)
    (hp : p ∈ splitSet w x) (hq : q ∈ splitSet w x) :
    ∃ z, feasible w m z ∧ (splitSet w z).card < (splitSet w x).card ∧
      cost G w l r z ≤ cost G w l r x + (min (w p) (w q))^2 := by
  obtain ⟨t,ht,ft,lt⟩ := forward_endpoint w x feas ne hp hq
  obtain ⟨s,hs,fs,ls⟩ := forward_endpoint w x feas ne.symm hq hp
  have tP := ft.1.2 p
  have sP := fs.1.1 p
  have tQ := ft.1.1 q
  have sQ := fs.1.2 q
  simp [shift,movement,ne,ne.symm] at tP sP tQ sQ
  have width : s+t ≤ min (w p) (w q) := le_min (by linarith only [tP,sP]) (by linarith only [tQ,sQ])
  obtain ⟨slope,curve⟩ := quadratic G w x (movement p q) l r
  have flip : shift x (movement q p) s = shift x (movement p q) (-s) := by
    funext i
    simp only [shift,movement]
    ring
  rcases chord s t slope _ _ hs ht (PrismGrid.curvature_le G l r p q) width with h|h
  · refine ⟨_,ft,lt,?_⟩
    rw [curve]
    linarith only [h]
  · refine ⟨_,fs,ls,?_⟩
    rw [flip,curve]
    linarith only [h]

/-- At any fixed shore mass, insisting on at most one split costs at most one
squared maximum vertex weight in ordered units. -/
theorem one_split {G : SimpleGraph V} (tf : G.CliqueFree 3) (w x : V → ℝ) (l r : V → Fin 4)
    {m cap : ℝ} (feas : feasible w m x) (upper : ∀ i, w i ≤ cap) :
    ∃ z, feasible w m z ∧ (splitSet w z).card ≤ 1 ∧
      cost G w l r z ≤ cost G w l r x + cap^2 := by
  obtain ⟨a,fa,best,_,two⟩ := exists_min_two G tf w l r x feas
  have base := best x feas
  by_cases one : (splitSet w a).card ≤ 1
  · exact ⟨a,fa,one,by linarith [sq_nonneg cap]⟩
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (lt_of_not_ge one)
  obtain ⟨z,fz,less,bound⟩ := endpoint (G := G) w a l r fa ne hp hq
  have lo : 0 ≤ min (w p) (w q) :=
    le_min ((fa.1.1 p).trans (fa.1.2 p)) ((fa.1.1 q).trans (fa.1.2 q))
  have hi := (min_le_left (w p) (w q)).trans (upper p)
  exact ⟨z,fz,by omega, by linarith [sq_le_sq' (by linarith : -cap ≤ min (w p) (w q)) hi]⟩

#print axioms endpoint
#print axioms one_split
end Erdos23.PrismGap
