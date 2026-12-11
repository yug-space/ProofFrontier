import IntegralBlowup
import WeightApproximation
import DensityTransfer

/-! The finite unweighted conjecture and its real-weight version are equivalent. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.WeightedTransfer
open IndependentFace WeightedExtremum WeightedNeighborhood WeightApproximation IntegralBlowup LeafBridge
variable {V : Type} [Fintype V]

def Bounded (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  25*value G w ≤ 2*(∑ i, w i)^2

def InBand (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  2486*(∑ i, w i)^2 ≤ 10000*density G w ∧
  10000*density G w ≤ 3197*(∑ i, w i)^2

private theorem bounded_closed (G : SimpleGraph V) : IsClosed {w | Bounded G w} := by
  apply isClosed_le <;> fun_prop

private theorem band_closed (G : SimpleGraph V) : IsClosed {w | InBand G w} := by
  have l : IsClosed {w : V → ℝ | 2486*(∑ i, w i)^2 ≤ 10000*density G w} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have r : IsClosed {w : V → ℝ | 10000*density G w ≤ 3197*(∑ i, w i)^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact l.inter r

private theorem bounded_scale (G : SimpleGraph V) (w : V → ℝ) (s : ℝ) (h : Bounded G w) :
    Bounded G (fun i ↦ s*w i) := by
  unfold Bounded at *
  rw [value_scale,← mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s)]

private theorem band_scale (G : SimpleGraph V) (w : V → ℝ) (s : ℝ) (h : InBand G w) :
    InBand G (fun i ↦ s*w i) := by
  obtain ⟨lo,hi⟩ := h
  unfold InBand
  rw [density_eq,form_scale,← density_eq,← mul_sum]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg s),
    mul_le_mul_of_nonneg_left hi (sq_nonneg s)]

omit [Fintype V] in
private theorem clone_free (G : SimpleGraph V) (k : V → ℕ) (tf : G.CliqueFree 3) :
    (graph G k).CliqueFree 3 := by
  intro s hs
  obtain ⟨u,v,x,uv,ux,vx,_⟩ := is3Clique_iff.mp hs
  exact OMA.R_Erdos23_erdos_23_R2.tri tf (a := u.1) (b := v.1) (c := x.1) uv ux vx

private theorem density_clone (G : SimpleGraph V) (k : V → ℕ) :
    density G (fun i ↦ (k i : ℝ)) = 2*((graph G k).edgeFinset.card : ℝ) := by
  rw [density_eq,← constant_loss,Blowup.twice_edges]
  simp
  congr 1

private theorem bridge (G : SimpleGraph V) (k : V → ℕ) (tf : G.CliqueFree 3) :
    let m := fun i ↦ 5*k i
    let x := fun i ↦ (5:ℝ)*(k i:ℝ)
    let n := ∑ i, k i
    Fintype.card (Clone m) = 5*n ∧ (graph G m).CliqueFree 3 ∧
    (Blowup.minimum (graph G m) ≤ 2*n^2 → Bounded G x) ∧
    (Band n (graph G m).edgeFinset.card → InBand G x) := by
  intro m x n
  have order : Fintype.card (Clone m) = 5*n := by simp [Clone,m,n,mul_sum]
  have castm : (fun i ↦ (m i : ℝ)) = x := by ext i; simp [x,m]
  have mass : ∑ i, x i = 5*(n:ℝ) := by simp [x,n,mul_sum]
  refine ⟨order,clone_free G m tf,?_,?_⟩
  · intro small
    have le : (Blowup.minimum (graph G m) : ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast small
    rw [IntegralBlowup.minimum,castm] at le
    unfold Bounded
    rw [mass]
    nlinarith only [le]
  · rintro ⟨lo,hi⟩
    have low : 1243*(n:ℝ)^2 < 400*((graph G m).edgeFinset.card:ℝ) := by exact_mod_cast lo
    have high : 800*((graph G m).edgeFinset.card:ℝ) < 3197*(n:ℝ)^2 := by exact_mod_cast hi
    have den := density_clone G m
    rw [castm] at den
    unfold InBand
    rw [mass,den]
    constructor <;> nlinarith

/-- A strict weighted violation entails an ordinary finite counterexample. -/
theorem of_general (general : Erdos23.Statements.general) (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : Bounded G w := by
  apply of_integral {z | Bounded G z} (bounded_closed G)
    (fun x hx s _ ↦ bounded_scale G x s hx) _ w nn
  intro k
  obtain ⟨order,free,toBound,_⟩ := bridge G k tf
  obtain ⟨H,_,bip,deleted⟩ := general _ _ order _ free
  exact toBound (of_subgraph _ H bip _ deleted)

theorem general_iff_weighted : Erdos23.Statements.general ↔
    ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.CliqueFree 3 →
      ∀ w : U → ℝ, (∀ i, 0 ≤ w i) → Bounded G w := by
  refine ⟨fun h _ _ G ↦ of_general h G, ?_⟩
  intro all n U inst hc G tf
  suffices good : Good G n by
    obtain ⟨S,hs⟩ := good
    obtain ⟨H,sub,bip,deleted⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G S
    exact ⟨H,sub,bip,deleted.trans_le hs⟩
  by_cases zero : n = 0
  · subst n
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by simpa using hc)
    have empty : G = ⊥ := by ext v; exact isEmptyElim v
    exact ⟨∅,by simp [empty]⟩
  by_contra bad
  obtain ⟨b,w,above,peak⟩ := WeightedExtremum.from_bad G n (Nat.pos_of_ne_zero zero) hc bad
  have h := all U G tf w peak.1.1.1
  unfold Bounded at h
  rw [peak.2.1,peak.1.1.2] at h
  linarith

/-- The published finite, unweighted density tails constrain any real-weighted violation. -/
theorem closed_band (paper : PublishedTails) (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) : Bounded G w ∨ InBand G w := by
  apply of_integral ({z | Bounded G z} ∪ {z | InBand G z}) ((bounded_closed G).union (band_closed G))
    (fun z hz s _ ↦ hz.elim (fun a ↦ Or.inl (bounded_scale G z s a))
      (fun b ↦ Or.inr (band_scale G z s b))) _ w nn
  intro k
  obtain ⟨order,free,toBound,toBand⟩ := bridge G k tf
  by_cases band : Band (∑ i, k i) (graph G (fun i ↦ 5*k i)).edgeFinset.card
  · exact Or.inr (toBand band)
  · obtain ⟨c,small⟩ := (good_iff _ _).mp (tails_of_published paper _ _ _ order free band)
    exact Or.inl (toBound ((Blowup.minimum_le _ c).trans small))

#print axioms general_iff_weighted
#print axioms closed_band
end Erdos23.WeightedTransfer
