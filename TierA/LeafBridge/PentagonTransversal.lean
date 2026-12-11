import EdgePivot
import ApproxRamsey
import CyclePeakMass

/-! A second-neighborhood cut bounds the loss after hitting all pentagons. -/
open Finset
open scoped Classical
namespace Erdos23.PentagonTransversal
open WeightedExtremum IndependentFace WeightedNeighborhood
variable {V : Type} [Fintype V]

def two (G : SimpleGraph V) (r v : V) : Prop := ∃ u, G.Adj r u ∧ G.Adj u v

noncomputable def conflict (G : SimpleGraph V) (w : V → ℝ) (r : V) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ two G r i ∧ two G r j then w i * w j else 0

/-- Each internal edge of the two-step neighborhood has a pentagon through the root. -/
abbrev NoPentagon (G : SimpleGraph V) : Prop :=
  ∀ r a i j c, G.Adj r a → G.Adj a i → G.Adj i j → G.Adj j c → G.Adj c r → False

theorem rooted_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (r : V) :
    2*value G w ≤ form G (fun i ↦ decide (G.Adj r i)) w w + conflict G w r := by
  let p (i : V) : ℝ := if G.Adj r i then 1 else if two G r i then 0 else 1/2
  let x (i : V) := p i * w i
  let y (i : V) := (1-p i) * w i
  have box (i : V) : 0 ≤ p i ∧ p i ≤ 1 := by
    by_cases a : G.Adj r i <;> by_cases b : two G r i <;> norm_num [p,a,b]
  have h := EdgePivot.fractional_cut G x y (fun i ↦ mul_nonneg (box i).1 (nn i))
    (fun i ↦ mul_nonneg (sub_nonneg.mpr (box i).2) (nn i))
  have total : (fun i ↦ x i+y i) = w := by funext i; dsimp [x,y]; ring
  rw [total] at h
  have cell (i j : V) : 2*(x i*(adj G i j*x j)+y i*(adj G i j*y j)) ≤
      kernel G (fun k ↦ decide (G.Adj r k)) i j*w i*w j +
      (if G.Adj i j ∧ two G r i ∧ two G r j then w i*w j else 0) := by
    by_cases e : G.Adj i j
    · have forbid : G.Adj r i → ¬G.Adj r j := fun a b ↦ OMA.R_Erdos23_erdos_23_R2.tri tf a b e
      have pi : G.Adj r i → two G r j := fun a ↦ ⟨i,a,e⟩
      have pj : G.Adj r j → two G r i := fun a ↦ ⟨j,a,e.symm⟩
      have nonneg := mul_nonneg (nn i) (nn j)
      by_cases a : G.Adj r i <;> by_cases b : G.Adj r j <;>
        by_cases c : two G r i <;> by_cases d : two G r j <;>
        first | exact (forbid a b).elim | exact (c (pj b)).elim | exact (d (pi a)).elim |
          norm_num [x,y,p,adj,kernel,a,b,c,d,e] <;> nlinarith
    · simp [adj,kernel,e]
  have sum := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ cell i j))
  simp only [mul_add,sum_add_distrib,← mul_sum] at sum
  change 2*density G x + 2*density G y ≤ form G _ w w + conflict G w r at sum
  linarith

/-- The probability of a two-step conflict appears explicitly in the bound. -/
theorem moment (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) :
    2*value G w ≤ density G w - 2*∑ i, w i*(deg G w i)^2 + ∑ r, w r*conflict G w r := by
  have root (r : V) := rooted_bound G tf w hw.1 r
  simp_rw [WeightedNeighborhood.rooted G tf w] at root
  have h := sum_le_sum (s := univ) (fun r _ ↦ mul_le_mul_of_nonneg_left (root r) (hw.1 r))
  have m : (∑ r, w r*(∑ i, adj G r i*w i*deg G w i)) = ∑ i, w i*(deg G w i)^2 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    calc
      _ = (∑ r, adj G i r*w r)*(w i*deg G w i) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro r _
        have sym : adj G r i = adj G i r := by simp [adj,G.adj_comm r i]
        rw [sym]
        ring
      _ = _ := by change deg G w i * _ = _; ring
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hw.2,one_mul] at h
  have t : (∑ r, w r*(2*∑ i, adj G r i*w i*deg G w i)) =
      2*(∑ r, w r*(∑ i, adj G r i*w i*deg G w i)) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rwa [t,m] at h

theorem density_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) :
    value G w ≤ density G w/2 - (density G w)^2 + (∑ r, w r*conflict G w r)/2 := by
  let d := density G w
  have spread := sum_nonneg (s := (univ : Finset V))
    (fun i _ ↦ mul_nonneg (hw.1 i) (sq_nonneg (deg G w i-d)))
  have e : (∑ i, w i*(deg G w i-d)^2) =
      (∑ i, w i*(deg G w i)^2) - (∑ i, w i*deg G w i)*(2*d) + (∑ i, w i)*d^2 := by
    simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [e,hw.2] at spread
  change 0 ≤ (∑ i, w i*(deg G w i)^2) - d*(2*d) + 1*d^2 at spread
  have h := moment G tf w hw
  change 2*value G w ≤ d - _ + _ at h
  change value G w ≤ d/2 - d^2 + _
  have v : d^2 ≤ ∑ i, w i*(deg G w i)^2 := by nlinarith only [spread]
  linarith only [h,v]

theorem conflict_needed (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (bad : 2/25 < value G w) :
    7/200 < ∑ r, w r*conflict G w r := by
  nlinarith only [bad,density_bound G tf w hw,sq_nonneg (density G w-1/4)]

theorem pentagon_free (G : SimpleGraph V) (tf : G.CliqueFree 3) (free : NoPentagon G)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) :
    value G w ≤ density G w/2 - (density G w)^2 := by
  have zero (r : V) : conflict G w r = 0 := by
    unfold conflict
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    have off : ¬(G.Adj i j ∧ two G r i ∧ two G r j) := by
      rintro ⟨e,⟨a,ra,ai⟩,⟨c,rc,cj⟩⟩
      exact free r a i j c ra ai e cj.symm rc.symm
    simp [off]
  simpa [zero] using density_bound G tf w hw

theorem transversal {G J : SimpleGraph V} (sub : J ≤ G) (tf : J.CliqueFree 3) (free : NoPentagon J)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) (bad : 2/25 < value G w) :
    7/400 < ApproxRamsey.omitted G J w := by
  have h := ApproxRamsey.subgraph_loss sub w hw.1
  have j := pentagon_free J tf free w hw
  nlinarith only [bad,h,j,sq_nonneg (density J w-1/4)]

/-- Uniform mass on a pentagon witnesses the lower branch of the gap. -/
theorem pentagon_weight {G : SimpleGraph V} (existsFive : ¬NoPentagon G) :
    ∃ z ∈ stdSimplex ℝ V, 2/25 ≤ value G z := by
  classical
  unfold NoPentagon at existsFive
  push Not at existsFive
  obtain ⟨r,a,i,j,c,ra,ai,ij,jc,cr,_⟩ := existsFive
  let f : Fin 5 → V := ![r,a,i,j,c]
  have step (k : Fin 5) : G.Adj (f k) (f (k+1)) := by
    fin_cases k <;> first | exact ra | exact ai | exact ij | exact jc | exact cr
  have cyclic : ∀ i j : Fin 5, CyclePeakMass.C5.Adj i j → i+1=j ∨ j+1=i := by decide +kernel
  have hom (k l : Fin 5) (e : CyclePeakMass.C5.Adj k l) : G.Adj (f k) (f l) := by
    rcases cyclic k l e with eq|eq
    · exact eq ▸ step k
    · exact eq ▸ (step l).symm
  let u : Fin 5 → ℝ := fun _ ↦ 1/5
  have nn (i : Fin 5) : 0 ≤ u i := by norm_num [u]
  have noLoss : HomDefect.defect CyclePeakMass.C5 G f u = 0 := by
    unfold HomDefect.defect
    apply sum_eq_zero
    intro k _
    apply sum_eq_zero
    intro l _
    simp [show ¬(CyclePeakMass.C5.Adj k l ∧ ¬G.Adj (f k) (f l)) from fun h ↦ h.2 (hom k l h.1)]
  refine ⟨HomDefect.load f u,⟨?_,?_⟩,?_⟩
  · intro v
    exact sum_nonneg (fun k _ ↦ by split <;> norm_num [u])
  · simpa [u] using HomDefect.sum_load f u (fun _ ↦ 1)
  · have h := HomDefect.pullback CyclePeakMass.C5 G f u nn
    rw [noLoss,add_zero,CyclePeakMass.pentagon_value u nn] at h
    norm_num [u] at h
    exact h

/-- Global weighted maximum values cannot lie strictly between 1/16 and 2/25. -/
theorem peak_gap {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) : b ≤ 1/16 ∨ 2/25 ≤ b := by
  by_cases free : NoPentagon G
  · left
    have upper := pentagon_free G tf free w peak.1.1
    rw [peak.2.1] at upper
    nlinarith only [upper,sq_nonneg (density G w-1/4)]
  · right
    obtain ⟨z,hz,h⟩ := pentagon_weight free
    exact h.trans (peak.2.2 z hz)

#print axioms peak_gap
#print axioms moment
#print axioms conflict_needed
#print axioms pentagon_free
#print axioms transversal
end Erdos23.PentagonTransversal
