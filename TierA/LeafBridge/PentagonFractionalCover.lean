import PentagonPackingDensity
import RoundWitness

/-! Fractional vertex covers of pentagons at a real-weighted violation.
The floor rounding is performed at a scale chosen using the actual violation gap. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PentagonFractionalCover
open WeightedExtremum PentagonPackingDensity IntegralBlowup
variable {V : Type} [Fintype V]

def Covers {U : Type} (G : SimpleGraph U) (c : U → ℝ) : Prop :=
  ∀ p : Fin 5 → U, (∀ i, G.Adj (p i) (p (i+1))) → 1 ≤ ∑ i, c (p i)

/-- Enumerate the embedded cycles from the inductive packing and certify capacity
by testing against arbitrary nonnegative vertex prices. -/
theorem extract {G : SimpleGraph V} {k r : ℕ} (pack : Packing V G k r) :
    ∃ p : Fin k → Fin 5 → V, (∀ t i, G.Adj (p t i) (p t (i+1))) ∧
      ∀ c : V → ℝ, (∀ i, 0 ≤ c i) → (∑ t, ∑ i, c (p t i)) ≤ ∑ i, c i := by
  induction pack with
  | stop =>
    exact ⟨Fin.elim0,fun t ↦ Fin.elim0 t,fun c nn ↦ by simpa using sum_nonneg (s := univ) (fun i _ ↦ nn i)⟩
  | @step U inst K S p cyc k r rest ih =>
    obtain ⟨q,cycles,pay⟩ := ih
    let f : Fin (k+1) → Fin 5 → U := Fin.cases (fun i ↦ (p i).val) (fun t i ↦ (q t i).val)
    refine ⟨f,Fin.cases cyc (fun t ↦ cycles t),?_⟩
    intro c nn
    rw [Fin.sum_univ_succ]
    simp only [f,Fin.cases_zero,Fin.cases_succ]
    rw [p.sum_comp (fun v ↦ c v.val),Finset.sum_coe_sort]
    have outside := pay (fun x ↦ c x.val) (fun x ↦ nn x.val)
    rw [Finset.sum_coe_sort] at outside
    linarith only [outside,S.sum_add_sum_compl c]

theorem price {G : SimpleGraph V} {k r : ℕ} (pack : Packing V G k r) (c : V → ℝ)
    (nn : ∀ i, 0 ≤ c i) (cover : Covers G c) : (k:ℝ) ≤ ∑ i, c i := by
  obtain ⟨p,cycles,pay⟩ := extract pack
  have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun t _ ↦ cover (p t) (cycles t))
  simpa using h.trans (pay c nn)

/-- A small amount of slack against 1/49 covers loss of mass at finite rounding. -/
theorem bounded (G : SimpleGraph V) (tf : G.CliqueFree 3) {k r : ℕ} (h : Packing V G k r)
    (few : 195*k ≤ 4*Fintype.card V) : WeightedTransfer.Bounded G (fun _ ↦ 1) := by
  have n := h.order
  have gap : (175:ℝ)*k ≤ 4*r := by exact_mod_cast (show 175*k ≤ 4*r by omega)
  have k0 : 0≤(k:ℝ) := by positivity
  have z := sub_nonneg.mpr gap
  have cross := mul_nonneg k0 z
  have square := sq_nonneg (4*(r:ℝ)-175*k)
  have up := loss_bound_transport G tf h
  simp only [WeightedTransfer.Bounded,sum_const,card_univ,nsmul_eq_mul,mul_one,n]
  push_cast
  nlinarith only [up,square,cross,sq_nonneg (k:ℝ),k0]

/-- At the weights of a strict violation, the original graph admits a fractional
pentagon packing of mass greater than 1/49. Each listed pentagon has mass 1/(5M).
Testing against a single-vertex price gives the usual vertex capacity inequality. -/
theorem packing (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V)
    (bad : 2/25 < value G w) :
    ∃ (M k : ℕ) (p : Fin k → Fin 5 → V), 0 < M ∧ 5*M < 49*k ∧
      (∀ t i, G.Adj (p t i) (p t (i+1))) ∧ ∀ c : V → ℝ, (∀ i, 0 ≤ c i) →
        (∑ t, ∑ i, c (p t i)) ≤ (5*(M:ℝ))*∑ i, w i*c i := by
  let a : ℝ := Fintype.card V
  let gap := value G w-2/25
  have pos : 0 < gap := sub_pos.mpr bad
  obtain ⟨M,big⟩ := exists_nat_gt (max (196*a) (2*a/gap))
  have room : 196*a < (M:ℝ) := lt_of_le_of_lt (le_max_left _ _) big
  have margin : 2*a < (M:ℝ)*gap := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) big)
  have a0 : 0 ≤ a := Nat.cast_nonneg _
  have mpos : 0 < (M:ℝ) := by linarith
  let f (i : V) := ⌊(M:ℝ)*w i⌋₊
  let mult i := 5*f i
  let K := graph G mult
  obtain ⟨_,order,tri,large⟩ := RoundWitness.round_counterexample G tf w hw M
    (by exact_mod_cast mpos) margin
  change Fintype.card (Clone mult) = 5*∑ i, f i at order
  change K.CliqueFree 3 at tri
  change 2*(∑ i, f i)^2 < Blowup.minimum K at large
  obtain ⟨k,r,pack⟩ := exists_packing K tri
  have deficit (i : V) : (M:ℝ)*w i ≤ (f i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have orders := sum_le_sum (s := univ) (fun i _ ↦ deficit i)
  simp only [←mul_sum,hw.2,mul_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at orders
  have clones : (Fintype.card (Clone mult):ℝ) = 5*∑ i, (f i:ℝ) := by exact_mod_cast order
  change 196*(Fintype.card V:ℝ) < M at room
  have crowded : 4*Fintype.card (Clone mult) < 195*k := by
    by_contra! few
    have good := good_of_unit_bound K order (bounded K tri pack few)
    obtain ⟨cut,le⟩ := (LeafBridge.good_iff K _).1 good
    exact (Nat.not_lt_of_ge ((Blowup.minimum_le K cut).trans le)) large
  obtain ⟨q,cycles,pay⟩ := extract pack
  refine ⟨M,k,fun t i ↦ (q t i).1,by exact_mod_cast mpos,?_,cycles,?_⟩
  · have hc : 4*(Fintype.card (Clone mult):ℝ) < 195*k := by exact_mod_cast crowded
    exact_mod_cast (show 5*(M:ℝ) < 49*k by linarith only [orders,clones,room,hc])
  · intro c nn
    have prices := pay (fun x ↦ c x.1) (fun x ↦ nn x.1)
    have sumPrices : (∑ x : Clone mult, c x.1) = ∑ i, (mult i:ℝ)*c i := by
      rw [Fintype.sum_sigma]
      simp
    rw [sumPrices] at prices
    have each (i : V) : (mult i:ℝ)*c i ≤ (5*(M:ℝ))*(w i*c i) := by
      have floor := Nat.floor_le (mul_nonneg mpos.le (hw.1 i))
      change (f i:ℝ) ≤ (M:ℝ)*w i at floor
      dsimp [mult]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right floor (nn i)]
    simpa only [mul_sum] using prices.trans (sum_le_sum (fun i _ ↦ each i))

/-- Every fractional transversal must pay for every fractionally packed cycle. -/
theorem weighted (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V)
    (bad : 2/25 < value G w) (c : V → ℝ) (nn : ∀ i, 0 ≤ c i) (cover : Covers G c) :
    1/49 < ∑ i, w i*c i := by
  obtain ⟨M,k,p,pos,big,cycles,pay⟩ := packing G tf w hw bad
  have paid := (sum_le_sum (s := (univ : Finset (Fin k))) (fun t _ ↦ cover (p t) (cycles t))).trans (pay c nn)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at paid
  have gt : 5*(M:ℝ) < 49*k := by exact_mod_cast big
  by_contra! low
  have h := mul_le_mul_of_nonneg_left low (show 0 ≤ 5*(M:ℝ) by positivity)
  linarith only [paid,gt,h]

#print axioms extract
#print axioms packing
#print axioms price
#print axioms bounded
#print axioms weighted
end Erdos23.PentagonFractionalCover
