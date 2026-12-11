import ThreeColorCuts
import CyclePeakMass
import WeightedTransfer
import RealTwins

/-! Weighted cut stability around a five-cycle partition. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PairSurplusCuts
open WeightedNeighborhood WeightedExtremum IndependentFace WeightedTransfer CyclePeakMass
variable {V : Type} [Fintype V]

private theorem deg_nonneg (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0≤w i) (i : V) :
    0 ≤ deg G w i := by
  unfold deg
  apply sum_nonneg
  intro j _
  by_cases e : G.Adj i j <;> simp [adj,e,nn j]

private theorem common_missing (G K : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) {i j : V} (e : G.Adj i j) :
    (∑ z, if K.Adj i z ∧ K.Adj j z then w z else 0) ≤ deg (K \ G) w i + deg (K \ G) w j := by
  unfold deg
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro z _
  have nt := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf i j z e
  by_cases a : G.Adj i z <;> by_cases b : G.Adj j z <;>
    by_cases u : K.Adj i z <;> by_cases v : K.Adj j z <;> simp_all [adj,sdiff_adj]

/-- Every edge outside the template must be paid for by missing template incidences
at its endpoints. A bound on each vertex's degree outside the template prevents
the same missing incidences from being counted too many times. -/
theorem charge (G K : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (nn : ∀ i, 0≤w i)
    (L q : ℝ) (pos : 0<L) (nq : 0≤q)
    (common : ∀ i j, (G \ K).Adj i j →
      L ≤ ∑ z, if K.Adj i z ∧ K.Adj j z then w z else 0)
    (localCap : ∀ i, q*deg (G \ K) w i ≤ L) :
    q*density (G \ K) w ≤ 2*density (K \ G) w := by
  let J := G \ K
  let M := K \ G
  let d := deg M w
  let b := deg J w
  let e := fun i j ↦ w i*(adj J i j*w j)
  have eps (i j : V) : 0 ≤ e i j := by
    by_cases h : J.Adj i j <;> simp [e,adj,h,mul_nonneg (nn _) (nn _)]
  have sym (i j : V) : e i j=e j i := by
    by_cases h : J.Adj i j
    · simp [e,adj,h,h.symm,mul_comm]
    · simp [e,adj,h,show ¬J.Adj j i from fun rev ↦ h rev.symm]
  have point (i j : V) : L*e i j ≤ e i j*d i + e j i*d j := by
    by_cases h : J.Adj i j
    · have le := (common i j h).trans (common_missing G K tf w nn ((sdiff_adj _ _ _ _).mp h).1)
      change L≤d i+d j at le
      rw [←sym i j]
      nlinarith only [mul_le_mul_of_nonneg_left le (eps i j)]
    · simp [e,adj,h,show ¬J.Adj j i from fun eq ↦ h eq.symm]
  have row (i : V) : (∑ j, e i j)=w i*b i := by simp [e,b,deg,mul_sum]
  have rows : (∑ i, ∑ j, e i j*d i)=∑ i, w i*b i*d i := by simp only [←sum_mul,row]
  have rev : (∑ i, ∑ j, e j i*d j)=∑ i, w i*b i*d i := sum_comm.trans rows
  have ordered := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ point i j))
  simp only [←mul_sum,sum_add_distrib,rows,rev,row] at ordered
  change L*density J w ≤ _ at ordered
  have pay (i : V) : q*(w i*b i*d i) ≤ L*(w i*d i) := by
    have factors := mul_nonneg (nn i) (deg_nonneg M w nn i)
    change 0≤w i*d i at factors
    nlinarith only [mul_le_mul_of_nonneg_right (localCap i) factors]
  have sumPay := sum_le_sum (s := univ) (fun i _ ↦ pay i)
  simp only [←mul_sum] at sumPay
  change q*_ ≤ L*density M w at sumPay
  apply le_of_mul_le_mul_left (a := L) _ pos
  change L*(q*density J w) ≤ L*(2*density M w)
  nlinarith only [mul_le_mul_of_nonneg_left ordered nq,sumPay]

private def cut (k i : Fin 5) := decide (((i.val+5-k.val)%5)%2=0)

private theorem count_ordinary : ∀ i j : Fin 5, C5.Adj i j →
    (∑ k : Fin 5, if cut k i=cut k j then (1 : ℕ) else 0)=1 := by decide +kernel
private theorem count_chord : ∀ i j : Fin 5, ¬C5.Adj i j → i≠j →
    (∑ k : Fin 5, if cut k i=cut k j then (1 : ℕ) else 0)=3 := by decide +kernel

private theorem count_bound (f : V → Fin 5) (G : SimpleGraph V) (w : V → ℝ) (nn : ∀ i, 0≤w i)
    (t : ℕ) (bad : ∀ i j, G.Adj i j → ¬C5.Adj (f i) (f j) →
      (∑ k, if cut k (f i)=cut k (f j) then (1 : ℕ) else 0)≤t) :
    5*value G w ≤ density (G ⊓ C5.comap f) w + t*density (G \ C5.comap f) w := by
  let K := C5.comap f
  have cell (i j : V) :
      (∑ k, kernel G (cut k ∘ f) i j * w i*w j) ≤
      w i*(adj (G ⊓ K) i j*w j) + t*(w i*(adj (G \ K) i j*w j)) := by
    by_cases e : G.Adj i j
    · have collapse : (∑ k, kernel G (cut k ∘ f) i j * w i*w j) =
          ((∑ k, if cut k (f i)=cut k (f j) then (1 : ℕ) else 0) : ℕ)* (w i*w j) := by
        push_cast
        simp only [kernel,e,true_and,Function.comp_apply,←sum_mul]
        ring
      rw [collapse]
      by_cases h : C5.Adj (f i) (f j)
      · simp [K,adj,inf_adj,sdiff_adj,e,h,count_ordinary _ _ h]
      · have le : ((∑ k, if cut k (f i)=cut k (f j) then (1 : ℕ) else 0) : ℝ)≤t :=
          by exact_mod_cast bad i j e h
        simpa [K,adj,inf_adj,sdiff_adj,e,h] using mul_le_mul_of_nonneg_right le (mul_nonneg (nn i) (nn j))
    · simp [kernel,e,adj,inf_adj,sdiff_adj]
  have low := sum_le_sum (s := (univ : Finset (Fin 5))) (fun k _ ↦ value_le G w (cut k ∘ f))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at low
  apply low.trans
  unfold form density deg
  rw [sum_comm (f := fun k i ↦ ∑ j, kernel G (cut k ∘ f) i j*w i*w j)]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum (fun j _ ↦ cell i j)

private theorem partition_density (G K : SimpleGraph V) (w : V → ℝ) :
    density (G ⊓ K) w + density (K \ G) w = density K w := by
  unfold density deg
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases g : G.Adj i j <;> by_cases k : K.Adj i j <;> simp [adj,inf_adj,sdiff_adj,g,k]

private theorem c5_common : ∀ i j : Fin 5, ¬C5.Adj i j → ∃ k, C5.Adj i k ∧ C5.Adj j k := by
  decide +kernel

private theorem pent_common (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (nn : ∀i, 0≤w i)
    (L : ℝ) (lower : ∀ k, L ≤ HomDefect.load f w k) {i j : V} (e : (G \ C5.comap f).Adj i j) :
    L ≤ ∑ z, if (C5.comap f).Adj i z ∧ (C5.comap f).Adj j z then w z else 0 := by
  obtain ⟨k,ik,jk⟩ := c5_common _ _ ((sdiff_adj _ _ _ _).mp e).2
  apply (lower k).trans
  unfold HomDefect.load
  apply sum_le_sum
  intro z _
  by_cases h : f z=k
  · simp [comap_adj,h,ik,jk]
  · rw [if_neg h]
    split <;> simp [nn]

private theorem stable_aux (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (lower : ∀ k, L ≤ HomDefect.load f w k)
    (t : ℕ) (localCap : ∀ i, (2*t)*deg (G \ C5.comap f) w i ≤ L)
    (counts : ∀ i j, G.Adj i j → ¬C5.Adj (f i) (f j) →
      (∑ k, if cut k (f i)=cut k (f j) then (1 : ℕ) else 0)≤t) :
    5*value G w ≤ density (C5.comap f) w := by
  have holes := charge G (C5.comap f) tf w nn L (2*t) pos (by positivity)
    (fun i j e ↦ by
      convert pent_common G f w nn L lower e using 1
      congr 1
      funext z
      by_cases h : (C5.comap f).Adj i z ∧ (C5.comap f).Adj j z <;> simp_all) localCap
  have cuts := count_bound f G w nn t counts
  linarith only [holes,cuts,partition_density G (C5.comap f) w]

private theorem count_five (a b : Fin 5) :
    (∑ k, if cut k a=cut k b then (1 : ℕ) else 0)≤5 := by
  have h := sum_le_sum (s := (univ : Finset (Fin 5))) (fun k _ ↦
    show (if cut k a=cut k b then (1 : ℕ) else 0)≤1 by split <;> omega)
  simpa using h

/-- Five cycle cuts pay for all wrong edges, including edges within a class. -/
theorem stable (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (lower : ∀ k, L ≤ HomDefect.load f w k)
    (localCap : ∀ i, 10*deg (G \ C5.comap f) w i ≤ L) :
    5*value G w ≤ density (C5.comap f) w :=
  stable_aux G tf f w nn L pos lower 5 (by norm_num at *; assumption)
    (fun _ _ _ _ ↦ count_five _ _)

/-- With independent classes the only possible wrong edges are chords, which
are monochromatic in exactly three of the five cuts. -/
theorem stable_chords (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (lower : ∀ k, L ≤ HomDefect.load f w k)
    (proper : ∀ i j, G.Adj i j → f i≠f j) (localCap : ∀ i, 6*deg (G \ C5.comap f) w i ≤ L) :
    5*value G w ≤ density (C5.comap f) w :=
  stable_aux G tf f w nn L pos lower 3 (by norm_num at *; assumption)
    (fun i j e h ↦ (count_chord _ _ h (proper i j e)).le)

private theorem cycle_degree : ∀ k : Fin 5,
    (univ.filter (C5.Adj k)).card=2 := by decide +kernel

private theorem balanced_density (f : V → Fin 5) (w : V → ℝ) (L : ℝ)
    (eq : ∀ k, HomDefect.load f w k=L) : density (C5.comap f) w = 2*L*(∑ i, w i) := by
  have target (k : Fin 5) : (∑ j, HomDefect.load f w j * adj C5 k j) = 2*L := by
    simp only [eq,adj,mul_ite,mul_one,mul_zero]
    rw [←sum_filter]
    simp [cycle_degree]
  have degree (i : V) : deg (C5.comap f) w i = 2*L := by
    have h := (HomDefect.sum_load f w (adj C5 (f i))).symm.trans (target (f i))
    simpa [adj,deg,mul_comm] using h
  simp [density,degree,sum_mul,mul_comm]

private theorem balanced_done (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (L : ℝ)
    (eq : ∀ k, HomDefect.load f w k=L) (good : 5*value G w ≤ density (C5.comap f) w) : Bounded G w := by
  have mass : (∑ i, w i)=5*L := by
    have := HomDefect.sum_load f w (fun _ ↦ (1:ℝ))
    simpa [eq,mul_comm] using this.symm
  rw [balanced_density f w L eq] at good
  unfold Bounded
  nlinarith only [good,congrArg (fun x : ℝ ↦ x*(∑ i, w i)) mass]

/-- An arbitrarily chromatic graph can have errors both inside the five equal-mass
classes and between nonconsecutive classes. The local degree condition gives the
unrestricted conjectured bound. -/
theorem balanced (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (eq : ∀ k, HomDefect.load f w k=L)
    (localCap : ∀ i, 10*deg (G \ C5.comap f) w i ≤ L) : Bounded G w :=
  balanced_done G f w L eq (stable G tf f w nn L pos (fun k ↦ (eq k).ge) localCap)

theorem balanced_chords (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (eq : ∀ k, HomDefect.load f w k=L)
    (proper : ∀ i j, G.Adj i j → f i≠f j) (localCap : ∀ i, 6*deg (G \ C5.comap f) w i ≤ L) :
    Bounded G w := balanced_done G f w L eq
  (stable_chords G tf f w nn L pos (fun k ↦ (eq k).ge) proper localCap)

open PrismCuts ThreeColorCuts

/-- Ordered mass of the edges made monochromatic by the three labels outside both independent sets. -/
noncomputable def remainderLoss (G : SimpleGraph V) (w : V → ℝ) (S T : Finset V)
    (c : V → Fin 3) : ℝ := ∑ i, ∑ j,
  if i ∉ S ∧ i ∉ T ∧ j ∉ S ∧ j ∉ T ∧ G.Adj i j ∧ c i=c j then w i*w j else 0

/-- The two independent sets require no compatibility with the three labels on
the remainder. Each monochromatic remainder edge adds exactly two losses across
the three explicit cuts. -/
theorem with_remainder (G : SimpleGraph V) (w : V → ℝ) (c : V → Fin 3)
    (S T : Finset V)
    (sInd : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) (tInd : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j)
    (sep : ∀ i ∈ S, i ∉ T) :
    3*value G w + 2*∑ i ∈ S, w i*(2*into G w T i-deg G w i) ≤ density G w + 2*remainderLoss G w S T c := by
  classical
  let part := fun i ↦ decide (i ∈ S)
  let label := fun i ↦ if i ∈ S ∨ i ∈ T then (3 : Fin 4) else (c i).castSucc
  let g := fun i j ↦ if i ∈ S then
    w i*(2*(if j ∈ T then adj G i j*w j else 0)-adj G i j*w j) else 0
  have cell (i j : V) :
      (if G.Adj i j ∧ part i ≠ part j then w i*w j else 0) -
      2*(if G.Adj i j ∧ ((part i=part j) ↔ (label i=label j)) then w i*w j else 0) =
      g i j + g j i - 2*(if i ∉ S ∧ i ∉ T ∧ j ∉ S ∧ j ∉ T ∧ G.Adj i j ∧ c i=c j
        then w i*w j else 0) := by
    have lt (v : V) : (c v).castSucc ≠ (3 : Fin 4) := by
      intro eq
      have h := congrArg Fin.val eq
      change (c v).val = 3 at h
      omega
    by_cases e : G.Adj i j
    · by_cases si : i ∈ S <;> by_cases sj : j ∈ S <;>
        by_cases ti : i ∈ T <;> by_cases tj : j ∈ T <;>
        first | exact False.elim (sInd _ si _ sj e) | exact False.elim (tInd _ ti _ tj e)
              | exact False.elim (sep _ si ti) | exact False.elim (sep _ sj tj)
              | by_cases diff : c i=c j <;>
                simp [part,label,g,adj,e,e.symm,si,sj,ti,tj,diff,lt,Ne.symm (lt _)] <;>
                first | solve | ring | simp | (ring_nf; simp)
    · have rev : ¬G.Adj j i := fun h ↦ e h.symm
      simp [part,label,g,adj,e,rev]
  have row (i : V) : (∑ j, g i j) =
      if i ∈ S then w i*(2*into G w T i-deg G w i) else 0 := by
    by_cases h : i ∈ S
    · simp only [g,h,if_true,mul_sub,mul_sum,into,deg,sum_sub_distrib,mul_ite,mul_zero]
      rw [sum_ite_mem]
      simp
    · simp [g,h]
  have rows : (∑ i, ∑ j, g i j)=∑ i ∈ S, w i*(2*into G w T i-deg G w i) := by
    simp only [row,sum_ite_mem,univ_inter]
  have rev : (∑ i, ∑ j, g j i)=∑ i ∈ S, w i*(2*into G w T i-deg G w i) := sum_comm.trans rows
  have tally := congrArg (fun (f : V → V → ℝ) ↦ ∑ i, ∑ j, f i j)
    (funext (fun i ↦ funext (cell i)))
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,rows,rev] at tally
  change crossMass G w part - 2*errorMass G w part label = _ at tally
  unfold remainderLoss
  linarith only [tally,four_labels G w part label]


theorem proper_remainder (G : SimpleGraph V) (w : V → ℝ) (c : V → Fin 3) (S T : Finset V)
    (sInd : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) (tInd : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j)
    (sep : ∀ i ∈ S, i ∉ T)
    (proper : ∀ i ∉ S, i ∉ T → ∀ j ∉ S, j ∉ T → G.Adj i j → c i≠c j) :
    3*value G w + 2*∑ i ∈ S, w i*(2*into G w T i-deg G w i) ≤ density G w := by
  have zero : remainderLoss G w S T c=0 := by
    unfold remainderLoss
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split
    · rename_i h
      exact (proper i h.1 h.2.1 j h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).elim
    · rfl
  simpa [zero] using with_remainder G w c S T sInd tInd sep

#print axioms with_remainder
#print axioms proper_remainder

#print axioms balanced
#print axioms balanced_chords

#print axioms charge
section Harmonic

private noncomputable def reciprocal (a : Fin 5 → ℝ) (k : Fin 5) : ℝ :=
  (a k * a (k-1))⁻¹

/-- Probability of the cut losing the edge between classes k and k-1. -/
noncomputable def probability (a : Fin 5 → ℝ) (k : Fin 5) : ℝ :=
  reciprocal a k / ∑ j, reciprocal a j

private theorem reciprocal_pos (a : Fin 5 → ℝ) (pos : ∀ k, 0<a k) (k) : 0<reciprocal a k :=
  inv_pos.mpr (mul_pos (pos k) (pos _))

private theorem prob_pos (a : Fin 5 → ℝ) (pos : ∀ k, 0<a k) (k) : 0<probability a k :=
  div_pos (reciprocal_pos a pos k) (sum_pos (fun j _ ↦ reciprocal_pos a pos j) univ_nonempty)

private theorem prob_sum (a : Fin 5 → ℝ) (pos : ∀ k, 0<a k) : ∑ k, probability a k = 1 := by
  simp only [probability,←sum_div]
  exact div_self (ne_of_gt (sum_pos (fun j _ ↦ reciprocal_pos a pos j) univ_nonempty))

private theorem am_three {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (one : x*y*z=1) :
    3 ≤ x+y+z := by
  have s : 0≤x+y+z := by positivity
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) s
  nlinarith only [one,mul_nonneg s (sq_nonneg (x-y)),mul_nonneg s (sq_nonneg (y-z)),
    mul_nonneg s (sq_nonneg (z-x)),mul_nonneg hx (sq_nonneg (y-z)),
    mul_nonneg hy (sq_nonneg (z-x)),mul_nonneg hz (sq_nonneg (x-y))]

/-- The harmonic mean of the five consecutive edge products is bounded by
the square of the mean class weight. -/
theorem harmonic_mean (a : Fin 5 → ℝ) (pos : ∀ k, 0<a k) :
    125 ≤ (∑ k, reciprocal a k)*(∑ k, a k)^2 := by
  let m := (∑ k, a k)/5
  have mp : 0<m := div_pos (sum_pos (fun k _ ↦ pos k) univ_nonempty) (by norm_num)
  have one (k : Fin 5) : (a k/m)*(a (k-1)/m)*(m^2*reciprocal a k)=1 := by
    unfold reciprocal
    field_simp [ne_of_gt mp,ne_of_gt (pos k),ne_of_gt (pos (k-1))]
  have point (k : Fin 5) := am_three (div_nonneg (pos k).le mp.le) (div_nonneg (pos _).le mp.le)
    (mul_nonneg (sq_nonneg m) (reciprocal_pos a pos k).le) (one k)
  have shift : (∑ k, a (k-1))=∑ k, a k := (Equiv.subRight (1:Fin 5)).sum_comp a
  have combined := sum_le_sum (s := univ) (fun k _ ↦ point k)
  simp only [sum_add_distrib,←sum_div,←mul_sum,shift,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at combined
  have eq : (∑ k, a k)/m=5 := (div_eq_iff (ne_of_gt mp)).2 (by dsimp [m]; ring)
  rw [eq] at combined
  dsimp only [m] at combined
  nlinarith only [combined]

private theorem positions : ∀ k i j : Fin 5, (C5.Adj i j ∧ cut k i=cut k j) ↔
    (i=k ∧ j=k-1) ∨ (i=k-1 ∧ j=k) := by decide +kernel

private theorem full_cut (a : Fin 5 → ℝ) (k : Fin 5) :
    form C5 (cut k) a a = 2*(a k*a (k-1)) := by
  have apart : k ≠ k-1 := by omega
  have cell (i j : Fin 5) : kernel C5 (cut k) i j*a i*a j =
      (if i=k ∧ j=k-1 then a k*a (k-1) else 0) +
      (if i=k-1 ∧ j=k then a (k-1)*a k else 0) := by
    unfold kernel
    simp only [positions]
    by_cases h : i=k <;> by_cases h' : i=k-1 <;>
      by_cases t : j=k <;> by_cases t' : j=k-1 <;> simp_all
  unfold form
  simp only [cell,sum_add_distrib]
  simp only [ite_and,sum_ite_irrel,sum_ite_eq',sum_const_zero,mem_univ,if_true]
  ring

private noncomputable def mono (μ : Fin 5 → ℝ) (a b : Fin 5) : ℝ :=
  ∑ k, if cut k a=cut k b then μ k else 0

private theorem good_mono (μ : Fin 5 → ℝ) (nn : ∀ k, 0≤μ k) (s : ℝ) (lower : ∀ k, s≤μ k)
    (a b : Fin 5) (e : C5.Adj a b) : s≤mono μ a b := by
  have ex : ∀ a b : Fin 5, C5.Adj a b → ∃ k, cut k a=cut k b := by decide +kernel
  obtain ⟨k,hit⟩ := ex a b e
  apply (lower k).trans
  have le := single_le_sum (s := univ) (f := fun i ↦ if cut i a=cut i b then μ i else 0)
    (fun i _ ↦ by split <;> simp [nn]) (mem_univ k)
  simpa [hit,mono] using le

private theorem total_mono (μ : Fin 5 → ℝ) (nn : ∀ k, 0≤μ k) (total : ∑ k, μ k=1)
    (a b : Fin 5) : mono μ a b≤1 := by
  rw [←total]
  exact sum_le_sum (fun k _ ↦ by split <;> simp [nn])

private theorem chord_mono (μ : Fin 5 → ℝ) (s : ℝ) (lower : ∀ k, s≤μ k)
    (total : ∑ k, μ k=1) (a b : Fin 5) (e : ¬C5.Adj a b) (ne : a≠b) :
    mono μ a b≤1-2*s := by
  have card : ∀ a b : Fin 5, ¬C5.Adj a b → a≠b →
      (univ.filter (fun k ↦ cut k a≠cut k b)).card=2 := by decide +kernel
  have lo := sum_le_sum (s := univ.filter (fun k ↦ cut k a≠cut k b)) (fun k _ ↦ lower k)
  simp only [sum_const,card a b e ne,nsmul_eq_mul,Nat.cast_ofNat] at lo
  have split := sum_filter_add_sum_filter_not (s := univ) (p := fun k ↦ cut k a=cut k b) μ
  rw [sum_filter] at split
  change mono μ a b + _ = _ at split
  linarith only [lo,split,total]

private theorem mix_form (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (μ : Fin 5 → ℝ) :
    (∑ k, μ k*form G (cut k ∘ f) w w) =
      ∑ i, ∑ j, (if G.Adj i j then mono μ (f i) (f j) else 0)*w i*w j := by
  unfold form
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · simp only [kernel,e,true_and,Function.comp_apply,if_true,mono,sum_mul]
    apply sum_congr rfl
    intro k _
    split <;> simp_all [mul_assoc]
  · simp [kernel,e]

private theorem mix_compare (G K : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (nn : ∀ i, 0≤w i)
    (μ : Fin 5 → ℝ) (μnn : ∀ k, 0≤μ k) (total : ∑ k, μ k=1) (s t : ℝ)
    (good : ∀ i j, (K \ G).Adj i j → s≤mono μ (f i) (f j))
    (wrong : ∀ i j, (G \ K).Adj i j → mono μ (f i) (f j)≤t) :
    value G w + s*density (K \ G) w ≤ (∑ k, μ k * form K (cut k ∘ f) w w) + t*density (G \ K) w := by
  have lo := sum_le_sum (s := univ) (fun k _ ↦ mul_le_mul_of_nonneg_left (value_le G w (cut k ∘ f)) (μnn k))
  rw [←sum_mul,total,one_mul] at lo
  apply (add_le_add lo (le_refl _)).trans
  rw [mix_form,mix_form]
  unfold density deg
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have prod := mul_nonneg (nn i) (nn j)
  by_cases g : G.Adj i j <;> by_cases h : K.Adj i j
  · simp [adj,sdiff_adj,h,g]
  · have e := wrong i j ((sdiff_adj _ _ _ _).2 ⟨g,h⟩)
    simpa [adj,sdiff_adj,h,g,mul_assoc] using mul_le_mul_of_nonneg_right e prod
  · have e := good i j ((sdiff_adj _ _ _ _).2 ⟨h,g⟩)
    simpa [adj,sdiff_adj,h,g,mul_assoc] using mul_le_mul_of_nonneg_right e prod
  · simp [adj,sdiff_adj,h,g]

private theorem finish_harmonic (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ)
    (ap : ∀ k, 0<HomDefect.load f w k)
    (estimate : value G w ≤ ∑ k, probability (HomDefect.load f w) k*form (C5.comap f) (cut k ∘ f) w w) :
    Bounded G w := by
  let a := HomDefect.load f w
  let μ := probability a
  let R := ∑ k, reciprocal a k
  have rp : 0<R := sum_pos (fun k _ ↦ reciprocal_pos a ap k) univ_nonempty
  change value G w ≤ ∑ k, μ k*form (C5.comap f) (cut k ∘ f) w w at estimate
  have entry (k) : μ k*form (C5.comap f) (cut k ∘ f) w w = 2/R := by
    rw [RealTwins.form_comap,full_cut]
    change ((a k*a (k-1))⁻¹/R)*(2*(a k*a (k-1))) = 2/R
    have nz : a k*a (k-1) ≠ 0 := mul_ne_zero (ne_of_gt (ap k)) (ne_of_gt (ap (k-1)))
    field_simp [nz]
    exact div_self nz
  simp only [entry,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at estimate
  have sharp := harmonic_mean a ap
  have tw : (∑ k, a k)=(∑ i, w i) := by simpa [a] using HomDefect.sum_load f w (fun _ ↦ (1:ℝ))
  rw [tw] at sharp
  change 125 ≤ R*(∑ i, w i)^2 at sharp
  unfold Bounded
  rw [show (5:ℝ)*(2/R)=10/R by ring] at estimate
  have low : value G w ≤ 10/R := by linarith only [estimate]
  have mult := (le_div_iff₀ rp).1 low
  apply le_of_mul_le_mul_right (a := R) _ rp
  nlinarith only [mult,sharp]

private theorem harmonic_aux (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) (L s t : ℝ) (lpos : 0<L) (spos : 0<s) (tnn : 0≤t)
    (lo : ∀ k, L≤HomDefect.load f w k)
    (floorP : ∀ k, s≤probability (HomDefect.load f w) k)
    (localCap : ∀ i, 2*t*deg (G \ C5.comap f) w i ≤ s*L)
    (cost : ∀ i j, (G \ C5.comap f).Adj i j → mono (probability (HomDefect.load f w)) (f i) (f j)≤t) :
    Bounded G w := by
  let a := HomDefect.load f w
  have ap (k) : 0<a k := lpos.trans_le (lo k)
  let μ := probability a
  let R := ∑ k, reciprocal a k
  have rp : 0<R := sum_pos (fun k _ ↦ reciprocal_pos a ap k) univ_nonempty
  have pos (k) : 0≤μ k := (prob_pos a ap k).le
  have common i j (e : (G \ C5.comap f).Adj i j) :
      L ≤ ∑ z, @ite ℝ ((C5.comap f).Adj i z ∧ (C5.comap f).Adj j z)
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) (w z) 0 := by
    convert pent_common G f w nn L lo e using 1
    congr 1
    funext z
    by_cases h : (C5.comap f).Adj i z ∧ (C5.comap f).Adj j z <;> simp_all
  have cap (i) : (2*t/s)*deg (G \ C5.comap f) w i ≤ L := by
    apply le_of_mul_le_mul_right (a := s) _ spos
    calc _ = 2*t*deg (G \ C5.comap f) w i := by field_simp
         _ ≤ _ := (localCap i).trans_eq (mul_comm s L)
  have pay := charge G (C5.comap f) tf w nn L (2*t/s) lpos (by positivity) common cap
  have pay' : t*density (G \ C5.comap f) w ≤ s*density (C5.comap f \ G) w := by
    have up := mul_le_mul_of_nonneg_right pay spos.le
    have cancel : (2*t/s)*density (G \ C5.comap f) w*s = 2*(t*density (G \ C5.comap f) w) := by field_simp
    rw [cancel] at up
    linarith
  have upper := mix_compare G (C5.comap f) f w nn μ pos (prob_sum a ap) s t
    (fun i j e ↦ good_mono μ pos s floorP _ _ ((sdiff_adj _ _ _ _).1 e).1) cost
  apply finish_harmonic G f w ap
  linarith only [upper,pay']

/-- Smallest of the five entries. -/
noncomputable def least (a : Fin 5 → ℝ) : ℝ := univ.inf' univ_nonempty a

private theorem least_le (a : Fin 5 → ℝ) (k : Fin 5) : least a ≤ a k := inf'_le a (mem_univ k)

private theorem least_pos (a : Fin 5 → ℝ) (pos : ∀ k, 0<a k) : 0<least a := by
  obtain ⟨k,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin 5))) univ_nonempty a
  exact (pos k).trans_eq eq.symm

/-- Arbitrary positive class masses. The five cuts are mixed with probabilities
inversely proportional to their intended monochromatic edge masses. -/
theorem harmonic (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (pos : ∀ k, 0<HomDefect.load f w k)
    (cap : ∀ i, 2*deg (G \ C5.comap f) w i ≤
      least (probability (HomDefect.load f w))*least (HomDefect.load f w)) : Bounded G w := by
  let a := HomDefect.load f w
  exact harmonic_aux G tf f w nn (least a) (least (probability a)) 1
    (least_pos a pos) (least_pos _ (prob_pos a pos)) zero_le_one (least_le _) (least_le _)
    (fun i ↦ by simpa only [mul_one] using cap i)
    (fun _ _ _ ↦ total_mono _ (fun k ↦ (prob_pos a pos k).le) (prob_sum a pos) _ _)

/-- For independent classes, every chord crosses at least twice the minimum
cut probability. This improves the admissible wrong-neighbor mass. -/
theorem harmonic_chords (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (pos : ∀ k, 0<HomDefect.load f w k) (proper : ∀ i j, G.Adj i j → f i≠f j)
    (cap : ∀ i, 2*(1-2*least (probability (HomDefect.load f w)))*deg (G \ C5.comap f) w i ≤
      least (probability (HomDefect.load f w))*least (HomDefect.load f w)) : Bounded G w := by
  let a := HomDefect.load f w
  let s := least (probability a)
  have five := sum_le_sum (s := univ) (fun k _ ↦ least_le (probability a) k)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,prob_sum a pos] at five
  change 5*s ≤ 1 at five
  exact harmonic_aux G tf f w nn (least a) s (1-2*s) (least_pos a pos) (least_pos _ (prob_pos a pos))
    (by linarith only [five]) (least_le _) (least_le _) cap
    (fun i j e ↦ chord_mono _ s (least_le _) (prob_sum a pos) _ _ ((sdiff_adj _ _ _ _).1 e).2
      (proper i j ((sdiff_adj _ _ _ _).1 e).1))

private theorem probability_floor (a : Fin 5 → ℝ) (L M : ℝ) (pos : 0<L)
    (lo : ∀ k, L≤a k) (hi : ∀ k, a k≤M) (k : Fin 5) :
    L^2/(5*M^2) ≤ probability a k := by
  have ap (i) := pos.trans_le (lo i)
  have mp := (ap k).trans_le (hi k)
  have small (i) : reciprocal a i ≤ (L^2)⁻¹ := by
    apply (inv_le_inv₀ (mul_pos (ap i) (ap (i-1))) (sq_pos_of_pos pos)).2
    simpa only [sq] using mul_le_mul (lo i) (lo (i-1)) pos.le (ap i).le
  have large : (M^2)⁻¹ ≤ reciprocal a k := by
    apply (inv_le_inv₀ (sq_pos_of_pos mp) (mul_pos (ap k) (ap (k-1)))).2
    simpa only [sq] using mul_le_mul (hi k) (hi (k-1)) (ap _).le mp.le
  have R := sum_le_sum (s := univ) (fun i _ ↦ small i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at R
  apply (le_div_iff₀ (sum_pos (fun i _ ↦ reciprocal_pos a ap i) univ_nonempty)).2
  calc
    _ ≤ L^2/(5*M^2)*(5*(L^2)⁻¹) := mul_le_mul_of_nonneg_left R (by positivity)
    _ = (M^2)⁻¹ := by field_simp
    _ ≤ _ := large

/-- A direct ratio-only condition: if every class has mass in [L,M], a wrong
degree of at most L³/(10M²) at every vertex suffices. -/
theorem harmonic_ratio (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L M : ℝ) (pos : 0<L)
    (lo : ∀ k, L ≤ HomDefect.load f w k) (hi : ∀ k, HomDefect.load f w k ≤ M)
    (cap : ∀ i, 10*M^2*deg (G \ C5.comap f) w i ≤ L^3) : Bounded G w := by
  let a := HomDefect.load f w
  have ap (k) : 0<a k := pos.trans_le (lo k)
  have mp : 0<M := (ap 0).trans_le (hi 0)
  apply harmonic_aux G tf f w nn L (L^2/(5*M^2)) 1 pos (by positivity) zero_le_one lo
    (probability_floor a L M pos lo hi)
  · intro i
    apply le_of_mul_le_mul_right (a := 5*M^2) _ (by positivity)
    have cancel : L^2/(5*M^2)*L*(5*M^2) = L^3 := by field_simp
    rw [cancel]
    nlinarith only [cap i]
  · exact fun _ _ _ ↦ total_mono _ (fun k ↦ (prob_pos a ap k).le) (prob_sum a ap) _ _

#print axioms harmonic_mean
#print axioms harmonic
#print axioms harmonic_chords
#print axioms harmonic_ratio

private noncomputable def price (s : ℝ) (a b : Fin 5) : ℝ := if a=b then 1/2 else 1-2*s

/-- Wrong neighbor mass weighted by the number of common intended classes and
the loss probability of the five-cycle harmonic mixture. -/
noncomputable def pricedDegree (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (s : ℝ) (i : V) : ℝ :=
  ∑ j, adj (G \ C5.comap f) i j * w j * price s (f i) (f j)

private theorem two_common (f : V → Fin 5) (w : V → ℝ) (nn : ∀ i, 0≤w i) (L : ℝ)
    (lo : ∀ k, L≤HomDefect.load f w k) {i j : V} (same : f i=f j) :
    2*L ≤ ∑ z, if (C5.comap f).Adj i z ∧ (C5.comap f).Adj j z then w z else 0 := by
  have two : ∀ k : Fin 5, ∃ a b, a≠b ∧ C5.Adj k a ∧ C5.Adj k b := by decide +kernel
  obtain ⟨a,b,ab,ha,hb⟩ := two (f j)
  apply (show 2*L≤HomDefect.load f w a + HomDefect.load f w b by linarith only [lo a,lo b]).trans
  unfold HomDefect.load
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases za : f z=a <;> by_cases zb : f z=b <;>
    simp_all [comap_adj]
  split <;> simp_all

private theorem mix_missing (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (nn : ∀ i, 0≤w i)
    (μ : Fin 5 → ℝ) (μnn : ∀ k, 0≤μ k) (total : ∑ k, μ k=1) (s : ℝ) (lower : ∀ k, s≤μ k) :
    value G w + s*density (C5.comap f \ G) w ≤
    (∑ k, μ k * form (C5.comap f) (cut k ∘ f) w w) + ∑ k, μ k*form (G \ C5.comap f) (cut k ∘ f) w w := by
  let K := C5.comap f
  have lo := sum_le_sum (s := univ) (fun k _ ↦ mul_le_mul_of_nonneg_left (value_le G w (cut k ∘ f)) (μnn k))
  rw [←sum_mul,total,one_mul] at lo
  apply (add_le_add lo (le_refl _)).trans
  rw [mix_form,mix_form,mix_form]
  unfold density deg
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases g : G.Adj i j <;> by_cases h : C5.Adj (f i) (f j)
  · simp [adj,sdiff_adj,g,h]
  · simp [adj,sdiff_adj,g,h]
  · have e := good_mono μ μnn s lower _ _ h
    simpa [adj,sdiff_adj,g,h,mul_assoc] using mul_le_mul_of_nonneg_right e (mul_nonneg (nn i) (nn j))
  · simp [adj,sdiff_adj,g,h]

private theorem priced_charge (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) (μ : Fin 5 → ℝ) (μnn : ∀ k, 0≤μ k) (total : ∑ k, μ k=1)
    (s L : ℝ) (lp : 0<L) (_sp : 0<s) (lower : ∀ k, s≤μ k) (mass : ∀ k, L≤HomDefect.load f w k)
    (cap : ∀ i, 0<w i → 2*pricedDegree G f w s i ≤ s*L) :
    (∑ k, μ k*form (G \ C5.comap f) (cut k ∘ f) w w) ≤ s*density (C5.comap f \ G) w := by
  let K := C5.comap f
  let J := G \ K
  let M := K \ G
  let h := deg M w
  let γ := fun i j ↦ price s (f i) (f j)
  let e := fun i j ↦ adj J i j*w j*γ i j
  let cost := fun i j ↦ (@ite ℝ (J.Adj i j) (Classical.propDecidable _) (mono μ (f i) (f j)) 0)*w i*w j
  have five := sum_le_sum (s := univ) (fun k _ ↦ lower k)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,total] at five
  have tnn : 0≤1-2*s := by linarith only [five]
  have point (i j : V) : L*cost i j ≤ w i*e i j*h i + w j*e j i*h j := by
    by_cases edge : J.Adj i j
    · obtain ⟨g,bad⟩ := (sdiff_adj _ _ _ _).mp edge
      have raw := common_missing G K tf w nn g
      have bound : L*mono μ (f i) (f j) ≤ γ i j*(h i+h j) := by
        by_cases same : f i=f j
        · have lc := two_common f w nn L mass same
          have n : 2*L≤h i+h j := by
            apply (lc.trans_eq ?_).trans raw
            apply sum_congr rfl
            intro z _
            by_cases q : C5.Adj (f i) (f z) ∧ C5.Adj (f j) (f z) <;> simp [K,comap_adj,q]
          have free := total_mono μ μnn total (f i) (f j)
          rw [show γ i j=(1/2:ℝ) by simp [γ,price,same]]
          nlinarith only [n,mul_le_mul_of_nonneg_left free lp.le]
        · have lc := pent_common G f w nn L mass edge
          have n : L≤h i+h j := by
            apply (lc.trans_eq ?_).trans raw
            apply sum_congr rfl
            intro z _
            by_cases q : C5.Adj (f i) (f z) ∧ C5.Adj (f j) (f z) <;> simp [K,comap_adj,q]
          have free := chord_mono μ s lower total _ _ bad same
          simp only [γ,price,if_neg same]
          exact (mul_le_mul_of_nonneg_left free lp.le).trans
            (by simpa only [mul_comm L (1-2*s)] using mul_le_mul_of_nonneg_left n tnn)
      have swap : γ j i=γ i j := by simp [γ,price,eq_comm]
      simp only [cost,edge,if_true,e,adj,edge.symm,one_mul,swap]
      nlinarith only [mul_le_mul_of_nonneg_right bound (mul_nonneg (nn i) (nn j))]
    · simp [cost,e,adj,edge,show ¬J.Adj j i from fun rev ↦ edge rev.symm]
  have rows : (∑ i, ∑ j, w i*e i j*h i)=∑ i, w i*pricedDegree G f w s i*h i := by
    simp only [←sum_mul,←mul_sum]
    rfl
  have rev : (∑ i, ∑ j, w j*e j i*h j)=∑ i, w i*pricedDegree G f w s i*h i := sum_comm.trans rows
  have count := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ point i j)
  simp only [←mul_sum,sum_add_distrib,rows,rev] at count
  have pay (i : V) : 2*(w i*pricedDegree G f w s i*h i)≤s*L*(w i*h i) := by
    by_cases zero : w i=0
    · simp [zero]
    · nlinarith only [mul_le_mul_of_nonneg_right (cap i (lt_of_le_of_ne (nn i) (Ne.symm zero)))
        (mul_nonneg (nn i) (deg_nonneg M w nn i))]
  have paid := sum_le_sum (s := univ) fun i _ ↦ pay i
  simp only [←mul_sum] at paid
  change 2*_ ≤ s*L*density M w at paid
  rw [mix_form]
  change (∑ i, ∑ j, cost i j) ≤ s*density M w
  apply le_of_mul_le_mul_left (a := L) _ lp
  nlinarith only [count,paid]

/-- A same-class edge forces holes into both adjacent classes, so it pays only
half a unit of wrong degree. Other wrong edges pay at most one minus twice the
least cut probability. -/
theorem harmonic_refined (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) (pos : ∀ k, 0<HomDefect.load f w k)
    (cap : ∀ i, 0<w i → 2*pricedDegree G f w (least (probability (HomDefect.load f w))) i ≤
      least (probability (HomDefect.load f w))*least (HomDefect.load f w)) : Bounded G w := by
  let a := HomDefect.load f w
  let μ := probability a
  let s := least μ
  let L := least a
  have posμ (k) : 0≤μ k := (prob_pos a pos k).le
  have pay := priced_charge G tf f w nn μ posμ (prob_sum a pos) s L
    (least_pos a pos) (least_pos μ (prob_pos a pos)) (least_le μ) (least_le a) cap
  have up := mix_missing G f w nn μ posμ (prob_sum a pos) s (least_le μ)
  apply finish_harmonic G f w pos
  linarith only [pay,up]

/-- Wrong neighbor mass from edges within the assigned class. -/
noncomputable def withinDegree (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, if G.Adj i j ∧ f i=f j then w j else 0

private theorem price_balanced (G : SimpleGraph V) (f : V → Fin 5) (w : V → ℝ) (i : V) :
    10*pricedDegree G f w (1/5) i = 6*deg (G \ C5.comap f) w i - withinDegree G f w i := by
  unfold pricedDegree deg withinDegree
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases g : G.Adj i j <;> by_cases same : f i=f j <;> by_cases k : C5.Adj (f i) (f j) <;>
    simp_all [adj,price,sdiff_adj,comap_adj] <;> ring

private theorem least_of_const (a : Fin 5 → ℝ) (v : ℝ) (h : ∀ k, a k=v) : least a=v := by
  obtain ⟨k,_,eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin 5))) univ_nonempty a
  exact eq.trans (h k)

/-- With equal class mass, internal wrong neighbors pay five and external
wrong neighbors pay six, in units of class mass. -/
theorem balanced_typed (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (eq : ∀ k, HomDefect.load f w k=L)
    (cap : ∀ i, 0<w i → 6*deg (G \ C5.comap f) w i-withinDegree G f w i ≤ L) : Bounded G w := by
  have pp (k : Fin 5) : probability (HomDefect.load f w) k=1/5 := by
    simp [probability,reciprocal,eq]
    field_simp
  apply harmonic_refined G tf f w nn (fun k ↦ pos.trans_eq (eq k).symm)
  intro i wi
  rw [least_of_const _ _ eq,least_of_const _ _ pp]
  linarith only [price_balanced G f w i,cap i wi]

/-- One sixth of the class mass in wrong neighbors suffices at every
positive-weight vertex, even if the five classes span arbitrary edges. -/
theorem balanced_six (G : SimpleGraph V) (tf : G.CliqueFree 3) (f : V → Fin 5) (w : V → ℝ)
    (nn : ∀ i, 0≤w i) (L : ℝ) (pos : 0<L) (eq : ∀ k, HomDefect.load f w k=L)
    (cap : ∀ i, 0<w i → 6*deg (G \ C5.comap f) w i ≤ L) : Bounded G w := by
  apply balanced_typed G tf f w nn L pos eq
  intro i wi
  have wnn : 0≤withinDegree G f w i := sum_nonneg fun j _ ↦ by split <;> simp_all
  linarith only [wnn,cap i wi]

#print axioms balanced_typed
#print axioms balanced_six

#print axioms harmonic_refined
end Harmonic

end Erdos23.PairSurplusCuts
