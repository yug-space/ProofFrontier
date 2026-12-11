import PentagonTransversal
import PrismImbalance

/-! Bias the colors outside a bipartite second neighborhood at a global weighted maximum. -/
open Finset
open scoped Classical
namespace Erdos23.PentagonBias
open WeightedExtremum IndependentFace WeightedNeighborhood PentagonTransversal
variable {V : Type} [Fintype V]

private noncomputable def layer (G : SimpleGraph V) (r i : V) : Fin 3 :=
  if G.Adj r i then 0 else if two G r i then 1 else 2

private def allowed (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
  (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 1)

omit [Fintype V] in
private theorem allowed_edge (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (r : V) {i j : V} (e : G.Adj i j) : allowed (layer G r i) (layer G r j) := by
  have forbid : G.Adj r i → ¬G.Adj r j := fun a b ↦ OMA.R_Erdos23_erdos_23_R2.tri tf a b e
  have x : G.Adj r i → two G r j := fun a ↦ ⟨i,a,e⟩
  have y : G.Adj r j → two G r i := fun a ↦ ⟨j,a,e.symm⟩
  by_cases a : G.Adj r i <;> by_cases b : G.Adj r j <;>
    by_cases c : two G r i <;> by_cases d : two G r j <;>
    first | exact (forbid a b).elim | exact (c (y b)).elim | exact (d (x a)).elim |
      norm_num [allowed,layer,a,b,c,d]

private def border (a b : Fin 3) : ℝ := if (a = 2 ↔ b = 2) then 0 else 1

private def insideSecond (a b : Fin 3) : ℝ := if a=1 ∧ b=1 then 1 else 0

private noncomputable def errors (G : SimpleGraph V) (w : V → ℝ) (r : V) : ℝ :=
  ∑ i, ∑ j, adj G i j * insideSecond (layer G r i) (layer G r j) * w i * w j

private theorem errors_eq (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ) (r : V) :
    errors G w r = conflict G w r := by
  unfold errors conflict
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have disj (x : V) : G.Adj r x → ¬two G r x := by
    rintro rx ⟨u,ru,ux⟩
    exact OMA.R_Erdos23_erdos_23_R2.tri tf ru rx ux
  by_cases e : G.Adj i j <;> by_cases a : G.Adj r i <;> by_cases b : G.Adj r j <;>
    by_cases c : two G r i <;> by_cases d : two G r j <;>
    first | exact (disj i a c).elim | exact (disj j b d).elim |
      simp [adj,e,insideSecond,layer,a,b,c,d]

private noncomputable def cross (G : SimpleGraph V) (w : V → ℝ) (r : V) : ℝ :=
  ∑ i, ∑ j, adj G i j * border (layer G r i) (layer G r j) * w i * w j

private noncomputable def p (a : Fin 3) : ℝ := if a = 0 then 1 else if a = 1 then 0 else 3/4

private def side (a : Fin 3) (c : Bool) := if a = 2 then c else decide (a=0)

private def eqr (a b : Bool) : ℝ := if a=b then 1 else 0

private theorem bias_table (a b : Fin 3) (h : allowed a b) :
    8*(p a*p b + (1-p a)*(1-p b)) =
      5*eqr (decide (a=0)) (decide (b=0)) - 3*border a b + 3*insideSecond a b := by
  fin_cases a <;> fin_cases b <;> norm_num [allowed,p,border,insideSecond,eqr,Fin.ext_iff] at *

private theorem cut_table (a b : Fin 3) (h : allowed a b) (c d : Bool) :
    eqr (side a c) (side b d) + eqr (side a (!c)) (side b (!d)) =
      (if a=2 ∧ b=2 then 2*eqr c d else 0) + border a b + 2*insideSecond a b := by
  fin_cases a <;> fin_cases b <;> cases c <;> cases d <;> norm_num [allowed,side,border,insideSecond,eqr,Fin.ext_iff] at *

omit [Fintype V] in
private theorem root_layer (G : SimpleGraph V) (r i : V) :
    decide (layer G r i = 0) = decide (G.Adj r i) := by
  by_cases h : G.Adj r i <;> by_cases h' : two G r i <;> simp [layer,h,h']

private theorem biased (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (w : V → ℝ) (nn : ∀ i, 0 ≤ w i) (r : V) :
    8*value G w ≤ 5*form G (fun i ↦ decide (G.Adj r i)) w w - 3*cross G w r + 3*errors G w r := by
  let l := layer G r
  let x (i : V) := p (l i) * w i
  let y (i : V) := (1-p (l i)) * w i
  have box (i : V) : 0 ≤ p (l i) ∧ p (l i) ≤ 1 := by
    generalize l i = a
    fin_cases a <;> norm_num [p]
  have rounded := EdgePivot.fractional_cut G x y (fun i ↦ mul_nonneg (box i).1 (nn i))
    (fun i ↦ mul_nonneg (sub_nonneg.mpr (box i).2) (nn i))
  have total : (fun i ↦ x i+y i) = w := by funext i; dsimp [x,y]; ring
  rw [total] at rounded
  have cell (i j : V) : 8*(x i*(adj G i j*x j)+y i*(adj G i j*y j)) =
      5*(kernel G (fun k ↦ decide (G.Adj r k)) i j*w i*w j) -
      3*(adj G i j*border (l i) (l j)*w i*w j) +
      3*(adj G i j*insideSecond (l i) (l j)*w i*w j) := by
    by_cases e : G.Adj i j
    · have tab := congrArg (fun t : ℝ ↦ t*w i*w j)
        (bias_table (l i) (l j) (allowed_edge G tf r e))
      have k : kernel G (fun k ↦ decide (G.Adj r k)) i j =
          eqr (decide (l i=0)) (decide (l j=0)) := by
        simp only [l,root_layer,kernel,e,eqr,true_and]
      rw [k]; simp only [adj,e,if_true,one_mul,x,y]
      linarith only [tab]
    · simp [kernel,adj,e]
  have h := congrArg (fun g : V → V → ℝ ↦ ∑ i, ∑ j, g i j) (funext fun i ↦ funext (cell i))
  simp only [mul_add,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  change 8*density G x + 8*density G y = 5*form G _ w w - 3*cross G w r + 3*errors G w r at h
  linarith

private noncomputable def exterior (G : SimpleGraph V) (r : V) (w : V → ℝ) (i : V) :=
  if layer G r i=2 then w i else 0

private theorem completion (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (w : V → ℝ) (r : V) :
    2*value G w ≤ 2*value G (exterior G r w) + cross G w r + 2*errors G w r := by
  let l := layer G r
  let z := exterior G r w
  obtain ⟨c,_,best⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Bool))) univ_nonempty
    (fun c ↦ form G c z z)
  let a (i : V) := side (l i) (c i)
  let b (i : V) := side (l i) (!(c i))
  have cell (i j : V) : kernel G a i j*w i*w j + kernel G b i j*w i*w j =
      2*(kernel G c i j*z i*z j) + adj G i j*border (l i) (l j)*w i*w j +
      2*(adj G i j*insideSecond (l i) (l j)*w i*w j) := by
    by_cases e : G.Adj i j
    · have k (f : V → Bool) : kernel G f i j = eqr (f i) (f j) := by simp [kernel,e,eqr]
      have t := cut_table (l i) (l j) (allowed_edge G tf r e) (c i) (c j)
      have zz (v : V) : z v = (if l v=2 then w v else 0) := rfl
      dsimp only [a,b]
      rw [k,k,k,zz,zz,show adj G i j = 1 by simp [adj,e]]
      by_cases hi : l i=2 <;> by_cases hj : l j=2 <;>
        simp [hi,hj] at t ⊢ <;> linear_combination (w i*w j)*t
    · simp [kernel,adj,e]
  have h := congrArg (fun g : V → V → ℝ ↦ ∑ i, ∑ j, g i j) (funext fun i ↦ funext (cell i))
  simp only [sum_add_distrib,← mul_sum] at h
  change form G a w w + form G b w w = 2*form G c z z + cross G w r + 2*errors G w r at h
  change value G z = form G c z z at best
  change 2*value G w ≤ 2*value G z + cross G w r + 2*errors G w r
  linarith only [h,best,value_le G w a,value_le G w b]

private theorem neighbor_with_error {G : SimpleGraph V} (tf : G.CliqueFree 3)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (nonneg : 0 ≤ b) (r u : V)
    (ru : G.Adj r u) (q : ℝ) (lowerDegree : q ≤ deg G w u) :
    8*b ≤ 5*form G (fun i ↦ decide (G.Adj r i)) w w - 6*b*(2*(deg G w r+q)-(deg G w r+q)^2) + 9*conflict G w r := by
  let z := exterior G r w
  let m := ∑ i, z i
  let d := deg G w r
  have nn := peak.1.1.1
  have nz (i : V) : 0 ≤ z i := by
    dsimp only [z,exterior]; split <;> simp [nn]
  have m0 : 0 ≤ m := sum_nonneg fun i _ ↦ nz i
  have cap : m + d + q ≤ 1 := by
    have cell (i : V) : z i + adj G r i*w i + adj G u i*w i ≤ w i := by
      by_cases a : G.Adj r i <;> by_cases b : G.Adj u i
      · exact (OMA.R_Erdos23_erdos_23_R2.tri tf ru a b).elim
      · simp [z,exterior,layer,adj,a,b]
      · have t : two G r i := ⟨u,ru,b⟩
        simp [z,exterior,layer,adj,a,b,t]
      · by_cases t : two G r i <;> simp [z,exterior,layer,adj,a,b,t,nn]
    have total := sum_le_sum (s := univ) (fun i _ ↦ cell i)
    simp only [sum_add_distrib,peak.1.1.2] at total
    change m + d + deg G w u ≤ 1 at total
    linarith only [total,lowerDegree]
  have square : m^2 ≤ (1-(d+q))^2 := by
    apply (sq_le_sq₀ m0 (by linarith)).mpr
    linarith
  have sc := PrismImbalance.scale_shore peak z nz
  change value G z ≤ m^2*b at sc
  have c := completion G tf w r
  rw [peak.2.1] at c
  change 2*b ≤ 2*value G z + cross G w r + 2*errors G w r at c
  have bigger := mul_le_mul_of_nonneg_right square nonneg
  have paid : 2*b*(2*(d+q)-(d+q)^2) ≤ cross G w r + 2*errors G w r := by nlinarith only [sc,c,bigger]
  have h := biased G tf w nn r
  rw [peak.2.1] at h
  have lower := mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ) ≤ 3)
  rw [← errors_eq G tf w r]
  nlinarith only [h,lower]

/-- At a global weighted maximum, the failure of the two-layer estimate is
controlled by edges inside the root's second neighborhood. -/
theorem root_neighbor_with_conflict {G : SimpleGraph V} (tf : G.CliqueFree 3)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (nonneg : 0 ≤ b) (r u : V) (ru : G.Adj r u) :
    8*b ≤ 5*form G (fun i ↦ decide (G.Adj r i)) w w -
      6*b*(2*(deg G w r+deg G w u)-(deg G w r+deg G w u)^2) + 9*conflict G w r :=
  neighbor_with_error tf peak nonneg r u ru _ le_rfl

private theorem neighbor_bound {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (nonneg : 0 ≤ b) (r u : V)
    (ru : G.Adj r u) (q : ℝ) (lowerDegree : q ≤ deg G w u) :
    8*b ≤ 5*form G (fun i ↦ decide (G.Adj r i)) w w - 6*b*(2*(deg G w r+q)-(deg G w r+q)^2) := by
  have zero : conflict G w r = 0 := by
    unfold conflict
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨ij,⟨a,ra,ai⟩,⟨c,rc,cj⟩⟩
    exact free r a i j c ra ai ij cj.symm rc.symm
  simpa [zero] using neighbor_with_error tf peak nonneg r u ru q lowerDegree

theorem root_neighbor_cost {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (nonneg : 0 ≤ b) (r u : V) (ru : G.Adj r u) :
    8*b ≤ 5*form G (fun i ↦ decide (G.Adj r i)) w w -
      6*b*(2*(deg G w r+deg G w u)-(deg G w r+deg G w u)^2) :=
  neighbor_bound tf free peak nonneg r u ru _ le_rfl

private theorem root_cost {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (large : 7/128 ≤ b) (r : V) (hr : 0 < w r) :
    8*b ≤ 5*form G (fun i ↦ decide (G.Adj r i)) w w -
      (21/64)*(2*(deg G w r+7/64)-(deg G w r+7/64)^2) := by
  have nn := peak.1.1.1
  let B : ℝ := 7/128
  have positiveDegree (i : V) (hi : 0 < w i) : 2*B ≤ deg G w i := by
    have h := PeakDegree.degree_lower peak i hi
    have eq : PeakDegree.degree G w i = deg G w i := by
      simp only [PeakDegree.degree,deg,adj,ite_mul,one_mul,zero_mul]
    rw [eq] at h
    dsimp [B]; linarith
  have neighbor : ∃ u, G.Adj r u ∧ 0 < w u := by
    by_contra! h
    have zero : deg G w r = 0 := by
      unfold deg
      apply sum_eq_zero
      intro j _
      by_cases e : G.Adj r j
      · simp [adj,e,le_antisymm (h j e) (nn j)]
      · simp [adj,e]
    have hpos := positiveDegree r hr
    dsimp [B] at hpos
    linarith
  obtain ⟨u,ru,wu⟩ := neighbor
  have ub := neighbor_bound tf free peak (by linarith) r u ru (2*B) (positiveDegree u wu)
  have du : deg G w r+deg G w u ≤ 1 := by
    have cell (i : V) : adj G r i*w i + adj G u i*w i ≤ w i := by
      by_cases a : G.Adj r i <;> by_cases e : G.Adj u i
      · exact (OMA.R_Erdos23_erdos_23_R2.tri tf ru a e).elim
      all_goals simp [adj,a,e,nn]
    simpa only [deg,←sum_add_distrib,←peak.1.1.2] using sum_le_sum (s := univ) (fun i _ ↦ cell i)
  let z := deg G w r+2*B
  have h0 : 0 ≤ z := by
    dsimp [z,B]
    have := positiveDegree r hr
    dsimp [B] at this
    linarith
  have h1 : z ≤ 1 := by dsimp [z]; linarith only [du,positiveDegree u wu]
  have nonneg : 0 ≤ 2*z-z^2 := by nlinarith only [h0,mul_nonneg h0 (sub_nonneg.mpr h1)]
  rw [show (7/64 : ℝ) = 2*B by norm_num [B]]
  apply ub.trans
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right (show (21/64:ℝ) ≤ 6*b by linarith only [large]) nonneg

/-- Bias the exterior by three quarters and use the degree of a positive neighbor
to control the mass of the second neighborhood. -/
theorem peak_bound_refined {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) : b < 7/128 := by
  by_contra! large
  let d := density G w
  let v := ∑ i, w i*(deg G w i)^2
  have nn := peak.1.1.1
  have root (r : V) : w r*(8*b) ≤ w r*(5*form G (fun i ↦ decide (G.Adj r i)) w w -
      (21/64)*(2*(deg G w r+7/64)-(deg G w r+7/64)^2)) := by
    rcases (nn r).eq_or_lt with h|hr
    · simp [←h]
    · exact mul_le_mul_of_nonneg_left (root_cost tf free peak large r hr) (nn r)
  simp_rw [WeightedNeighborhood.rooted G tf w] at root
  have h := sum_le_sum (s := univ) (fun r _ ↦ root r)
  let localSum r := ∑ i, adj G r i*w i*deg G w i
  have m : (∑ r, w r*localSum r) = v := by
    unfold localSum v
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
  let A : ℝ := 5-(21/64)*(2-2*(7/64))
  let C : ℝ := 10-21/64
  let E : ℝ := (21/64)*(2*(7/64)-(7/64)^2)
  have row (r : V) : w r*(5*(d-2*localSum r)-(21/64)*(2*(deg G w r+7/64)-(deg G w r+7/64)^2)) =
      w r*(5*d) - w r*localSum r*10 - w r*deg G w r*(5-A) + w r*(deg G w r)^2*(21/64) - w r*E := by
    dsimp [A,E]; ring
  change (∑ r, w r*(8*b)) ≤ ∑ r, w r*(5*(d-2*localSum r)-(21/64)*(2*(deg G w r+7/64)-(deg G w r+7/64)^2)) at h
  simp only [row,sum_add_distrib,sum_sub_distrib,← sum_mul,m,peak.1.1.2,one_mul] at h
  change 8*b ≤ 5*d - v*10 - d*(5-A) + v*(21/64) - E at h
  have spread := sum_nonneg (s := (univ : Finset V))
    (fun i _ ↦ mul_nonneg (nn i) (sq_nonneg (deg G w i-d)))
  have e : (∑ i, w i*(deg G w i-d)^2) =
      (∑ i, w i*(deg G w i)^2) - (∑ i, w i*deg G w i)*(2*d) + (∑ i, w i)*d^2 := by
    simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [e,peak.1.1.2] at spread
  change 0 ≤ v-d*(2*d)+1*d^2 at spread
  have sq := sq_nonneg (2*C*d-A)
  dsimp only [A,C,E] at h sq
  nlinarith only [large,h,spread,sq]

theorem peak_bound {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) : b < 3/50 :=
  (peak_bound_refined tf free peak).trans (by norm_num)

theorem uniform_refined (G : SimpleGraph V) (tf : G.CliqueFree 3) (free : NoPentagon G)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w < 7/128 := by
  obtain ⟨b,z,h,peak⟩ := exists_optimal_peak G w hw
  exact h.trans_lt (peak_bound_refined tf free peak)

theorem uniform_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (free : NoPentagon G)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w < 3/50 := by
  obtain ⟨b,z,h,peak⟩ := exists_optimal_peak G w hw
  exact h.trans_lt (peak_bound tf free peak)

/-- Every pentagon edge transversal at a violation has ordered mass exceeding 2%. -/
theorem transversal {G J : SimpleGraph V} (sub : J ≤ G) (tf : J.CliqueFree 3)
    (free : NoPentagon J) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) (bad : 2/25 ≤ value G w) :
    1/50 < ApproxRamsey.omitted G J w := by
  linarith only [bad,uniform_bound J tf free w hw,ApproxRamsey.subgraph_loss sub w hw.1]

theorem peak_gap {G : SimpleGraph V} (tf : G.CliqueFree 3) {w : V → ℝ} {b : ℝ}
    (peak : OptimalPeak G b w) : b < 3/50 ∨ 2/25 ≤ b := by
  by_cases free : NoPentagon G
  · exact Or.inl (peak_bound tf free peak)
  · obtain ⟨z,hz,h⟩ := pentagon_weight free
    exact Or.inr (h.trans (peak.2.2 z hz))

#print axioms peak_gap
#print axioms uniform_bound
#print axioms transversal
end Erdos23.PentagonBias
