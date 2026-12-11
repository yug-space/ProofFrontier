import PrismRounding

/-! Denominators at an optimal fractional prism labelling with integer weights. -/
open Finset SimpleGraph
open scoped Classical Topology
namespace Erdos23.PrismGrid
open IndependentFace FractionalPrism PrismRounding
variable {V : Type} [Fintype V]

def Integral (a : ℝ) : Prop := ∃ n : ℤ, a = n

private theorem izero : Integral 0 := ⟨0,by simp⟩
private theorem ione : Integral 1 := ⟨1,by simp⟩
private theorem iadd {a b} : Integral a → Integral b → Integral (a+b) := by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,by simp⟩
private theorem isub {a b} : Integral a → Integral b → Integral (a-b) := by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i-j,by simp⟩
private theorem imul {a b} : Integral a → Integral b → Integral (a*b) := by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i*j,by simp⟩
private theorem ineg {a} : Integral a → Integral (-a) := by
  rintro ⟨i,rfl⟩; exact ⟨-i,by simp⟩
private theorem isum {I : Type} [Fintype I] (a : I → ℝ) (h : ∀ i, Integral (a i)) :
    Integral (∑ i, a i) := by
  choose z hz using h
  exact ⟨∑ i, z i,by simp [hz]⟩

private def fragments (w x : V → ℝ) := Sum.elim x (fun i ↦ w i-x i)

private def signed (h : V → ℝ) := Sum.elim h (fun i ↦ -h i)

private noncomputable def weight (G : SimpleGraph V) (l r : V → Fin 4) (i j : V ⊕ V) : ℝ :=
  if (doubled G).Adj i j ∧ (i.isLeft = j.isLeft ↔ Sum.elim l r i = Sum.elim l r j) then 1 else 0

private noncomputable def energy (G : SimpleGraph V) (l r : V → Fin 4) (a b : V ⊕ V → ℝ) :=
  ∑ i, ∑ j, weight G l r i j * a i * b j

private theorem defect_energy (G : SimpleGraph V) (x y : V → ℝ) (l r : V → Fin 4) :
    defect G x y l r = energy G l r (Sum.elim x y) (Sum.elim x y) := by
  unfold defect PrismCuts.errorMass energy weight
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hit : (doubled G).Adj i j ∧ (i.isLeft = j.isLeft ↔ Sum.elim l r i = Sum.elim l r j) <;>
    simp only [hit,and_self,if_true,if_false,one_mul,zero_mul]

private theorem energy_eq (G : SimpleGraph V) (w x : V → ℝ) (l r : V → Fin 4) :
    cost G w l r x = energy G l r (fragments w x) (fragments w x) := defect_energy _ _ _ _ _

private theorem energy_symm (G : SimpleGraph V) (l r : V → Fin 4) (a b : V ⊕ V → ℝ) :
    energy G l r a b = energy G l r b a := by
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [weight,(doubled G).adj_comm i j,eq_comm (a := Sum.isLeft i) (b := Sum.isLeft j),
    eq_comm (a := Sum.elim l r i) (b := Sum.elim l r j)]
  ring

private theorem polynomial (G : SimpleGraph V) (w x h : V → ℝ) (l r : V → Fin 4) (t : ℝ) :
    let a := fragments w x
    let d := signed h
    cost G w l r (shift x h t) = cost G w l r x +
      t*(2*energy G l r a d) + t^2*energy G l r d d := by
  intro a d
  have move (i : V ⊕ V) : fragments w (shift x h t) i = a i+t*d i := by
    cases i <;> simp [fragments,signed,a,d,shift]
    ring
  have double : 2*energy G l r a d = energy G l r a d + energy G l r d a := by
    rw [energy_symm G l r d a,two_mul]
  rw [double,energy_eq,energy_eq]
  unfold energy
  simp only [move,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change _ = weight G l r i j*a i*a j + _ + _
  ring

private theorem sum_movement (p q : V) (f : V → ℝ) :
    (∑ i, f i*movement p q i) = f p-f q := by
  simp [movement,mul_sub,sum_sub_distrib,mul_ite]
  
private theorem sum_signed (p q : V) (f : V ⊕ V → ℝ) :
    (∑ i, f i*signed (movement p q) i) =
      (f (.inl p)-f (.inl q))-(f (.inr p)-f (.inr q)) := by
  simp only [Fintype.sum_sum_type,signed,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib,
    sum_movement,sub_eq_add_neg]

/-- Twice the unordered quadratic coefficient, with each internal-edge failure contributing
minus one and each cross-edge failure contributing plus one. -/
theorem curvature (G : SimpleGraph V) (l r : V → Fin 4) {p q : V} (pq : G.Adj p q) :
    defect G (movement p q) (fun i ↦ -movement p q i) l r =
      2*((if l p = r q then 0 else 1) + (if r p = l q then 0 else 1) -
        (if l p = l q then 1 else 0) - (if r p = r q then 1 else 0)) := by
  let d := signed (movement p q)
  rw [defect_energy]
  change energy G l r d d = _
  unfold energy
  have factor (i : V ⊕ V) : (∑ j, weight G l r i j*d i*d j) =
      (∑ j, weight G l r i j*d j)*d i := by
    rw [sum_mul]; apply sum_congr rfl; intros; ring
  simp_rw [factor]
  simp only [d,sum_signed,weight,doubled,comap_adj,Sum.elim_inl,Sum.elim_inr,id_eq,
    Sum.isLeft_inl,Sum.isLeft_inr]
  simp [pq,pq.symm,eq_comm (a := l q) (b := r p),eq_comm (a := l q) (b := l p),
    eq_comm (a := r q) (b := l p),eq_comm (a := r q) (b := r p)]
  ring

theorem curvature_le (G : SimpleGraph V) (l r : V → Fin 4) (p q : V) :
    defect G (movement p q) (fun i ↦ -movement p q i) l r ≤ 4 := by
  by_cases adj : G.Adj p q
  · rw [curvature G l r adj]
    split_ifs <;> norm_num
  · obtain ⟨s,aff⟩ := affine G 0 0 l r adj
    obtain ⟨b,quad⟩ := quadratic G 0 0 (movement p q) l r
    have plus := (aff 1).symm.trans (quad 1)
    have neg := (aff (-1)).symm.trans (quad (-1))
    linarith

private theorem integral_slope (G : SimpleGraph V) (w z : V → ℝ) (l r : V → Fin 4)
    (D : ℝ) (hw : ∀ i, Integral (D*w i)) (hz : ∀ i, Integral (D*z i))
    (h : V → ℝ) (ih : ∀ i, Integral (h i)) :
    Integral (D*energy G l r (fragments w z) (signed h)) := by
  let a := fragments w z
  let d := signed h
  have ia (i : V ⊕ V) : Integral (D*a i) := by
    cases i with
    | inl i => exact hz i
    | inr i => change Integral (D*(w i-z i)); rw [mul_sub]; exact isub (hw i) (hz i)
  have id (i : V ⊕ V) : Integral (d i) := by
    cases i with
    | inl i => exact ih i
    | inr i => exact ineg (ih i)
  unfold energy
  simp only [mul_sum]
  apply isum
  intro i
  apply isum
  intro j
  change Integral (D*(weight G l r i j*a i*d j))
  have e : D*(weight G l r i j*a i*d j) = weight G l r i j*(D*a i)*d j := by ring
  rw [e]
  apply imul _ (id j)
  apply imul _ (ia i)
  unfold weight
  split <;> first | exact izero | exact ione

private theorem linear_integral (G : SimpleGraph V) (w z : V → ℝ) (l r : V → Fin 4)
    (D : ℝ) (hw : ∀ i, Integral (D*w i)) (hz : ∀ i, Integral (D*z i)) (p q : V) :
    Integral (D*energy G l r (fragments w z) (signed (movement p q))) := by
  apply integral_slope G w z l r D hw hz
  intro i
  unfold movement
  apply isub <;> split <;> first | exact izero | exact ione

private theorem four {a : ℝ} (h : Integral a) : Integral (4*a) :=
  imul ⟨4,by norm_num⟩ h

private theorem twice {a : ℝ} (h : Integral a) : Integral (2*a) :=
  imul ⟨2,by norm_num⟩ h

private theorem four_of_twice {a : ℝ} (h : Integral (2*a)) : Integral (4*a) := by
  convert twice h using 1
  ring

noncomputable def point (q : V) (i : V) : ℝ := if i=q then 1 else 0

private theorem affine_left (G : SimpleGraph V) (l r : V → Fin 4) (a b c : V ⊕ V → ℝ) (t : ℝ) :
    energy G l r (fun i ↦ a i+t*b i) c = energy G l r a c + t*energy G l r b c := by
  unfold energy
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

private theorem no_loop (G : SimpleGraph V) (l r : V → Fin 4) (q : V) :
    energy G l r (signed (point q)) (signed (point q)) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  cases i with | _ i =>
    cases j with | _ j =>
      by_cases a : i=q <;> by_cases b : j=q <;>
        simp [point,signed,a,b,weight,doubled]

/-- Moving two vertices in the same direction reverses the defect curvature for moving
them in opposite directions, because neither vertex has a loop. -/
theorem opposite_curvature (G : SimpleGraph V) (l r : V → Fin 4) (p q : V) :
    let h := fun i ↦ point p i+point q i
    defect G h (fun i ↦ -h i) l r = -defect G (movement p q) (fun i ↦ -movement p q i) l r := by
  intro h
  let P := signed (point p)
  let Q := signed (point q)
  have plus : signed h = (fun i ↦ P i+1*Q i) := by
    funext i
    cases i <;> simp [signed,h,P,Q,add_comm]
  have minus : signed (movement p q) = (fun i ↦ P i+(-1)*Q i) := by
    funext i
    cases i <;> simp only [P,Q,signed,point,movement,Sum.elim_inl,Sum.elim_inr] <;>
      split_ifs <;> norm_num
  rw [defect_energy,defect_energy]
  change energy G l r (signed h) (signed h) = -energy G l r (signed (movement p q)) (signed (movement p q))
  rw [plus,minus]
  have distribution (t : ℝ) :
      energy G l r (fun i ↦ P i+t*Q i) (fun i ↦ P i+t*Q i) = 2*t*energy G l r P Q := by
    rw [affine_left, energy_symm G l r P (fun i ↦ P i+t*Q i),
      energy_symm G l r Q (fun i ↦ P i+t*Q i),affine_left,affine_left,
      energy_symm G l r Q P,no_loop G l r p,no_loop G l r q]
    ring
  rw [distribution,distribution];ring

/-- Varying a single allocation across an integral base produces an affine defect with
an even integral slope. -/
theorem point_affine (G : SimpleGraph V) (w z : V → ℝ) (l r : V → Fin 4)
    (hw : ∀ i, Integral (w i)) (hz : ∀ i, Integral (z i)) (p : V) :
    ∃ B : ℤ, ∀ t : ℝ, cost G w l r (shift z (point p) t) = cost G w l r z + 2*B*t := by
  obtain ⟨B,slope⟩ := integral_slope G w z l r 1 (fun i ↦ by simpa using hw i)
    (fun i ↦ by simpa using hz i) (point p) (fun i ↦ by unfold point; split <;> first | exact ione | exact izero)
  rw [one_mul] at slope
  refine ⟨B,fun t ↦ ?_⟩
  rw [polynomial,slope,no_loop];ring

private theorem anchor_slope (G : SimpleGraph V) (l r : V → Fin 4) (w z : V → ℝ) (p q : V) :
    let d := signed (movement p q)
    let z₀ (i : V) := if i=q then 0 else z i
    2*energy G l r (fragments w z) d =
      2*energy G l r (fragments w z₀) d - z q*energy G l r d d := by
  intro d z₀
  let P := signed (point p)
  let Q := signed (point q)
  have split : d = (fun i ↦ P i+(-1)*Q i) := by
    funext i
    cases i <;> simp only [d,P,Q,signed,point,movement,Sum.elim_inl,Sum.elim_inr] <;>
      split_ifs <;> norm_num
  have mid : 2*energy G l r Q d = -energy G l r d d := by
    have expand (v : V ⊕ V → ℝ) : energy G l r d v = energy G l r P v - energy G l r Q v := by
      rw [split,affine_left]; ring
    have zeroP : energy G l r P P=0 := no_loop G l r p
    have zeroQ : energy G l r Q Q=0 := no_loop G l r q
    rw [energy_symm G l r Q d,expand Q,expand d,energy_symm G l r P d,energy_symm G l r Q d,
      expand P,expand Q,zeroP,zeroQ,energy_symm G l r Q P]
    ring
  have add : fragments w z = fun i ↦ fragments w z₀ i + z q*Q i := by
    funext i
    cases i with | _ i => by_cases eq : i=q <;> simp [z₀,Q,fragments,signed,point,eq] <;> ring
  rw [add,affine_left]
  linarith only [congrArg (fun y : ℝ ↦ z q*y) mid]

private theorem scalar_grid {L R a D B Q : ℝ} (lo : L ≤ a) (hi : a ≤ R)
    (iL : Integral (2*(D*L))) (iR : Integral (2*(D*R))) (iB : Integral (2*(D*B)))
    (strong : Q=4 → Integral (D*B))
    (curv : Q ≤ 0 ∨ Q=2 ∨ Q=4) :
    ∃ u, L ≤ u ∧ u ≤ R ∧ Integral (4*(D*u)) ∧ 2*B*u+Q*u^2 ≤ 2*B*a+Q*a^2 := by
  rcases curv with neg|pos
  · by_cases up : 0 ≤ 2*B+2*Q*a
    · refine ⟨L,le_rfl,lo.trans hi,four_of_twice iL,?_⟩
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos up (sub_nonpos.mpr lo),
        mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (L-a))]
    · refine ⟨R,lo.trans hi,le_rfl,four_of_twice iR,?_⟩
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge up) (sub_nonneg.mpr hi),
        mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (R-a))]
  · let v := -B/Q
    have qp : 0 < Q := pos.elim (fun e ↦ by rw [e];norm_num) (fun e ↦ by rw [e];norm_num)
    have zero : Q*v = -B := by dsimp [v]; field_simp
    have iv : Integral (4*(D*v)) := by
      rcases pos with rfl|rfl
      · convert ineg iB using 1
        dsimp [v]; ring
      · convert ineg (strong rfl) using 1
        dsimp [v]; ring
    by_cases left : v < L
    · refine ⟨L,le_rfl,lo.trans hi,four_of_twice iL,?_⟩
      nlinarith only [mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr lo))
        (show 0 ≤ a+L-2*v by linarith),congrArg (fun t : ℝ ↦ t*(a-L)) zero]
    by_cases right : R < v
    · refine ⟨R,lo.trans hi,le_rfl,four_of_twice iR,?_⟩
      nlinarith only [mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr hi))
        (show 0 ≤ 2*v-a-R by linarith),congrArg (fun t : ℝ ↦ t*(R-a)) zero]
    · refine ⟨v,le_of_not_gt left,le_of_not_gt right,iv,?_⟩
      nlinarith only [mul_nonneg qp.le (sq_nonneg (a-v)),congrArg (fun t : ℝ ↦ t*(a-v)) zero]

private theorem last_integral (z : V → ℝ) (q : V) (total : Integral (∑ i, z i))
    (other : ∀ i, i ≠ q → Integral (z i)) : Integral (z q) := by
  let f (i : V) := if i=q then 0 else z i
  have all (i : V) : Integral (f i) := by
    dsimp [f]
    split
    · exact izero
    · exact other i (by assumption)
  have eq : (∑ i, z i) - (∑ i, f i) = z q := by
    rw [← sum_sub_distrib, sum_eq_single q]
    · simp [f]
    · intro i _ ne; simp [f,ne]
    · simp
  exact eq ▸ isub total (isum f all)

private theorem whole {w x : V → ℝ} {m : ℝ} (hx : feasible w m x) {D : ℝ}
    (hw : ∀ i, Integral (D*w i)) {i : V} (out : i ∉ splitSet w x) : Integral (D*x i) := by
  by_cases zero : x i=0
  · simpa [zero] using izero
  have upper := hx.1.2 i
  have lower : 0 < x i := lt_of_le_of_ne (hx.1.1 i) (Ne.symm zero)
  have eq : x i=w i := by
    by_contra ne
    exact out (mem_filter.mpr ⟨mem_univ _,lower,lt_of_le_of_ne upper ne⟩)
  rw [eq]; exact hw i

private theorem shift_sum (x : V → ℝ) (p q : V) (t : ℝ) :
    ∑ i, shift x (movement p q) t i = ∑ i, x i := by
  have zero : ∑ i, movement p q i = 0 := by simp [movement,sum_sub_distrib]
  simp [shift,sum_add_distrib,←mul_sum,zero]

private theorem pair_grid (G : SimpleGraph V) (w x : V → ℝ) (l r : V → Fin 4)
    {m D : ℝ} (hx : feasible w m x) (hw : ∀ i, Integral (D*w i)) (hm : Integral (2*(D*m)))
    {p q : V} (pq : G.Adj p q) (rest : ∀ i, i ≠ p → i ≠ q → i ∉ splitSet w x) :
    ∃ z, feasible w m z ∧ cost G w l r z ≤ cost G w l r x ∧
      (∀ i, Integral (4*(D*z i))) ∧ ∀ i, i ≠ p → i ≠ q → z i=x i := by
  let h := movement p q
  let a := x p
  let z := shift x h (-a)
  let at' (t : ℝ) := shift z h t
  have zp : z p=0 := by simp [z,h,a,shift,movement,pq.ne]
  have zq : z q=x q+a := by simp [z,h,a,shift,movement,pq.ne.symm]
  have restz {i : V} (ip : i ≠ p) (iq : i ≠ q) : z i=x i := by simp [z,h,shift,movement,ip,iq]
  have first (t : ℝ) : at' t p=t := by simp [at',shift,h,movement,pq.ne,zp]
  have second (t : ℝ) : at' t q=z q-t := by simp [at',shift,h,movement,pq.ne.symm,sub_eq_add_neg]
  have fixed (t : ℝ) {i : V} (ip : i ≠ p) (iq : i ≠ q) : at' t i=x i := by
    simp [at',shift,h,movement,ip,iq,restz ip iq]
  have orig : at' a=x := by
    funext i
    by_cases ip : i=p
    · exact ip ▸ first a
    by_cases iq : i=q
    · rw [iq,second,zq]; ring
    exact fixed a ip iq
  have mass : ∑ i, z i=m := (shift_sum x p q (-a)).trans hx.2
  have outside (i : V) (ne : i ≠ q) : Integral (D*z i) := by
    by_cases ip : i=p
    · simpa [ip,zp] using izero
    rw [restz ip ne]
    exact whole hx hw (rest _ ip ne)
  have zi (i : V) : Integral (2*(D*z i)) := by
    by_cases iq : i=q
    · rw [iq]
      exact last_integral (fun i ↦ 2*(D*z i)) q (by rwa [←mul_sum,←mul_sum,mass])
        (fun j ne ↦ twice (outside j ne))
    exact twice (outside i iq)
  let L := max 0 (z q-w q)
  let R := min (w p) (z q)
  have valid : L ≤ a ∧ a ≤ R := by
    dsimp [L,R]
    rw [zq]
    exact ⟨max_le (hx.1.1 p) (by linarith only [hx.1.2 q]),
      le_min (hx.1.2 p) (by linarith only [show 0 ≤ x q from hx.1.1 q])⟩
  have iL : Integral (2*(D*L)) := by
    rcases le_total 0 (z q-w q) with lo|hi
    · dsimp [L]; rw [max_eq_right lo,mul_sub,mul_sub]; exact isub (zi q) (twice (hw q))
    · dsimp [L]; rw [max_eq_left hi,mul_zero,mul_zero]; exact izero
  have iR : Integral (2*(D*R)) := by
    rcases le_total (w p) (z q) with lo|hi
    · dsimp [R]; rw [min_eq_left lo]; exact twice (hw p)
    · dsimp [R]; rw [min_eq_right hi]; exact zi q
  let B := energy G l r (fragments w z) (signed h)
  let Q := energy G l r (signed h) (signed h)
  have curv : Q ≤ 0 ∨ Q=2 ∨ Q=4 := by
    change energy G l r (Sum.elim h (fun i ↦ -h i)) (Sum.elim h (fun i ↦ -h i)) ≤ 0 ∨ _
    have eq : Q = defect G h (fun i ↦ -h i) l r := (defect_energy _ _ _ _ _).symm
    change Q ≤ 0 ∨ Q=2 ∨ Q=4
    rw [eq,curvature G l r pq]
    split_ifs <;> norm_num
  have weak : Integral (2*(D*B)) := by
    rw [← mul_assoc]
    exact linear_integral G w z l r (2*D) (fun i ↦ by rw [mul_assoc];exact twice (hw i))
      (fun i ↦ by rw [mul_assoc];exact zi i) p q
  have strong (eq : Q=4) : Integral (D*B) := by
    let z₀ (i : V) := if i=q then 0 else z i
    let B₀ := energy G l r (fragments w z₀) (signed h)
    have base : Integral (D*B₀) := by
      apply linear_integral G w z₀ l r D hw _ p q
      intro i
      by_cases iq : i=q
      · simpa [z₀,iq] using izero
      · simpa [z₀,iq] using outside i iq
    have anchor := anchor_slope G l r w z p q
    change 2*B = 2*B₀-z q*Q at anchor
    rw [eq] at anchor
    convert isub base (zi q) using 1
    nlinarith only [congrArg (fun y : ℝ ↦ D*y) anchor]
  obtain ⟨u,lo,hi,iu,better⟩ := scalar_grid valid.1 valid.2 iL iR weak strong curv
  refine ⟨at' u,⟨?_,(shift_sum z p q u).trans mass⟩,?_,?_,fun _ ip iq ↦ fixed u ip iq⟩
  · have low := (max_le_iff.mp lo)
    have high := (le_min_iff.mp hi)
    constructor <;> intro i <;> by_cases ip : i=p
    · change 0 ≤ at' u i; rw [ip,first]; exact low.1
    · by_cases iq : i=q
      · change 0 ≤ at' u i; rw [iq,second]; linarith only [high.2]
      · change 0 ≤ at' u i; rw [fixed u ip iq]; exact hx.1.1 i
    · rw [ip,first]; exact high.1
    · by_cases iq : i=q
      · rw [iq,second]; linarith only [low.2]
      · rw [fixed u ip iq]; exact hx.1.2 i
  · rw [←orig]
    change cost G w l r (shift z h u) ≤ cost G w l r (shift z h a)
    rw [polynomial G w z h l r u,polynomial G w z h l r a]
    change _ + u*(2*B)+u^2*Q ≤ _ + a*(2*B)+a^2*Q
    nlinarith only [better]
  · intro i
    by_cases ip : i=p
    · rwa [ip,first]
    by_cases iq : i=q
    · rw [iq,second,mul_sub,mul_sub]; exact isub (four_of_twice (zi q)) iu
    rw [fixed u ip iq]
    exact four (whole hx hw (rest _ ip iq))

/-- On a mass slice where capacities are multiples of (1/D) and twice the total is a multiple of (1/D), a
triangle-free graph has an optimal allocation on the (1/(4D)) grid, with split
vertices still forming a clique of size at most two. -/
theorem exists_min_half_grid (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (l r : V → Fin 4) {m D : ℝ} (x : V → ℝ) (hx : feasible w m x)
    (hw : ∀ i, Integral (D*w i)) (hm : Integral (2*(D*m))) :
    ∃ z, feasible w m z ∧ (∀ y, feasible w m y → cost G w l r z ≤ cost G w l r y) ∧
      G.IsClique (splitSet w z) ∧ (splitSet w z).card ≤ 2 ∧ ∀ i, Integral (4*(D*z i)) := by
  obtain ⟨a,ha,minimum,clique,size⟩ := exists_min_two G tf w l r x hx
  by_cases two : (splitSet w a).card=2
  · obtain ⟨p,q,ne,members⟩ := card_eq_two.mp two
    have hp : p ∈ splitSet w a := members ▸ (by simp)
    have hq : q ∈ splitSet w a := members ▸ (by simp)
    have rest (i : V) (ip : i ≠ p) (iq : i ≠ q) : i ∉ splitSet w a := by simp [members,ip,iq]
    obtain ⟨z,hz,low,grid,fixed⟩ := pair_grid G w a l r ha hw hm (clique hp hq ne) rest
    have sub : splitSet w z ⊆ splitSet w a := by
      intro i hi
      by_cases ip : i=p
      · exact ip ▸ hp
      by_cases iq : i=q
      · exact iq ▸ hq
      simpa only [splitSet,mem_filter,mem_univ,true_and,fixed i ip iq] using hi
    exact ⟨z,hz,fun y hy ↦ low.trans (minimum y hy),clique.subset sub,(card_le_card sub).trans size,grid⟩
  · refine ⟨a,ha,minimum,clique,size,fun i ↦ four_of_twice ?_⟩
    by_cases hi : i ∈ splitSet w a
    · have one : (splitSet w a).card ≤ 1 := by omega
      apply last_integral (fun j ↦ 2*(D*a j)) i
      · rwa [←mul_sum,←mul_sum,ha.2]
      · intro j ne
        exact twice (whole ha hw (fun hj ↦ ne ((card_le_one.mp one) _ hj _ hi)))
    · exact twice (whole ha hw hi)

/-- On any mass slice where the totals and capacities are multiples of (1/D), a
triangle-free graph has an optimal allocation on the (1/(4D)) grid, with split
vertices still forming a clique of size at most two. -/
theorem exists_min_grid (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (l r : V → Fin 4) {m D : ℝ} (x : V → ℝ) (hx : feasible w m x)
    (hw : ∀ i, Integral (D*w i)) (hm : Integral (D*m)) :
    ∃ z, feasible w m z ∧ (∀ y, feasible w m y → cost G w l r z ≤ cost G w l r y) ∧
      G.IsClique (splitSet w z) ∧ (splitSet w z).card ≤ 2 ∧ ∀ i, Integral (4*(D*z i)) :=
  exists_min_half_grid G tf w l r x hx hw (twice hm)

/-- Balanced integer weights always admit an optimal eighth-grid assignment. -/
theorem balanced_eighths (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℕ)
    (l r : V → Fin 4) :
    let W := fun i ↦ (w i : ℝ)
    ∃ z, feasible W ((∑ i, W i)/2) z ∧
      (∀ y, feasible W ((∑ i, W i)/2) y → cost G W l r z ≤ cost G W l r y) ∧
      G.IsClique (splitSet W z) ∧ (splitSet W z).card ≤ 2 ∧ ∀ i, Integral (8*z i) := by
  intro W
  let x (i : V) := W i/2
  have hx : feasible W ((∑ i, W i)/2) x := by
    refine ⟨⟨fun i ↦ by dsimp [x,W]; positivity,fun i ↦ ?_⟩,?_⟩
    · change (w i : ℝ)/2 ≤ w i
      linarith [Nat.cast_nonneg (α := ℝ) (w i)]
    · simp [x,sum_div]
  have raw (i : V) : Integral (W i) := ⟨w i,by simp [W]⟩
  obtain ⟨z,hz,optimal,c,n,grid⟩ := exists_min_grid G tf W l r x hx (D := 2)
    (fun i ↦ imul (show Integral 2 from ⟨2,by norm_num⟩) (raw i))
    (by convert isum W raw using 1;ring)
  exact ⟨z,hz,optimal,c,n,fun i ↦ by convert grid i using 1;ring⟩

/-- If the integer mass is even, the balanced optimum lies on the quarter grid. -/
theorem balanced_quarters (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℕ)
    (even : Even (∑ i, w i)) (l r : V → Fin 4) :
    let W := fun i ↦ (w i : ℝ)
    ∃ z, feasible W ((∑ i, W i)/2) z ∧
      (∀ y, feasible W ((∑ i, W i)/2) y → cost G W l r z ≤ cost G W l r y) ∧
      G.IsClique (splitSet W z) ∧ (splitSet W z).card ≤ 2 ∧ ∀ i, Integral (4*z i) := by
  intro W
  let x (i : V) := W i/2
  have hx : feasible W ((∑ i, W i)/2) x := by
    refine ⟨⟨fun i ↦ by dsimp [x,W]; positivity,fun i ↦ ?_⟩,?_⟩
    · change (w i : ℝ)/2 ≤ w i
      linarith [Nat.cast_nonneg (α := ℝ) (w i)]
    · simp [x,sum_div]
  obtain ⟨k,eq⟩ := even
  have total : ∑ i, W i = (k:ℝ)+k := by dsimp [W]; exact_mod_cast eq
  have raw (i : V) : Integral (W i) := ⟨w i,by simp [W]⟩
  obtain ⟨z,hz,optimal,c,n,grid⟩ := exists_min_grid G tf W l r x hx (D := 1)
    (fun i ↦ by simpa using raw i)
    (by refine ⟨k,?_⟩; rw [one_mul,total];push_cast;ring)
  exact ⟨z,hz,optimal,c,n,fun i ↦ by simpa using grid i⟩

/-- Every integer weighting admits a balanced global optimum on the quarter grid. -/
theorem balanced_quarters_all (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℕ)
    (l r : V → Fin 4) :
    let W := fun i ↦ (w i : ℝ)
    ∃ z, feasible W ((∑ i, W i)/2) z ∧
      (∀ y, feasible W ((∑ i, W i)/2) y → cost G W l r z ≤ cost G W l r y) ∧
      G.IsClique (splitSet W z) ∧ (splitSet W z).card ≤ 2 ∧ ∀ i, Integral (4*z i) := by
  intro W
  let x (i : V) := W i/2
  have hx : feasible W ((∑ i, W i)/2) x := by
    refine ⟨⟨fun i ↦ by dsimp [x,W]; positivity,fun i ↦ ?_⟩,?_⟩
    · change (w i : ℝ)/2 ≤ w i
      linarith [Nat.cast_nonneg (α := ℝ) (w i)]
    · simp [x,sum_div]
  have raw (i : V) : Integral (W i) := ⟨w i,by simp [W]⟩
  obtain ⟨z,hz,optimal,c,n,grid⟩  := exists_min_half_grid G tf W l r x hx (D := 1)
    (fun i ↦ by simpa using raw i)
    (by convert isum W raw using 1;ring)
  exact ⟨z,hz,optimal,c,n,fun i ↦ by simpa using grid i⟩

namespace Sharp

/-- One edge and one isolated vertex with unit weights. -/
def graph : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j ↦ i=0 ∧ j=1)

def left : Fin 3 → Fin 4 := ![0,1,0]
def right : Fin 3 → Fin 4 := ![2,3,0]

private theorem formula (x : Fin 3 → ℝ) :
    cost graph (fun _ ↦ 1) left right x = 2*(x 0+x 1-2*x 0*x 1) := by
  unfold cost defect PrismCuts.errorMass
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, doubled, graph, SimpleGraph.fromRel,
    left, right, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp +decide
  ring

theorem triangle_free : graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
  change (a ≠ b ∧ ((a=0 ∧ b=1) ∨ (b=0 ∧ a=1))) at ab
  change (a ≠ c ∧ ((a=0 ∧ c=1) ∨ (c=0 ∧ a=1))) at ac
  change (b ≠ c ∧ ((b=0 ∧ c=1) ∨ (c=0 ∧ b=1))) at bc
  grind

private theorem lower (x : Fin 3 → ℝ) (hx : feasible (fun _ ↦ 1) (3/2) x) :
    3/4 ≤ cost graph (fun _ ↦ 1) left right x := by
  have mass := hx.2
  rw [Fin.sum_univ_three] at mass
  have l : 0 ≤ x 2 := hx.1.1 2
  have u : x 2 ≤ 1 := hx.1.2 2
  have lo : 0 ≤ x 0+x 1-1/2 := by linarith
  have hi : 0 ≤ 3/2-(x 0+x 1) := by linarith
  rw [formula]
  nlinarith only [mul_nonneg lo hi,sq_nonneg (x 0-x 1)]

/-- For these fixed labels, a quarter allocation attains 3/4; every balanced real allocation
costs at least 3/4 and every half-grid allocation costs at least 1. -/
theorem quarter_necessary :
    (∃ z : Fin 3 → ℝ, feasible (fun _ ↦ 1) (3/2) z ∧ (∀ i, Integral (4*z i)) ∧
      cost graph (fun _ ↦ 1) left right z=3/4) ∧
    (∀ x, feasible (fun _ ↦ 1) (3/2) x → 3/4 ≤ cost graph (fun _ ↦ 1) left right x) ∧
    (∀ x, feasible (fun _ ↦ 1) (3/2) x → (∀ i, Integral (2*x i)) →
      1 ≤ cost graph (fun _ ↦ 1) left right x) := by
  refine ⟨?_,lower,?_⟩
  · let z (i : Fin 3) : ℝ := if i=2 then 1 else 1/4
    have z0 : z 0=1/4 := if_neg (by decide)
    have z1 : z 1=1/4 := if_neg (by decide)
    have z2 : z 2=1 := if_pos rfl
    refine ⟨z,⟨⟨fun i ↦ ?_,fun i ↦ ?_⟩,?_⟩,fun i ↦ ?_,?_⟩
    · change 0 ≤ (if i=2 then (1:ℝ) else 1/4)
      split <;> norm_num
    · change (if i=2 then (1:ℝ) else 1/4) ≤ 1
      split <;> norm_num
    · rw [Fin.sum_univ_three,z0,z1,z2]; norm_num
    · dsimp only [z]
      split
      · exact ⟨4,by norm_num⟩
      · exact ⟨1,by norm_num⟩
    · rw [formula,z0,z1]; norm_num
  · intro x hx grid
    obtain ⟨i,hi⟩ := grid 0
    obtain ⟨j,hj⟩ := grid 1
    have base := lower x hx
    rw [formula] at base ⊢
    have formulaI : 2*(x 0+x 1-2*x 0*x 1) = (i:ℝ)+(j:ℝ)-(i:ℝ)*j := by
      rw [←hi,←hj]; ring
    rw [formulaI] at base ⊢
    have pos : (0:ℝ) < (i:ℝ)+(j:ℝ)-i*j := by linarith
    have intpos : (0:ℤ) < i+j-i*j := by exact_mod_cast pos
    exact_mod_cast (show (1:ℤ) ≤ i+j-i*j by omega)

end Sharp

#print axioms Sharp.quarter_necessary
#print axioms exists_min_half_grid
#print axioms balanced_quarters_all
#print axioms curvature
#print axioms curvature_le
#print axioms exists_min_grid
#print axioms balanced_eighths
#print axioms balanced_quarters
end Erdos23.PrismGrid
