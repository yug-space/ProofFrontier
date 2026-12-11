import SeparatorSixData
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic

/-! Exact sign-energy lower bound for the product of the Hoffman–Singleton graph and K₃. -/
open Finset
namespace Erdos23.SeparatorSix
abbrev Vec := I → ℝ
private def A (i j : I) : ℝ := (aN i j : ℝ)
private noncomputable def act (x : Vec) (i : I) := ∑ j, A i j*x j
private noncomputable def dot (x y : Vec) : ℝ := ∑ i, x i*y i
private noncomputable def form (x y : Vec) : ℝ := dot x (act y)
private noncomputable def normSq (x : Vec) : ℝ := dot x x
private noncomputable def total (x : Vec) : ℝ := ∑ i, x i

private theorem sym (i j : I) : A i j = A j i := by simp only [A,aN,hs_symm i j]
private theorem row (i : I) : ∑ j, A i j=7 := by unfold A;exact_mod_cast hs_rows i
private theorem square (i j : I) : (∑ k, A i k*A k j) = (if i=j then 6 else 0)+1-A i j := by
  apply eq_sub_of_add_eq
  have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (hs_square i j)
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at h
  exact h

private theorem adjoint (x y : Vec) : dot (act x) y=dot x (act y) := by
  unfold dot act
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [sym i j];ring

private theorem act_act (x : Vec) (i : I) : act (act x) i=6*x i-act x i+total x := by
  unfold act
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,square,sub_mul,add_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_add_distrib]
  simp [total]
  ring

private theorem total_act (x : Vec) : total (act x)=7*total x := by
  unfold total act
  rw [sum_comm]
  simp only [←sum_mul]
  have col (i : I) : ∑ j, A j i=7 := by simpa only [sym _ i] using row i
  simp only [col,mul_sum]

private theorem square_act (x : Vec) : normSq (act x)=6*normSq x-form x x+(total x)^2 := by
  unfold normSq form
  rw [adjoint]
  unfold dot
  simp only [act_act,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul]
  have coeff (i : I) : x i*(6*x i)=6*(x i*x i) := by ring
  simp only [coeff,←mul_sum,total,sq]

private theorem shiftedNorm (x : Vec) (t : ℝ) :
    normSq (fun i ↦ act x i+t*x i) = normSq (act x)+2*t*form x x+t^2*normSq x := by
  unfold normSq form dot
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem cauchy (x : Vec) : (total x)^2 ≤ 50*normSq x := by
  simpa [total,normSq,dot,sq] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := x))

private theorem compressed (x : Vec) (t : ℝ) :
    ((7+t)*total x)^2 ≤ 50*(6*normSq x-form x x+(total x)^2+2*t*form x x+t^2*normSq x) := by
  have h := cauchy (fun i ↦ act x i + t*x i)
  rw [shiftedNorm,square_act] at h
  have sum' : total (fun i ↦ act x i+t*x i) = (7+t)*total x := by
    unfold total
    rw [sum_add_distrib,←mul_sum]
    change total (act x) + t*total x = (7+t)*total x
    rw [total_act]
    ring
  simpa only [sum'] using h

private theorem lowerH (x : Vec) : -(3*normSq x) ≤ form x x := by
  nlinarith only [compressed x 3,sq_nonneg (total x)]
private theorem upperH (x : Vec) : form x x ≤ 2*normSq x+(total x)^2/10 := by
  nlinarith only [compressed x (-2)]

private theorem form_symm (x y : Vec) : form x y=form y x := by
  unfold form
  rw [← adjoint]
  simp [dot,mul_comm]

private theorem fadd (x y z : Vec) : form (x+y) z=form x z+form y z := by
  simp [form,dot,add_mul,sum_add_distrib]
private theorem fsub (x y z : Vec) : form (x-y) z=form x z-form y z := by
  simp [form,dot,sub_mul,sum_sub_distrib]
private theorem gadd (x y z : Vec) : form x (y+z)=form x y+form x z := by
  rw [form_symm,fadd,form_symm y x,form_symm z x]
private theorem gsub (x y z : Vec) : form x (y-z)=form x y-form x z := by
  rw [form_symm,fsub,form_symm y x,form_symm z x]

private theorem spreadNorm (x y z : Vec) :
    normSq (x+y+z)+normSq (x-y)+normSq (x-z)+normSq (y-z) = 3*(normSq x+normSq y+normSq z) := by
  unfold normSq dot
  simp only [mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

private theorem spreadForm (x y z : Vec) :
    2*form (x+y+z) (x+y+z)-form (x-y) (x-y)-form (x-z) (x-z)-form (y-z) (y-z) =
      6*(form x y+form x z+form y z) := by
  simp only [fadd,fsub,gadd,gsub]
  rw [form_symm y x,form_symm z x,form_symm z y];ring

private theorem tsub (x y : Vec) : total (x-y)=total x-total y := by simp [total,sum_sub_distrib]

private theorem spread (a b c : ℝ) (ha : -50≤a ∧ a≤50) (hb : -50≤b ∧ b≤50) (hc : -50≤c ∧ c≤50) :
    (a-b)^2+(a-c)^2+(b-c)^2 ≤ 20000 := by
  have ordered (x y z : ℝ) (low : -50≤x) (high : z≤50) (xy : x≤y) (yz : y≤z) :
      (x-y)^2+(x-z)^2+(y-z)^2 ≤ 20000 := by
    have h := mul_nonneg (show 0 ≤ 100-(z-x) by linarith) (show 0 ≤ 100+(z-x) by linarith)
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr yz)]
  rcases le_total a b with ab|ab <;> rcases le_total b c with bc|bc <;> rcases le_total a c with ac|ac <;>
    first | nlinarith only [ordered a b c ha.1 hc.2 ab bc]
          | nlinarith only [ordered a c b ha.1 hb.2 ac bc]
          | nlinarith only [ordered b a c hb.1 hc.2 ab ac]
          | nlinarith only [ordered b c a hb.1 ha.2 bc ac]
          | nlinarith only [ordered c a b hc.1 hb.2 ac ab]
          | nlinarith only [ordered c b a hc.1 ha.2 bc ab]

/-- Every sign assignment on the three layers has total signed edge weight at least
−1550/3, counting each edge once. -/
private theorem product_energy (x y z : Vec) (nx : normSq x=50) (ny : normSq y=50) (nz : normSq z=50)
    (tx : -50≤total x ∧ total x≤50) (ty : -50≤total y ∧ total y≤50)
    (tz : -50≤total z ∧ total z≤50) : -1550 ≤ 3*(form x y+form x z+form y z) := by
  let S := (total (x-y))^2+(total (x-z))^2+(total (y-z))^2
  have size : S ≤ 20000 := by simpa [S,tsub] using spread _ _ _ tx ty tz
  dsimp only [S] at size
  nlinarith only [spreadForm x y z,spreadNorm x y z,lowerH (x+y+z),upperH (x-y),
    upperH (x-z),upperH (y-z),cauchy (x-y),cauchy (x-z),cauchy (y-z),size,nx,ny,nz]

private noncomputable def sign (b : I → Bool) (i : I) : ℝ := if b i then 1 else -1

private theorem sign_norm (b : I → Bool) : normSq (sign b)=50 := by
  have each (i : I) : sign b i * sign b i = 1 := by cases h : b i <;> simp [sign,h]
  simp [normSq,dot,each]

private theorem sign_total (b : I → Bool) : -50≤total (sign b) ∧ total (sign b)≤50 := by
  have lo (i : I) : (-1 : ℝ) ≤ sign b i := by cases h : b i <;> simp [sign,h]
  have hi (i : I) : sign b i ≤ (1 : ℝ) := by cases h : b i <;> simp [sign,h]
  exact ⟨by simpa [total] using sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ lo i),
    by simpa [total] using sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ hi i)⟩

def pairLoss (b c : I → Bool) : ℕ := ∑ i, ∑ j, if he i j = true ∧ b i = c j then 1 else 0

private theorem signed_pair (b c : I → Bool) :
    2*(pairLoss b c : ℝ)=350+form (sign b) (sign c) := by
  have point (i j : I) : 2*(if he i j = true ∧ b i = c j then (1 : ℝ) else 0) =
      A i j + sign b i * (A i j * sign c j) := by
    cases h : he i j <;> cases u : b i <;> cases v : c j <;> norm_num [A,aN,sign,h,u,v]
  have mass : (∑ i : I, ∑ j : I, A i j) = 350 := by norm_num [row]
  unfold pairLoss form dot act
  push_cast
  rw [←mass]
  simp only [mul_sum,point,sum_add_distrib]

/-- Number of monochromatic product edges. Each of the three pairs of layers occurs once. -/
def productLoss (c : Fin 3 → I → Bool) : ℕ :=
  pairLoss (c 0) (c 1)+pairLoss (c 0) (c 2)+pairLoss (c 1) (c 2)

theorem product_loss_ge (c : Fin 3 → I → Bool) : 267 ≤ productLoss c := by
  have bound := product_energy _ _ _ (sign_norm (c 0)) (sign_norm (c 1)) (sign_norm (c 2))
    (sign_total _) (sign_total _) (sign_total _)
  have r : (800 : ℝ) ≤ 3*(productLoss c : ℝ) := by
    unfold productLoss
    push_cast
    linarith only [bound,signed_pair (c 0) (c 1),signed_pair (c 0) (c 2),signed_pair (c 1) (c 2)]
  have n : 800 ≤ 3*productLoss c := by exact_mod_cast r
  omega

#print axioms product_loss_ge
end Erdos23.SeparatorSix
