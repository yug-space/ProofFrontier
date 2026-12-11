import Blowup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace Erdos23.ChallengerTrace

/-- The two eigenvalues can differ. Their mean controls the potentially
positive mixed coefficient, and their difference contributes two squares. -/
theorem entry_bound (L u v : ℝ) (hL : 0 ≤ L) (hu : -L ≤ u) (hv : -L ≤ v) :
    (-(147*((u+v)/2)) - 45*L)*(L+u)*(L+v) ≤ 32*L*((u^2+v^2)/2) := by
  let x := -(u+v)/2
  have hxdef : -(147*((u+v)/2)) = 147*x := by dsimp [x]; ring
  rw [hxdef]
  have hU : 0 ≤ L+u := by linarith
  have hV : 0 ≤ L+v := by linarith
  rcases le_total (147*x - 45*L) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hU) hV).trans
      (by positivity)
  · have hx : 0 ≤ x := by linarith
    have hy : 0 ≤ L-x := by dsimp [x]; linarith
    have gm : (L+u)*(L+v) ≤ (L-x)^2 := by dsimp [x]; nlinarith only [sq_nonneg (u-v)]
    have second : x^2 ≤ (u^2+v^2)/2 := by dsimp [x]; nlinarith only [sq_nonneg (u-v)]
    have f := mul_nonneg (sq_nonneg (4*x-3*(L-x))) (show 0 ≤ 2*x+5*(L-x) by linarith only [hx,hy])
    have a := mul_le_mul_of_nonneg_left gm h
    have b := mul_le_mul_of_nonneg_left second (show 0 ≤ 32*L by positivity)
    nlinarith only [a,b,f]

private theorem contraction_sum {I : Type*} [Fintype I] (c : I → ℝ) (q : I → I → ℝ)
    (row : ∀ i, ∑ j, q i j ≤ 1) (col : ∀ j, ∑ i, q i j ≤ 1) :
    (∑ i, ∑ j, (c i ^ 2 + c j ^ 2) * q i j) ≤ 2 * ∑ i, c i ^ 2 := by
  have hrow : ∑ i, ∑ j, c i ^ 2 * q i j ≤ ∑ i, c i ^ 2 := by
    apply sum_le_sum; intro i _
    rw [← mul_sum]
    simpa using mul_le_mul_of_nonneg_left (row i) (sq_nonneg (c i))
  have hcol : ∑ i, ∑ j, c j ^ 2 * q i j ≤ ∑ j, c j ^ 2 := by
    rw [sum_comm]
    apply sum_le_sum; intro j _
    rw [← mul_sum]
    simpa using mul_le_mul_of_nonneg_left (col j) (sq_nonneg (c j))
  simp_rw [add_mul, sum_add_distrib]
  linarith only [hrow,hcol]

/-- q is the matrix of squared entries of the contraction obtained by
conjugating the cross block by the inverse square root of L+C on its support.
b contains the squared entries of the cross block in a C eigenbasis. -/
theorem trace_bound {I : Type*} [Fintype I] (L : ℝ) (c : I → ℝ) (b q : I → I → ℝ)
    (hL : 0 ≤ L) (hc : ∀ i, -L ≤ c i) (hq : ∀ i j, 0 ≤ q i j)
    (factor : ∀ i j, b i j = (L+c i)*(L+c j)*q i j)
    (row : ∀ i, ∑ j, q i j ≤ 1) (col : ∀ j, ∑ i, q i j ≤ 1) :
    (∑ i, ∑ j, (-(147*((c i+c j)/2)) - 45*L) * b i j) ≤ 32*L*∑ i, c i ^ 2 := by
  have each (i j : I) : (-(147*((c i+c j)/2)) - 45*L)*b i j ≤
      (16*L)*((c i ^ 2+c j ^ 2)*q i j) := by
    rw [factor]
    have h := mul_le_mul_of_nonneg_right (entry_bound L (c i) (c j) hL (hc i) (hc j)) (hq i j)
    linarith only [h]
  have all := sum_le_sum (s := (univ : Finset I)) (fun i _ ↦
    sum_le_sum (s := (univ : Finset I)) (fun j _ ↦ each i j))
  simp_rw [← mul_sum] at all
  have energy := mul_le_mul_of_nonneg_left (contraction_sum c q row col)
    (show 0 ≤ 16*L by positivity)
  linarith only [all,energy]

/-- Uniform margin for the graph-level energy inequality. -/
theorem margin (a b : ℝ) (lo : 4/25 ≤ a) (ab : a ≤ b) :
    (b-a)*(32*a*(1-a)+45*b*(1-b)) + 1/10 < 147*a*b^2 := by
  let l : ℝ := 4/25
  have hl : 0 ≤ l := by norm_num [l]
  have ha : 0 ≤ a := hl.trans lo
  have hb : 0 ≤ b := ha.trans ab
  have da : 0 ≤ a-l := sub_nonneg.mpr lo
  have lb : l ≤ b := le_trans lo ab
  have a2 := mul_le_mul ab ab ha hb
  have al := mul_le_mul ab lb hl hb
  have l2 := mul_le_mul lb lb hl hb
  let f (x : ℝ) := 147*x*b^2 - (b-x)*(32*x*(1-x)+45*b*(1-b))
  have monotone : f l ≤ f a := by
    have coeff : 0 ≤ 102*b^2+13*b+32*(a+l)*b+32*(a+l)-32*(a^2+a*l+l^2) := by
      nlinarith only [a2, al, l2, sq_nonneg b, hb, ha, hl, mul_nonneg (add_nonneg ha hl) hb]
    dsimp [f]
    nlinarith only [mul_nonneg da coeff]
  have base : 1/10 < f l := by
    dsimp [f,l]
    have cert := mul_nonneg (show 0 ≤ 45*b+108/25 by positivity) (sq_nonneg (b-11/30))
    nlinarith only [cert,hb]
  have h := lt_of_lt_of_le base monotone
  dsimp [f] at h
  linarith only [h]

/-- The orientation supplied by a balanced sign eigenvector can have
eigenvalue up to n/400 above the bottom. gap is twice that distance over n. -/
theorem near_bottom (a b gap : ℝ) (ab : a ≤ b) (hgap : 0 ≤ gap)
    (close : gap ≤ 1/200)
    (trace : 147*a*b^2 ≤ (b-a+gap)*(32*a*(1-a)+45*b*(1-b))) :
    a < 4/25 := by
  by_contra! lo
  have energy : 32*a*(1-a)+45*b*(1-b) ≤ 77/4 := by
    nlinarith only [sq_nonneg (a-1/2), sq_nonneg (b-1/2)]
  have h := mul_le_mul_of_nonneg_left energy hgap
  nlinarith only [h, trace, margin a b lo ab, close]

/-- A putative counterexample with a sign eigenvalue within n/400 of the
bottom must have normalized eigenvalue magnitude at least 1/18. The moment
hypothesis follows from the vanishing cubic adjacency trace. -/
theorem mean_lower (μ δ k : ℝ) (hL : 0 ≤ μ+δ) (hδ : δ ≤ 1/400)
    (hk : 4/25+μ ≤ k) (kcap : k ≤ 1) (moment : k^2 ≤ (μ+δ)*(1-k)) :
    1/18 ≤ μ := by
  by_contra! bad
  have hp : 0 ≤ μ+1/400 := by linarith only [hL,hδ]
  have d : 0 ≤ k-(4/25+μ) := sub_nonneg.mpr hk
  have sq := mul_nonneg d (show 0 ≤ k+(4/25+μ) by linarith only [hp,hk])
  have dis := mul_nonneg hp d
  have cap := mul_nonneg (sub_nonneg.mpr hδ) (sub_nonneg.mpr kcap)
  have mono := mul_nonneg (sub_nonneg.mpr bad.le)
    (show 0 ≤ 1-3*(4/25:ℝ)-1/400-2*(μ+1/18) by linarith only [bad])
  nlinarith only [sq,dis,cap,mono,moment]

/-- The variance correction dominates the triangle-free spectral radius p/2
of either sign class, with r=p/(1-p). This permits unequal class sizes. -/
theorem side_error (r d μ δ : ℝ) (hr : 0 ≤ r) (hd : 1/25 ≤ d)
    (hm : 1/18 ≤ μ) (hδ : δ ≤ 1/400) :
    r+(1+r)/500 < 2*(1+r)*((1+r)*(2+r)*d+(r^2/2+11*r/98+64/147)*μ-(57*r+83)*δ/147) := by
  have dpart := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ (1+r)*(2+r) by positivity)
  have mpart := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ r^2/2+11*r/98+64/147 by positivity)
  have gpart := mul_nonneg (sub_nonneg.mpr hδ)
    (show 0 ≤ (57*r+83)/147 by positivity)
  let A := (1+r)*(2+r)*d+(r^2/2+11*r/98+64/147)*μ-(57*r+83)*δ/147
  let low := (1+r)*(2+r)*(1/25:ℝ)+(r^2/2+11*r/98+64/147)*(1/18)-
    (57*r+83)*(1/400)/147
  have start : low ≤ A := by dsimp [low,A]; nlinarith only [dpart,mpart,gpart]
  have poly : r+(1+r)/500 < (2*(1+r))*low := by
    dsimp [low]
    nlinarith only [sq_nonneg (204318*r-144450), mul_nonneg hr (sq_nonneg r)]
  exact poly.trans_le (mul_le_mul_of_nonneg_left start (by positivity))

/-- Stability after correcting the local sign imbalance by a rank-four matrix.
gap bounds the normalized Rayleigh gap and eta bounds the Frobenius correction. -/
theorem approximate_gap (a b gap eta : ℝ) (ab : a ≤ b) (hg : 0 ≤ gap) (he : 0 ≤ eta)
    (small : gap ≤ 1/10000000000) (close : eta ≤ 6/100000)
    (trace : 147*a*b^2 ≤ (b-a+2*(gap+eta))*(32*a*(1-a)+45*b*(1-b))+972*eta) :
    a < 4/25 := by
  by_contra! lo
  have energy : 32*a*(1-a)+45*b*(1-b) ≤ 77/4 := by
    nlinarith only [sq_nonneg (a-1/2), sq_nonneg (b-1/2)]
  have h := mul_le_mul_of_nonneg_left energy (show 0 ≤ 2*(gap+eta) by positivity)
  nlinarith only [h,trace,margin a b lo ab,small,close]

#print axioms approximate_gap
#print axioms mean_lower
#print axioms side_error
#print axioms trace_bound
#print axioms near_bottom
end Erdos23.ChallengerTrace
