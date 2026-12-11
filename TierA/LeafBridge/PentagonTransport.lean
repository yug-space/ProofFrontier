import PentagonBias

/-! Averaging a root and one neighbor controls the exterior of a pentagon-free graph.
The exact two-endpoint identity keeps the second moment of the weighted degrees. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PentagonTransport
open WeightedExtremum IndependentFace WeightedNeighborhood PentagonTransversal
variable {V : Type} [Fintype V]

/-- Fraction of the squared unit mass outside a remainder of size at most one minus t. -/
def gain (t : ℝ) : ℝ := 2*t-t^2

/-- The symmetrized change from sampling an endpoint to sampling one of its neighbors. -/
theorem pair_identity {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    (gain (x+y)-gain (2*x))/x + (gain (x+y)-gain (2*y))/y =
      (x-y)^2*(2-x-y)/(x*y) := by
  unfold gain
  field_simp
  ring

/-- Each bound Q at a root may depend on the sum of the root degree and an
arbitrary neighbor degree. After averaging, twice the root degree suffices. -/
theorem transport (G : SimpleGraph V) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V)
    (positive : ∀ i, 0<w i → 0<deg G w i) (a : ℝ) (an : 0≤a) (Q : V → ℝ)
    (localBound : ∀ i j, G.Adj i j → a*gain (deg G w i+deg G w j)≤Q i) :
    a*(∑ i, w i*gain (2*deg G w i)) ≤ ∑ i, w i*Q i := by
  let d := deg G w
  let M (i j : V) := w i*adj G i j*w j
  let q (i : V) := Q i-a*gain (2*d i)
  let t (i j : V) := M i j*(q i/d i)
  have sym (i j : V) : M i j=M j i := by
    dsimp [M]; rw [show adj G i j=adj G j i by simp [adj,G.adj_comm i j]]; ring
  have upper (i) : d i≤1 := by
    apply (sum_le_sum (s := univ) (f := fun j ↦ adj G i j*w j) (g := w) ?_).trans_eq hw.2
    intro j _
    by_cases e : G.Adj i j <;> simp [adj,e,hw.1]
  have point (i j : V) : 0≤t i j+t j i := by
    by_cases e : G.Adj i j
    · rcases (hw.1 i).eq_or_lt with z|wi
      · simp [t,M,←z]
      rcases (hw.1 j).eq_or_lt with z|wj
      · simp [t,M,←z]
      have hi := positive i wi
      have hj := positive j wj
      have corr := pair_identity hi hj
      have nonneg : 0≤(d i-d j)^2*(2-d i-d j)/(d i*d j) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [upper i,upper j])) (mul_pos hi hj).le
      change (gain (d i+d j)-gain (2*d i))/d i + (gain (d i+d j)-gain (2*d j))/d j = _ at corr
      have budget := mul_nonneg an (show 0≤(gain (d i+d j)-gain (2*d i))/d i +
          (gain (d i+d j)-gain (2*d j))/d j from corr.trans_ge nonneg)
      have qi := div_nonneg (sub_nonneg.mpr (localBound i j e)) hi.le
      have qj := div_nonneg (sub_nonneg.mpr (localBound j i e.symm)) hj.le
      change 0≤(Q j-a*gain (d j+d i))/d j at qj
      rw [add_comm (d j) (d i)] at qj
      change 0≤(Q i-a*gain (d i+d j))/d i at qi
      have alg : 0≤ q i/d i+q j/d j := by
        dsimp [q]
        simp only [div_eq_mul_inv] at *
        nlinarith only [budget,qi,qj]
      change 0≤M i j*(q i/d i)+M j i*(q j/d j)
      rw [←sym i j,←mul_add]
      exact mul_nonneg (by simp [M,adj,e,wi.le,wj.le,mul_nonneg]) alg
    · have ne : ¬G.Adj j i := fun h ↦ e h.symm
      simp [t,M,adj,e,ne]
  have row (i : V) : (∑ j, t i j)=w i*q i := by
    have raw : (∑ j, M i j)=w i*d i := by
      simp only [M,d,deg,mul_assoc,←mul_sum]
    rw [show (∑ j, t i j)=(∑ j, M i j)*(q i/d i) by simp [t,sum_mul],raw]
    rcases (hw.1 i).eq_or_lt with z|wi
    · simp [←z]
    · have nz : d i≠0 := (positive i wi).ne'
      field_simp [nz]
  have sum := sum_nonneg (s := univ) (fun i _ ↦ sum_nonneg (s := univ) (fun j _ ↦ point i j))
  simp only [sum_add_distrib] at sum
  rw [sum_comm (f := fun i j ↦ t j i)] at sum
  simp only [row,q,mul_sub,sum_sub_distrib] at sum
  have mult : (∑ i, w i*(a*gain (2*d i)))=a*∑ i, w i*gain (2*d i) := by
    simp only [mul_sum]; apply sum_congr rfl; intros; ring
  rw [mult] at sum
  linarith

/-- Symmetry converts the average neighbor-degree sum into the second moment. -/
private theorem moment (G : SimpleGraph V) (w : V → ℝ) :
    (∑ i, w i*(∑ j, adj G i j*w j*deg G w j)) = ∑ j, w j*(deg G w j)^2 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ i, adj G j i*w i)*(w j*deg G w j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [show adj G i j=adj G j i by simp [adj,G.adj_comm i j]]
      ring
    _ = _ := by change deg G w j * _ = _; ring

/-- Average root tests with additive error. Their integrated error enters once,
weighted by root mass. -/
theorem moment_with_error {G : SimpleGraph V} (tf : G.CliqueFree 3)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (bp : 0<b) (err : V → ℝ)
    (root : ∀ i j, G.Adj i j → 8*b ≤ 5*form G (fun t ↦ decide (G.Adj i t)) w w -
      6*b*gain (deg G w i+deg G w j) + err i) :
    8*b+24*b*(density G w-∑ i, w i*(deg G w i)^2) ≤
      5*(density G w-2*∑ i, w i*(deg G w i)^2) + ∑ i, w i*err i := by
  let d := deg G w
  let μ := density G w
  let v := ∑ i, w i*(d i)^2
  let s (i : V) := ∑ j, adj G i j*w j*d j
  let Q (i : V) := 5*(μ-2*s i)-8*b+err i
  have pos (i) (wi : 0<w i) : 0<d i := by
    have h := PeakDegree.degree_lower peak i wi
    have eq : PeakDegree.degree G w i = d i := by
      simp only [d,PeakDegree.degree,deg,adj,ite_mul,one_mul,zero_mul]
    rw [eq] at h
    linarith
  have cost (i j) (e : G.Adj i j) : 6*b*gain (d i+d j)≤ Q i := by
    have h := root i j e
    rw [WeightedNeighborhood.rooted G tf w i] at h
    dsimp only [Q,μ,s,d]
    linarith only [h]
  have h := transport G w peak.1.1 pos (6*b) (by positivity) Q cost
  have rows (i) : w i*Q i = w i*(5*μ) - w i*s i*10 - w i*(8*b) + w i*err i := by dsimp [Q]; ring
  have gains (i) : w i*gain (2*d i) = w i*d i*4 - w i*(d i)^2*4 := by unfold gain; ring
  change 6*b*(∑ i, w i*gain (2*d i)) ≤ ∑ i, w i*Q i at h
  simp only [rows,gains,sum_add_distrib,sum_sub_distrib,←sum_mul,peak.1.1.2,one_mul] at h
  have mom : ∑ i, w i*s i=v := moment G w
  rw [mom] at h
  change 6*b*(μ*4-v*4) ≤ 5*μ - v*10 - 8*b + ∑ i, w i*err i at h
  change 8*b+24*b*(μ-v) ≤ 5*(μ-2*v) + ∑ i, w i*err i
  linarith only [h]

/-- At a positive pentagon-free extremum, the root tests hold with zero error. -/
theorem peak_moment {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) (bp : 0<b) :
    8*b+24*b*(density G w-∑ i, w i*(deg G w i)^2) ≤
      5*(density G w-2*∑ i, w i*(deg G w i)^2) := by
  simpa only [mul_zero,sum_const_zero,add_zero] using
    moment_with_error tf peak bp (fun _ ↦ 0) (fun i j e ↦ by
      simpa only [gain,add_zero] using PentagonBias.root_neighbor_cost tf free peak bp.le i j e)

/-- In every normalized weighted triangle-free, pentagon-free graph the minimum
ordered cut loss is strictly below 51/1000. -/
theorem peak_bound {G : SimpleGraph V} (tf : G.CliqueFree 3) (free : NoPentagon G)
    {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w) : b<51/1000 := by
  by_contra! above
  let d := deg G w
  let μ := density G w
  let v := ∑ i, w i*(d i)^2
  have upper (i) : d i≤1 := by
    apply (sum_le_sum (s := univ) (f := fun j ↦ adj G i j*w j) (g := w) ?_).trans_eq peak.1.1.2
    intro j _
    by_cases e : G.Adj i j <;> simp [adj,e,peak.1.1.1]
  have dnn (i) : 0≤d i := sum_nonneg fun j _ ↦ by
    by_cases e : G.Adj i j <;> simp [adj,e,peak.1.1.1]
  have gap : v≤μ := sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (dnn i) (sub_nonneg.mpr (upper i))]) (peak.1.1.1 i)
  have var := sum_nonneg (s := univ) (fun i _ ↦ mul_nonneg (peak.1.1.1 i) (sq_nonneg (d i-μ)))
  have expand (i) : w i*(d i-μ)^2=w i*(d i)^2-w i*d i*(2*μ)+w i*μ^2 := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←sum_mul,peak.1.1.2,one_mul] at var
  change 0≤v-μ*(2*μ)+μ^2 at var
  have h := peak_moment tf free peak (by linarith)
  change 8*b+24*b*(μ-v)≤5*(μ-2*v) at h
  have low := mul_nonneg (sub_nonneg.mpr above) (sub_nonneg.mpr gap)
  nlinarith only [above,h,low,var,sq_nonneg ((2*(10-24*(51/1000:ℝ)))*μ-(5-24*(51/1000:ℝ)))]

theorem uniform_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (free : NoPentagon G)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) : value G w < 51/1000 := by
  obtain ⟨b,z,h,peak⟩ := exists_optimal_peak G w hw
  exact h.trans_lt (peak_bound tf free peak)

#print axioms moment_with_error
#print axioms peak_moment
#print axioms peak_bound
#print axioms uniform_bound

#print axioms pair_identity
#print axioms transport
end Erdos23.PentagonTransport
