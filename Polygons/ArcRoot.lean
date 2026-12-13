import Polygons.Lift
import Polygons.SixAlgebra
import Polygons.Seventh

/-! Six roots of unity obtained from three concurrently crossing sides. -/
namespace Polygons
noncomputable section

private theorem six_unity {A B C D E F R : ℂ} {N : ℕ}
    (a : A^N=1) (b : B^N=1) (c : C^N=1) (d : D^N=1) (e : E^N=1) (f : F^N=1)
    (sq : R^2 = A*B*C*D*E*F) : ∀ i, (six A B C D E F R i)^(2*N)=1 := by
  have s : R^(2*N)=1 := by rw [pow_mul, sq]; simp only [mul_pow,a,b,c,d,e,f,one_mul]
  have a' := pow_up a (Nat.dvd_mul_left N 2)
  have b' := pow_up b (Nat.dvd_mul_left N 2)
  have c' := pow_up c (Nat.dvd_mul_left N 2)
  have d' := pow_up d (Nat.dvd_mul_left N 2)
  have e' := pow_up e (Nat.dvd_mul_left N 2)
  have f' := pow_up f (Nat.dvd_mul_left N 2)
  intro i
  fin_cases i <;> simp [six,div_pow,mul_pow,a',b',c',d',e',f',s]

private theorem six_arc {x y z u v w θ : ℝ}
    (hu : x < θ ∧ θ < x+u) (hv : y < θ ∧ θ < y+v) (hw : z < θ ∧ θ < z+w)
    (s : u+v+w ≤ 1/7) :
    ∀ i, ∃ a : ℝ, |a| < 1/14 ∧
      six (pt x) (pt (x+u)) (pt y) (pt (y+v)) (pt z) (pt (z+w))
        (pt (x+u/2+(y+v/2)+(z+w/2))) i = pt a := by
  intro i
  have e : x+u/2+(y+v/2)+(z+w/2) = y+v/2+(z+w/2)+(x+u/2) := by ring
  have f : x+u/2+(y+v/2)+(z+w/2) = z+w/2+(x+u/2)+(y+v/2) := by ring
  fin_cases i
  · exact short_term hu hv hw s (Or.inl rfl)
  · exact short_term hu hv hw s (Or.inr rfl)
  · rw [e]
    exact short_term hv hw hu (by linarith) (Or.inl rfl)
  · rw [e]
    exact short_term hv hw hu (by linarith) (Or.inr rfl)
  · rw [f]
    exact short_term hw hu hv (by linarith) (Or.inl rfl)
  · rw [f]
    exact short_term hw hu hv (by linarith) (Or.inr rfl)

private theorem six_non {m k l N q : ℕ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hN : N = Nat.lcm m (Nat.lcm k l)) (h : 0 < N) (hq : q.Prime) (hh : 7 ≤ q)
    (hd : q ∣ N) (x y z : ℝ) (R : ℂ) :
    ∃ i, six (pt x) (pt (x+1/(m:ℝ))) (pt y) (pt (y+1/(k:ℝ))) (pt z)
      (pt (z+1/(l:ℝ))) R i ^ (2*N/q) ≠ 1 := by
  by_contra! hn
  have md := order_from_pair (d := 2*N/q) (x := x) (B := pt y) (C := pt (y+1/(k:ℝ)))
    (R := R) hm (hn 0) (hn 1)
  have kd := order_from_pair (d := 2*N/q) (x := y) (B := pt z) (C := pt (z+1/(l:ℝ)))
    (R := R) hk (hn 2) (hn 3)
  have ld := order_from_pair (d := 2*N/q) (x := z) (B := pt x) (C := pt (x+1/(m:ℝ)))
    (R := R) hl (hn 4) (hn 5)
  have d : N ∣ 2*N/q := (dvd_of_eq hN).trans (Nat.lcm_dvd md (Nat.lcm_dvd kd ld))
  have pos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < 2*N) (dvd_mul_of_dvd_right hd 2)) hq.pos
  have le := Nat.le_of_dvd pos d
  have lt : 2*N/q < N := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by nlinarith)
  omega

theorem exclude_short_triple {m k l : ℕ} {p : ℂ}
    (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (s : (1:ℝ)/m + 1/k + 1/l ≤ 1/7)
    (large : ∃ q : ℕ, Nat.Prime q ∧ 7 ≤ q ∧ q ∣ Nat.lcm m (Nat.lcm k l)) : False := by
  let N := Nat.lcm m (Nat.lcm k l)
  have dm : m ∣ N := Nat.dvd_lcm_left _ _
  have dk : k ∣ N := (Nat.dvd_lcm_left k l).trans (Nat.dvd_lcm_right _ _)
  have dl : l ∣ N := (Nat.dvd_lcm_right k l).trans (Nat.dvd_lcm_right _ _)
  have h₁ : 0 < m := by omega
  have h₂ : 0 < k := by omega
  have h₃ : 0 < l := by omega
  have hN : 0 < N := Nat.lcm_pos h₁ (Nat.lcm_pos h₂ h₃)
  obtain ⟨q,hq,h7,hd⟩ := large
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨x,px,ax,hx⟩ := lift_edge hm dm pm
  obtain ⟨y,py,ay,hy⟩ := lift_edge (by omega) dk pk
  obtain ⟨z,pz,az,hz⟩ := lift_edge (by omega) dl pl
  have a12 := narrow h₁ hmk
  have a13 := narrow h₁ (hmk.trans hkl)
  have a23 := narrow h₂ hkl
  have b1 := short_width hm
  have b2 := a12.le.trans b1
  have d12 := crossing_endpoints_ne (by positivity) a12 b1 px py
  have d13 := crossing_endpoints_ne (by positivity) a13 b1 px pz
  have d23 := crossing_endpoints_ne (by positivity) a23 b2 py pz
  have n12 := crossing_slopes_ne (by positivity) a12 b1 px py
  have n13 := crossing_slopes_ne (by positivity) a13 b1 px pz
  have n23 := crossing_slopes_ne (by positivity) a23 b2 py pz
  have sq := square_center x y z (1/(m:ℝ)) (1/(k:ℝ)) (1/(l:ℝ))
  obtain ⟨gone,eq,sep⟩ := six_algebra (pt_nz _) sq (chord_relation px) (chord_relation py)
    (chord_relation pz) n12 n13 n23 d12 d13 d23
  have last (i : ℕ) (t : ℝ) (a : pt t ^ N = 1) (hi : 0 < i) (di : i ∣ N) :
      pt (t + 1/(i:ℝ)) ^ N = 1 := by
    rw [pt_add, mul_pow, a, one_mul]
    exact ((primitive_step i hi).pow_eq_one_iff_dvd N).mpr di
  have un := six_unity ax (last m x ax h₁ dm) ay (last k y ay h₂ dk) az (last l z az h₃ dl) sq
  exact six_short (by positivity : 0 < 2*N) h7 (dvd_mul_of_dvd_right hd 2) _ un gone
    (six_non h₁ h₂ h₃ rfl hN hq h7 hd x y z _) eq (six_arc hx hy hz s) sep

end
end Polygons
