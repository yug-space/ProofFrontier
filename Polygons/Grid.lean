import Polygons.Lines
import Polygons.Power

/-! Every proper triple on a common vertex grid has at least two interior grid points
on its shortest open arc. -/
noncomputable section
namespace Polygons

theorem step_start (m i : ℕ) :
    start 0 m i + 1/(m:ℝ) = start 0 m (i+1) := by
  simp only [start, add_zero, Nat.cast_add, Nat.cast_one, add_div]

theorem short_width {m : ℕ} (hm : 3 ≤ m) : 1/(m:ℝ) ≤ 1/3 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)

theorem narrow {m k : ℕ} (hm : 0 < m) (hmk : m < k) : 1/(k:ℝ) < 1/(m:ℝ) :=
  one_div_lt_one_div_of_lt (by exact_mod_cast hm) (by exact_mod_cast hmk)

theorem grid_start {m N : ℕ} (hm : 0 < m) (d : m ∣ N) (i : ℕ) :
    (N:ℝ) * start 0 m i = ((N/m : ℕ) : ℝ)*i := by
  have h : (N:ℝ) = ((N/m : ℕ) : ℝ) * (m:ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel d).symm
  unfold start
  rw [add_zero, h]
  field_simp

theorem grid_slot {m k N : ℕ} (hm : 0 < m) (hk : 0 < k) (hN : 0 < N)
    (dm : m ∣ N) (dk : k ∣ N) (i j : ℕ)
    (hi : inside (start 0 k j) (1/(k:ℝ)) (start 0 m i)) :
    ∃ b : ℤ, 0 < b ∧ b < (N/k : ℕ) ∧
      pt (start 0 m i) = pt (start 0 k j + b/N) := by
  obtain ⟨z,h₁,h₂⟩ := hi
  let b : ℤ := ((N/m : ℕ) : ℤ)*i + (N:ℤ)*z - ((N/k : ℕ) : ℤ)*j
  have he : (b:ℝ) = N * (start 0 m i + z - start 0 k j) := by
    rw [mul_sub, mul_add, grid_start hm dm, grid_start hk dk]
    simp only [b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hb : 0 < (b:ℝ) := he.symm ▸ mul_pos hn (sub_pos.mpr h₁)
  have hb' : (b:ℝ) < ((N/k : ℕ) : ℝ) := by
    rw [he]
    calc
      _ < (N:ℝ)*(1/k) := mul_lt_mul_of_pos_left (by linarith) hn
      _ = ((N/k : ℕ) : ℝ) := by simpa [start] using grid_start hk dk 1
  refine ⟨b,by exact_mod_cast hb,by apply (Int.cast_lt (R := ℝ)).mp; rw [Int.cast_natCast]; exact hb',?_⟩
  rw [he, mul_div_cancel_left₀ _ hn.ne', add_sub_cancel, pt_add_int]

theorem endpoint_inside {m k i j : ℕ} {p : ℂ} (hm : 3 ≤ m) (hmk : m < k)
    (hm' : p ∈ edge (start 0 m i) (1/(m:ℝ)))
    (hk' : p ∈ edge (start 0 k j) (1/(k:ℝ))) :
    ∃ a : ℕ, (a = i ∨ a = i+1) ∧ inside (start 0 k j) (1/(k:ℝ)) (start 0 m a) := by
  have hpk : 0 < k := by omega
  have := (crossing_iff (by positivity) (narrow (by omega) hmk) (short_width hm)).mp ⟨p,hm',hk'⟩
  rw [step_start] at this
  exact this.elim (fun h ↦ ⟨i,Or.inl rfl,h⟩) (fun h ↦ ⟨i+1,Or.inr rfl,h⟩)

theorem crossing_nodiv {m k : ℕ} {p : ℂ} (hm : 3 ≤ m) (hmk : m < k)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) : ¬m ∣ k := by
  rintro h
  obtain ⟨i,ha⟩ := pm
  obtain ⟨j,hb⟩ := pk
  obtain ⟨a,_,hi⟩ := endpoint_inside hm hmk ha hb
  obtain ⟨b,h₁,h₂,_⟩ := grid_slot (by omega) (by omega) (by omega) h dvd_rfl a j hi
  rw [Nat.div_self (by omega)] at h₂
  omega

theorem grid_three {m k l N : ℕ} {p : ℂ}
    (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (hN : 0 < N) (dm : m ∣ N) (dk : k ∣ N) (dl : l ∣ N) :
    3 ≤ N/l := by
  by_contra! H
  obtain ⟨i,ha⟩ := pm
  obtain ⟨j,hb⟩ := pk
  obtain ⟨t,hc⟩ := pl
  obtain ⟨a,h₁,hi⟩ := endpoint_inside hm (hmk.trans hkl) ha hc
  obtain ⟨b,h₂,hj⟩ := endpoint_inside (by omega) hkl hb hc
  obtain ⟨u,hu,hu',eu⟩ := grid_slot (by omega) (by omega) hN dm dl a t hi
  obtain ⟨v,hv,hv',ev⟩ := grid_slot (by omega) (by omega) hN dk dl b t hj
  have eq : u = v := by omega
  have clash : pt (start 0 m a) = pt (start 0 k b) := by rw [eu,ev,eq]
  have hpk : 0 < k := by omega
  have sep := crossing_endpoints_ne (by positivity) (narrow (by omega) hmk) (short_width hm) ha hb
  simp only [step_start] at sep
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> tauto

end Polygons
