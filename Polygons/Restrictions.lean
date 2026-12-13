import Polygons.Even
import Polygons.FixedPower
import Polygons.Move
import Polygons.Small
import Polygons.Orders

/-! Necessary arithmetic bounds on the orders of a proper triple crossing. -/
namespace Polygons

private theorem move_forbidden {N m k l q : ℕ} {p : ℂ} (hN : 0 < N)
    (hm : 4 ≤ m) (hk : 3 ≤ k) (hkl : k < l)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l)
    (mn : m ∣ N) (kn : k ∣ N) (ln : l ∣ N)
    (minimal : ∀ X, m ∣ X → k ∣ X → l ∣ X → N ∣ X)
    (hq : q.Prime) (large : 3 ≤ q ∨ q ∣ N/q)
    (qk : q ∣ N/k) (ql : q ∣ N/l) : False := by
  obtain ⟨d,σ,h₁,h₂,hs,a,b⟩ := make_move hN hm hk hkl pk pl mn kn ln minimal hq large qk ql
  obtain ⟨h₃,h₄⟩ := (fixed_power (by omega) pm h₁ h₂ hs).resolve_left a
  exact b.elim (· h₃) h₄

theorem triple_restrictions {m k l : ℕ} {p : ℂ}
    (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (pm : p ∈ boundary 0 m) (pk : p ∈ boundary 0 k) (pl : p ∈ boundary 0 l) :
    (1:ℝ)/m + 1/k + 1/l ≤ 1/7 ∧ ∃ q : ℕ, Nat.Prime q ∧ 7 ≤ q ∧ q ∣ Nat.lcm m (Nat.lcm k l) := by
  let N := Nat.lcm m (Nat.lcm k l)
  have hN : 0 < N := Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
  have mn : m ∣ N := Nat.dvd_lcm_left _ _
  have kn : k ∣ N := (Nat.dvd_lcm_left k l).trans (Nat.dvd_lcm_right _ _)
  have ln : l ∣ N := (Nat.dvd_lcm_right k l).trans (Nat.dvd_lcm_right _ _)
  have f : ∀ X, m ∣ X → k ∣ X → l ∣ X → N ∣ X :=
    fun _ a b c ↦ Nat.lcm_dvd a (Nat.lcm_dvd b c)
  have bound (q : ℕ) (hq : q.Prime) (big : 3 ≤ q ∨ q ∣ N/q) :
      (q ∣ N/m → q ∣ N/k → False) ∧ (q ∣ N/m → q ∣ N/l → False) ∧
      (4 ≤ m → q ∣ N/k → q ∣ N/l → False) := by
    exact ⟨move_forbidden hN (by omega) hm hmk pl pm pk ln mn kn (fun x c a b ↦ f x a b c)
      hq big, move_forbidden hN (by omega) hm (hmk.trans hkl) pk pm pl kn mn ln
      (fun x b a c ↦ f x a b c) hq big,
      fun h ↦ move_forbidden hN h (by omega) hkl pm pk pl mn kn ln f hq big⟩
  have nmk := crossing_nodiv hm hmk pm pk
  have nml := crossing_nodiv hm (hmk.trans hkl) pm pl
  have nkl := crossing_nodiv (by omega) hkl pk pl
  have h6 := small_exclude hm hmk hkl hN mn kn ln nmk nml nkl bound
  have half : (1:ℝ)/m + 1/k + 1/l ≤ 1/2 := by
    have b : (1:ℝ)/m ≤ 1/6 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h6)
    linarith [narrow (by omega) hmk,narrow (by omega) hkl]
  have nf := no_four_half hm hmk hkl pm pk pl half
  apply order_bounds hN hm hmk hkl mn kn ln (grid_three hm hmk hkl pm pk pl hN mn kn ln) nf
  intro q hq big
  obtain ⟨a,b,c⟩ := bound q hq (Or.inl big)
  rintro (⟨d,e⟩|⟨d,e⟩|⟨d,e⟩)
  · exact a d e
  · exact b d e
  · exact c (by omega) d e

end Polygons
