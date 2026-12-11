import Mathlib.Tactic
import Mathlib.Data.Finset.Max

/-! Two cuts suffice to certify an affine family of cut costs on a closed segment. -/
namespace Erdos23.IndependentPairMinimax
open Finset

variable {C : Type*}

/-- If a single mixed cut meets both endpoint targets, one of its two constituent
cuts meets the target at every interpolation parameter. -/
private theorem from_mixture {A B : C → ℝ} {K : ℝ} {c d : C} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (ha : p*A c+(1-p)*A d ≤ K) (hb : p*B c+(1-p)*B d ≤ K)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ∃ x, (1-t)*A x+t*B x ≤ K := by
  by_contra! bad
  have av := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)
  let cost := fun x ↦ (1-t)*A x+t*B x
  have mix : p*cost c+(1-p)*cost d ≤ K := by
    dsimp [cost]
    linear_combination av
  have floor := lt_min (bad c) (bad d)
  have low := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (cost c) (cost d)) hp.1)
    (mul_le_mul_of_nonneg_left (min_le_right (cost c) (cost d)) (sub_nonneg.mpr hp.2))
  change K < min (cost c) (cost d) at floor
  nlinarith only [low,mix,floor]

/-- Every interpolated instance has a cut of cost at most K if and only if some
mixture supported on at most two cuts has both endpoint costs at most K. -/
theorem two_cut_iff [Fintype C] (A B : C → ℝ) (K : ℝ) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ c, (1-t)*A c+t*B c ≤ K) ↔
    ∃ (c d : C) (p : ℝ), p ∈ Set.Icc 0 1 ∧ p*A c+(1-p)*A d ≤ K ∧ p*B c+(1-p)*B d ≤ K := by
  classical
  refine ⟨fun cover ↦ ?_,?_⟩
  · by_cases one : ∃ c, A c≤K ∧ B c≤K
    · obtain ⟨c,ha,hb⟩ := one
      exact ⟨c,c,1,⟨by norm_num,le_rfl⟩,by simpa using ha,by simpa using hb⟩
    have leftBad (x : C) (a : A x≤K) : K<B x := lt_of_not_ge fun b ↦ one ⟨x,a,b⟩
    have rightBad (x : C) (b : B x≤K) : K<A x := lt_of_not_ge fun a ↦ one ⟨x,a,b⟩
    let L := univ.filter (fun x ↦ A x≤K)
    let R := univ.filter (fun x ↦ B x≤K)
    let l := fun x ↦ (K-A x)/(B x-A x)
    let r := fun x ↦ (A x-K)/(A x-B x)
    obtain ⟨x,hx⟩ := cover 0 ⟨le_rfl,by norm_num⟩
    obtain ⟨y,hy⟩ := cover 1 ⟨by norm_num,le_rfl⟩
    have ln : L.Nonempty := ⟨x,by simpa [L] using hx⟩
    have rn : R.Nonempty := ⟨y,by simpa [R] using hy⟩
    obtain ⟨c,hc,maxc⟩ := L.exists_max_image l ln
    obtain ⟨d,hd,mind⟩ := R.exists_min_image r rn
    have ac : A c ≤ K := (mem_filter.mp hc).2
    have bd : B d ≤ K := (mem_filter.mp hd).2
    have bc := leftBad c ac
    have ad := rightBad d bd
    have lzero : 0≤l c := div_nonneg (by linarith) (by linarith)
    have rone : r d≤1 := (div_le_one (by linarith : 0<A d-B d)).mpr (by linarith)
    have overlap : r d≤l c := by
      by_contra! gap
      let t := (l c+r d)/2
      have t0 : 0<t := by dsimp [t]; linarith
      have t1 : t<1 := by dsimp [t]; linarith
      obtain ⟨v,hv⟩ := cover t ⟨t0.le,t1.le⟩
      by_cases a : A v≤K
      · have b := leftBad v a
        have le : t ≤ l v := (le_div_iff₀ (by linarith : 0<B v-A v)).mpr (by linarith)
        have next := le.trans (maxc v (by simp [L,a]))
        dsimp [t] at next
        linarith
      · have b : B v≤K := by
          by_contra! high
          have av := lt_of_not_ge a
          have up := add_lt_add (mul_lt_mul_of_pos_left av (sub_pos.mpr t1))
            (mul_lt_mul_of_pos_left high t0)
          linarith
        have le : r v ≤ t := (div_le_iff₀ (by linarith : 0<A v-B v)).mpr (by linarith)
        have next := (mind v (by simp [R,b])).trans le
        dsimp [t] at next
        linarith
    let p := (A d-K)/(A d-A c)
    have den : 0<A d-A c := by linarith
    have p0 : 0≤p := div_nonneg (by linarith) den.le
    have p1 : p≤1 := (div_le_one den).mpr (by linarith)
    have h := (div_le_div_iff₀ (by linarith : 0<A d-B d) (by linarith : 0<B c-A c)).mp overlap
    have eq : p*(A d-A c)=A d-K := div_mul_cancel₀ _ den.ne'
    refine ⟨c,d,p,⟨p0,p1⟩,by linarith,?_⟩
    apply (le_of_mul_le_mul_right _ den)
    linear_combination h + (B c-B d)*eq
  · rintro ⟨c,d,p,hp,ha,hb⟩
    exact from_mixture hp ha hb

#print axioms two_cut_iff
end Erdos23.IndependentPairMinimax
