import Mathlib

/-!
# The Bruck–Ryser theorem (1949)

Quaternion multiplication scales each block of four squared coordinates.
Cancelling one square for each line leaves `1 + s² = n t²` over the
rationals. After clearing denominators, the two-square criterion applies.
-/

open Configuration
open scoped Classical

/-- Count the common lines of each ordered pair of points in the expanded square. -/
private theorem incidence {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (x : P → ℚ) :
    ∑ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2 =
      (pp.order : ℚ) * (∑ p, x p ^ 2) + (∑ p, x p) ^ 2 := by
  have hcount (p q : P) :
      (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) =
        if p = q then (pp.order : ℚ) + 1 else 1 := by
    by_cases hpq : p = q
    · subst q
      simp only [and_self, ↓reduceIte, Finset.sum_boole]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (lineCount L p : ℚ) = _
      rw [ProjectivePlane.lineCount_eq L p, Nat.cast_add, Nat.cast_one]
    · obtain ⟨l₀, hl₀, huniq⟩ := HasLines.existsUnique_line P L p q hpq
      have heq (l : L) : (p ∈ l ∧ q ∈ l) ↔ l = l₀ :=
        ⟨huniq l, fun h => h ▸ hl₀⟩
      simp [heq, hpq]
  have splitWeight (p q : P) :
      (if p = q then (pp.order : ℚ) + 1 else 1) * (x p * x q) =
        (if p = q then (pp.order : ℚ) * x p * x q else 0) + x p * x q := by
    split_ifs <;> ring
  calc
    _ = ∑ p : P, ∑ q : P,
        (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) * (x p * x q) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      simp [ite_mul, mul_ite, ← ite_and, and_comm]
    _ = _ := by
      rw [pow_two (∑ p, x p), Finset.sum_mul_sum]
      simp_rw [hcount, splitWeight]
      simp [Finset.sum_add_distrib, Finset.mul_sum, pow_two, mul_assoc]

open scoped Quaternion

/-- Four squares supply a quaternion whose norm square is `n`. -/
private theorem fourBlocks {ι : Type} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (h : 4 ∣ Fintype.card ι) :
    ∃ B : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ), ∀ x,
      (∑ i, (B x i) ^ 2) = (n : ℚ) * ∑ i, (x i) ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  let q : ℍ[ℚ] := ⟨a, b, c, d⟩
  have hq : Quaternion.normSq q = n := by
    rw [Quaternion.normSq_def']
    dsimp [q]
    exact_mod_cast habcd
  let u := Units.mk0 q (Quaternion.normSq_ne_zero.mp (hq ▸ by positivity))
  let T : ℍ[ℚ] ≃ₗ[ℚ] (Fin 4 → ℚ) := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)
  have norm (z : ℍ[ℚ]) : (∑ j, (T z j) ^ 2) = Quaternion.normSq z := by
    rw [Fin.sum_univ_four, Quaternion.normSq_def']
    rfl
  obtain ⟨k, hk⟩ := h
  let e : (Fin k × Fin 4) ≃ ι := Fintype.equivOfCardEq (by simpa [mul_comm] using hk.symm)
  let B := (LinearEquiv.funCongrLeft ℚ ℚ e).trans (LinearEquiv.curry ℚ ℚ (Fin k) (Fin 4))
  let P := LinearEquiv.piCongrRight (fun _ : Fin k =>
    T.symm.trans ((u.mulLeftLinearEquiv ℚ ℍ[ℚ]).trans T))
  have blocks (x : ι → ℚ) : (∑ i, ∑ j, (B x i j) ^ 2) = ∑ i, (x i) ^ 2 := by
    exact (Fintype.sum_prod_type' (fun i j => (B x i j) ^ 2)).symm.trans (e.sum_comp fun i => (x i) ^ 2)
  refine ⟨B.trans (P.trans B.symm), fun x => ?_⟩
  rw [← blocks, ← blocks x, Finset.mul_sum]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, (T (q * T.symm (B x i)) j) ^ 2) = _
  rw [norm, map_mul, hq, ← norm, T.apply_symm_apply]

/-- Choose a sign at each pivot, preserving the extra coordinate throughout. -/
private theorem eliminate {ι : Type} [Fintype ι]
    (f : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    ∃ z : Option ι → ℚ, z none = 1 ∧ ∀ i, (f z i) ^ 2 = (z (some i)) ^ 2 := by
  suffices h : ∀ s : Finset ι, ∀ g : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ),
      ∃ z, z none = 1 ∧ ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 by
    simpa using h Finset.univ f
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 1, rfl, by simp⟩
  | @insert i s hi ih =>
    intro g
    let u : Option ι → ℚ := Pi.single (some i) 1
    let l : (Option ι → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp g
    obtain ⟨e, he, hd⟩ : ∃ e : ℚ, e ^ 2 = 1 ∧ e - l u ≠ 0 := by
      by_cases h : l u = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    -- Correct only coordinate i so that the two linear forms agree up to sign.
    let k := (e - l u)⁻¹ • (l - e • LinearMap.proj (some i))
    let C := LinearMap.id (R := ℚ) (M := Option ι → ℚ) + k.smulRight u
    have hfix (x) (j) (hj : j ≠ some i) : C x j = x j := by
      simp [C, u, Pi.single_eq_of_ne hj]
    have hpivot (x) : l (C x) = e * C x (some i) := by
      change l (x + k x • u) = e * (x (some i) + k x * u (some i))
      rw [map_add, map_smul, show u (some i) = 1 from Pi.single_eq_same ..]
      simp only [smul_eq_mul, mul_one, k, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply]
      field_simp
      ring
    obtain ⟨x, hx, hs⟩ := ih (g.comp C)
    refine ⟨C x, (hfix x none (by simp)).trans hx, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change (l (C x)) ^ 2 = _
      rw [hpivot, mul_pow, he, one_mul]
    · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]
      exact hs j hj

/-- Removing a nonzero square factor preserves parity at every prime congruent to 3 mod 4. -/
private theorem cancelSquare {n w d u : ℕ} (hn : n ≠ 0) (hw : w ≠ 0)
    (h : n * w ^ 2 = d ^ 2 + u ^ 2) : ∃ a b, n = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₄
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hm := Nat.primeFactors_mono (dvd_mul_right n (w ^ 2)) (mul_ne_zero hn (pow_ne_zero 2 hw)) hp
  have hv := Nat.eq_sq_add_sq_iff.mp ⟨d, u, h⟩ p hm h₄
  rw [padicValNat.mul hn (pow_ne_zero 2 hw), padicValNat.pow] at hv
  exact (Nat.even_add.mp hv).mpr (even_two_mul _)

private theorem descend {n : ℕ} (hn : 0 < n) (s t : ℚ) (h : 1 + s ^ 2 = n * t ^ 2) :
    ∃ a b, n = a ^ 2 + b ^ 2 := by
  have ht : t ≠ 0 := by rintro rfl; nlinarith [sq_nonneg s]
  apply cancelSquare hn.ne' (w := t.num.natAbs * s.den) (d := s.den * t.den)
    (u := s.num.natAbs * t.den)
  · exact mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht)) s.den_ne_zero
  · rw [← s.num_div_den, ← t.num_div_den] at h
    field_simp at h
    zify
    simp only [mul_pow, sq_abs]
    qify
    linear_combination -h

namespace SmallPlanes

theorem bruckRyser {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (n : ℕ) (pp : ProjectivePlane P L) (hpp : pp.order = n)
    (h₄ : n ≡ 1 [MOD 4] ∨ n ≡ 2 [MOD 4]) : ∃ a b, n = a ^ 2 + b ^ 2 := by
  have hn : 0 < n := hpp ▸ (ProjectivePlane.one_lt_order P L).le
  have hd : 4 ∣ Fintype.card (Option P) := by
    rw [Fintype.card_option, ProjectivePlane.card_points P L, hpp]
    apply Nat.modEq_zero_iff_dvd.mp
    rcases h₄ with h | h <;>
      exact ((((h.pow 2).add h).add_right 1).add_right 1).trans (by decide)
  obtain ⟨B, hB⟩ := fourBlocks n hn hd
  -- The extra coordinate is none. Pair each remaining coordinate with one line.
  let e : P ≃ L := Fintype.equivOfCardEq (ProjectivePlane.card_points_eq_card_lines P L)
  let Y : (Option P → ℚ) →ₗ[ℚ] (P → ℚ) :=
    { toFun x p := ∑ q : P, if q ∈ e p then x (some q) else 0
      map_add' x y := by ext p; simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' c x := by ext p; simp [Finset.mul_sum, mul_ite] }
  obtain ⟨z, hz, he⟩ := eliminate (Y.comp B.symm.toLinearMap)
  let x := B.symm z
  have hnorm := hB x
  rw [show B x = z from B.apply_symm_apply z, Fintype.sum_option, Fintype.sum_option, hz] at hnorm
  have hinc := incidence pp (fun p ↦ x (some p))
  rw [hpp, ← e.sum_comp] at hinc
  change (∑ p, (Y x p) ^ 2) = _ at hinc
  simp only [show ∀ p, (Y x p) ^ 2 = (z (some p)) ^ 2 from he] at hinc
  exact descend hn (∑ p, x (some p)) (x none) (by linear_combination hnorm - hinc)

lemma prime_power_or_exception (n : ℕ) (lower : 1 < n) (upper : n ≤ 11) :
    IsPrimePow n ∨ n = 6 ∨ n = 10 := by
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl Nat.prime_seven.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, by decide⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl Nat.prime_eleven.isPrimePow

/-- Six fails the necessary sum-of-two-squares condition. -/
theorem noSix {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) : pp.order ≠ 6 := by
  intro eq
  obtain ⟨a, b, h⟩ := bruckRyser 6 pp eq (Or.inr (by decide))
  have small (x : ℕ) (hx : x ^ 2 ≤ 6) : x ≤ 2 := by
    by_contra! big
    have lower := Nat.pow_le_pow_left (show 3 ≤ x by omega) 2
    norm_num at lower
    omega
  have ha : a ≤ 2 := small a (by omega)
  have hb : b ≤ 2 := small b (by omega)
  interval_cases a <;> interval_cases b <;> norm_num at h

/-- The catalogue bound through eleven, with order ten isolated. -/
theorem leq_eleven_except_ten {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (upper : pp.order ≤ 11) (notTen : pp.order ≠ 10) :
    IsPrimePow pp.order := by
  letI : ProjectivePlane P L := pp
  rcases prime_power_or_exception _ (ProjectivePlane.one_lt_order P L) upper with
    prime | six | ten
  · exact prime
  · exact False.elim (noSix pp six)
  · exact False.elim (notTen ten)

theorem leq_nine {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (upper : pp.order ≤ 9) : IsPrimePow pp.order :=
  leq_eleven_except_ten pp (by omega) (by omega)

private lemma filter_incidence {P L : Type} [Membership P L] [Fintype P]
    (S : Finset P) (l : L) :
    (Finset.univ.filter fun p : P => p ∈ l ∧ p ∈ S) = S.filter fun p => p ∈ l := by
  ext p
  simp [and_comm]

/-- Size and second moment of the intersections of a fixed point set with the lines.
The second identity counts ordered pairs of its points on a common line. -/
theorem order_ten_moments {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (ten : pp.order = 10) (S : Finset P) :
    (∑ l : L, (((S.filter fun p => p ∈ l).card : ℕ) : ℚ)) = 11 * S.card ∧
    (∑ l : L, (((S.filter fun p => p ∈ l).card : ℕ) : ℚ)^2) =
      10 * S.card + (S.card : ℚ)^2 := by
  classical
  let x : P → ℚ := fun p => if p ∈ S then 1 else 0
  have hs : ∑ p, x p = (S.card : ℚ) := by simp [x]
  have hs2 : ∑ p, (x p)^2 = (S.card : ℚ) := by simp [x, ite_pow]
  have hh (l : L) : (∑ p : P, if p ∈ l then x p else 0) =
      (((S.filter fun p => p ∈ l).card : ℕ) : ℚ) := by
    simp [x, ← ite_and, filter_incidence]
  have through (p : P) : (∑ l : L, if p ∈ l then (1 : ℚ) else 0) = 11 := by
    simp only [Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change (lineCount L p : ℚ) = _
    rw [ProjectivePlane.lineCount_eq L p, ten]
    norm_num
  constructor
  · simp_rw [← hh]
    rw [Finset.sum_comm, ← hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ S
    · simpa [x, hp] using through p
    · simp [x, hp]
  · simpa only [hh, hs, hs2, ten, Nat.cast_ofNat] using incidence pp x

/-- A nonempty point set meeting every line evenly has at least 12 points. -/
theorem order_ten_even_support {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (ten : pp.order = 10) (S : Finset P) (hne : S.Nonempty)
    (even : ∀ l : L, Even ((S.filter fun p => p ∈ l).card)) : 12 ≤ S.card := by
  obtain ⟨h1, h2⟩ := order_ten_moments pp ten S
  have bound (l : L) : 2 * (((S.filter fun p => p ∈ l).card : ℕ) : ℚ) ≤
      (((S.filter fun p => p ∈ l).card : ℕ) : ℚ)^2 := by
    obtain ⟨k, hk⟩ := even l
    rw [hk]
    cases k <;> push_cast <;> nlinarith
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset L)) (fun l _ => bound l)
  rw [← Finset.mul_sum, h1, h2] at ht
  have hp : 0 < (S.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hne
  by_contra! h
  have h' : (S.card : ℚ) < 12 := by exact_mod_cast h
  nlinarith [mul_pos hp (sub_pos.mpr h')]

/-- A set of 11 points intersecting every line contains all 11 points of one line. -/
theorem order_ten_minimum_blocking {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (ten : pp.order = 10) (S : Finset P) (hs : S.card = 11)
    (meets : ∀ l : L, 0 < (S.filter fun p => p ∈ l).card) :
    ∃ l : L, (S.filter fun p => p ∈ l).card = 11 := by
  letI : ProjectivePlane P L := pp
  obtain ⟨h1, h2⟩ := order_ten_moments pp ten S
  rw [hs] at h1 h2
  by_contra! missing
  have bound (l : L) : (((S.filter fun p => p ∈ l).card : ℕ) : ℚ)^2 + 10 ≤
      11 * (((S.filter fun p => p ∈ l).card : ℕ) : ℚ) := by
    have hc := Finset.card_le_card (S.filter_subset fun p => p ∈ l)
    have low := meets l
    have ne := missing l
    have lo : (1 : ℚ) ≤ ((S.filter fun p => p ∈ l).card : ℕ) := by exact_mod_cast low
    have hi : (((S.filter fun p => p ∈ l).card : ℕ) : ℚ) ≤ 10 := by
      exact_mod_cast (show (S.filter fun p => p ∈ l).card ≤ 10 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset L)) (fun l _ => bound l)
  have lines : Fintype.card L = 111 := by
    rw [ProjectivePlane.card_lines P (L := L), ten]
    decide
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2] at ht
  norm_num [lines] at ht

#print axioms order_ten_even_support
#print axioms order_ten_minimum_blocking

/-- For a binary sum of lines in an order-ten plane, every line meets its support
in a number of points of the same parity as the total weight. -/
theorem order_ten_code_parity {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (ten : pp.order = 10) (A : Finset L) (S : Finset P)
    (code : ∀ p : P, (if p ∈ S then (1 : ZMod 2) else 0) =
      ∑ l ∈ A, if p ∈ l then 1 else 0) (t : L) :
    (S.filter fun p => p ∈ t).card % 2 = S.card % 2 := by
  classical
  letI : ProjectivePlane P L := pp
  have line (l : L) : (∑ p : P, if p ∈ l then (1 : ZMod 2) else 0) = 1 := by
    simp only [Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change (pointCount P l : ZMod 2) = _
    rw [ProjectivePlane.pointCount_eq P l, ten]
    decide
  have meet (l : L) :
      (∑ p : P, if p ∈ t ∧ p ∈ l then (1 : ZMod 2) else 0) = 1 := by
    by_cases h : t = l
    · subst l
      simpa using line t
    · obtain ⟨q, hq, hu⟩ := HasPoints.existsUnique_point P L t l h
      have eq (p : P) : (p ∈ t ∧ p ∈ l) ↔ p = q := ⟨hu p, fun e => e ▸ hq⟩
      simp [eq]
  have total : (S.card : ZMod 2) = A.card := by
    calc
      _ = ∑ p : P, if p ∈ S then (1 : ZMod 2) else 0 := by simp
      _ = ∑ p : P, ∑ l ∈ A, if p ∈ l then 1 else 0 := by simp_rw [code]
      _ = _ := by rw [Finset.sum_comm]; simp [line]
  have hit : (((S.filter fun p => p ∈ t).card : ℕ) : ZMod 2) = A.card := by
    calc
      _ = ∑ p : P, (if p ∈ t then (1 : ZMod 2) else 0) *
            (if p ∈ S then 1 else 0) := by
          have hfilter : (Finset.univ.filter fun p : P => p ∈ S ∧ p ∈ t) =
              S.filter fun p => p ∈ t := by
            ext p
            simp
          simp [← ite_and, hfilter, filter_incidence]
      _ = ∑ p : P, ∑ l ∈ A, if p ∈ t ∧ p ∈ l then 1 else 0 := by
          simp_rw [code, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro l _
          by_cases ht : p ∈ t <;> simp [ht]
      _ = _ := by rw [Finset.sum_comm]; simp [meet]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (hit.trans total.symm)

/-- In the binary incidence code of a plane of order ten, a nonzero even word
has weight at least twelve. -/
theorem binary_even_weight_bound {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (ten : pp.order = 10) (A : Finset L) (S : Finset P)
    (code : ∀ p : P, (if p ∈ S then (1 : ZMod 2) else 0) =
      ∑ l ∈ A, if p ∈ l then 1 else 0) (hne : S.Nonempty) (heven : Even S.card) :
    12 ≤ S.card := by
  apply order_ten_even_support pp ten S hne
  intro l
  have h := order_ten_code_parity pp ten A S code l
  exact Nat.even_iff.mpr (h.trans (Nat.even_iff.mp heven))

#print axioms binary_even_weight_bound

#print axioms SmallPlanes.leq_eleven_except_ten
end SmallPlanes
