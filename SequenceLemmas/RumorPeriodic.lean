import Mathlib

/-! Discrete obstructions to periodic quotient digits in a running-modulus
recursion. The proofs work with integers so that differences can have either sign.
The index of a quotient is the step's source index. -/
namespace RumorPeriodic

def curvature (z : ℕ → ℤ) (p t : ℕ) : ℤ :=
  z (t + 2*p) - 2*z (t+p) + z t

/-- A periodic quotient makes the second stride difference multiply by b
    at every step of the period-controlled interval. -/
theorem curvature_step {z q : ℕ → ℤ} {b a : ℤ} {p t : ℕ}
    (step : ∀ j, z (j+1) = b*z j - (a+j+1)*q j)
    (h₁ : q (t+p) = q t) (h₂ : q (t+2*p) = q t) :
    curvature z p (t+1) = b * curvature z p t := by
  unfold curvature
  rw [show t+1+2*p = t+2*p+1 by omega, show t+1+p = t+p+1 by omega]
  rw [step (t+2*p), step (t+p), step t, h₁, h₂]
  push_cast
  ring

/-- Exact finite-block identity. The hypotheses inspect digits only through
    the three translated intervals of length k. -/
theorem finite_block {z q : ℕ → ℤ} {b a : ℤ} (p s k : ℕ)
    (step : ∀ j, z (j+1) = b*z j - (a+j+1)*q j)
    (digits : ∀ i < k, q (s+i+p) = q (s+i) ∧ q (s+i+2*p) = q (s+i)) :
    curvature z p (s+k) = b^k * curvature z p s := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := digits k (by omega)
    rw [show s+(k+1) = (s+k)+1 by omega, curvature_step step h₁ h₂,
      ih (fun i hi => digits i (by omega)), pow_succ]
    ring

private theorem two_pow_bound (k : ℕ) : ((k:ℤ)+4)^2 ≤ (2:ℤ)^(k+4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k+1+4 = (k+4)+1 by omega, pow_succ (2:ℤ) (k+4)]
    push_cast
    nlinarith [sq_nonneg (k:ℤ), Int.natCast_nonneg k]

private theorem curv_bound {z : ℕ → ℤ} {C : ℕ}
    (bounds : ∀ j, 0 ≤ z j ∧ z j ≤ (C:ℤ)+j) (p t : ℕ) :
    |curvature z p t| ≤ 4*((C:ℤ)+t+2*p) := by
  have h₀ := bounds t
  have h₁ := bounds (t+p)
  have h₂ := bounds (t+2*p)
  push_cast at h₁ h₂
  unfold curvature
  rw [abs_le]
  constructor <;> omega

/-- Under a linear bound on remainders, globally periodic quotient digits
    force every stride-p subsequence to have vanishing second difference. -/
theorem affine_of_periodic {z q : ℕ → ℤ} {b a : ℤ} {p C : ℕ}
    (hb : 2 ≤ b) (bounds : ∀ j, 0 ≤ z j ∧ z j ≤ (C:ℤ)+j)
    (step : ∀ j, z (j+1) = b*z j - (a+j+1)*q j)
    (periodic : ∀ j, q (j+p) = q j) (s : ℕ) :
    curvature z p s = 0 := by
  by_contra h
  have hunit : 1 ≤ |curvature z p s| := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  let K := 4*(C+s+2*p+4)
  have grow := finite_block p s (K+4) step (fun i _ => ⟨periodic _, by
    rw [show s+i+2*p = (s+i+p)+p by omega, periodic, periodic]⟩)
  have upper := curv_bound bounds p (s+(K+4))
  rw [grow, abs_mul, abs_of_nonneg (pow_nonneg (by omega : 0 ≤ b) _)] at upper
  have lower : (2:ℤ)^(K+4) ≤ b^(K+4) := by gcongr
  have hu := mul_le_mul_of_nonneg_left hunit (pow_nonneg (by omega : 0 ≤ b) (K+4))
  rw [mul_one] at hu
  have hsq := two_pow_bound K
  push_cast at upper
  have hK : (K:ℤ) = 4*((C:ℤ)+s+2*p+4) := by dsimp [K]
  nlinarith [sq_nonneg (K:ℤ), Int.natCast_nonneg K]

#print axioms affine_of_periodic

private theorem shorter_period {z q : ℕ → ℤ} {b : ℤ} {a p : ℕ}
    (hb : 2 ≤ b) (hp : 0 < p)
    (hz : ∀ j, 0 < z j ∧ z j < (a:ℤ)+j+1)
    (hq : ∀ j, 0 ≤ q j ∧ q j < b)
    (step : ∀ j, z (j+1) = b*z j - ((a:ℤ)+j+1)*q j)
    (periodic : ∀ j, q (j+p) = q j) :
    ∃ r, 0 < r ∧ r < p ∧ ∃ N, ∀ j, q (N+j+r) = q (N+j) := by
  let d (t : ℕ) := z (t+p) - z t
  have bound (j) : 0 ≤ z j ∧ z j ≤ (a:ℤ)+j := by have := hz j; omega
  have dper (t) : d (t+p) = d t := by
    have h := affine_of_periodic hb bound step periodic t
    unfold curvature at h
    dsimp [d]
    rw [show t+p+p=t+2*p by omega]
    omega
  have affine (t k) : z (t+k*p) = z t + (k:ℤ)*d t ∧ d (t+k*p) = d t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show t+(k+1)*p = (t+k*p)+p by rw [Nat.succ_mul]; omega]
      constructor
      · have h := ih.2
        change z (t+k*p+p) - z (t+k*p) = d t at h
        push_cast
        rw [add_mul, one_mul]
        linarith [ih.1]
      · rw [dper, ih.2]
  have dbound (t) : 0 ≤ d t ∧ d t ≤ p := by
    let K := a+t+1
    have line := (affine t K).1
    have initial := bound t
    have atK := bound (t+K*p)
    have hK : (K:ℤ) = a+t+1 := by simp [K]
    push_cast at atK
    constructor
    · by_contra h
      have hm : 0 ≤ -d t - 1 := by omega
      nlinarith [mul_nonneg (Int.natCast_nonneg K) hm]
    · by_contra h
      have hm : 0 ≤ d t - p - 1 := by omega
      nlinarith [mul_nonneg (Int.natCast_nonneg K) hm]
  have dstep (t) : d (t+1) = b*d t - (p:ℤ)*q t := by
    dsimp [d]
    rw [show t+1+p=(t+p)+1 by omega, step (t+p), step t, periodic]
    push_cast
    ring
  have dpos (t) : 0 < d t := by
    by_contra h
    have ht : d t = 0 := by have := dbound t; omega
    have grow (k) : d (t+k) = 0 ∧ z t + (k:ℤ) ≤ z (t+k) := by
      induction k with
      | zero => simpa using ht
      | succ k ih =>
        have hs := dstep (t+k)
        rw [ih.1, mul_zero, zero_sub] at hs
        have hq₀ : q (t+k) = 0 := by
          by_contra hq'
          have hpos : 0 < q (t+k) := by have := hq (t+k); omega
          have := mul_pos (show (0:ℤ) < p by exact_mod_cast hp) hpos
          have := dbound (t+k+1)
          omega
        rw [hq₀, mul_zero, neg_zero] at hs
        have update := step (t+k)
        rw [hq₀, mul_zero, sub_zero] at update
        have zg := hz (t+k)
        rw [show t+(k+1)=t+k+1 by omega]
        constructor
        · exact hs
        · push_cast
          nlinarith [ih.2, mul_nonneg (show 0 ≤ b-2 by omega) zg.1.le]
    have last := (grow p).2
    dsimp [d] at ht
    omega
  have dlt (t) : d t < p := by
    by_contra h
    have ht : d t = p := by have := dbound t; omega
    have drop (k) : d (t+k) = p ∧ z (t+k) + (k:ℤ) ≤ z t := by
      induction k with
      | zero => simpa using ht
      | succ k ih =>
        have hs := dstep (t+k)
        rw [ih.1] at hs
        have hq₁ : q (t+k) = b-1 := by
          by_contra hq'
          have hpos : 0 ≤ b-2-q (t+k) := by have := hq (t+k); omega
          have hnext := dbound (t+k+1)
          nlinarith [mul_nonneg (Int.natCast_nonneg p) hpos]
        rw [hq₁] at hs
        have update := step (t+k)
        rw [hq₁] at update
        have hd := (hz (t+k)).2
        have strict : 0 < (b-1)*((a:ℤ)+(t+k:ℕ)+1-z (t+k)) :=
          mul_pos (by omega) (by omega)
        rw [show t+(k+1)=t+k+1 by omega]
        constructor
        · linear_combination hs
        · push_cast at update strict ⊢
          nlinarith [ih.2]
    have last := (drop p).2
    dsimp [d] at ht
    omega
  have resid (t) : (b*d t) % (p:ℤ) = d (t+1) := by
    calc
      (b*d t) % (p:ℤ) = (d (t+1) + q t * (p:ℤ)) % p := by
        congr 1
        linarith only [dstep t, mul_comm (p:ℤ) (q t)]
      _ = d (t+1) := by simp [Int.emod_eq_of_lt (dpos _).le (dlt _)]
  let f (t : Fin p) : Fin (p-1) :=
    ⟨(d t).toNat - 1, by have := dpos t; have := dlt t; omega⟩
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  have raw := congrArg Fin.val he
  change (d x).toNat - 1 = (d y).toNat - 1 at raw
  have same : d x = d y := by have := dpos x; have := dpos y; omega
  have ne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have ordered : ∃ i j : ℕ, i < j ∧ j < p ∧ d i = d j := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨_, _, h, y.isLt, same⟩
    · exact ⟨_, _, h, x.isLt, same.symm⟩
  obtain ⟨i,j,hij,hjp,hd⟩ := ordered
  have agree (k : ℕ) : d (i+k) = d (j+k) := by
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      simpa only [← Nat.add_assoc] using
        (calc d (i+k+1) = (b*d (i+k)) % (p:ℤ) := (resid _).symm
              _ = (b*d (j+k)) % (p:ℤ) := by rw [ih]
              _ = d (j+k+1) := resid _)
  refine ⟨j-i, by omega, by omega, i, fun k => ?_⟩
  rw [show i+k+(j-i)=j+k by omega]
  have e₁ := dstep (j+k)
  have e₂ := dstep (i+k)
  rw [agree k] at e₂
  have e₃ : d (i+k+1) = d (j+k+1) := by
    simpa only [← Nat.add_assoc] using agree (k+1)
  rw [e₃] at e₂
  have eqmul : (p:ℤ)*q (j+k) = p*q (i+k) := by linarith
  exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega) eqmul

/-- The actual quotient of b*z(t) by the next modulus. -/
def quotient (b : ℤ) (a : ℕ) (z : ℕ → ℤ) (t : ℕ) : ℤ :=
  (b*z t) / ((a:ℤ)+t+1)

/-- Periodic quotient digits imply termination for every base, offset and
    initial integer. This is the periodic-digit form of Dearden and Metzger's
    2010 Theorem 2. The proof uses stride differences and the pigeonhole
    principle. -/
theorem periodic_digits_force_zero {b : ℤ} {a : ℕ} {z : ℕ → ℤ} (hb : 2 ≤ b)
    (step : ∀ t, z (t+1) = (b*z t) % ((a:ℤ)+t+1))
    (digits : ∃ p > 0, ∃ N : ℕ, ∀ j, quotient b a z (N+j+p) = quotient b a z (N+j)) :
    ∃ j, z j = 0 := by
  classical
  by_contra never
  let P (p : ℕ) := 0 < p ∧ ∃ N : ℕ, 0 < N ∧
    ∀ j, quotient b a z (N+j+p) = quotient b a z (N+j)
  obtain ⟨p₀,hp₀,N₀,per₀⟩ := digits
  have ex : ∃ r, P r := by
    refine ⟨p₀,hp₀,N₀+1,by omega,fun j => ?_⟩
    rw [show N₀+1+j=N₀+(j+1) by omega]
    exact per₀ (j+1)
  let p := Nat.find ex
  obtain ⟨hp,N,hN,per⟩ := (Nat.find_spec ex : P p)
  let Z (j : ℕ) := z (N+j)
  let Q (j : ℕ) := quotient b a z (N+j)
  have modpos (j : ℕ) : 0 < (a:ℤ)+j+1 := by positivity
  have bounds (j : ℕ) : 0 < Z j ∧ Z j < ((a+N:ℕ):ℤ)+j+1 := by
    obtain ⟨k,hk⟩ : ∃ k, N+j = k+1 := ⟨N+j-1, by omega⟩
    have lo : 0 ≤ z (k+1) := by rw [step]; exact Int.emod_nonneg _ (modpos k).ne'
    have hi : z (k+1) < (a:ℤ)+k+1 := by rw [step]; exact Int.emod_lt_of_pos _ (modpos k)
    have nz : z (k+1) ≠ 0 := fun e => never ⟨_,e⟩
    dsimp only [Z]
    rw [hk]
    push_cast
    omega
  have qbounds (j : ℕ) : 0 ≤ Q j ∧ Q j < b := by
    have h := bounds j
    dsimp only [Q,quotient]
    constructor
    · exact Int.ediv_nonneg (mul_nonneg (by omega) h.1.le) (modpos _).le
    · apply (Int.ediv_lt_iff_lt_mul (modpos _)).2
      apply mul_lt_mul_of_pos_left _ (by omega)
      simpa only [Nat.cast_add, add_assoc] using h.2
  have update (j : ℕ) : Z (j+1) = b*Z j - (((a+N:ℕ):ℤ)+j+1)*Q j := by
    dsimp only [Z,Q,quotient]
    rw [show N+(j+1) = (N+j)+1 by omega, step]
    have div := Int.emod_add_mul_ediv (b*z (N+j)) ((a:ℤ)+(N+j:ℕ)+1)
    push_cast at div ⊢
    linear_combination div
  obtain ⟨r,hr,hrp,M,newPer⟩ := shorter_period (b:=b) (z:=Z) (q:=Q) hb hp bounds qbounds update
    (fun j => by simpa only [Q,Nat.add_assoc] using per j)
  have smaller : P r := by
    refine ⟨hr,N+M,by omega,fun j => ?_⟩
    simpa only [Q,Nat.add_assoc] using newPer j
  have := Nat.find_min' ex smaller
  change p ≤ r at this
  omega

#print axioms periodic_digits_force_zero

end RumorPeriodic

/-!
The radix lemmas below are excerpts from the Google DeepMind Formal Papers library
(PaperLib/Analysis/Real/RadixExpansion.lean, revision 91adefe6461210c45db016e24d90cbff62062886)
and Tau Ceti (TauCeti/Analysis/Real/OfDigits.lean, revision d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
Copyright (c) 2026 The Tau Ceti contributors. Both sources use Apache-2.0.
Only the rational-to-periodic implication is needed here.
-/

namespace Real
variable {b : ℕ}

/-- The value of a digit sequence exceeds its `n`-th partial sum by at most `b⁻ⁿ`. -/
theorem ofDigits_le_sum_ofDigitsTerm_add (a : ℕ → Fin b) (n : ℕ) :
    ofDigits a ≤ ∑ i ∈ Finset.range n, ofDigitsTerm a i + ((b : ℝ) ^ n)⁻¹ := by
  rw [ofDigits_eq_sum_add_ofDigits a n]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) (ofDigits_le_one _)) _

/-- A base-`b` digit sequence `a : ℕ → Fin b` is *proper* if infinitely many digits are strictly
smaller than `b - 1`, equivalently `(a n : ℕ) + 1 < b` for arbitrarily large indices `n`. -/
def IsProperDigits (a : ℕ → Fin b) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (a n : ℕ) + 1 < b

/-- Definitional equality for `Real.IsProperDigits`. -/
theorem isProperDigits_def (a : ℕ → Fin b) :
    IsProperDigits a = ∀ N : ℕ, ∃ n ≥ N, (a n : ℕ) + 1 < b :=
  rfl

/-- Characterization of `Real.IsProperDigits a` by infinitely many digits strictly below `b - 1`. -/
@[simp, grind =]
theorem isProperDigits_iff {a : ℕ → Fin b} :
    IsProperDigits a ↔ ∀ N : ℕ, ∃ n ≥ N, (a n : ℕ) + 1 < b :=
  Iff.rfl

/-- Negation of `IsProperDigits`: a base-`b` digit sequence is improper if and only if its digits
are eventually equal to `b - 1`. -/
theorem not_isProperDigits_iff {a : ℕ → Fin b} :
    ¬ IsProperDigits a ↔ ∃ N : ℕ, ∀ n ≥ N, (a n : ℕ) + 1 = b := by
  simp only [isProperDigits_iff, not_forall, not_exists, not_and, not_lt]
  refine exists_congr fun N ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hlt : (a n : ℕ) < b := (a n).isLt
  omega

/-- Properness of a digit sequence is invariant under arbitrary shifts of the index. -/
theorem isProperDigits_shift_iff {a : ℕ → Fin b} {k : ℕ} :
    IsProperDigits (fun i ↦ a (i + k)) ↔ IsProperDigits a := by
  simp only [isProperDigits_iff]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨n, hn, hlt⟩ := h N
    exact ⟨n + k, by omega, hlt⟩
  · obtain ⟨m, hm, hlt⟩ := h (N + k)
    exact ⟨m - k, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- A base-`b` digit sequence `a : ℕ → Fin b` is *eventually periodic* if there exist a preperiod
threshold `N` and a positive period `p > 0` such that `a (n + p) = a n` for all `n ≥ N`. -/
def IsEventuallyPeriodicDigits (a : ℕ → Fin b) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, a (n + p) = a n

private lemma ofDigits_lt_one_of_exists_add_one_lt {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b}
    (h : ∃ n, (a n : ℕ) + 1 < b) : ofDigits a < 1 := by
  obtain ⟨n, hn⟩ := h
  let lastSeq : ℕ → Fin b := fun _ ↦ ⟨b - 1, Nat.sub_one_lt_of_lt hb⟩
  have hlast : ofDigits lastSeq = 1 := ofDigits_const_last_eq_one' hb
  have h1 : 1 = (∑ i ∈ Finset.range n, ofDigitsTerm lastSeq i) + ofDigitsTerm lastSeq n +
      ((b : ℝ) ^ (n + 1))⁻¹ := by
    have heq := ofDigits_eq_sum_add_ofDigits lastSeq (n + 1)
    rwa [hlast, mul_one, Finset.sum_range_succ] at heq
  have hsum_le : ∑ i ∈ Finset.range n, ofDigitsTerm a i ≤
      ∑ i ∈ Finset.range n, ofDigitsTerm lastSeq i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [ofDigitsTerm, lastSeq]
    gcongr
    have hi : (a i : ℕ) < b := (a i).isLt
    exact_mod_cast (show (a i : ℕ) ≤ b - 1 by omega)
  have hterm_lt : ofDigitsTerm a n < ofDigitsTerm lastSeq n := by
    simp only [ofDigitsTerm, lastSeq]
    exact mul_lt_mul_of_pos_right
      (by exact_mod_cast (show (a n : ℕ) < b - 1 by omega)) (by positivity)
  have ha_le := ofDigits_le_sum_ofDigitsTerm_add a (n + 1)
  rw [Finset.sum_range_succ] at ha_le
  linarith

/-- In any base `b > 1`, `Real.ofDigits a = 1` if and only if every digit equals `b - 1`. -/
theorem ofDigits_eq_one_iff {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} :
    ofDigits a = 1 ↔ ∀ n, (a n : ℕ) + 1 = b := by
  constructor
  · intro h1 n
    by_contra hne
    have hlt : (a n : ℕ) + 1 < b := by have := (a n).isLt; omega
    exact (ofDigits_lt_one_of_exists_add_one_lt hb ⟨n, hlt⟩).ne h1
  · intro h
    have ha : a = fun _ ↦ (⟨b - 1, Nat.sub_one_lt_of_lt hb⟩ : Fin b) :=
      funext fun n ↦ Fin.ext (by have := h n; dsimp; omega)
    rw [ha, ofDigits_const_last_eq_one' hb]

/-- In any base `b > 1`, `Real.ofDigits a < 1` if and only if at least one digit is strictly
smaller than `b - 1`. -/
theorem ofDigits_lt_one_iff {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} :
    ofDigits a < 1 ↔ ∃ n, (a n : ℕ) + 1 < b := by
  refine ⟨fun hlt ↦ ?_, ofDigits_lt_one_of_exists_add_one_lt hb⟩
  by_contra hno
  push Not at hno
  have hall : ∀ n, (a n : ℕ) + 1 = b := fun n ↦ by have := (a n).isLt; have := hno n; omega
  exact hlt.ne ((ofDigits_eq_one_iff hb).mpr hall)

/-- Every proper base-`b` digit sequence (`b > 1`) evaluates to a real number in `[0, 1)`. -/
theorem IsProperDigits.ofDigits_mem_Ico {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b}
    (ha : IsProperDigits a) : ofDigits a ∈ Set.Ico 0 1 := by
  obtain ⟨n, _, hn⟩ := ha 0
  exact ⟨ofDigits_nonneg a, (ofDigits_lt_one_iff hb).mpr ⟨n, hn⟩⟩

/-- Strict lexicographic monotonicity for proper digit sequences: if `a` is proper, `a` and `a'`
agree before index `n`, and `a n < a' n`, then `ofDigits a < ofDigits a'`. -/
theorem IsProperDigits.ofDigits_lt_ofDigits_of_lt {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b}
    (ha : IsProperDigits a) {n : ℕ} (h : ∀ i < n, a i = a' i) (hn : a n < a' n) :
    ofDigits a < ofDigits a' := by
  have hsum : ∑ i ∈ Finset.range n, ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, ofDigitsTerm a' i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ofDigitsTerm, h i (Finset.mem_range.mp hi)]
  have htail_lt : ofDigits (fun i ↦ a (i + (n + 1))) < 1 :=
    ((isProperDigits_shift_iff.mpr ha).ofDigits_mem_Ico hb).2
  have hpow_pos : 0 < ((b : ℝ) ^ (n + 1))⁻¹ := by positivity
  have hn_le : (a n : ℝ) + 1 ≤ (a' n : ℝ) := by exact_mod_cast Fin.lt_def.mp hn
  have heq₁ := ofDigits_eq_sum_add_ofDigits a (n + 1)
  have heq₂ := ofDigits_eq_sum_add_ofDigits a' (n + 1)
  rw [Finset.sum_range_succ, hsum, ofDigitsTerm] at heq₁
  rw [Finset.sum_range_succ, ofDigitsTerm] at heq₂
  have hmul₁ : ((b : ℝ) ^ (n + 1))⁻¹ * ofDigits (fun i ↦ a (i + (n + 1))) <
      ((b : ℝ) ^ (n + 1))⁻¹ := by simpa using mul_lt_mul_of_pos_left htail_lt hpow_pos
  have hmul₂ : 0 ≤ ((b : ℝ) ^ (n + 1))⁻¹ * ofDigits (fun i ↦ a' (i + (n + 1))) :=
    mul_nonneg hpow_pos.le (ofDigits_nonneg _)
  have hstep : ((a n : ℝ) + 1) * ((b : ℝ) ^ (n + 1))⁻¹ ≤
      (a' n : ℝ) * ((b : ℝ) ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_right hn_le hpow_pos.le
  linarith

/-- Two proper base-`b` digit sequences (`b > 1`) with the same `Real.ofDigits` value are equal. -/
theorem IsProperDigits.eq_of_ofDigits_eq {b : ℕ} (hb : 1 < b) {a a' : ℕ → Fin b}
    (ha : IsProperDigits a) (ha' : IsProperDigits a') (heq : ofDigits a = ofDigits a') :
    a = a' := by
  classical
  by_contra hne
  have hne' : ∃ i, a i ≠ a' i := Function.ne_iff.mp hne
  let n := Nat.find hne'
  have hmin : ∀ i < n, a i = a' i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hne' hi)
  rcases lt_or_gt_of_ne (Nat.find_spec hne') with hlt | hgt
  · exact (ha.ofDigits_lt_ofDigits_of_lt hb hmin hlt).ne heq
  · exact (ha'.ofDigits_lt_ofDigits_of_lt hb (fun i hi ↦ (hmin i hi).symm) hgt).ne heq.symm

/-- Iterated `k`-step radix shift identity: multiplying `Real.ofDigits a` by `b ^ k` separates the
big-endian integer value of the first `k` digits from `Real.ofDigits` of the `k`-shifted tail. -/
theorem mul_pow_ofDigits_eq {b : ℕ} (a : ℕ → Fin b) (k : ℕ) :
    (b : ℝ) ^ k * ofDigits a =
      (∑ i ∈ Finset.range k, (a i : ℝ) * (b : ℝ) ^ (k - 1 - i)) +
        ofDigits (fun i ↦ a (i + k)) := by
  have hb0 : 0 < b := Fin.pos (a 0)
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  rw [ofDigits_eq_sum_add_ofDigits a k, mul_add, Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k hb_ne), one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hexp : (k - 1 - i) + (i + 1) = k := by omega
  calc
    (b : ℝ) ^ k * ofDigitsTerm a i =
        (a i : ℝ) * (((b : ℝ) ^ (k - 1 - i) * (b : ℝ) ^ (i + 1)) * ((b : ℝ) ^ (i + 1))⁻¹) := by
      rw [ofDigitsTerm, ← pow_add, hexp]
      ring
    _ = (a i : ℝ) * (b : ℝ) ^ (k - 1 - i) := by
      rw [mul_assoc ((b : ℝ) ^ (k - 1 - i)), mul_inv_cancel₀ (pow_ne_zero _ hb_ne), mul_one]

/-- For a proper base-`b` digit sequence (`b > 1`), the fractional part of `b ^ k * ofDigits a` is
the `Real.ofDigits` value of the `k`-shifted sequence. -/
theorem fract_pow_mul_ofDigits {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b} (ha : IsProperDigits a)
    (k : ℕ) :
    Int.fract ((b : ℝ) ^ k * ofDigits a) = ofDigits (fun i ↦ a (i + k)) := by
  have hmem : ofDigits (fun i ↦ a (i + k)) ∈ Set.Ico 0 1 :=
    (isProperDigits_shift_iff.mpr ha).ofDigits_mem_Ico hb
  let m : ℤ := ∑ i ∈ Finset.range k, (a i : ℤ) * (b : ℤ) ^ (k - 1 - i)
  have hm : (m : ℝ) = ∑ i ∈ Finset.range k, (a i : ℝ) * (b : ℝ) ^ (k - 1 - i) := by
    dsimp [m]; push_cast; rfl
  rw [mul_pow_ofDigits_eq a k, ← hm, add_comm, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨hmem.1, hmem.2⟩]

theorem eventuallyPeriodic_of_rational_ofDigits {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b}
    (hr : ∃ q : ℚ, (q : ℝ) = ofDigits a) : IsEventuallyPeriodicDigits a := by
  obtain ⟨q, hq⟩ := hr
  by_cases ha : IsProperDigits a
  · have hq_nonneg : 0 ≤ q := by exact_mod_cast hq ▸ ofDigits_nonneg a
    let m : ℕ := q.num.toNat
    let d : ℕ := q.den
    have hd : 0 < d := q.pos
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hq_eq : ofDigits a = (m : ℝ) / (d : ℝ) := by
      rw [← hq, Rat.cast_def]
      have hnum : (q.num : ℝ) = (m : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq_nonneg)).symm
      rw [hnum]
    have hfract_mod : ∀ k : ℕ, Int.fract ((b : ℝ) ^ k * ofDigits a) =
        (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) := fun k ↦ by
      have hdiv : ((b ^ k * m : ℕ) : ℝ) / (d : ℝ) =
          (((b ^ k * m) / d : ℕ) : ℝ) + (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) := by
        have hnat : ((b ^ k * m : ℕ) : ℝ) =
            (d : ℝ) * (((b ^ k * m) / d : ℕ) : ℝ) + (((b ^ k * m) % d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod (b ^ k * m) d).symm
        rw [hnat, add_div, mul_div_cancel_left₀ _ hd_ne]
      have hmul : (b : ℝ) ^ k * ofDigits a = ((b ^ k * m : ℕ) : ℝ) / (d : ℝ) := by
        rw [hq_eq, ← mul_div_assoc]; push_cast; rfl
      have hrem_nonneg : 0 ≤ (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) := by positivity
      have hrem_lt : (((b ^ k * m) % d : ℕ) : ℝ) / (d : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt _ hd)
      rw [hmul, hdiv, add_comm, ← Int.cast_natCast ((b ^ k * m) / d), Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hrem_nonneg, hrem_lt⟩]
    let f : ℕ → Fin d := fun k ↦ ⟨(b ^ k * m) % d, Nat.mod_lt _ hd⟩
    obtain ⟨k₁, k₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hmod_pair : ∃ N p : ℕ, 0 < p ∧ (b ^ (N + p) * m) % d = (b ^ N * m) % d := by
      have hval : (b ^ k₁ * m) % d = (b ^ k₂ * m) % d := congrArg Fin.val hfeq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨k₁, k₂ - k₁, by omega, by rw [Nat.add_sub_cancel' hlt.le, hval]⟩
      · exact ⟨k₂, k₁ - k₂, by omega, by rw [Nat.add_sub_cancel' hgt.le, hval]⟩
    obtain ⟨N, p, hp, hNP⟩ := hmod_pair
    refine ⟨N, p, hp, fun n hn ↦ ?_⟩
    have hmod_n : (b ^ (n + p) * m) % d = (b ^ n * m) % d := by
      calc
        (b ^ (n + p) * m) % d = (b ^ (n - N) * (b ^ (N + p) * m)) % d := by
          congr 1; rw [← mul_assoc, ← pow_add, show n - N + (N + p) = n + p by omega]
        _ = (b ^ (n - N) * (b ^ N * m)) % d := by rw [Nat.mul_mod, hNP, ← Nat.mul_mod]
        _ = (b ^ n * m) % d := by
          congr 1; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    have hof_eq : ofDigits (fun i ↦ a (i + (n + p))) = ofDigits (fun i ↦ a (i + n)) := by
      rw [← fract_pow_mul_ofDigits hb ha (n + p), ← fract_pow_mul_ofDigits hb ha n,
        hfract_mod, hfract_mod, hmod_n]
    have hseq_eq : (fun i ↦ a (i + (n + p))) = (fun i ↦ a (i + n)) :=
      (isProperDigits_shift_iff.mpr ha).eq_of_ofDigits_eq hb
        (isProperDigits_shift_iff.mpr ha) hof_eq
    simpa using congrFun hseq_eq 0
  · obtain ⟨N, hN⟩ := not_isProperDigits_iff.mp ha
    refine ⟨N, 1, Nat.zero_lt_one, fun n hn ↦ Fin.ext ?_⟩
    have := hN (n + 1) (by omega)
    have := hN n hn
    omega

end Real

namespace RumorPeriodic

/-- Dearden and Metzger, Running Modulus Recursions (2010), Theorem 2.
Index t in the series denotes the authors' digit d_(t+1). The integer seed
is arbitrary, so the first quotient may lie outside the ordinary digit range. -/
theorem eventually_zero_of_rational_sum (b a : ℕ) (hb : 2 ≤ b) (_ha : 1 ≤ a)
    (z : ℕ → ℤ) (step : ∀ t, z (t+1) = ((b:ℤ)*z t) % ((a:ℤ)+t+1))
    (rational : ∃ w : ℚ, (w : ℝ) =
      ∑' t : ℕ, (quotient b a z t : ℝ) / (b : ℝ)^(t+1)) :
    ∃ N : ℕ, ∀ n ≥ N, z n = 0 := by
  let q := quotient b a z
  have bounds (t : ℕ) : 0 ≤ q (t+1) ∧ q (t+1) < (b:ℤ) := by
    have hp : 0 < (a:ℤ)+t+1 := by positivity
    have hz : 0 ≤ z (t+1) := by rw [step]; exact Int.emod_nonneg _ hp.ne'
    have hz' : z (t+1) < (a:ℤ)+t+1 := by rw [step]; exact Int.emod_lt_of_pos _ hp
    dsimp only [q, quotient]
    constructor
    · exact Int.ediv_nonneg (mul_nonneg (by positivity) hz) (by positivity)
    · apply (Int.ediv_lt_iff_lt_mul (by positivity)).mpr
      apply mul_lt_mul_of_pos_left _ (by omega)
      push_cast
      omega
  let d (t : ℕ) : Fin b := ⟨(q (t+1)).toNat, by
    have h := bounds t
    omega⟩
  have hdi (t : ℕ) : ((d t : ℕ) : ℤ) = q (t+1) :=
    Int.toNat_of_nonneg (bounds t).1
  have hdr (t : ℕ) : ((d t : ℕ) : ℝ) = (q (t+1) : ℝ) := by exact_mod_cast hdi t
  let term (t : ℕ) : ℝ := (q t : ℝ) / (b : ℝ)^(t+1)
  have tail : (fun n => term (n+1)) = fun n => (b : ℝ)⁻¹ * Real.ofDigitsTerm d n := by
    funext n
    dsimp only [term, Real.ofDigitsTerm]
    rw [hdr n, pow_succ (b:ℝ) (n+1), div_eq_mul_inv, mul_inv_rev]
    ring
  have summable : Summable term := (summable_nat_add_iff 1).mp (by
    rw [tail]
    exact Real.summable_ofDigitsTerm.mul_left _)
  have split : (∑' t, term t) = term 0 + (b : ℝ)⁻¹ * Real.ofDigits d := by
    rw [← summable.sum_add_tsum_nat_add 1, Finset.sum_range_one, tail, tsum_mul_left] <;> rfl
  obtain ⟨w, hw⟩ := rational
  change (w : ℝ) = ∑' t, term t at hw
  rw [split] at hw
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hr : ∃ v : ℚ, (v : ℝ) = Real.ofDigits d := by
    refine ⟨(b : ℚ)*w - (q 0 : ℚ), ?_⟩
    push_cast
    dsimp [term] at hw
    field_simp [hb0] at hw
    linarith
  obtain ⟨N, p, hp, periodic⟩ := Real.eventuallyPeriodic_of_rational_ofDigits hb hr
  obtain ⟨n, hn⟩ := periodic_digits_force_zero (b := (b:ℤ)) (a := a) (z := z)
    (by exact_mod_cast hb) step (by
      refine ⟨p, hp, N+1, fun j => ?_⟩
      have h := congrArg (fun i : Fin b => ((i : ℕ) : ℤ)) (periodic (N+j) (by omega))
      rw [hdi, hdi] at h
      simpa only [q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [← Nat.add_assoc, step, ih]
    simp

#print axioms eventually_zero_of_rational_sum
end RumorPeriodic

/-! Attributed Lean reduction by @Killerbee437, Apache-2.0.
Source https://github.com/lefttosolve2/open-math-agents/pull/201262
Revision 977aaafb6e5720269b67359713ef2e3ee2473703. The conclusion names the local conjecture proposition. -/
namespace A177356Offset

/-- At step j+1 the modulus is offset+j+1. -/
def rumorSeq (base offset seed : Nat) : Nat → Nat
  | 0 => seed
  | j + 1 => (base * rumorSeq base offset seed j) % (j + 1 + offset)

/-- The universal termination question from the catalogue. -/
def Conjecture : Prop :=
  ∀ b n s : Nat, 1 < b → 0 < n → ∃ m, rumorSeq b n s m = 0

end A177356Offset


/-!
# Reduction R4 of A177356: coprime offsets are never minimal counterexamples

State `(n, z)` with `z < n` stands for `rumorSeq b n z`; its successor is `(n + 1, b * z % (n + 1))`.
By strong induction on the offset `n` (for a fixed base `b`) it suffices to show that every
state at offset `n` terminates once every state at a smaller offset does.

New here, for every base `b ≥ 2` (`coprime_offset`): if `gcd(b, n) = 1` and `b < n`, every state at
offset `n` terminates once all states at offset `n - 1` do.  Every `z ≠ n - b` has a predecessor at
offset `n - 1`, and the orphan `n - b` is the successor of the extended start `(n - 1, n - 1)`.
Let `f` be the first `m > n` with `g = gcd(b, f) > 1`, `q = f / g`, `p = minFac b`, so `f ≤ n + p - 1`
and `g ≥ p`.  Every step into the moduli `n, ..., f - 1` is a bijection on the extended range, so
every value `≤ f - 1` at offset `f - 1` descends from a start `y ≤ n - 1` at offset `n - 1` or from
one of the `f - n` top states `(m, m)` (`cover`).  The residue class mod `q` of the orphan's value
has `g` elements below `f`.  If none of them came from a `y < n - 1`, then `g - 1 ≤ f - n ≤ p - 1 ≤ g - 1`,
so every top descendant lies in that class.  The tops `f - 1` and `f - 2` then force `q ∣ b`, so
`f = p ^ 2` and `b = p` is prime, and the top `f - 3` lands in another class for `p ≥ 5`.  For `p = 2`
only `(b, n) = (2, 3)` survives; it and `(3, 7)` are checked directly.  So the orphan merges at
offset `f` with the trajectory of a start `y < n - 1` (`coprime_merge`).

Also used (idea of @maximredmond, re-proved here): if `1 < gcd(b, n) < gcd(b, n + 1)`, the Chinese
remainder theorem gives a covered start that every state at offset `n` merges with at `n + 1`
(`gcd_increase`).

What is left are the offsets that share a factor with `b`, with no gcd increase, starting from a
state with no predecessor.  Both hypotheses keep the induction hypothesis (all states at smaller
offsets terminate):
* `H1`: base 2, even offset, odd start.
* `H2`: base `b ≥ 3`, `1 < gcd(b, n)`, `gcd(b, n + 1) ≤ gcd(b, n)`, a start with no predecessor.
For a prime base `p`, `H2` is exactly the offsets divisible by `p`.
-/

namespace OMA.R_oeis_a177356_R4

open A177356Offset



theorem rs_succ (b n z k : ℕ) :
    rumorSeq b n z (k + 1) = (b * rumorSeq b n z k) % (k + 1 + n) := rfl

theorem rs_zero (b n z : ℕ) : rumorSeq b n z 0 = z := rfl

theorem restart (b n z j k : ℕ) :
    rumorSeq b (n + j) (rumorSeq b n z j) k = rumorSeq b n z (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (b * rumorSeq b (n + j) (rumorSeq b n z j) k) % (k + 1 + (n + j)) =
        (b * rumorSeq b n z (j + k)) % (j + k + 1 + n)
      rw [ih, show k + 1 + (n + j) = j + k + 1 + n by omega]

theorem zero_stays (b n k : ℕ) : rumorSeq b n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rumorSeq, ih]

theorem tail_hits {b n z : ℕ} (j : ℕ) (h : ∃ m : ℕ, rumorSeq b n z m = 0) :
    ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [restart, Nat.add_comm j m, ← restart, hm, zero_stays]

theorem hit_of_merge {b n z y j : ℕ}
    (h : rumorSeq b n z j = rumorSeq b n y j) (hy : ∃ m : ℕ, rumorSeq b n y m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := tail_hits j hy
  rw [← h, restart] at hk
  exact ⟨j + k, hk⟩

/-- `b * (n - 1) mod n = n - b`. -/
theorem mul_pred_mod {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) : (b * (n - 1)) % n = n - b := by
  have hm : b * (n - 1) = (n - b) + n * (b - 1) := by
    have h1 : b * (n - 1) + b = b * n := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h2 : n * (b - 1) + n = b * n := by
      rw [Nat.mul_comm b n, ← Nat.mul_succ]; congr 1; omega
    omega
  rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Multiplication by a unit modulo `M` is onto. -/
theorem mul_surj {b M v : ℕ} (hcop : Nat.Coprime b M) (hv : v < M) :
    ∃ u < M, b * u % M = v := by
  obtain ⟨u, hu, hbu⟩ := Nat.exists_mul_mod_eq_of_coprime v hcop (by omega)
  exact ⟨u, hu, hbu.trans (Nat.mod_eq_of_lt hv)⟩

/-- Covering: across moduli coprime to `b`, every value at offset `N + j` (extended range
`[0, N + j]`) descends from a start `y ≤ N` at offset `N`, or from a top state `(m, m)`. -/
theorem cover (b N : ℕ) : ∀ j : ℕ, (∀ i, 1 ≤ i → i ≤ j → Nat.Coprime b (N + i)) →
    ∀ v ≤ N + j, (∃ y ≤ N, rumorSeq b N y j = v) ∨
      (∃ m, N < m ∧ m ≤ N + j ∧ rumorSeq b m m (N + j - m) = v) := by
  intro j
  induction j with
  | zero =>
      intro _ v hv
      exact Or.inl ⟨v, by omega, rfl⟩
  | succ j ih =>
      intro hcop v hv
      by_cases hvt : v = N + (j + 1)
      · refine Or.inr ⟨N + (j + 1), by omega, le_refl _, ?_⟩
        rw [Nat.sub_self, rs_zero, hvt]
      obtain ⟨u, hu, hbu⟩ := mul_surj (hcop (j + 1) (by omega) le_rfl) (show v < N + (j + 1) by omega)
      rcases ih (fun i hi hij => hcop i hi (by omega)) u (by omega) with
        ⟨y, hy, hyu⟩ | ⟨m, hm1, hm2, hmu⟩
      · refine Or.inl ⟨y, hy, ?_⟩
        rw [rs_succ, hyu, show j + 1 + N = N + (j + 1) by omega]
        exact hbu
      · refine Or.inr ⟨m, hm1, by omega, ?_⟩
        rw [show N + (j + 1) - m = (N + j - m) + 1 by omega, rs_succ, hmu,
          show N + j - m + 1 + m = N + (j + 1) by omega]
        exact hbu

theorem arith_top3 (b : ℕ) (hb : 4 ≤ b) : (b * (b * b - 2 - b)) % (b * b - 1) = b * b - b - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  have e1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
  rw [e1, show k * k + 8 * k + 16 - 2 - (k + 4) = k * k + 7 * k + 10 by omega,
    show k * k + 8 * k + 16 - 1 = k * k + 8 * k + 15 by omega,
    show k * k + 8 * k + 16 - (k + 4) - 2 = k * k + 7 * k + 10 by omega,
    show (k + 4) * (k * k + 7 * k + 10) = (k * k + 7 * k + 10) + (k * k + 8 * k + 15) * (k + 2) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem arith_mod_a (b : ℕ) (hb : 4 ≤ b) : (b * b - 1) % b = b - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  have e1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
  have e2 : (k + 4) * (k + 3) = k * k + 7 * k + 12 := by ring
  rw [e1, show k * k + 8 * k + 16 - 1 = (k + 3) + (k + 4) * (k + 3) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega
  
theorem arith_mod_b (b : ℕ) (hb : 4 ≤ b) : (b * b - b - 2) % b = b - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  have e1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
  have e2 : (k + 4) * (k + 2) = k * k + 6 * k + 8 := by ring
  rw [e1, show k * k + 8 * k + 16 - (k + 4) - 2 = (k + 2) + (k + 4) * (k + 2) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- At an offset `n` coprime to `b`, the orphan `n - b` (the successor of the extended start
`(n - 1, n - 1)`) merges with the trajectory of a start `y < n - 1` at offset `n - 1`. -/
theorem coprime_merge (b n : ℕ) (hb : 2 ≤ b) (hbn : b < n) (hcop : Nat.Coprime b n)
    (hex : ¬ (b = 2 ∧ n = 3)) (hex' : ¬ (b = 3 ∧ n = 7)) :
    ∃ y < n - 1, ∃ L, rumorSeq b (n - 1) y L = rumorSeq b (n - 1) (n - 1) L := by
  classical
  have hexf : ∃ m, n < m ∧ 1 < Nat.gcd b m :=
    ⟨b * n, by nlinarith, by rw [Nat.gcd_eq_left (Dvd.intro n rfl)]; omega⟩
  obtain ⟨hnf, hgf⟩ := Nat.find_spec hexf
  set f := Nat.find hexf with hfdef
  have hmin : ∀ m, n < m → m < f → Nat.Coprime b m := by
    intro m h1 h2
    have h := Nat.find_min hexf h2
    have hpos : 0 < Nat.gcd b m := Nat.gcd_pos_of_pos_left _ (by omega)
    unfold Nat.Coprime
    by_contra hne
    exact h ⟨h1, by omega⟩
  set p := Nat.minFac b with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpb : p ∣ b := Nat.minFac_dvd b
  have hp2 : 2 ≤ p := hp.two_le
  have hpn : n % p ≠ 0 := by
    intro h
    have h1 : p ∣ Nat.gcd b n := Nat.dvd_gcd hpb (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hfle : f ≤ n + p - 1 := by
    have hdm := Nat.div_add_mod n p
    have hlt := Nat.mod_lt n (show 0 < p by omega)
    have hm0 : n + (p - n % p) = p * (n / p + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hg : 1 < Nat.gcd b (n + (p - n % p)) := by
      have h1 : p ∣ Nat.gcd b (n + (p - n % p)) := Nat.dvd_gcd hpb ⟨n / p + 1, hm0⟩
      have hpos : 0 < Nat.gcd b (n + (p - n % p)) := Nat.gcd_pos_of_pos_left _ (by omega)
      have := Nat.le_of_dvd hpos h1
      omega
    have := Nat.find_min' hexf ⟨show n < n + (p - n % p) by omega, hg⟩
    omega
  set g := Nat.gcd b f with hgdef
  have hpg : p ≤ g := Nat.minFac_le_of_dvd hgf (Nat.gcd_dvd_left b f)
  have hgb : g ∣ b := Nat.gcd_dvd_left b f
  set q := f / g with hqdef
  have hfq : f = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b f)).symm
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hfq; omega
    · exact h
  set N := n - 1 with hN
  have hcov := cover b N (f - 1 - N) (by
    intro i hi hij
    by_cases hin : N + i = n
    · rw [hin]; exact hcop
    · exact hmin _ (by omega) (by omega))
  rw [show N + (f - 1 - N) = f - 1 by omega] at hcov
  have key : ∃ y < N, rumorSeq b N y (f - 1 - N) % q = rumorSeq b N N (f - 1 - N) % q := by
    by_contra hcon
    push Not at hcon
    set c := rumorSeq b N N (f - 1 - N) % q with hc
    have hcq : c < q := Nat.mod_lt _ hq
    set T := Finset.Ioc N (f - 1) with hT
    set S := T.filter (fun m => rumorSeq b m m (f - 1 - m) % q = c) with hS
    have hsub : (Finset.range g).image (fun k => c + k * q) ⊆
        insert (rumorSeq b N N (f - 1 - N)) (S.image (fun m => rumorSeq b m m (f - 1 - m))) := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨k, hkK, rfl⟩ := hv
      rw [Finset.mem_range] at hkK
      rw [Finset.mem_insert]
      by_cases hkne : c + k * q = rumorSeq b N N (f - 1 - N)
      · exact Or.inl hkne
      right
      have hvlt : c + k * q ≤ f - 1 := by
        have : (k + 1) * q ≤ g * q := Nat.mul_le_mul_right q (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hvmod : (c + k * q) % q = c := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcq]
      rcases hcov (c + k * q) hvlt with ⟨y, hy, hyv⟩ | ⟨m, hm1, hm2, hmv⟩
      · exfalso
        rcases Nat.lt_or_ge y N with hyN | hyN
        · apply hcon y hyN
          rw [hyv, hvmod]
        · have hyN' : y = N := by omega
          rw [hyN'] at hyv
          exact hkne hyv.symm
      · rw [Finset.mem_image]
        refine ⟨m, ?_, hmv⟩
        rw [hS, Finset.mem_filter, hT, Finset.mem_Ioc]
        exact ⟨⟨hm1, hm2⟩, by rw [hmv, hvmod]⟩
    have hcard : g - 1 ≤ S.card := by
      have e1 : ((Finset.range g).image (fun k => c + k * q)).card = g := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a a' h
        have : a * q = a' * q := by simp only at h; omega
        exact Nat.eq_of_mul_eq_mul_right hq this
      have e2 := Finset.card_le_card hsub
      have e3 := Finset.card_insert_le (rumorSeq b N N (f - 1 - N))
        (S.image (fun m => rumorSeq b m m (f - 1 - m)))
      have e4 : (S.image (fun m => rumorSeq b m m (f - 1 - m))).card ≤ S.card :=
        Finset.card_image_le
      omega
    have hTcard : T.card = f - 1 - N := Nat.card_Ioc N (f - 1)
    have hST : S.card ≤ T.card := Finset.card_filter_le _ _
    have hgp : g = p := by omega
    have hfn : f = n + p - 1 := by omega
    have hSeq : S = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hall : ∀ m, N < m → m ≤ f - 1 → rumorSeq b m m (f - 1 - m) % q = c := by
      intro m h1 h2
      have hmT : m ∈ T := by rw [hT]; exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
      rw [← hSeq, hS] at hmT
      exact (Finset.mem_filter.mp hmT).2
    have hc1 : (f - 1) % q = c := by
      have := hall (f - 1) (by omega) le_rfl
      rwa [Nat.sub_self, rs_zero] at this
    rcases Nat.lt_or_ge p 3 with hp3 | hp3
    · -- p = 2: only (b, n) = (2, 3) survives
      have hp2' : p = 2 := by omega
      have hΦN : rumorSeq b N N (f - 1 - N) = n - b := by
        rw [show f - 1 - N = 0 + 1 by omega, rs_succ, rs_zero, show 0 + 1 + N = n by omega]
        exact mul_pred_mod (by omega) (by omega)
      have hmod : n % q = (n - b) % q := by
        rw [hc, hΦN, show f - 1 = n by omega] at hc1
        exact hc1
      have hqb : q ∣ b := by
        have := Nat.sub_mod_eq_zero_of_mod_eq hmod
        rw [show n - (n - b) = b by omega] at this
        exact Nat.dvd_of_mod_eq_zero this
      have hqg : q ∣ g := Nat.dvd_gcd hqb ⟨g, by rw [hfq, Nat.mul_comm]⟩
      rw [hgp, hp2'] at hqg
      have hq2 : q ≤ 2 := Nat.le_of_dvd (by omega) hqg
      rw [hgp, hp2'] at hfq
      exact hex ⟨by omega, by omega⟩
    · -- p ≥ 3: the tops f - 1 and f - 2 force q ∣ b, hence f = p * p and b = p
      have hc2 : (f - 1 - b) % q = c := by
        have := hall (f - 2) (by omega) (by omega)
        rwa [show f - 1 - (f - 2) = 0 + 1 by omega, rs_succ, rs_zero,
          show 0 + 1 + (f - 2) = f - 1 by omega, show f - 2 = (f - 1) - 1 by omega,
          mul_pred_mod (by omega) (by omega)] at this
      have hqb : q ∣ b := by
        have := Nat.sub_mod_eq_zero_of_mod_eq (hc1.trans hc2.symm)
        rw [show f - 1 - (f - 1 - b) = b by omega] at this
        exact Nat.dvd_of_mod_eq_zero this
      have hqg : q ∣ g := Nat.dvd_gcd hqb ⟨g, by rw [hfq, Nat.mul_comm]⟩
      rw [hgp] at hqg
      rcases Nat.Prime.eq_one_or_self_of_dvd hp q hqg with hq1 | hqp
      · rw [hq1, hgp, Nat.mul_one] at hfq
        have := Nat.minFac_le (show 0 < b by omega)
        omega
      · rw [hqp, hgp] at hfq
        have hbprime : b.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (show 0 < b by omega) hnp
          rw [← hpdef, sq] at this
          omega
        have hbp : p = b := by rw [hpdef]; exact hbprime.minFac_eq
        rw [hbp] at hfq hfn hqp
        rcases Nat.lt_or_ge b 4 with hb4 | hb4
        · have hb3 : b = 3 := by omega
          rw [hb3] at hfq hfn
          exact hex' ⟨hb3, by omega⟩
        · have hc3 : (b * b - b - 2) % q = c := by
            have := hall (f - 3) (by omega) (by omega)
            rw [show f - 1 - (f - 3) = (0 + 1) + 1 by omega, rs_succ, rs_succ, rs_zero,
              show 0 + 1 + (f - 3) = f - 2 by omega, show 0 + 1 + 1 + (f - 3) = f - 1 by omega,
              show f - 3 = (f - 2) - 1 by omega, mul_pred_mod (by omega) (by omega), hfq,
              show b * b - 2 - b = b * b - 2 - b from rfl, arith_top3 b hb4] at this
            exact this
          rw [hfq, hqp, arith_mod_a b hb4] at hc1
          rw [hqp, arith_mod_b b hb4] at hc3
          omega
  obtain ⟨y, hy, hyq⟩ := key
  refine ⟨y, hy, f - N, ?_⟩
  rw [show f - N = (f - 1 - N) + 1 by omega, rs_succ, rs_succ,
    show f - 1 - N + 1 + N = f by omega]
  have h2 := Nat.ModEq.mul_left' b (show rumorSeq b N y (f - 1 - N) ≡ rumorSeq b N N (f - 1 - N) [MOD q] from hyq)
  have h3 : f ∣ b * q := by rw [hfq]; exact Nat.mul_dvd_mul_right hgb q
  exact Nat.ModEq.of_dvd h3 h2

/-- Coprime offsets are never minimal counterexamples. -/
theorem coprime_offset (b n : ℕ) (hb : 2 ≤ b) (hbn : b < n) (hcop : Nat.Coprime b n)
    (ih : ∀ k < n, ∀ x < k, ∃ m, rumorSeq b k x m = 0) :
    ∀ z < n, ∃ m, rumorSeq b n z m = 0 := by
  intro z hz
  by_cases hzo : z = n - b
  · by_cases hex : b = 2 ∧ n = 3
    · obtain ⟨rfl, rfl⟩ := hex
      subst hzo
      exact ⟨5, by decide⟩
    by_cases hex' : b = 3 ∧ n = 7
    · obtain ⟨rfl, rfl⟩ := hex'
      subst hzo
      exact ⟨23, by decide⟩
    obtain ⟨y, hy, L, hL⟩ := coprime_merge b n hb hbn hcop hex hex'
    have htop : ∃ m, rumorSeq b (n - 1) (n - 1) m = 0 :=
      hit_of_merge hL.symm (ih (n - 1) (by omega) y hy)
    obtain ⟨k, hk⟩ := tail_hits 1 htop
    have h1 : rumorSeq b (n - 1) (n - 1) 1 = n - b := by
      rw [rs_succ, rs_zero, show 0 + 1 + (n - 1) = n by omega]
      exact mul_pred_mod (by omega) (by omega)
    rw [h1, show n - 1 + 1 = n by omega, ← hzo] at hk
    exact ⟨k, hk⟩
  · obtain ⟨u, hu, hbu⟩ := mul_surj hcop hz
    have hu' : u < n - 1 := by
      by_contra h
      have hu1 : u = n - 1 := by omega
      rw [hu1, mul_pred_mod (by omega) (by omega)] at hbu
      exact hzo hbu.symm
    obtain ⟨k, hk⟩ := tail_hits 1 (ih (n - 1) (by omega) u hu')
    have h1 : rumorSeq b (n - 1) u 1 = z := by
      rw [rs_succ, rs_zero, show 0 + 1 + (n - 1) = n by omega]
      exact hbu
    rw [h1, show n - 1 + 1 = n by omega] at hk
    exact ⟨k, hk⟩


theorem hit_from_tail {b n z j : ℕ}
    (h : ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨j + k, (restart b n z j k).symm.trans hk⟩

theorem at_base_modulus {b n z : ℕ} (h : n < b) : ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - n ≠ 0 by omega)
  refine ⟨k + 1, ?_⟩
  rw [rs_succ, show k + 1 + n = b by omega, Nat.mul_mod_right]

theorem prior_start {b n z y : ℕ} (hn : 0 < n) (hy : y < n - 1) (heq : (b * y) % n = z)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := tail_hits 1 (ih (n - 1) (by omega) y hy)
  have h1 : rumorSeq b (n - 1) y 1 = z := by
    rw [rs_succ, rs_zero, show 0 + 1 + (n - 1) = n by omega]
    exact heq
  rw [h1, show n - 1 + 1 = n by omega] at hk
  exact ⟨k, hk⟩

/-- Every multiple of `gcd(b, n) > 1` below `n` has a predecessor at offset `n - 1`. -/
theorem covered_of_dvd {b n y : ℕ} (hd2 : 1 < Nat.gcd b n) (hy : y < n)
    (hd : Nat.gcd b n ∣ y) : ∃ w < n - 1, (b * w) % n = y := by
  set d := Nat.gcd b n with hdd
  have hdpos : 0 < d := by omega
  have hcop : Nat.Coprime (b / d) (n / d) := Nat.coprime_div_gcd_div_gcd hdpos
  have hbd : b = d * (b / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b n)).symm
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b n)).symm
  have hyd : y = d * (y / d) := (Nat.mul_div_cancel' hd).symm
  have hyn : y / d < n / d := by
    rcases Nat.lt_or_ge (y / d) (n / d) with h | h
    · exact h
    · have := Nat.mul_le_mul_left d h
      omega
  obtain ⟨u, hu, hbu⟩ := mul_surj hcop hyn
  have hn2 : n / d < n - 1 + 1 := by
    have h2 : 2 * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ hd2
    omega
  refine ⟨u, ?_, ?_⟩
  · have h2 : 2 * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ hd2
    have hpos : 0 < n / d := by omega
    omega
  · rw [hbd, hnd, Nat.mul_assoc, Nat.mul_mod_mul_left, hbu, ← hyd]

/-- Gcd increase (idea of @maximredmond): if `1 < gcd(b, n) < gcd(b, n + 1)`, every state at
offset `n` merges at offset `n + 1` with a covered state, found by the Chinese remainder theorem. -/
theorem gcd_increase {b n z : ℕ} (hd : 1 < Nat.gcd b n)
    (he : Nat.gcd b n < Nat.gcd b (n + 1))
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  set d := Nat.gcd b n with hdd
  set e := Nat.gcd b (n + 1) with hee
  set r := (n + 1) / e with hrr
  have her : n + 1 = e * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b (n + 1))).symm
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, Nat.mul_zero] at her; omega
    · exact h
  have hcop : Nat.Coprime d r := by
    have h1 : Nat.Coprime n (n + 1) := by
      have := (Nat.coprime_self_add_right (m := n) (n := 1)).mpr (Nat.coprime_one_right n)
      exact this
    exact Nat.Coprime.coprime_dvd_right ⟨e, by rw [her, Nat.mul_comm]⟩
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right b n) h1)
  let y := Nat.chineseRemainder hcop 0 z
  have hy0 : (y : ℕ) ≡ 0 [MOD d] := y.2.1
  have hyz : (y : ℕ) ≡ z [MOD r] := y.2.2
  have hylt : (y : ℕ) < d * r := Nat.chineseRemainder_lt_mul hcop 0 z (by omega) (by omega)
  have hdr : d * r < n + 1 := by
    rw [her]; exact Nat.mul_lt_mul_of_pos_right he hrpos
  have hyn : (y : ℕ) < n := by omega
  have hdy : d ∣ (y : ℕ) := Nat.dvd_of_mod_eq_zero hy0
  obtain ⟨w, hw, hbw⟩ := covered_of_dvd hd hyn hdy
  have hycov := prior_start (by omega) hw hbw ih
  refine hit_of_merge (j := 1) (y := (y : ℕ)) ?_ hycov
  rw [rs_succ, rs_succ, rs_zero, rs_zero, show 0 + 1 + n = n + 1 by omega]
  have h2 := Nat.ModEq.mul_left' b hyz.symm
  have h3 : n + 1 ∣ b * r := by rw [her]; exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left b (n + 1)) r
  exact Nat.ModEq.of_dvd h3 h2

/-- Binary leaf: even offset, odd start (the even starts have predecessors). -/
def H1 : Prop :=
  ∀ n z : ℕ, 2 ≤ n → n % 2 = 0 → z < n → z % 2 = 1 →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

/-- Higher bases: an offset sharing a factor with `b`, no gcd increase at the next step, and a
start with no predecessor. -/
def H2 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n → 1 < Nat.gcd b n → Nat.gcd b (n + 1) ≤ Nat.gcd b n → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) →
    ∃ m : ℕ, rumorSeq b n z m = 0

theorem normalized (h1 : H1) (h2 : H2) {b : ℕ} (hb : 2 ≤ b) :
    ∀ n z : ℕ, z < n → ∃ m : ℕ, rumorSeq b n z m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro z hz
      have ih' : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0 :=
        fun k hk x hx => ih k hk x hx
      by_cases hn : n < b
      · exact at_base_modulus hn
      by_cases hcop : Nat.Coprime b n
      · have hbn : b < n := by
          rcases Nat.lt_or_ge b n with h | h
          · exact h
          · have hbn : b = n := by omega
            rw [hbn, Nat.Coprime, Nat.gcd_self] at hcop
            omega
        exact coprime_offset b n hb hbn hcop ih' z hz
      have hd : 1 < Nat.gcd b n := by
        have hpos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_left _ (by omega)
        unfold Nat.Coprime at hcop
        omega
      by_cases hp : ∃ y < n - 1, (b * y) % n = z
      · obtain ⟨y, hy, heq⟩ := hp
        exact prior_start (by omega) hy heq ih'
      push Not at hp
      by_cases hinc : Nat.gcd b n < Nat.gcd b (n + 1)
      · exact gcd_increase hd hinc ih'
      by_cases hb2 : b = 2
      · subst hb2
        have hn2 : n % 2 = 0 := by
          have : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
          have hle := Nat.le_of_dvd (by omega) this
          have hg2 : Nat.gcd 2 n = 2 := by omega
          have := Nat.gcd_dvd_right 2 n
          rw [hg2] at this
          omega
        have hz2 : z % 2 = 1 := by
          by_contra hze
          exact hp (z / 2) (by omega) (by rw [show 2 * (z / 2) = z by omega, Nat.mod_eq_of_lt hz])
        exact h1 n z (by omega) hn2 hz hz2 ih'
      · exact h2 b n z (by omega) (by omega) hd (by omega) hz hp ih'

theorem main : H1 → H2 → A177356Offset.Conjecture := by
  intro h1 h2 b n z hb hn
  apply hit_from_tail (j := 1)
  apply normalized h1 h2 (by omega)
  rw [rs_succ, rs_zero, show 0 + 1 + n = n + 1 by omega]
  exact Nat.mod_lt _ (by omega)

end OMA.R_oeis_a177356_R4

#print axioms OMA.R_oeis_a177356_R4.main
