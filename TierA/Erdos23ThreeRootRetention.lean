import Mathlib.Tactic

/-! The two Clebsch recolourings win throughout the independent edge retention
family in the relevant density range. The exact profile enumeration and its
polynomial identities are replayed by check_three_root_retention.py. -/
namespace Erdos23ThreeRootRetention

def gainOne (p q : ℚ) : ℚ :=
  5*p^4 - 10*p^3 + 4*p^2*q^2 - 8*p^2*q + 11*p^2 +
    3*p*q^3 - 12*p*q^2 + 8*p*q - 2*q^4 + 8*q^3 - 8*q^2

def gainTwo (p q : ℚ) : ℚ :=
  2 * (2*p^3*q - 2*p^2*q^2 + 2*p^2*q - 11*p^2 +
    2*p*q^2 - 7*p*q + 14*p - 2*q^2)

private theorem first_box (x y : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : gainOne (7/10 + x/4) (64/75 + 11*y/75) < 0 := by
  have hx0 : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hy0 : 0 ≤ 1-y := sub_nonneg.mpr hy'
  let gap : ℚ :=
    (23019901/36000000) * (1-x)^4 * (1-y)^4 +
    (6923315293/2025000000) * (1-x)^4 * y * (1-y)^3 +
    (8589387613/1350000000) * (1-x)^4 * y^2 * (1-y)^2 +
    (10156782013/2025000000) * (1-x)^4 * y^3 * (1-y) +
    (11612082013/8100000000) * (1-x)^4 * y^4 +
    (18445357/9000000) * x * (1-x)^3 * (1-y)^4 +
    (6034543693/506250000) * x * (1-x)^3 * y * (1-y)^3 +
    (7838793613/337500000) * x * (1-x)^3 * y^2 * (1-y)^2 +
    (9540844513/506250000) * x * (1-x)^3 * y^3 * (1-y) +
    (11126082013/2025000000) * x * (1-x)^3 * y^4 +
    (40728139/18000000) * x^2 * (1-x)^2 * (1-y)^4 +
    (5083079593/337500000) * x^2 * (1-x)^2 * y * (1-y)^3 +
    (2342642371/75000000) * x^2 * (1-x)^2 * y^2 * (1-y)^2 +
    (8865844513/337500000) * x^2 * (1-x)^2 * y^3 * (1-y) +
    (10581019513/1350000000) * x^2 * (1-x)^2 * y^4 +
    (7849469/9000000) * x^3 * (1-x) * (1-y)^4 +
    (3942360493/506250000) * x^3 * (1-x) * y * (1-y)^3 +
    (6030225613/337500000) * x^3 * (1-x) * y^2 * (1-y)^2 +
    (8005219513/506250000) * x^3 * (1-x) * y^3 * (1-y) +
    (9850332013/2025000000) * x^3 * (1-x) * y^4 +
    (72738149/63281250) * x^4 * y * (1-y)^3 +
    (142528859/42187500) * x^4 * y^2 * (1-y)^2 +
    (417137743/126562500) * x^4 * y^3 * (1-y) +
    (33786148/31640625) * x^4 * y^4
  have eq : gainOne (7/10 + x/4) (64/75 + 11*y/75) = (-533867987/8100000000) - gap := by
    dsimp [gap, gainOne]
    ring
  have nonneg : 0 ≤ gap := by dsimp [gap]; positivity
  rw [eq]
  linarith

private theorem second_box (x y : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : gainTwo (19/20 + x/20) (64/75 + 11*y/75) < 0 := by
  have hx0 : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hy0 : 0 ≤ 1-y := sub_nonneg.mpr hy'
  let gap : ℚ :=
    (467973/250000) * (1-x)^3 * y * (1-y) +
    (1465387/750000) * (1-x)^3 * y^2 +
    (118511/187500) * x * (1-x)^2 * (1-y)^2 +
    (646159/93750) * x * (1-x)^2 * y * (1-y) +
    (203439/31250) * x * (1-x)^2 * y^2 +
    (1455239/1125000) * x^2 * (1-x) * (1-y)^2 +
    (1542143/187500) * x^2 * (1-x) * y * (1-y) +
    (898131/125000) * x^2 * (1-x) * y^2 +
    (743693/1125000) * x^3 * (1-y)^2 +
    (600631/187500) * x^3 * y * (1-y) +
    (985631/375000) * x^3 * y^2
  have eq : gainTwo (19/20 + x/20) (64/75 + 11*y/75) = (-514369/375000) - gap := by
    dsimp [gap, gainTwo]
    ring
  have nonneg : 0 ≤ gap := by dsimp [gap]; positivity
  rw [eq]
  linarith

/-- For old-cut cost at least 1/25 and density above 0.2486, the
retention rates in this family satisfy these box constraints. -/
theorem one_gain_negative (p q : ℚ) (hp : 7/10 ≤ p) (hp' : p ≤ 1)
    (hq : 64/75 ≤ q) (hq' : q ≤ 1) : gainOne p q < 0 ∨ gainTwo p q < 0 := by
  let y : ℚ := (75*q - 64)/11
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy' : y ≤ 1 := by dsimp [y]; linarith
  have q_eq : (64/75 : ℚ) + 11*y/75 = q := by dsimp [y]; ring
  by_cases h : p ≤ 19/20
  · left
    let x : ℚ := 4*(p - 7/10)
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hx' : x ≤ 1 := by dsimp [x]; linarith
    have p_eq : (7/10 : ℚ) + x/4 = p := by dsimp [x]; ring
    rw [← p_eq, ← q_eq]
    exact first_box x y hx hx' hy hy'
  · right
    let x : ℚ := 20*(p - 19/20)
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hx' : x ≤ 1 := by dsimp [x]; linarith
    have p_eq : (19/20 : ℚ) + x/20 = p := by dsimp [x]; ring
    rw [← p_eq, ← q_eq]
    exact second_box x y hx hx' hy hy'

#print axioms one_gain_negative
end Erdos23ThreeRootRetention
