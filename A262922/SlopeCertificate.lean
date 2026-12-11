import Std

/-! Finite obstruction used after the paper proof that all positive slopes are
integral, bounded by 8, and force R ≤ 60. m is the target index of the update. -/

namespace A262922.PositiveSlope

/-- An integer slope updates by addition of one, or by exact division by
the same gcd as the sequence. Test whether a proposed slope survives n updates. -/
def survives (R : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, m, x, u =>
    let d := Nat.gcd x m
    if d = 1 then survives R n (m+1) (x+m+R) (u+1)
    else if u % d = 0 then survives R n (m+1) (x/d) (u/d)
    else false

def initial (R : Nat) (branch : Fin 4) : Nat :=
  match branch.val with
  | 0 => R
  | 1 => R + 2
  | 2 => 2*R
  | _ => 2*R + 2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem table :
    ∀ i : Fin 57, ∀ b : Fin 4, ∀ s : Fin 8,
      survives (i.val+4) 21 2 (initial (i.val+4) b) (s.val+1) = false := by
  decide

/-- Every legal positive starting slope for all four possible inputs fails
to remain integral through the update at target 22 at the latest. -/
theorem finite_obstruction (R u : Nat) (hR : 4 ≤ R) (hR' : R ≤ 60)
    (hu : 0 < u) (hu' : u ≤ 8) (b : Fin 4) :
    survives R 21 2 (initial R b) u = false := by
  have h := table ⟨R-4, by omega⟩ b ⟨u-1, by omega⟩
  change survives ((R-4)+4) 21 2 (initial ((R-4)+4) b) ((u-1)+1) = false at h
  rwa [show R-4+4=R by omega, show u-1+1=u by omega] at h

/-- Any sequence of integer slopes obeying the affine step identities passes
the executable test on every finite window. -/
theorem survives_of_traces (R : Nat) (x u : Nat → Nat)
    (addStep : ∀ j, (x j).gcd (j+2) = 1 →
      x (j+1) = x j + (j+2) + R ∧ u (j+1) = u j + 1)
    (divStep : ∀ j, (x j).gcd (j+2) ≠ 1 →
      x (j+1) = x j / (x j).gcd (j+2) ∧ u j = (x j).gcd (j+2) * u (j+1))
    (n j : Nat) : survives R n (j+2) (x j) (u j) = true := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    by_cases hd : (x j).gcd (j+2) = 1
    · obtain ⟨hx, hu⟩ := addStep j hd
      rw [survives, if_pos hd, ← hx, ← hu]
      exact ih (j+1)
    · obtain ⟨hx, hu⟩ := divStep j hd
      have dp : 0 < (x j).gcd (j+2) := Nat.gcd_pos_of_pos_right _ (by omega)
      have hm : u j % (x j).gcd (j+2) = 0 := by rw [hu]; simp
      have hq : u j / (x j).gcd (j+2) = u (j+1) := by
        rw [hu, Nat.mul_div_cancel_left _ dp]
      rw [survives, if_neg hd, if_pos hm, ← hx, hq]
      exact ih (j+1)

/-- No infinite integer slope trace can satisfy the actual recurrence for
any of the four initial values in the finite range supplied by the paper. -/
theorem no_integral_trace (R : Nat) (hR : 4 ≤ R) (hR' : R ≤ 60) (b : Fin 4)
    (x u : Nat → Nat) (hx : x 0 = initial R b) (hu : 0 < u 0) (hu' : u 0 ≤ 8)
    (addStep : ∀ j, (x j).gcd (j+2) = 1 →
      x (j+1) = x j + (j+2) + R ∧ u (j+1) = u j + 1)
    (divStep : ∀ j, (x j).gcd (j+2) ≠ 1 →
      x (j+1) = x j / (x j).gcd (j+2) ∧ u j = (x j).gcd (j+2) * u (j+1)) :
    False := by
  have h := survives_of_traces R x u addStep divStep 21 0
  change survives R 21 2 (x 0) (u 0) = true at h
  rw [hx, finite_obstruction R (u 0) hR hR' hu hu' b] at h
  contradiction

end A262922.PositiveSlope

#print axioms A262922.PositiveSlope.finite_obstruction

#print axioms A262922.PositiveSlope.no_integral_trace
