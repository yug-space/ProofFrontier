import TierA.BalancedCutSampling
import TierA.BalancedCutAveraging

/-! Rooted partial-colouring inequality from the balanced-cut calculation
in FlagCertificate.md. Unknown vertices are rounded together, then uniformly flipped. -/
namespace FlagCutPolicy
open Finset SimpleGraph
open scoped Classical
abbrev Vertex := Fin 25
abbrev Policy := Vertex → Option Bool
abbrev Graph := SimpleGraph Vertex
abbrev Edge := Sym2 Vertex

/-- Scaled upper bound for the collision probability of an edge. -/
def weight (a b : Option Bool) : ℤ :=
  match a, b with
  | some x, some y => if x = y then 371450 else 0
  | none, none => 129097
  | _, _ => 185725

private def paint (a : Option Bool) (c flip : Bool) : Bool :=
  a.getD (xor c flip)

private def indicator (a b : Bool) : ℤ := if a = b then 1 else 0

private def twoLoss (a b : Option Bool) (x y : Bool) : ℤ :=
  indicator (paint a x false) (paint b y false) + indicator (paint a x true) (paint b y true)

private theorem two_unknown (x y : Bool) :
    twoLoss none none x y = 2 * indicator x y := by cases x <;> cases y <;> decide

private theorem one_unknown (x y z : Bool) :
    twoLoss none (some z) x y = 1 ∧ twoLoss (some z) none x y = 1 := by
  cases x <;> cases y <;> cases z <;> decide

private theorem both_fixed (a b x y : Bool) :
    twoLoss (some a) (some b) x y = 2 * indicator a b := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

/-- The graph induced by the unknown vertices, with the remaining vertices isolated. -/
def unknownGraph (G : Graph) (p : Policy) : Graph where
  Adj u v := G.Adj u v ∧ p u = none ∧ p v = none
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private noncomputable def samples := (univ : Finset Vertex).powersetCard 12
private abbrev Draw := Finset Vertex × BalancedCutAveraging.Coins
private noncomputable def draws : Finset Draw := samples ×ˢ univ
private noncomputable def rounded (G : Graph) (s : Draw) (v : Vertex) : Bool :=
  BalancedCutAveraging.colour (BalancedCutSampling.vertexSign G s.1 v) s.2 v

private theorem unknown_bound (G : Graph) (ht : G.CliqueFree 3) {u v : Vertex}
    (uv : G.Adj u v) :
    371450 * (∑ s ∈ draws, indicator (rounded G s u) (rounded G s v)) ≤
      129097 * (draws.card : ℤ) := by
  have bound (s : Finset Vertex) (a : Vertex) :
      -1 ≤ BalancedCutSampling.vertexSign G s a ∧ BalancedCutSampling.vertexSign G s a ≤ 1 := by
    rcases BalancedCutSampling.vertexSign_values G s a with h | h | h <;> simp [h]
  have hh := BalancedCutSampling.edge_collision_bound G ht uv
  change 371450 * ((samples.card : ℤ) + ∑ s ∈ samples,
    BalancedCutSampling.vertexSign G s u * BalancedCutSampling.vertexSign G s v) ≤
      129097 * (2 * (samples.card : ℤ)) at hh
  have summand (s : Finset Vertex) :
      (∑ t : BalancedCutAveraging.Coins, indicator (rounded G (s,t) u) (rounded G (s,t) v)) =
        16777216 * (1 + BalancedCutSampling.vertexSign G s u * BalancedCutSampling.vertexSign G s v) :=
    BalancedCutAveraging.tie_sum u v uv.ne _ _ (bound s u) (bound s v)
  simp only [draws, sum_product, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.reducePow, Nat.cast_mul, Nat.cast_ofNat]
  rw [sum_congr rfl (fun s (_ : s ∈ samples) => summand s),
    ← mul_sum, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith

private theorem per_edge (G : Graph) (ht : G.CliqueFree 3) (p : Policy)
    {u v : Vertex} (uv : G.Adj u v) :
    371450 * (∑ s ∈ draws, twoLoss (p u) (p v)
        (rounded (unknownGraph G p) s u) (rounded (unknownGraph G p) s v)) ≤
      (2 * (draws.card : ℤ)) * weight (p u) (p v) := by
  cases hu : p u with
  | none =>
    cases hv : p v with
    | none =>
      have sub : unknownGraph G p ≤ G := fun _ _ h => h.1
      have adj : (unknownGraph G p).Adj u v := ⟨uv, hu, hv⟩
      have h := unknown_bound (unknownGraph G p) (ht.anti sub) adj
      simp only [two_unknown, ← mul_sum, weight]
      linarith
    | some b =>
      simp only [(one_unknown _ _ _).1, sum_const, nsmul_eq_mul, mul_one, weight]
      ring_nf
      rfl
  | some a =>
    cases hv : p v with
    | none =>
      simp only [(one_unknown _ _ _).2, sum_const, nsmul_eq_mul, mul_one, weight]
      ring_nf
      rfl
    | some b =>
      simp only [both_fixed, sum_const, nsmul_eq_mul, weight, indicator]
      split_ifs <;> ring_nf <;> rfl

/-- Every full colouring has at least 26 monochromatic edges. -/
def all_losses_ge_26 (G : Graph) : Prop := ∀ c : Vertex → Bool,
  26 ≤ (G.edgeFinset.filter (fun e => c e.out.1 = c e.out.2)).card

/-- Sum of the scaled edge weights of any rooted policy in a counterexample. -/
theorem weighted_policy_bound (G : Graph) (ht : G.CliqueFree 3) (p : Policy)
    (hard : all_losses_ge_26 G) :
    (371450 * 26 : ℤ) ≤ ∑ e ∈ G.edgeFinset, weight (p e.out.1) (p e.out.2) := by
  let color (s : Draw) (v : Vertex) := rounded (unknownGraph G p) s v
  have low (s : Draw) (flip : Bool) :
      (26 : ℤ) ≤ ∑ e ∈ G.edgeFinset,
        indicator (paint (p e.out.1) (color s e.out.1) flip) (paint (p e.out.2) (color s e.out.2) flip) := by
    simp only [indicator, sum_boole]
    exact_mod_cast hard (fun v => paint (p v) (color s v) flip)
  let loss (s : Draw) (e : Edge) := twoLoss (p e.out.1) (p e.out.2) (color s e.out.1) (color s e.out.2)
  have low2 (s : Draw) : (2 * 26 : ℤ) ≤ ∑ e ∈ G.edgeFinset, loss s e := by
    simp only [loss, twoLoss, sum_add_distrib]
    linarith [low s false, low s true]
  have upper (e) (he : e ∈ G.edgeFinset) :
      371450 * (∑ s ∈ draws, loss s e) ≤ (2 * (draws.card : ℤ)) * weight (p e.out.1) (p e.out.2) := by
    have adj : G.Adj e.out.1 e.out.2 := by
      change s(e.out.1,e.out.2) ∈ G.edgeSet
      rw [show s(e.out.1,e.out.2) = e from e.out_eq]
      exact SimpleGraph.mem_edgeFinset.mp he
    exact per_edge G ht p adj
  have inequality : 2 * (draws.card : ℤ) * (371450 * 26) ≤
      (2 * (draws.card : ℤ)) * ∑ e ∈ G.edgeFinset, weight (p e.out.1) (p e.out.2) := calc
    _ = 371450 * ∑ _s ∈ draws, (2 * 26 : ℤ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 371450 * ∑ s ∈ draws, ∑ e ∈ G.edgeFinset, loss s e :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun s _ => low2 s)) (by decide)
    _ = ∑ e ∈ G.edgeFinset, 371450 * ∑ s ∈ draws, loss s e := by rw [sum_comm, mul_sum]
    _ ≤ _ := (sum_le_sum upper).trans_eq (mul_sum ..).symm
  have hne : draws.Nonempty :=
    (powersetCard_nonempty.mpr (by simp) : samples.Nonempty).product univ_nonempty
  have pos : (0 : ℤ) < draws.card := by exact_mod_cast card_pos.mpr hne
  exact le_of_mul_le_mul_left inequality (by positivity)

/-- Scaled form of 26 ≤ same + mixed/2 + (129097/371450)·unknown.
All three counts are of unordered edges. -/
theorem policy_bound (G : Graph) (ht : G.CliqueFree 3) (p : Policy) (hard : all_losses_ge_26 G) :
    (371450 * 26 : ℤ) ≤
      371450 * ((G.edgeFinset.filter (fun e => (p e.out.1).isSome ∧ p e.out.1 = p e.out.2)).card : ℤ) +
      185725 * ((G.edgeFinset.filter (fun e => (p e.out.1).isSome ≠ (p e.out.2).isSome)).card : ℤ) +
      129097 * ((G.edgeFinset.filter (fun e => p e.out.1 = none ∧ p e.out.2 = none)).card : ℤ) := by
  have w (a b : Option Bool) : weight a b =
      371450 * (if a.isSome ∧ a = b then 1 else 0) +
      185725 * (if a.isSome ≠ b.isSome then 1 else 0) +
      129097 * (if a = none ∧ b = none then 1 else 0) := by
    cases a with
    | none => cases b <;> simp [weight]
    | some a => cases b with
      | none => simp [weight]
      | some b => by_cases he : a = b <;> simp [weight, he]
  have h := weighted_policy_bound G ht p hard
  simpa only [w, sum_add_distrib, ← mul_sum, sum_boole] using h

/-- Rational form for sampling the weighted edges over induced seven-vertex sets. -/
theorem rational_policy_bound (G : Graph) (ht : G.CliqueFree 3) (p : Policy)
    (hard : all_losses_ge_26 G) :
    (26 : ℚ) ≤ ∑ e ∈ G.edgeFinset, (weight (p e.out.1) (p e.out.2) : ℚ) / 371450 := by
  have hz := weighted_policy_bound G ht p hard
  have hq : (371450 * 26 : ℚ) ≤ ∑ e ∈ G.edgeFinset, (weight (p e.out.1) (p e.out.2) : ℚ) := by
    exact_mod_cast hz
  rw [← sum_div, le_div_iff₀ (by norm_num)]
  linarith

#print axioms rational_policy_bound
#print axioms weighted_policy_bound
#print axioms policy_bound
end FlagCutPolicy
