import LeafBridge
import Mathlib.Combinatorics.SimpleGraph.Sum

open SimpleGraph Finset
open scoped Classical
namespace Erdos23.LeafBridge
open OMA.R_Erdos23_erdos_23_R2

/-- The sharp two tails of Balogh–Clemen–Lidický, Theorem 1.2(b,c).
The inequalities clear the denominators in the thresholds for e / (N choose 2).
Loss counts both orientations of every monochromatic edge. -/
abbrev PublishedTails : Prop := ∃ cutoff : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let N := Fintype.card V
  let m := G.edgeFinset.card
  cutoff ≤ N → G.CliqueFree 3 →
    (20000 * m + 2486 * N ≤ 2486 * N ^ 2 ∨ 3197 * N ^ 2 ≤ 20000 * m + 3197 * N) →
    ∃ c : V → Bool, 25 * Blowup.loss G c ≤ 2 * N ^ 2

private theorem constant_loss {V : Type} [Fintype V] (G : SimpleGraph V) :
    Blowup.loss G (fun _ ↦ false) = 2 * G.edgeFinset.card := by
  rw [Blowup.twice_edges]
  simp

private theorem padded_loss {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℕ)
    (c : V ⊕ Fin p → Bool) :
    Blowup.loss (G ⊕g (⊥ : SimpleGraph (Fin p))) c = Blowup.loss G (c ∘ Sum.inl) := by
  classical
  simp only [Blowup.loss, Fintype.sum_sum_type]
  simp

/-- The blow-up is padded with one isolated vertex in the sparse tail to
retain the endpoint. The padding cost vanishes by integrality for large t. -/
theorem tails_of_published (paper : PublishedTails) : Tails := by
  classical
  obtain ⟨cutoff, paper⟩ := paper
  intro n V _ G hc tf outside
  by_cases hn : n = 0
  · subst n
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hc)
    have empty : G = ⊥ := by ext v; exact isEmptyElim v
    exact ⟨∅, by simp [empty]⟩
  let t := cutoff + 2 * n + 2
  have ht : 0 < t := by dsimp [t]; omega
  have : NeZero t := ⟨ht.ne'⟩
  let A := ZMod t
  let K := G.comap (Prod.fst : V × A → V)
  have ca : Fintype.card A = t := ZMod.card t
  have kedge : K.edgeFinset.card = t ^ 2 * G.edgeFinset.card := by
    have h := Blowup.constant_fibres (A := A) G (fun _ ↦ false)
    change Blowup.loss K (fun _ ↦ false) = _ at h
    rw [constant_loss, constant_loss, ca] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    calc
      _ = _ := h
      _ = _ := by ac_rfl
  have ktf : K.CliqueFree 3 := by
    intro s hs
    obtain ⟨u,v,w, huv,huw,hvw,_⟩ := is3Clique_iff.mp hs
    exact tri tf (a := u.1) (b := v.1) (c := w.1) huv huw hvw
  let m := G.edgeFinset.card
  have hband : 400 * m ≤ 1243 * n ^ 2 ∨ 3197 * n ^ 2 ≤ 800 * m := by
    change ¬ (_ ∧ _) at outside
    change 400 * G.edgeFinset.card ≤ _ ∨ _ ≤ 800 * G.edgeFinset.card
    omega
  obtain ⟨p,hp,hthresh⟩ : ∃ p : ℕ, p ≤ 1 ∧
      (20000 * (t ^ 2 * m) + 2486 * (5*n*t+p) ≤ 2486 * (5*n*t+p)^2 ∨
       3197 * (5*n*t+p)^2 ≤ 20000 * (t ^ 2 * m) + 3197 * (5*n*t+p)) := by
    rcases hband with lo | hi
    · refine ⟨1, by decide, Or.inl ?_⟩
      nlinarith only [Nat.mul_le_mul_left (50 * t^2) lo, Nat.zero_le (n*t)]
    · refine ⟨0, by decide, Or.inr ?_⟩
      nlinarith only [Nat.mul_le_mul_left (25 * t^2) hi, Nat.zero_le (n*t)]
  let H := K ⊕g (⊥ : SimpleGraph (Fin p))
  have hedge : H.edgeFinset.card = t^2*m := by
    have h := padded_loss K p (fun _ ↦ false)
    change Blowup.loss H (fun _ ↦ false) = Blowup.loss K (fun _ ↦ false) at h
    rw [constant_loss, constant_loss] at h
    exact (Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide) h).trans kedge
  have htf : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨u,v,w,huv,huw,hvw,_⟩ := is3Clique_iff.mp hs
    cases u <;> cases v <;> cases w <;> simp_all [H]
    exact tri ktf huv huw hvw
  have order : Fintype.card ((V × A) ⊕ Fin p) = 5*n*t+p := by simp [hc, ca]
  have lower : cutoff ≤ 5*n*t+p := by
    have := Nat.mul_le_mul_right t (show 1 ≤ 5*n by omega)
    dsimp [t] at *
    omega
  obtain ⟨c, h⟩ := paper _ H (order ▸ lower) htf (by simpa only [order, hedge] using hthresh)
  change 25 * Blowup.loss (K ⊕g (⊥ : SimpleGraph (Fin p))) c ≤ _ at h
  rw [padded_loss, order] at h
  obtain ⟨s, section_le⟩ := Blowup.choose_section G (c ∘ Sum.inl)
  rw [ca] at section_le
  apply (good_iff G n).2
  refine ⟨_, show Blowup.loss G (fun u ↦ c (.inl (u, s u))) ≤ 2 * n^2 from ?_⟩
  by_contra! bad
  have lowerLoss := Nat.mul_le_mul_left (t^2) (Nat.succ_le_of_lt bad)
  have upper := Nat.pow_le_pow_left (Nat.add_le_add_left hp (5*n*t)) 2
  have gap : 2*n+2 ≤ t := by dsimp [t]; omega
  have gapMul := Nat.mul_le_mul_right t gap
  change t^2 * Blowup.loss G (fun u ↦ c (.inl (u,s u))) ≤ _ at section_le
  nlinarith only [lowerLoss, section_le, h, upper, gapMul, ht]

theorem general_of_published_middle (paper : PublishedTails) (middle : MiddleCase) :
    Erdos23.Statements.general := general_of_tails_middle (tails_of_published paper) middle

#print axioms general_of_published_middle
end Erdos23.LeafBridge
