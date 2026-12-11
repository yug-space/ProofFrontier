import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-186227
-- Bob Spaghetti · https://mathoverflow.net/questions/186227
-- Credit: @t1c1
section

namespace OMA.S_mo_186227

noncomputable def G (p : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p,
    if n < m then
      |(∑ i ∈ Finset.Icc n m, (f i : ℝ)) / ((m : ℝ) - n + 1) -
        (∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) / p|
    else 0

def Adm (p k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 p, f i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 p, f i = k

private def Alt (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < p → f i + f (i+1) = 1

private theorem balance {p : ℕ} {f : ℕ → ℕ} (h : Alt p f)
    (_bit : ∀ i ∈ Finset.Icc 1 p, f i ≤ 1) {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) (hm : m ≤ p) :
    2*(∑ i ∈ Finset.Icc n m, f i) + 1 = (m+1-n) + f n + f m := by
  induction m, hnm using Nat.le_induction with
  | base => simp; omega
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have eq := h k (by omega) (by omega)
    have step := ih (by omega)
    omega

private noncomputable def cost (f : ℕ → ℕ) (n m : ℕ) : ℝ :=
  if n < m then |2*(∑ i ∈ Finset.Icc n m, (f i : ℝ)) - ((m : ℝ)-n+1)| /
    (2*((m : ℝ)-n+1)) else 0

private theorem total {p : ℕ} (hp : 0 < p) (ev : Even p)
    {f : ℕ → ℕ} (hf : Adm p (p/2) f) :
    G p f = ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p, cost f n m := by
  have one : (∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) / p = 1/2 := by
    have t : 2*(∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) = p := by
      rw [← Nat.cast_sum, hf.2]
      obtain ⟨k,hk⟩ := ev
      exact_mod_cast (show 2*(p/2) = p by omega)
    apply (div_eq_iff (by positivity : (p : ℝ) ≠ 0)).mpr
    linarith
  unfold G cost
  simp_rw [one]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with lt
  · have pos : 0 < (m : ℝ)-n+1 := by
      have h : (n : ℝ) < m := by exact_mod_cast lt
      linarith
    rw [← abs_of_pos (show 0 < 2*((m : ℝ)-n+1) by positivity),← abs_div]
    congr 1
    field_simp
  · rfl

private theorem best {p : ℕ} {f : ℕ → ℕ} (h : Alt p f)
    (bit : ∀ i ∈ Finset.Icc 1 p, f i ≤ 1) (g : ℕ → ℕ)
    (n : ℕ) (hn : n ∈ Finset.Icc 1 p) (m : ℕ) (hm : m ∈ Finset.Icc 1 p) :
    cost f n m ≤ cost g n m := by
  unfold cost
  split_ifs with lt
  · have pos : (n : ℝ) < m := by exact_mod_cast lt
    apply div_le_div_of_nonneg_right _ (by linarith)
    have t := balance h bit (Finset.mem_Icc.mp hn).1 lt.le (Finset.mem_Icc.mp hm).2
    have u := bit n hn
    have v := bit m hm
    rw [← Nat.cast_sum,← Nat.cast_sum]
    have zz : |2*((∑ i ∈ Finset.Icc n m, f i : ℕ) : ℤ) - ((m : ℤ)-n+1)| ≤
        |2*((∑ i ∈ Finset.Icc n m, g i : ℕ) : ℤ) - ((m : ℤ)-n+1)| := by
      rw [abs_eq_max_neg,abs_eq_max_neg]
      omega
    exact_mod_cast zz
  · exact le_rfl

private theorem neighbor (f : ℕ → ℕ) (i : ℕ) :
    cost f i (i+1) = 0 ↔ f i + f (i+1) = 1 := by
  simp only [cost,if_pos (Nat.lt_succ_self i),Finset.sum_Icc_succ_top (Nat.le_succ i),
    Finset.Icc_self,Finset.sum_singleton,Nat.cast_add,Nat.cast_one]
  rw [show (i : ℝ)+1-i+1 = 2 by ring]
  rw [div_eq_zero_iff,abs_eq_zero]
  constructor
  · intro h
    have t : (f i : ℝ)+f (i+1) = 1 := by rcases h with h|h <;> linarith
    exact_mod_cast t
  · intro h
    left
    rw [← Nat.cast_add,h]
    norm_num

theorem main : ∀ p : ℕ, 0 < p → Even p → ∀ α : ℕ → ℕ, Adm p (p / 2) α →
    ((∀ β : ℕ → ℕ, Adm p (p / 2) β → G p α ≤ G p β) ↔
      ((∀ i ∈ Finset.Icc 1 p, α i = (i + 1) % 2) ∨ (∀ i ∈ Finset.Icc 1 p, α i = i % 2))) := by
  intro p hp ev α ha
  let f := fun i : ℕ ↦ i % 2
  have af : Alt p f := by intro i _ _; dsimp [f]; omega
  have bit : ∀ i ∈ Finset.Icc 1 p, f i ≤ 1 := by intro i _; dsimp [f]; omega
  have hf : Adm p (p/2) f := by
    refine ⟨bit,?_⟩
    have t := balance af bit (n := 1) (m := p) le_rfl hp le_rfl
    have z : f p = 0 := Nat.even_iff.mp ev
    have o : f 1 = 1 := rfl
    omega
  constructor
  · intro opt
    have cmp := opt f hf
    rw [total hp ev ha,total hp ev hf] at cmp
    have rows := fun n hn ↦ Finset.sum_le_sum (best af bit α n hn)
    have eq := (Finset.sum_eq_sum_iff_of_le rows).mp (le_antisymm (Finset.sum_le_sum rows) cmp)
    have alt : Alt p α := by
      intro i hi lt
      have mem : i ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hi,lt.le⟩
      have same := (Finset.sum_eq_sum_iff_of_le (best af bit α i mem)).mp
        (eq i mem) (i+1) (Finset.mem_Icc.mpr ⟨by omega,lt⟩)
      exact (neighbor α i).mp (same.symm.trans ((neighbor f i).mpr (af i hi lt)))
    have formula (i : ℕ) (hi : 1 ≤ i) (le : i ≤ p) :
        α i = (i + 1 + α 1) % 2 := by
      have t := ha.1 1 (Finset.mem_Icc.mpr ⟨le_rfl,hp⟩)
      induction i, hi using Nat.le_induction with
      | base => omega
      | succ k hk ih =>
        have b := alt k hk le
        have a := ih (by omega)
        omega
    have t := ha.1 1 (Finset.mem_Icc.mpr ⟨le_rfl,hp⟩)
    by_cases z : α 1 = 0
    · left
      intro i hi
      rw [formula i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,z,add_zero]
    · right
      intro i hi
      rw [formula i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]
      omega
  · intro pattern β hb
    have alt : Alt p α := by
      intro i hi lt
      rcases pattern with h|h <;>
        rw [h i (Finset.mem_Icc.mpr ⟨hi,lt.le⟩),h (i+1) (Finset.mem_Icc.mpr ⟨by omega,lt⟩)] <;> omega
    rw [total hp ev ha,total hp ev hb]
    exact Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum (best alt ha.1 β n hn)

#print axioms main
end OMA.S_mo_186227
end
