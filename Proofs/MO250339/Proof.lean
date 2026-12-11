import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-250339
-- leo · https://mathoverflow.net/questions/250339
-- Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
section
namespace OMA.S_mo_250339

open Filter Topology

theorem main : ∀ a b : ℝ, 1 < a → 1 < b →
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by
  intro a b ha hb
  have h : 0 < 1/b := one_div_pos.mpr (by linarith)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.le
    (show 1/b < 1 by rwa [div_lt_one (by linarith : 0 < b)])).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have small := (ht.const_mul a).eventually (gt_mem_nhds (show a*0 < (1:ℝ)/2 by norm_num))
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [small] with i hi
  have pa : 0 < a := by linarith
  simp only [Function.comp_apply] at hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [pow_succ a,pow_succ (2:ℕ),mul_two,pow_add]
  calc
    _ = (a * (1/b)^(2^i)) * (a^i * (1/b)^(2^i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi.le (by positivity)

#print axioms main
end OMA.S_mo_250339
end
