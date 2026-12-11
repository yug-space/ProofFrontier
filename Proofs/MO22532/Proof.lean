import Mathlib

/- ProofFrontier. Statements and definitions adapted from the Left to Solve
   collection (Apache 2.0). Proof bodies supplied here. The comments give the
   question authors, source links and original formalization credits. -/

-- https://lefttosolve.com/p/mo-22532
-- Pat · https://mathoverflow.net/questions/22532
section
namespace OMA.S_mo_22532
abbrev Data := Fin 2 → Fin 3 → Fin 2 → Fin 6 → ℝ
noncomputable def cells (d : Data) (w : Fin 6 → ℝ) (x : Fin 2) (y : Fin 3) : ℝ :=
  (∑ s, ∑ t, w t * d x y s t) / 2
noncomputable def xSS {k : ℕ} (u : Fin 2 → Fin k → ℝ) (n : Fin k → ℝ) : ℝ :=
  (∑ j, (u 1 j - u 0 j)) ^ 2 / (∑ j, 2 / n j)
noncomputable def pooled (u : Fin 2 → Fin 3 → ℝ) (x : Fin 2) (j : Fin 2) : ℝ :=
  if j = 0 then (u x 0 + u x 1) / 2 else u x 2
noncomputable def change (d : Data) (w : Fin 6 → ℝ) : ℝ :=
  xSS (cells d w) (fun _ => 2) - xSS (pooled (cells d w)) (fun j => if j = 0 then 4 else 2)
noncomputable def avg (_ : Fin 6) : ℝ := 1/6
noncomputable def contrast (t : Fin 6) : ℝ := if t = 0 then 1 / Real.sqrt 2 else if t = 1 then -(1 / Real.sqrt 2) else 0

theorem main : ∀ B : ℝ, ∃ d : Data, B < change d avg ∧ B < change d contrast := by
  intro B
  let t := |B| + 1
  let d : Data := fun x y _ j ↦
    if x = 0 ∨ j ≠ 0 then 0 else if y = 2 then -(12*t) else 12*t
  have calcSS (w : Fin 6 → ℝ) : change d w = 48*t^2*(w 0)^2 := by
    norm_num [change,xSS,cells,pooled,d,Fin.sum_univ_succ,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
    ring
  refine ⟨d,?_⟩
  rw [calcSS,calcSS]
  have big : B < t^2 := by
    dsimp [t]
    nlinarith [le_abs_self B,abs_nonneg B,sq_nonneg |B|]
  norm_num [avg,contrast,div_pow,Real.sq_sqrt]
  constructor <;> nlinarith [sq_nonneg t]

#print axioms main
end OMA.S_mo_22532
end
