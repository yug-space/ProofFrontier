import Mathlib.Tactic

/-! An exact-half atomic obstruction to the five-cut recursion on the Petersen graph. -/
namespace Erdos23.PetersenAtomicCuts
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option synthInstance.maxSize 10000
abbrev V := Fin 10
def w : Array ℕ := #[5,5,5,6,6,5,1,5,6,6]
def edges : List (V × V) := [(0,7), (0,8), (0,9), (1,5), (1,6), (1,9), (2,4), (2,6), (2,8), (3,4), (3,5), (3,7), (4,9), (5,8), (6,7)]

def mass (shore : Fin 1024) : ℕ :=
  ((List.finRange 10).map (fun i ↦ if shore.val.testBit i.val then w[i.val]! else 0)).sum

theorem exact_halves : ∀ s : Fin 1024, mass s=25 → s=167 ∨ s=856 := by decide +kernel

private def edge (k : Fin 15) : V × V := edges[k.val]!
private def sameShore (shore : Fin 1024) (k : Fin 15) : Bool :=
  shore.val.testBit (edge k).1.val == shore.val.testBit (edge k).2.val
private def score (shore : Fin 1024) (b : Fin 15 → Bool) : ℕ :=
  (List.ofFn fun k : Fin 15 ↦ if b k = sameShore shore k then
    w[(edge k).1.val]! * w[(edge k).2.val]! else 0).sum

private def indicators {L : Type} [DecidableEq L] (label : V → L) (k : Fin 15) : Bool :=
  decide (label (edge k).1 = label (edge k).2)

def loss {L : Type} [DecidableEq L] (shore : Fin 1024) (label : V → L) : ℕ :=
  score shore (indicators label)

private theorem complement : ∀ k : Fin 15, sameShore 856 k = sameShore 167 k := by decide +kernel

-- Branch on equality at the heaviest undecided edge. A branch closes when
-- equality transitivity contradicts a disequality, or when its known defects weigh at least 65.
private theorem atomic_bound {L : Type} [DecidableEq L] (f : V → L) : 65 ≤ score 167 (indicators f) := by
  change 65 ≤ (if decide (f 0 = f 7) = true then 25 else 0) + (
    (if decide (f 0 = f 8) = false then 30 else 0) + (
    (if decide (f 0 = f 9) = false then 30 else 0) + (
    (if decide (f 1 = f 5) = true then 25 else 0) + (
    (if decide (f 1 = f 6) = false then 5 else 0) + (
    (if decide (f 1 = f 9) = false then 30 else 0) + (
    (if decide (f 2 = f 4) = false then 30 else 0) + (
    (if decide (f 2 = f 6) = false then 5 else 0) + (
    (if decide (f 2 = f 8) = false then 30 else 0) + (
    (if decide (f 3 = f 4) = true then 36 else 0) + (
    (if decide (f 3 = f 5) = false then 30 else 0) + (
    (if decide (f 3 = f 7) = false then 30 else 0) + (
    (if decide (f 4 = f 9) = true then 36 else 0) + (
    (if decide (f 5 = f 8) = false then 30 else 0) + (
    (if decide (f 6 = f 7) = false then 5 else 0) + (
    0)))))))))))))))
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, ite_not]
  by_cases h9 : f 3 = f 4
  · by_cases h12 : f 4 = f 9
    · simp only [if_pos h9, if_pos h12] ; all_goals omega
    · by_cases h1 : f 0 = f 8
      · by_cases h2 : f 0 = f 9
        · by_cases h5 : f 1 = f 9
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · exact False.elim (by grind)
              · simp only [if_pos h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8] ; all_goals omega
            · simp only [if_pos h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6] ; all_goals omega
          · simp only [if_pos h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5] ; all_goals omega
        · simp only [if_pos h9, if_neg h12, if_pos h1, if_neg h2] ; all_goals omega
      · simp only [if_pos h9, if_neg h12, if_neg h1] ; all_goals omega
  · by_cases h12 : f 4 = f 9
    · by_cases h1 : f 0 = f 8
      · by_cases h2 : f 0 = f 9
        · by_cases h5 : f 1 = f 9
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · simp only [if_neg h9, if_pos h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_pos h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_pos h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10] ; all_goals omega
              · exact False.elim (by grind)
            · simp only [if_neg h9, if_pos h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6] ; all_goals omega
          · simp only [if_neg h9, if_pos h12, if_pos h1, if_pos h2, if_neg h5] ; all_goals omega
        · simp only [if_neg h9, if_pos h12, if_pos h1, if_neg h2] ; all_goals omega
      · simp only [if_neg h9, if_pos h12, if_neg h1] ; all_goals omega
    · by_cases h1 : f 0 = f 8
      · by_cases h2 : f 0 = f 9
        · by_cases h5 : f 1 = f 9
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · exact False.elim (by grind)
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0, if_pos h3] ; all_goals omega
                        · exact False.elim (by grind)
                      · exact False.elim (by grind)
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_neg h11, if_pos h13, if_neg h0, if_pos h3] ; all_goals omega
                        · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_neg h11, if_neg h13] ; all_goals omega
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_neg h10, if_pos h11, if_pos h13, if_neg h0, if_pos h3] ; all_goals omega
                        · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_neg h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_neg h10, if_neg h11] ; all_goals omega
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0, if_pos h3] ; all_goals omega
                        · exact False.elim (by grind)
                      · exact False.elim (by grind)
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · by_cases h14 : f 6 = f 7
                              · exact False.elim (by grind)
                              · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_pos h4, if_pos h7, if_neg h14] ; all_goals omega
                            · exact False.elim (by grind)
                          · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_neg h11, if_pos h13, if_neg h0, if_pos h3] ; all_goals omega
                        · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_neg h11, if_neg h13] ; all_goals omega
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_neg h10, if_pos h11, if_pos h13, if_neg h0, if_pos h3] ; all_goals omega
                        · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_neg h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_neg h10, if_neg h11] ; all_goals omega
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_neg h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0] ; all_goals omega
                      · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_neg h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_neg h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_pos h5, if_neg h6, if_neg h8, if_neg h10] ; all_goals omega
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · exact False.elim (by grind)
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0] ; all_goals omega
                      · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_pos h6, if_neg h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_pos h6, if_neg h8, if_neg h10] ; all_goals omega
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0] ; all_goals omega
                      · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_neg h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_neg h6, if_pos h8, if_neg h10] ; all_goals omega
              · simp only [if_neg h9, if_neg h12, if_pos h1, if_pos h2, if_neg h5, if_neg h6, if_neg h8] ; all_goals omega
        · by_cases h5 : f 1 = f 9
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_pos h3] ; all_goals omega
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_neg h11, if_neg h13] ; all_goals omega
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_neg h11] ; all_goals omega
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0] ; all_goals omega
                      · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_pos h6, if_neg h8, if_neg h10] ; all_goals omega
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_pos h13, if_pos h0] ; all_goals omega
                      · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_neg h6, if_pos h8, if_neg h10] ; all_goals omega
              · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_pos h5, if_neg h6, if_neg h8] ; all_goals omega
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_neg h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_neg h5, if_pos h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_neg h5, if_pos h6, if_pos h8, if_neg h10] ; all_goals omega
              · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_neg h5, if_pos h6, if_neg h8] ; all_goals omega
            · simp only [if_neg h9, if_neg h12, if_pos h1, if_neg h2, if_neg h5, if_neg h6] ; all_goals omega
      · by_cases h2 : f 0 = f 9
        · by_cases h5 : f 1 = f 9
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_pos h0] ; all_goals omega
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_neg h11, if_neg h13] ; all_goals omega
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_pos h13, if_pos h0] ; all_goals omega
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                    · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10, if_neg h11] ; all_goals omega
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                    · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_pos h6, if_neg h8, if_neg h10] ; all_goals omega
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · by_cases h0 : f 0 = f 7
                      · exact False.elim (by grind)
                      · by_cases h3 : f 1 = f 5
                        · exact False.elim (by grind)
                        · by_cases h4 : f 1 = f 6
                          · by_cases h7 : f 2 = f 6
                            · exact False.elim (by grind)
                            · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_pos h4, if_neg h7] ; all_goals omega
                          · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_pos h13, if_neg h0, if_neg h3, if_neg h4] ; all_goals omega
                    · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_neg h6, if_pos h8, if_neg h10] ; all_goals omega
              · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_pos h5, if_neg h6, if_neg h8] ; all_goals omega
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_neg h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_neg h5, if_pos h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_neg h5, if_pos h6, if_pos h8, if_neg h10] ; all_goals omega
              · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_neg h5, if_pos h6, if_neg h8] ; all_goals omega
            · simp only [if_neg h9, if_neg h12, if_neg h1, if_pos h2, if_neg h5, if_neg h6] ; all_goals omega
        · by_cases h5 : f 1 = f 9
          · by_cases h6 : f 2 = f 4
            · by_cases h8 : f 2 = f 8
              · by_cases h10 : f 3 = f 5
                · by_cases h11 : f 3 = f 7
                  · by_cases h13 : f 5 = f 8
                    · exact False.elim (by grind)
                    · simp only [if_neg h9, if_neg h12, if_neg h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_pos h11, if_neg h13] ; all_goals omega
                  · simp only [if_neg h9, if_neg h12, if_neg h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_pos h10, if_neg h11] ; all_goals omega
                · simp only [if_neg h9, if_neg h12, if_neg h1, if_neg h2, if_pos h5, if_pos h6, if_pos h8, if_neg h10] ; all_goals omega
              · simp only [if_neg h9, if_neg h12, if_neg h1, if_neg h2, if_pos h5, if_pos h6, if_neg h8] ; all_goals omega
            · simp only [if_neg h9, if_neg h12, if_neg h1, if_neg h2, if_pos h5, if_neg h6] ; all_goals omega
          · simp only [if_neg h9, if_neg h12, if_neg h1, if_neg h2, if_neg h5] ; all_goals omega

theorem unlimited {L : Type} [DecidableEq L] (s : Fin 1024) (half : mass s=25) (f : V → L) :
    65 ≤ loss s f := by
  have h := atomic_bound f
  rcases exact_halves s half with rfl | rfl
  · exact h
  · simpa only [loss,score,complement] using h

/-- Counts of twins used on the first shore of the 25+25 partition. -/
def left (v : V) : ℕ := #[5,5,5,0,6,0,0,0,0,4][v.val]!
def right (v : V) : ℕ := w[v.val]! - left v
def cloneLabel : V → Fin 3 := ![0,1,0,2,2,1,1,0,0,0]

def cloneDefect : ℕ :=
  (edges.map fun (i,j) ↦ if cloneLabel i = cloneLabel j then
    left i * left j + right i * right j else left i * right j + right i * left j).sum

def interior (weights : V → ℕ) (cut : ℕ) : ℕ :=
  (edges.map fun (i,j) ↦ if cut.testBit i.val = cut.testBit j.val then
    weights i * weights j else 0).sum

theorem split_one_class :
    (List.ofFn left).sum = 25 ∧ (List.ofFn right).sum = 25 ∧
    (∀ v, left v + right v = w[v.val]!) ∧
    (∀ v, 0 < left v → 0 < right v → v = 9) ∧
    cloneDefect = 47 ∧ interior left 19 = 0 ∧ interior right 160 = 0 := by decide +kernel

theorem sharp :
    loss 167 (![0,0,1,1,2,1,1,1,1,0] : V → Fin 3) = 65 := by decide +kernel

theorem edge_mass : (edges.map fun (i,j) ↦ w[i.val]! * w[j.val]!).sum = 377 := by decide +kernel
#print axioms split_one_class

#print axioms exact_halves
#print axioms unlimited
end Erdos23.PetersenAtomicCuts
