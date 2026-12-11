import PeakAtoms
import EdgePivot

/-! Combine the cut at an edge with the support of the optimal-cut flow. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23.PeakPivot
open WeightedNeighborhood WeightedExtremum StationaryCuts
variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : ℝ} {w : V → ℝ}

private theorem erase_one (G : SimpleGraph V) (w : V → ℝ) (i : V) :
    density G (fun k ↦ if k=i then 0 else w k) = density G w - 2*w i*deg G w i := by
  let z := fun k ↦ if k=i then 0 else w k
  have d (k : V) : deg G z k = deg G w k - adj G i k*w i := by
    unfold deg
    rw [show adj G i k = adj G k i by simp [adj,G.adj_comm i k]]
    have c (j : V) : adj G k j*z j = adj G k j*w j - (if i=j then adj G k i*w i else 0) := by
      by_cases e : i=j
      · subst j
        simp [z]
      · simp [z,e,Ne.symm e]
    simp [c,sum_sub_distrib]
  have cell (k : V) : z k*deg G z k =
      w k*deg G w k - (if i=k then w i*deg G w i else 0) - w i*(adj G i k*w k) := by
    rw [d]
    by_cases e : i=k
    · subst k
      simp [z,adj]
    · rw [if_neg e,show z k = w k by simp [z,Ne.symm e]]
      ring
  change (∑ k, z k*deg G z k) = _
  simp only [cell,sum_sub_distrib,sum_ite_eq,if_pos (mem_univ _),←mul_sum]
  unfold density deg
  ring

/-- Account exactly for the two incident stars, counting the common edge once. -/
theorem incident (tf : G.CliqueFree 3) (nn : ∀ i, 0 ≤ w i) {i j : V} (e : G.Adj i j) :
    2*value G w + 2*(w i*deg G w i + w j*deg G w j - w i*w j) ≤ density G w := by
  let z := fun k ↦ if k=i then 0 else w k
  have h := EdgePivot.residual G tf w nn e
  have pair : (fun k ↦ if k=i ∨ k=j then 0 else w k) = (fun k ↦ if k=j then 0 else z k) := by
    ext k
    by_cases a : k=i <;> by_cases b : k=j <;> simp [z,a,b]
  have d : deg G z j = deg G w j - w i := by
    have c (k : V) : adj G j k*z k = adj G j k*w k - (if i=k then w i else 0) := by
      by_cases a : i=k
      · subst k
        simp [z,adj,e.symm]
      · simp [z,a,Ne.symm a]
    simp [deg,c,sum_sub_distrib]
  rw [pair,erase_one,d,show z j = w j by simp [z,e.ne.symm]] at h
  change 2*value G w ≤ density G (fun k ↦ if k=i then 0 else w k) - _ at h
  rw [erase_one] at h
  linarith

theorem degree (F : Flow G b w) {i j : V} (e : G.Adj i j) :
    b*(w i+w j) ≤ b*deg G w i + F.mass i j := by
  have cell (k : V) : F.mass i k + (if j=k then b*w j else 0) ≤
      b*(adj G i k*w k) + (if j=k then F.mass i j else 0) := by
    by_cases jk : j=k
    · subst k
      simp [adj,e,add_comm]
    rw [if_neg jk,if_neg jk,add_zero,add_zero]
    by_cases h : G.Adj i k
    · simp only [adj,if_pos h,one_mul]
      rw [F.symm,←F.row k]
      exact single_le_sum (fun v _ ↦ F.nonneg k v) (mem_univ i)
    · simpa [adj,h] using F.cap i k
  have total := sum_le_sum (s := univ) (fun k _ ↦ cell k)
  rw [sum_add_distrib,sum_add_distrib,F.row,sum_ite_eq,if_pos (mem_univ _),
    sum_ite_eq,if_pos (mem_univ _),←mul_sum,←mul_add] at total
  exact total

private theorem stars (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (hb : 0 < b) {i j : V} (e : G.Adj i j) (order : w j ≤ w i) :
    2*(w i+w j)^2 ≤ 3*(w i*deg G w i + w j*deg G w j - w i*w j) := by
  obtain ⟨F,support⟩ := supported_flow peak pos
  have di := degree F e
  have dj := degree F e.symm
  rw [F.symm j i] at dj
  rcases (F.nonneg i j).eq_or_lt with zero|hit
  · rw [←zero,add_zero] at di dj
    have a := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left di hb) (pos i).le
    have c := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left dj hb) (pos j).le
    nlinarith only [a,c,sq_nonneg (w i-w j),mul_nonneg (pos i).le (pos j).le]
  obtain ⟨cut,_,same⟩ := support i j hit
  have c := mul_le_mul_of_nonneg_left (PeakAtoms.eligible peak pos cut e same) (pos j).le
  rcases le_total (w i) (2*w j) with low|high
  · have a := mul_le_mul_of_nonneg_left (PeakAtoms.eligible peak pos cut e.symm same.symm) (pos i).le
    nlinarith only [a,c,mul_nonneg (show 0 ≤ 2*w i-w j by linarith [pos i]) (sub_nonneg.mpr low)]
  · have cap : F.mass i j ≤ b*w j := by
      rw [F.symm,←F.row j]
      exact single_le_sum (fun v _ ↦ F.nonneg j v) (mem_univ i)
    have d : w i ≤ deg G w i := le_of_mul_le_mul_left (by linarith only [cap,di]) hb
    have a := mul_le_mul_of_nonneg_left d (pos i).le
    nlinarith only [a,c,mul_nonneg (sub_nonneg.mpr high) (add_nonneg (pos i).le (pos j).le)]

/-- A density-dependent test for each edge of an arbitrary positive peak. -/
theorem pair_density (tf : G.CliqueFree 3) (peak : OptimalPeak G b w) (pos : ∀ i, 0 < w i)
    (hb : 0 < b) {i j : V} (e : G.Adj i j) :
    6*b + 4*(w i+w j)^2 ≤ 3*density G w := by
  have h := incident tf (fun i ↦ (pos i).le) e
  rw [peak.2.1] at h
  rcases le_total (w j) (w i) with order|order
  · nlinarith only [h,stars peak pos hb e order]
  · nlinarith only [h,stars peak pos hb e.symm order]

theorem middle_edge {N : ℕ} (H : SaturatedPeak.Witness (2/25) N)
    (band : letI := H.fintype; density H.graph H.w ≤ 3197/10000)
    {i j : H.V} (e : H.graph.Adj i j) : H.w i + H.w j < 3461/10000 := by
  let := H.fintype
  have h := pair_density H.triangleFree H.peak H.positive (by linarith [H.above]) e
  by_contra! large
  nlinarith only [h,H.above,band,large,sq_nonneg (H.w i+H.w j-3461/10000)]

/-- With the density tails assumed, it suffices to rule out witnesses
obeying the sharper bound on all adjacent pairs simultaneously. -/
theorem general_iff (paper : LeafBridge.PublishedTails) :
    Erdos23.Statements.general ↔
      ¬ ∃ (N : ℕ) (H : SaturatedPeak.Witness (2/25) N),
        SaturatedPeak.SmallerSafe H ∧ WeightedObstruction.Conditions H ∧
        (∀ i, H.w i < 49/200) ∧ (∀ i j, H.graph.Adj i j → H.w i + H.w j < 3461/10000) := by
  rw [PeakAtoms.general_iff paper]
  constructor
  · rintro excludes ⟨N,H,sm,cond,atoms,edges⟩
    exact excludes ⟨N,H,sm,cond,atoms,fun i j e ↦ by linarith only [edges i j e]⟩
  · rintro excludes ⟨N,H,sm,cond,atoms,_⟩
    let := H.fintype
    have upper := (WeightedObstruction.strict_density paper H).2.le
    exact excludes ⟨N,H,sm,cond,atoms,fun _ _ e ↦ middle_edge H upper e⟩

#print axioms general_iff
#print axioms incident
#print axioms pair_density
#print axioms middle_edge
end Erdos23.PeakPivot
