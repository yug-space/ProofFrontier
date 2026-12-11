import PrismCuts
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Three cuts adapted to two independent sets in a properly three-colored graph. -/
open Finset SimpleGraph
open scoped Classical Pointwise
namespace Erdos23.ThreeColorCuts
open WeightedExtremum WeightedNeighborhood PrismCuts
variable {V : Type} [Fintype V]

/-- Weighted neighbor mass in the chosen independent set. -/
noncomputable def into (G : SimpleGraph V) (w : V → ℝ) (T : Finset V) (i : V) : ℝ :=
  ∑ j ∈ T, adj G i j * w j

/-- Two independent sets receive opposite labels in the three-dimensional cube.
Every edge between the sets is cut three times. An edge leaving the first set
for the remaining three color classes is cut only once. -/
theorem independent_pair (G : SimpleGraph V) (w : V → ℝ) (c : V → Fin 3)
    (proper : ∀ i j, G.Adj i j → c i ≠ c j) (S T : Finset V)
    (sInd : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) (tInd : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j)
    (sep : ∀ i ∈ S, i ∉ T) :
    3*value G w + 2*∑ i ∈ S, w i*(2*into G w T i-deg G w i) ≤ density G w := by
  classical
  let part := fun i ↦ decide (i ∈ S)
  let label := fun i ↦ if i ∈ S ∨ i ∈ T then (3 : Fin 4) else (c i).castSucc
  let g := fun i j ↦ if i ∈ S then
    w i*(2*(if j ∈ T then adj G i j*w j else 0)-adj G i j*w j) else 0
  have cell (i j : V) :
      (if G.Adj i j ∧ part i ≠ part j then w i*w j else 0) -
      2*(if G.Adj i j ∧ ((part i=part j) ↔ (label i=label j)) then w i*w j else 0) =
      g i j + g j i := by
    have lt (v : V) : (c v).castSucc ≠ (3 : Fin 4) := by
      intro eq
      have h := congrArg Fin.val eq
      change (c v).val = 3 at h
      omega
    by_cases e : G.Adj i j
    · have diff := proper i j e
      by_cases si : i ∈ S <;> by_cases sj : j ∈ S <;>
        by_cases ti : i ∈ T <;> by_cases tj : j ∈ T <;>
        first | exact False.elim (sInd _ si _ sj e) | exact False.elim (tInd _ ti _ tj e)
              | exact False.elim (sep _ si ti) | exact False.elim (sep _ sj tj)
              | simp [part,label,g,adj,e,e.symm,si,sj,ti,tj,diff,lt,Ne.symm (lt _)] <;> first | solve | ring | simp | (ring_nf; simp)
    · have rev : ¬G.Adj j i := fun h ↦ e h.symm
      simp [part,label,g,adj,e,rev]
  have row (i : V) : (∑ j, g i j) =
      if i ∈ S then w i*(2*into G w T i-deg G w i) else 0 := by
    by_cases h : i ∈ S
    · simp only [g,h,if_true,mul_sub,mul_sum,into,deg,sum_sub_distrib,mul_ite,mul_zero]
      rw [sum_ite_mem]
      simp
    · simp [g,h]
  have rows : (∑ i, ∑ j, g i j)=∑ i ∈ S, w i*(2*into G w T i-deg G w i) := by
    simp only [row,sum_ite_mem,univ_inter]
  have rev : (∑ i, ∑ j, g j i)=∑ i ∈ S, w i*(2*into G w T i-deg G w i) := sum_comm.trans rows
  have tally := congrArg (fun (f : V → V → ℝ) ↦ ∑ i, ∑ j, f i j)
    (funext (fun i ↦ funext (cell i)))
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,rows,rev] at tally
  change crossMass G w part - 2*errorMass G w part label = _ at tally
  linarith only [tally,four_labels G w part label]

omit [Fintype V] in
/-- Vertices seeing more than half of the mass in a set form an independent set
in a triangle-free graph. -/
theorem adjacent_into (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (T : Finset V) {u v : V} (e : G.Adj u v) :
    into G w T u + into G w T v ≤ ∑ i ∈ T, w i := by
  unfold into
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have nt := @OMA.R_Erdos23_erdos_23_R2.tri _ G tf u v i e
  by_cases a : G.Adj u i <;> by_cases b : G.Adj v i <;> simp_all [adj]

/-- The computed surplus depends only on the independent set and its neighbor masses. -/
noncomputable def heavy (G : SimpleGraph V) (w : V → ℝ) (T : Finset V) : Finset V :=
  univ.filter fun i ↦ (∑ j ∈ T, w j) < 2*into G w T i ∧ deg G w i < 2*into G w T i

theorem heavy_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (c : V → Fin 3) (proper : ∀ i j, G.Adj i j → c i ≠ c j)
    (T : Finset V) (tInd : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j) :
    3*value G w + 2*∑ i ∈ heavy G w T, w i*(2*into G w T i-deg G w i) ≤ density G w := by
  have greater {i : V} (h : i ∈ heavy G w T) : (∑ j ∈ T, w j) < 2*into G w T i :=
    (mem_filter.mp h).2.1
  refine independent_pair G w c proper _ T ?_ tInd ?_
  · intro i hi j hj e
    linarith only [greater hi,greater hj,adjacent_into G tf w nn T e]
  · intro i hi h
    have zero : into G w T i = 0 := sum_eq_zero fun j hj ↦ by simp [adj,tInd i h j hj]
    have pos := greater hi
    have m := sum_nonneg (s := T) (fun j _ ↦ nn j)
    linarith

/-- A violation of the sharp normalized target forces low surplus on every independent set. -/
theorem surplus_obstruction (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (c : V → Fin 3) (proper : ∀ i j, G.Adj i j → c i ≠ c j)
    (T : Finset V) (tInd : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j)
    (bad : (2/25)*(∑ i, w i)^2 < value G w) :
    2*∑ i ∈ heavy G w T, w i*(2*into G w T i-deg G w i) <
      density G w - (6/25)*(∑ i, w i)^2 := by
  linarith only [bad,heavy_bound G tf w nn c proper T tInd]

private noncomputable def neighbors (G : SimpleGraph V) (r : V) : Finset V :=
  univ.filter (G.Adj r)

private theorem neigh_indep (G : SimpleGraph V) (tf : G.CliqueFree 3) (r : V) :
    ∀ i ∈ neighbors G r, ∀ j ∈ neighbors G r, ¬G.Adj i j := by
  intro i hi j hj ij
  exact @OMA.R_Erdos23_erdos_23_R2.tri _ G tf r i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij

private noncomputable def edgeSum (G : SimpleGraph V) (w : V → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ r, ∑ s, w r * (adj G r s * w s) * f r s

/-- Weighted homomorphism count of the four-cycle. The sampled vertices may coincide. -/
noncomputable def cycleFour (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  edgeSum G w fun r s ↦ ∑ i ∈ neighbors G r, w i * into G w (neighbors G s) i

/-- Weighted homomorphism count of the path with three edges. -/
noncomputable def pathThree (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  ∑ r, w r * deg G w r * (∑ i ∈ neighbors G r, w i * deg G w i)

/-- Averaging the independent-pair certificate over the neighborhoods of adjacent
roots gives an inequality between ordinary weighted homomorphism counts. -/
theorem four_cycle_bound (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (nn : ∀ i, 0 ≤ w i) (c : V → Fin 3) (proper : ∀ i j, G.Adj i j → c i ≠ c j) :
    3*value G w*density G w + 4*cycleFour G w ≤ (density G w)^2 + 2*pathThree G w := by
  let d := density G w
  let b := value G w
  let k := fun r s ↦ w r*(adj G r s*w s)
  let x := fun r s ↦ ∑ i ∈ neighbors G r, w i*into G w (neighbors G s) i
  let y := fun r ↦ ∑ i ∈ neighbors G r, w i*deg G w i
  have point (r s : V) : 3*b*k r s + 4*(k r s*x r s) ≤ d*k r s+2*(k r s*y r) := by
    by_cases e : G.Adj r s
    · have sep : ∀ i ∈ neighbors G r, i ∉ neighbors G s := by
        intro i hr hs
        exact @OMA.R_Erdos23_erdos_23_R2.tri _ G tf r s i e (mem_filter.mp hr).2 (mem_filter.mp hs).2
      have h := independent_pair G w c proper _ _ (neigh_indep G tf r) (neigh_indep G tf s) sep
      have gain : (∑ i ∈ neighbors G r, w i*(2*into G w (neighbors G s) i-deg G w i)) =
          2*x r s-y r := by
        simp only [x,y,mul_sum,←sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        ring
      rw [gain] at h
      change 3*b + 2*(2*x r s-y r) ≤ d at h
      have nnk : 0 ≤ k r s := by simp [k,adj,e,mul_nonneg (nn _) (nn _)]
      nlinarith only [mul_le_mul_of_nonneg_right h nnk]
    · simp [k,adj,e]
  have row (r : V) : (∑ s, k r s)=w r*deg G w r := by simp [k,deg,mul_sum]
  have mass : (∑ r, ∑ s, k r s)=d := by simp only [row,d,density]
  have p : (∑ r, ∑ s, k r s*y r)=pathThree G w := by simp only [←sum_mul,row,pathThree,y]
  have h := sum_le_sum (s := univ) fun r _ ↦ sum_le_sum (s := univ) fun s _ ↦ point r s
  simp only [sum_add_distrib,←mul_sum,mass,p] at h
  change 3*b*d + 4*cycleFour G w ≤ d*d+2*pathThree G w at h
  exact h.trans_eq (by dsimp only [d]; ring)

#print axioms four_cycle_bound

#print axioms independent_pair
#print axioms surplus_obstruction
open IndependentFace

private theorem triple_amgm (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have t : 0≤a+b+c := by positivity
  nlinarith only [mul_nonneg t (sq_nonneg (a-b)),mul_nonneg t (sq_nonneg (b-c)),
    mul_nonneg t (sq_nonneg (c-a)),mul_nonneg ha (sq_nonneg (b-c)),
    mul_nonneg hb (sq_nonneg (c-a)),mul_nonneg hc (sq_nonneg (a-b))]

/-- Cauchy-Davenport bounds the total size of three triangle-free difference classes. -/
theorem difference_sizes {p : ℕ} [NeZero p] (prime : p.Prime) (A B C : Finset (ZMod p))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (free : Disjoint (A+B) C) :
    A.card+B.card+C.card≤p+1 := by
  have total := card_le_univ ((A+B) ∪ C)
  rw [card_union_of_disjoint free,ZMod.card] at total
  have div := ZMod.cauchy_davenport prime ha hb
  have pos := card_pos.mpr hc
  omega

private theorem pair_isolation {T : Type} [Fintype T] (G : SimpleGraph (Fin 3 × T))
    (a : Fin 3 → ℝ) (inside : ∀ i (x y : T), ¬G.Adj (i,x) (i,y)) :
    let w := fun z : Fin 3 × T ↦ a z.1
    let m := fun i j ↦ ∑ x : T, ∑ y : T, adj G (i,x) (j,y) * a i * a j
    (value G w ≤ 2*m 0 1) ∧ (value G w ≤ 2*m 1 2) ∧ (value G w ≤ 2*m 0 2) := by
  intro w m
  have ms (i j : Fin 3) : m i j=m j i := by
    dsimp only [m]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    have h : adj G (i,y) (j,x)=adj G (j,x) (i,y) := by simp [adj,G.adj_comm]
    rw [h];ring
  have diag (i : Fin 3) : m i i=0 := by simp [m,adj,inside]
  let cut := fun (k : Fin 3) (v : Fin 3 × T) ↦ decide (v.1=k)
  have pair (k i j : Fin 3) : (∑ x : T, ∑ y : T, kernel G (cut k) (i,x) (j,y)*a i*a j) =
      if (i=k ↔ j=k) then m i j else 0 := by
    by_cases hi : i=k <;> by_cases hj : j=k <;> simp [kernel,cut,m,adj,hi,hj]
  have calcform (k : Fin 3) : form G (cut k) w w =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i=k ↔ j=k) then m i j else 0 := by
    unfold form
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ pair k i j
  have low (k) := (value_le G w (cut k)).trans_eq (calcform k)
  have h0 := low 0
  have h1 := low 1
  have h2 := low 2
  simp only [Fin.sum_univ_three,diag] at h0 h1 h2
  simp (disch := decide) at h0 h1 h2
  constructor
  · linarith only [h2,ms 0 1]
  constructor
  · linarith only [h0,ms 1 2]
  · linarith only [h1,ms 0 2]

private theorem pair_degree {p : ℕ} [NeZero p] (G : SimpleGraph (Fin 3 × ZMod p))
    (a : Fin 3 → ℝ) (i j : Fin 3) (A : Finset (ZMod p))
    (eq : ∀ x y : ZMod p, G.Adj (i,x) (j,y) ↔ y-x ∈ A) :
    (∑ x : ZMod p, ∑ y : ZMod p, adj G (i,x) (j,y)*a i*a j) =
      (p : ℝ)*A.card*a i*a j := by
  have row (x : ZMod p) : (∑ y : ZMod p, adj G (i,x) (j,y)) = (A.card : ℝ) := by
    unfold adj
    simp only [eq]
    rw [Fintype.sum_equiv (Equiv.subRight x) (fun y ↦ if y-x ∈ A then (1 : ℝ) else 0)
      (fun z ↦ if z ∈ A then 1 else 0) (fun _ ↦ rfl)]
    simp
  simp only [←sum_mul,row,sum_const,card_univ,ZMod.card,nsmul_eq_mul]


/-- Uniform choice of a root and its three star cuts saves both incidences of
every edge in the sum over roots, even with arbitrary vertex weights. -/
theorem star_average (G : SimpleGraph V) (tf : G.CliqueFree 3) (w : V → ℝ)
    (c : V → Fin 3) (proper : ∀ i j, G.Adj i j → c i ≠ c j) :
    3*(Fintype.card V : ℝ)*value G w ≤ ((Fintype.card V : ℝ)-2)*density G w := by
  classical
  let T := fun r ↦ univ.filter (G.Adj r)
  have bound (r : V) : 3 * value G w + 2*(w r*deg G w r) ≤ density G w := by
    have ind : ∀ i ∈ T r, ∀ j ∈ T r, ¬G.Adj i j := by
      intro i hi j hj ij
      exact @OMA.R_Erdos23_erdos_23_R2.tri _ G tf r i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij
    have star := independent_pair G w c proper {r} (T r) (by simp) ind (by simp [T])
    have span : into G w (T r) r = deg G w r := by
      unfold into deg T
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases e : G.Adj r i <;> simp [e,adj]
    simpa [span,two_mul,add_mul] using star
  have h := sum_le_sum (s := univ) (fun r _ ↦ bound r)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  change (Fintype.card V : ℝ)*(3*value G w)+2*density G w ≤ _ at h
  nlinarith only [h]

private def cap (q x : ℕ) : ℚ := 3*q/(25*x)
private def cStar (q : ℕ) : ℚ := (3*q-2)/(9*q)
private def tStar (q x y z : ℕ) : ℚ :=
  max 0 ((1-(cap q x+cap q y+cap q z))*(3*q/2))
private def tColor (q x y z k : ℕ) : ℚ :=
  let R := cap q x+cap q y+cap q z
  if 1≤R then cap q k/R else cap q k-tStar q x y z*cStar q

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check_cover : ∀ q x y z : Fin 13,
    2 ≤ q.val → 0 < x.val → 0 < y.val → 0 < z.val → x.val+y.val+z.val ≤ q.val+1 →
    let s := tStar q x y z
    let a := tColor q x y z x
    let b := tColor q x y z y
    let c := tColor q x y z z
    0≤s ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧ s+a+b+c=1 ∧
      (a+s*cStar q)*x ≤ 3*q/25 ∧ (b+s*cStar q)*y ≤ 3*q/25 ∧
      (c+s*cStar q)*z ≤ 3*q/25 := by decide +kernel

/-- Small aperiodic quotients admit one mixture for every choice of the three
class masses, obtained from three class cuts and the average of the star cuts. -/
theorem small_orbit_bound (q x y z : ℕ) (hq : 2≤q ∧ q≤12) (hx : 0<x) (hy : 0<y)
    (hz : 0<z) (sizes : x+y+z≤q+1) (u v w D : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
    (a : D ≤ x*u) (b : D ≤ y*v) (c : D ≤ z*w)
    (star : D ≤ ((3*q-2)/(9*q) : ℝ)*(x*u+y*v+z*w)) :
    D ≤ (3*q/25 : ℝ)*(u+v+w) := by
  let Q : Fin 13 := ⟨q,by omega⟩
  let X : Fin 13 := ⟨x,by omega⟩
  let Y : Fin 13 := ⟨y,by omega⟩
  let Z : Fin 13 := ⟨z,by omega⟩
  obtain ⟨hs,ha,hb,hc,sum,ax,by',cz⟩ := check_cover Q X Y Z hq.1 hx hy hz sizes
  let S : ℝ := tStar q x y z
  let A : ℝ := tColor q x y z x
  let B : ℝ := tColor q x y z y
  let C : ℝ := tColor q x y z z
  dsimp only [Q,X,Y,Z] at hs ha hb hc sum ax by' cz
  have ss : 0≤S := by dsimp only [S]; exact_mod_cast hs
  have sa : 0≤A := by dsimp only [A]; exact_mod_cast ha
  have sb : 0≤B := by dsimp only [B]; exact_mod_cast hb
  have sc : 0≤C := by dsimp only [C]; exact_mod_cast hc
  have one : S+A+B+C=1 := by dsimp only [A,B,C,S];exact_mod_cast sum
  let m : ℝ := (3*q-2)/(9*q)
  change D ≤ m*_ at star
  have cm : ((cStar q : ℚ) : ℝ) = m := by simp [cStar,m]
  have ax' : (A+S*m)*x ≤ 3*q/25 := by
    rw [←cm]
    dsimp only [A,S]
    have lift := (Rat.cast_le (K := ℝ)).2 ax
    push_cast at lift
    exact lift
  have by'' : (B+S*m)*y ≤ 3*q/25 := by
    rw [←cm]
    dsimp only [B,S]
    have lift := (Rat.cast_le (K := ℝ)).2 by'
    push_cast at lift
    exact lift
  have cz' : (C+S*m)*z ≤ 3*q/25 := by
    rw [←cm]
    dsimp only [C,S]
    have lift := (Rat.cast_le (K := ℝ)).2 cz
    push_cast at lift
    exact lift
  nlinarith only [congrArg (fun f ↦ f*D) one,mul_le_mul_of_nonneg_left a sa,
    mul_le_mul_of_nonneg_left b sb,mul_le_mul_of_nonneg_left c sc,mul_le_mul_of_nonneg_left star ss,
    mul_le_mul_of_nonneg_right ax' hu,mul_le_mul_of_nonneg_right by'' hv,mul_le_mul_of_nonneg_right cz' hw]
#print axioms small_orbit_bound

/-- Three independent classes of equal cardinality. Each of the three pair-edge
counts is a multiple of the class order and their multipliers sum to at most
one more than that order. Under these hypotheses the sharp bound holds at all
orders for arbitrary nonnegative class-constant vertex weights. -/
theorem orbit_template {T : Type} [Fintype T] (G : SimpleGraph (Fin 3 × T)) (tf : G.CliqueFree 3)
    (inside : ∀ i (x y : T), ¬ G.Adj (i,x) (i,y)) (q X Y Z : ℕ)
    (size : Fintype.card T = q) (two : 2 ≤ q) (sizes : X+Y+Z ≤ q+1)
    (ab : (∑ x : T, ∑ y : T, adj G (0,x) (1,y)) = (q : ℝ)*X)
    (bc : (∑ x : T, ∑ y : T, adj G (1,x) (2,y)) = (q : ℝ)*Y)
    (ac : (∑ x : T, ∑ y : T, adj G (0,x) (2,y)) = (q : ℝ)*Z)
    (a : Fin 3 → ℝ) (nn : ∀ i, 0 ≤ a i) :
    value G (fun v ↦ a v.1) ≤ (2/25)*(∑ z : Fin 3 × T, a z.1)^2 := by
  let m := fun i j ↦ ∑ x : T, ∑ y : T, adj G (i,x) (j,y)*a i*a j
  let D := value G (fun v ↦ a v.1)
  let u := a 0*a 1
  let v := a 1*a 2
  let w := a 0*a 2
  let t := a 0+a 1+a 2
  have aa := nn 0
  have bb := nn 1
  have cc := nn 2
  have hu : 0≤u := mul_nonneg aa bb
  have hv : 0≤v := mul_nonneg bb cc
  have hw : 0≤w := mul_nonneg aa cc
  have pp : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have total : (∑ z : Fin 3 × T, a z.1)=(q:ℝ)*t := by
    simp [Fintype.sum_prod_type,size,Fin.sum_univ_three,t,mul_add]
  rw [total]
  change D ≤ _
  have mab : m 0 1 = q*X*u := by simp only [m,←sum_mul,ab,u]; ring
  have mbc : m 1 2 = q*Y*v := by simp only [m,←sum_mul,bc,v]; ring
  have mac : m 0 2 = q*Z*w := by simp only [m,←sum_mul,ac,w]; ring
  obtain ⟨h₁,h₂,h₃⟩ := pair_isolation G a inside
  change D ≤ 2*m 0 1 at h₁
  change D ≤ 2*m 1 2 at h₂
  change D ≤ 2*m 0 2 at h₃
  rw [mab] at h₁
  rw [mbc] at h₂
  rw [mac] at h₃
  have target : 0 ≤ (2/25)*((q:ℝ)*t)^2 := by positivity
  rcases Nat.eq_zero_or_pos X with h|hx
  · exact (by simpa [h] using h₁ : D ≤ 0).trans target
  rcases Nat.eq_zero_or_pos Y with h|hy
  · exact (by simpa [h] using h₂ : D ≤ 0).trans target
  rcases Nat.eq_zero_or_pos Z with h|hz
  · exact (by simpa [h] using h₃ : D ≤ 0).trans target
  by_cases large : 13≤q
  · have ht : 0≤t := by dsimp [t]; positivity
    by_cases eq : t=0
    · have az : a 0=0 := by dsimp [t] at eq;linarith
      exact (by simpa [u,az] using h₁ : D ≤ 0).trans target
    have pos : 0<t := lt_of_le_of_ne ht (Ne.symm eq)
    have ag : 27*a 0*a 1*a 2 ≤ t^3 := triple_amgm _ _ _ aa bb cc
    have card : (X : ℝ)+Y+Z ≤ q+1 := by exact_mod_cast sizes
    have bound : D*t ≤ (2*q*a 0*a 1*a 2)*(q+1) := by
      dsimp only [t,u,v,w] at *
      nlinarith only [mul_le_mul_of_nonneg_right h₁ cc,mul_le_mul_of_nonneg_right h₂ aa,
        mul_le_mul_of_nonneg_right h₃ bb,mul_le_mul_of_nonneg_left card
          (show 0≤2*(q:ℝ)*a 0*a 1*a 2 by positivity)]
    have pr : (13:ℝ)≤q := by exact_mod_cast large
    have scale : 25*((q:ℝ)+1)≤27*q := by linarith
    apply le_of_mul_le_mul_right (a := t) _ pos
    nlinarith only [bound,mul_le_mul_of_nonneg_left ag (show 0≤2*(q:ℝ)*(q+1) by positivity),
      mul_le_mul_of_nonneg_right scale (show 0≤(2:ℝ)*q*t^3 by positivity)]
  · have diagonal (i : Fin 3) : m i i=0 := by simp [m,adj,inside]
    have sym (i j : Fin 3) : m i j = m j i := by
      dsimp only [m]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      have h : adj G (i,y) (j,x)=adj G (j,x) (i,y) := by simp [adj,G.adj_comm]
      rw [h]; ring
    have den : density G (fun z ↦ a z.1)=2*q*(X*u+Y*v+Z*w) := by
      have eq : density G (fun z ↦ a z.1)=∑ i, ∑ j, m i j := by
        unfold density deg
        simp only [mul_sum,Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        ring
      rw [eq]
      simp only [Fin.sum_univ_three,diagonal,zero_add,add_zero]
      rw [sym 1 0,sym 2 0,sym 2 1,mab,mbc,mac]
      ring
    have proper (i j : Fin 3 × T) (e : G.Adj i j) : i.1≠j.1 := by
      obtain ⟨i,x⟩ := i
      obtain ⟨j,y⟩ := j
      intro eq
      change i=j at eq
      subst j
      exact inside i x y e
    have st := star_average G tf (fun z ↦ a z.1) Prod.fst proper
    rw [Fintype.card_prod,Fintype.card_fin,size,den] at st
    push_cast at st
    change 3*(3*(q:ℝ))*D ≤ (3*q-2)*(2*q*(X*u+Y*v+Z*w)) at st
    let d := D/(2*q)
    have comm : d*(2*q)=D := by dsimp [d];field_simp
    have up {k : ℕ} {z : ℝ} (h : D ≤ 2*(q*k*z)) : d ≤ k*z := by
      apply le_of_mul_le_mul_right (a := (2:ℝ)*q) _ (by positivity)
      nlinarith only [comm,h]
    have star : d ≤ (3*q-2)/(9*q)*(X*u+Y*v+Z*w) := by
      apply le_of_mul_le_mul_right (a := (9:ℝ)*q) _ (by positivity)
      have den' : (3*q-2)/(9*q)*(X*u+Y*v+Z*w)*(9*q) = (3*q-2)*(X*u+Y*v+Z*w) := by field_simp
      rw [den']
      apply le_of_mul_le_mul_right (a := (2:ℝ)*q) _ (by positivity)
      nlinarith only [st,congrArg (fun r : ℝ ↦ r*(9*q)) comm]
    have mix := small_orbit_bound q X Y Z ⟨two,by omega⟩ hx hy hz sizes u v w d hu hv hw
      (up h₁) (up h₂) (up h₃) star
    have sym2 : 3*(u+v+w) ≤ t^2 := by
      dsimp only [u,v,w,t]
      nlinarith only [sq_nonneg (a 0-a 1),sq_nonneg (a 0-a 2),sq_nonneg (a 1-a 2)]
    nlinarith only [comm,mul_le_mul_of_nonneg_right mix (by positivity : (0:ℝ)≤2*q),
      mul_le_mul_of_nonneg_left sym2 (by positivity : (0:ℝ)≤2*q^2)]
#print axioms orbit_template

/-- A prime cyclic shift acts simultaneously on three independent color classes.
The edges between each pair of classes are specified by their allowed differences.
With a constant weight on each class the sharp bound holds at every prime order
of a class, including unbalanced masses across classes. -/
theorem cyclic_prime {p : ℕ} [NeZero p] (prime : p.Prime)
    (G : SimpleGraph (Fin 3 × ZMod p)) (tf : G.CliqueFree 3)
    (inside : ∀ i (x y : ZMod p), ¬G.Adj (i,x) (i,y))
    (A B C : Finset (ZMod p))
    (ab : ∀ x y : ZMod p, G.Adj (0,x) (1,y) ↔ y-x ∈ A)
    (bc : ∀ x y : ZMod p, G.Adj (1,x) (2,y) ↔ y-x ∈ B)
    (ac : ∀ x y : ZMod p, G.Adj (0,x) (2,y) ↔ y-x ∈ C)
    (a : Fin 3 → ℝ) (nn : ∀ i, 0≤a i) :
    value G (fun z ↦ a z.1) ≤ (2/25)*(∑ z : Fin 3 × ZMod p, a z.1)^2 := by
  have free : Disjoint (A+B) C := by
    apply Finset.disjoint_left.mpr
    intro z hz hC
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    exact @OMA.R_Erdos23_erdos_23_R2.tri _ G tf (0,0) (1,u) (2,u+v)
      ((ab _ _).2 (by simpa using hu)) ((ac _ _).2 (by simpa using hC))
      ((bc _ _).2 (by simpa using hv))
  obtain ⟨h₁,h₂,h₃⟩ := pair_isolation G a inside
  dsimp only at h₁ h₂ h₃
  rw [pair_degree G a 0 1 A ab] at h₁
  rw [pair_degree G a 1 2 B bc] at h₂
  rw [pair_degree G a 0 2 C ac] at h₃
  have target : 0 ≤ (2/25)*(∑ z : Fin 3 × ZMod p, a z.1)^2 := by positivity
  rcases A.eq_empty_or_nonempty with h|ha
  · exact (by simpa [h] using h₁ : value G (fun z ↦ a z.1) ≤ 0).trans target
  rcases B.eq_empty_or_nonempty with h|hb
  · exact (by simpa [h] using h₂ : value G (fun z ↦ a z.1) ≤ 0).trans target
  rcases C.eq_empty_or_nonempty with h|hc
  · exact (by simpa [h] using h₃ : value G (fun z ↦ a z.1) ≤ 0).trans target
  exact orbit_template G tf inside p A.card B.card C.card (ZMod.card p) prime.two_le
    (difference_sizes prime A B C ha hb hc free)
    (by simpa using pair_degree G (fun _ ↦ 1) 0 1 A ab)
    (by simpa using pair_degree G (fun _ ↦ 1) 1 2 B bc)
    (by simpa using pair_degree G (fun _ ↦ 1) 0 2 C ac) a nn

#print axioms cyclic_prime

end Erdos23.ThreeColorCuts
