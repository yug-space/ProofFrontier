import PentagonForest

/-! A random break in a cyclic arrangement of pentagons yields a quantitative
edgewise cut cover, including a quarter cover for cycles of length at least twelve. -/
open Finset SimpleGraph
namespace Erdos23.PentagonCycleCoupling
open PentagonForest WeightedExtremum WeightedNeighborhood IndependentFace
variable {V T : Type} [Fintype V] [Fintype T]

/-- For each tag, deleting the edges between its class and the rest leaves a five-cut cover. -/
def Seam (G : SimpleGraph V) (tag : V → T) : Prop :=
  ∀ t, ∃ c : I → V → Bool, ∀ i j, G.Adj i j → (tag i=t ↔ tag j=t) →
    Once (fun k ↦ c k i) (fun k ↦ c k j)

private theorem local_count : ∀ (u v : I → Bool) (p q : Bool), (p=q → Once u v) →
    (∑ k : I, ∑ b : Bool, if (u k ^^ (p && b)) = (v k ^^ (q && b)) then 1 else 0 : ℕ) ≤
      2+(if p=true then 3 else 0)+(if q=true then 3 else 0) := by
  unfold Once
  decide +kernel

omit [Fintype V] in
/-- Choose a tag uniformly and flip all its vertices with probability one half.
Each edge touches at most two exceptional tags among the possible choices. -/
theorem seam_cover (G : SimpleGraph V) (tag : V → T) (h : Seam G tag) :
    ∃ c : (T × I × Bool) → V → Bool, ∀ i j, G.Adj i j →
      (∑ s : T × I × Bool, if c s i=c s j then 1 else 0 : ℕ) ≤ 2*Fintype.card T+6 := by
  classical
  choose f good using h
  let c (s : T × I × Bool) (i : V) := f s.1 s.2.1 i ^^ (decide (tag i=s.1) && s.2.2)
  refine ⟨c,fun i j e ↦ ?_⟩
  have point (t : T) : (∑ k : I, ∑ b : Bool, if c (t,k,b) i=c (t,k,b) j then 1 else 0 : ℕ) ≤
      2+(if tag i=t then 3 else 0)+(if tag j=t then 3 else 0) := by
    simpa only [c,decide_eq_true_eq] using local_count (fun k ↦ f t k i) (fun k ↦ f t k j)
      (decide (tag i=t)) (decide (tag j=t)) (fun eq ↦ good t i j e (by simpa using eq))
  simp only [Fintype.sum_prod_type]
  apply (sum_le_sum (s := univ) (fun t _ ↦ point t)).trans_eq
  simp [sum_add_distrib,mul_comm]

/-- The factor is (L+3)/(5L) for L tags and arbitrary nonnegative weights. -/
theorem seam_loss (G : SimpleGraph V) (tag : V → T) (h : Seam G tag)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) :
    10*(Fintype.card T:ℝ)*value G w ≤ (2*(Fintype.card T:ℝ)+6)*density G w := by
  classical
  obtain ⟨c,bound⟩ := seam_cover G tag h
  let L : ℝ := Fintype.card T
  have cell (i j) : (∑ s, kernel G (c s) i j) ≤ (2*L+6)*adj G i j := by
    by_cases e : G.Adj i j
    · simp only [kernel,e,true_and,adj,if_true,mul_one]
      dsimp [L]
      exact_mod_cast bound i j e
    · simp [kernel,adj,e]
  have low := sum_le_sum (s := univ) (fun s _ ↦ value_le G w (c s))
  have total : (∑ s, form G (c s) w w) ≤ (2*L+6)*density G w := by
    simp only [form,density,deg,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [←sum_mul,←sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cell i j) (nn i)) (nn j)]
  have full := low.trans total
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at full
  change 10*L*value G w ≤ (2*L+6)*density G w
  norm_num at full
  linarith only [full]

omit [Fintype T] in
open scoped Classical in
/-- With the tag fixed in advance, the additional loss is controlled by that
tag's incident weighted degree. The tag can be chosen after seeing the weights. -/
theorem single_loss (G : SimpleGraph V) (tag : V → T) (h : Seam G tag) (t : T)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) : 5*value G w ≤ density G w +
      3*∑ i, (if tag i=t then w i*deg G w i else 0) := by
  classical
  obtain ⟨f,good⟩ := h t
  let c (s : I × Bool) (i : V) := f s.1 i ^^ (decide (tag i=t) && s.2)
  let v (i : V) : ℝ := if tag i=t then 1 else 0
  let mass (i j : V) := w i*adj G i j*w j
  have row (i) : (∑ j, mass i j)=w i*deg G w i := by simp only [mass,deg,mul_assoc,←mul_sum]
  have sym (i j) : mass j i=mass i j := by
    dsimp [mass]; rw [show adj G j i=adj G i j by by_cases e : G.Adj j i <;> simp [adj,e,G.adj_comm i j]]; ring
  have delta (i j) : (∑ s : I × Bool, kernel G (c s) i j) ≤ (2+3*v i+3*v j)*adj G i j := by
    by_cases e : G.Adj i j
    · have ct := local_count (fun k ↦ f k i) (fun k ↦ f k j)
        (decide (tag i=t)) (decide (tag j=t)) (fun eq ↦ good i j e (by simpa using eq))
      simp only [Fintype.sum_prod_type,kernel,e,true_and,adj,if_true,mul_one,c]
      by_cases p : tag i=t <;> by_cases q : tag j=t <;>
        simp only [p,q,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] at ct ⊢ <;>
        simp only [v,p,q,if_true,if_false,mul_zero,mul_one] <;> exact_mod_cast ct
    · simp [kernel,adj,e]
  have cell (i j) : (∑ s : I × Bool, kernel G (c s) i j*w i*w j) ≤
      2*mass i j + 3*(v i*mass i j) + 3*(v j*mass i j) := by
    rw [←sum_mul,←sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (delta i j) (nn i)) (nn j),
      show mass i j=w i*adj G i j*w j from rfl]
  have a := sum_le_sum (s := univ) fun s _ ↦ value_le G w (c s)
  have changes : (∑ s, form G (c s) w w) ≤
      ∑ i, ∑ j, (2*mass i j + 3*(v i*mass i j) + 3*(v j*mass i j)) := by
    unfold form
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    exact sum_le_sum fun j _ ↦ cell i j
  have rotate : (∑ i, ∑ j, v j*mass i j)=∑ i, ∑ j, v i*mass i j := by
    rw [sum_comm (f := fun i j ↦ v j*mass i j)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym]
  have diag : (∑ i, v i*(w i*deg G w i)) = ∑ i, if tag i=t then w i*deg G w i else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases p : tag i=t <;> simp [v,p]
  have raw := a.trans changes
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,←mul_sum] at raw
  have rotate' : (∑ i, ∑ j, v j*mass i j)=∑ i, v i*(∑ j, mass i j) := by simpa only [mul_sum] using rotate
  rw [rotate'] at raw
  simp only [row,diag] at raw
  change _ ≤ 2*density G w + 3*_+3*_ at raw
  norm_num at raw
  linarith only [raw]

theorem quarter (G : SimpleGraph V) (tag : V → T) (h : Seam G tag) (long : 12≤Fintype.card T)
    (w : V → ℝ) (nn : ∀ i, 0≤w i) : 4*value G w ≤ density G w := by
  let L : ℝ := Fintype.card T
  have ls : 12≤L := by dsimp [L]; exact_mod_cast long
  have up := seam_loss G tag h w nn
  have dn : 0≤density G w := sum_nonneg fun i _ ↦ mul_nonneg (nn i) (sum_nonneg fun j _ ↦ by
    by_cases e : G.Adj i j <;> simp [adj,e,nn])
  change 10*L*value G w ≤ (2*L+6)*density G w at up
  apply le_of_mul_le_mul_left (a := L) _ (by linarith)
  nlinarith only [up,mul_nonneg (sub_nonneg.mpr ls) dn]

/-- Vertices outside a pentagon may only meet one of its two cyclic neighbors. -/
def Cyclic {n : ℕ} (G : SimpleGraph (Fin (n+1) × I)) : Prop :=
  ∀ t s i j, G.Adj (t,i) (s,j) → t=s ∨ t+1=s ∨ s+1=t

private def prev {n : ℕ} (t : Fin (n+1)) : Fin (n+1) := ⟨t.val-1,by have := t.isLt; omega⟩

private theorem linear {n : ℕ} {t s : Fin (n+1)} (ne : t≠s) (h : t+1=s) (eq : t=0 ↔ s=0) :
    prev s=t ∧ t<s := by
  have nz : s≠0 := fun z ↦ ne ((eq.mpr z).trans z.symm)
  have last : t≠Fin.last n := by rintro rfl; simp_all
  have vs := congrArg Fin.val h
  rw [Fin.val_add_one,if_neg last] at vs
  constructor
  · apply Fin.ext
    change s.val-1=t.val
    omega
  · change t.val<s.val
    omega

/-- At any selected tile, removing its exterior edges converts the cyclic order
into a path and an isolated pentagon. -/
theorem cyclic_seam {n : ℕ} (G : SimpleGraph (Fin (n+1) × I)) (tf : G.CliqueFree 3)
    (cycles : ∀ t i, G.Adj (t,i) (t,i+1)) (links : Cyclic G) : Seam G Prod.fst := by
  classical
  intro q
  let move (x : Fin (n+1) × I) := (x.1+q,x.2)
  let K : SimpleGraph (Fin (n+1) × I) := {
    Adj := fun x y ↦ G.Adj (move x) (move y) ∧ (x.1=0 ↔ y.1=0)
    symm := ⟨fun _ _ e ↦ ⟨e.1.symm,e.2.symm⟩⟩
    loopless := ⟨fun _ e ↦ e.1.ne rfl⟩ }
  have tri : K.CliqueFree 3 := by
    intro z clique
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp clique
    exact tf {move a,move b,move c} (is3Clique_iff.mpr ⟨_,_,_,ab.1,ac.1,bc.1,rfl⟩)
  have cyc (t : Fin (n+1)) (i : I) : K.Adj (t,i) (t,i+1) := ⟨cycles (t+q) i,Iff.rfl⟩
  have tree (t s : Fin (n+1)) (i j : I) (e : K.Adj (t,i) (s,j)) :
      t=s ∨ (prev s=t ∧ t<s) ∨ (prev t=s ∧ s<t) := by
    by_cases eq : t=s
    · exact Or.inl eq
    rcases links (t+q) (s+q) i j e.1 with same|next|back
    · exact Or.inl (add_right_cancel same)
    · exact Or.inr (Or.inl (linear eq (add_right_cancel (b := q) (by simpa [add_right_comm] using next)) e.2))
    · exact Or.inr (Or.inr (linear (Ne.symm eq) (add_right_cancel (b := q) (by simpa [add_right_comm] using back)) e.2.symm))
  obtain ⟨c,ok⟩ := PentagonForest.forest_cuts K tri cyc prev tree
  let undo (v : Fin (n+1) × I) := (v.1-q,v.2)
  refine ⟨fun k v ↦ c k (undo v),fun i j e eq ↦ ok (undo i) (undo j) ?_⟩
  constructor
  · simpa [move,undo] using e
  · simpa [undo,sub_eq_zero] using eq

theorem cyclic_quarter {n : ℕ} (G : SimpleGraph (Fin (n+1) × I)) (tf : G.CliqueFree 3)
    (cycles : ∀ t i, G.Adj (t,i) (t,i+1)) (links : Cyclic G) (long : 12≤n+1)
    (w : Fin (n+1) × I → ℝ) (nn : ∀ i, 0≤w i) : 4*value G w ≤ density G w :=
  quarter G Prod.fst (cyclic_seam G tf cycles links) (by simpa using long) w nn

private noncomputable def mass2 (G : SimpleGraph V) (x y : V → ℝ) : ℝ :=
  ∑ i, ∑ j, x i*adj G i j*y j

private theorem mass_sym (G : SimpleGraph V) (x y : V → ℝ) : mass2 G x y=mass2 G y x := by
  unfold mass2
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show adj G j i=adj G i j by by_cases e : G.Adj j i <;> simp [adj,e,G.adj_comm i j]]
  ring

private theorem norm_pair (G : SimpleGraph V) (tf : G.CliqueFree 3) (x y : V → ℝ)
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) :
    mass2 G x x + mass2 G y y + 2*mass2 G x y ≤ 2 := by
  have m := EdgePivot.mantel G tf (fun i ↦ x i+y i) (fun i ↦ add_nonneg (hx.1 i) (hy.1 i))
  simp only [sum_add_distrib,hx.2,hy.2] at m
  have eq : density G (fun i ↦ x i+y i) =
      mass2 G x x + mass2 G x y + (mass2 G y x + mass2 G y y) := by
    simp only [density,deg,mul_add,add_mul,mul_sum,sum_add_distrib,mass2,mul_assoc]
    ring
  rw [eq,←mass_sym G x y] at m
  linarith only [m]

/-- Cross densities vanish outside the two neighboring classes and the class itself. -/
def NeighborTags {n : ℕ} (G : SimpleGraph V) (tag : V → Fin (n+1)) : Prop :=
  ∀ i j, G.Adj i j → tag i=tag j ∨ tag i+1=tag j ∨ tag j+1=tag i

private theorem mass_off {n : ℕ} (G : SimpleGraph V) (tag : V → Fin (n+1))
    (near : NeighborTags G tag) (z : Fin (n+1) → V → ℝ)
    (supp : ∀ t i, tag i≠t → z t i=0) (s t : Fin (n+1))
    (ts : t≠s) (p : t≠s-1) (q : t≠s+1) : mass2 G (z t) (z s)=0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases hi : tag i=t
  · by_cases hj : tag j=s
    · have ne : ¬G.Adj i j := by
        intro e
        rcases (show t=s ∨ t+1=s ∨ s+1=t by simpa [hi,hj] using near i j e) with h|h|h
        · exact ts h
        · exact p (eq_sub_iff_add_eq.mpr h)
        · exact q h.symm
      simp [adj,ne]
    · simp [supp s j hj]
  · simp [supp t i hi]

private theorem column {n : ℕ} (G : SimpleGraph V) (tf : G.CliqueFree 3) (tag : V → Fin (n+1))
    (near : NeighborTags G tag) (z : Fin (n+1) → V → ℝ)
    (simplex : ∀ t, z t ∈ stdSimplex ℝ V) (supp : ∀ t i, tag i≠t → z t i=0) (s : Fin (n+1)) :
    (∑ t, mass2 G (z t) (z s)) ≤ 2 := by
  let B (t u) := mass2 G (z t) (z u)
  have nn (t u) : 0≤B t u := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by
    by_cases e : G.Adj i j <;> simp [adj,e,mul_nonneg,(simplex t).1,(simplex u).1]
  have no (t) (a : t≠s) (b : t≠s-1) (c : t≠s+1) : B t s=0 := mass_off G tag near z supp s t a b c
  have hit (t) : B t s ≤ (if t=s then B s s else 0)+
      (if t=s-1 then B (s-1) s else 0)+(if t=s+1 then B (s+1) s else 0) := by
    have one : 0≤(if t=s then B s s else 0) := by split <;> simp [nn]
    have two : 0≤(if t=s-1 then B (s-1) s else 0) := by split <;> simp [nn]
    have three : 0≤(if t=s+1 then B (s+1) s else 0) := by split <;> simp [nn]
    by_cases a : t=s
    · rw [if_pos a,show B t s=B s s from congrArg (fun u ↦ B u s) a]
      linarith only [two,three]
    by_cases p : t=s-1
    · rw [if_pos p,show B t s=B (s-1) s from congrArg (fun u ↦ B u s) p]
      linarith only [one,three]
    by_cases q : t=s+1
    · rw [if_pos q,show B t s=B (s+1) s from congrArg (fun u ↦ B u s) q]
      linarith only [one,two]
    simp only [if_neg a,if_neg p,if_neg q,no t a p q,add_zero,le_refl]
  have h := sum_le_sum (s := univ) (fun t _ ↦ hit t)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at h
  have l := norm_pair G tf (z (s-1)) (z s) (simplex _) (simplex _)
  have r := norm_pair G tf (z (s+1)) (z s) (simplex _) (simplex _)
  change B (s-1) (s-1)+B s s+2*B (s-1) s ≤ 2 at l
  change B (s+1) (s+1)+B s s+2*B (s+1) s ≤ 2 at r
  change (∑ t, B t s)≤2
  linarith only [h,l,r,nn (s-1) (s-1),nn (s+1) (s+1)]

private theorem mix_row {n : ℕ} (G : SimpleGraph V) (w : V → ℝ) (m : Fin (n+1) → ℝ)
    (z : Fin (n+1) → V → ℝ) (mix : ∀ j, (∑ s, m s*z s j)=w j) (t : Fin (n+1)) :
    (∑ i, z t i*deg G w i)=∑ s, m s*mass2 G (z t) (z s) := by
  simp only [deg,mul_sum,mass2]
  rw [sum_comm (f := fun s i ↦ ∑ j, m s*(z t i*adj G i j*z s j))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f := fun s j ↦ m s*(z t i*adj G i j*z s j))]
  apply sum_congr rfl
  intro j _
  calc
    _ = (z t i*adj G i j)*(∑ s, m s*z s j) := by rw [mix]; ring
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intros; ring

/-- Summing the class-average degrees gives at most two, regardless of the
number of cyclic classes, their relative masses, or the numbers of vertices. -/
theorem mean_degree_sum {n : ℕ} (G : SimpleGraph V) (tf : G.CliqueFree 3) (tag : V → Fin (n+1))
    (near : NeighborTags G tag) (w : V → ℝ) (m : Fin (n+1) → ℝ) (hm : m ∈ stdSimplex ℝ _)
    (z : Fin (n+1) → V → ℝ) (simplex : ∀ t, z t ∈ stdSimplex ℝ V)
    (supp : ∀ t i, tag i≠t → z t i=0) (mix : ∀ j, (∑ s, m s*z s j)=w j) :
    (∑ t, ∑ i, z t i*deg G w i) ≤ 2 := by
  have row := mix_row G w m z mix
  simp only [row]
  rw [sum_comm]
  simp only [←mul_sum]
  have h := sum_le_sum (s := univ) (fun s _ ↦ mul_le_mul_of_nonneg_left
    (column G tf tag near z simplex supp s) (hm.1 s))
  simpa only [←sum_mul,hm.2,one_mul] using h

private theorem empty_tag {n : ℕ} {G : SimpleGraph V} {w : V → ℝ} {b : ℝ}
    (tf : G.CliqueFree 3) (peak : OptimalPeak G b w) (tag : V → Fin (n+1)) (seam : Seam G tag)
    (t : Fin (n+1)) (empty : HomDefect.load tag w t=0) : b≤2/25 := by
  classical
  let S := univ.filter (fun i ↦ tag i≠t)
  have out (i) (hi : i∉S) : w i=0 := by
    have hit : tag i=t := by simpa [S] using hi
    have le := single_le_sum (s := (univ : Finset V)) (f := fun j ↦ if tag j=t then w j else 0)
      (fun j _ ↦ by split <;> simp [peak.1.1.1]) (mem_univ i)
    rw [if_pos hit] at le
    have eq : (∑ j, if tag j=t then w j else 0)=HomDefect.load tag w t := by
      unfold HomDefect.load
      apply sum_congr rfl
      intro j _
      by_cases h : tag j=t <;> simp [h]
    exact le_antisymm ((le.trans_eq eq).trans_eq empty) (peak.1.1.1 i)
  have small := PositiveSupport.restrict_peak peak S out
  have sub : (G.comap (fun i : S ↦ i.val)).CliqueFree 3 :=
    tf.comap (SimpleGraph.Embedding.induce (G := G) (S : Set V)).isContained
  obtain ⟨c,good⟩ := seam t
  have outside (i : S) : tag i.val≠t := (mem_filter.mp i.property).2
  have val := PentagonForest.weighted (G.comap (fun i : S ↦ i.val)) sub (fun k i ↦ c k i)
    (fun i j e ↦ good i j e (by simp [outside i,outside j])) _ small.1.1
  rwa [small.2.1] at val

private abbrev steps (u v : Fin 11) : Prop := u=v ∨ u+1=v ∨ v+1=u

private theorem spaced : ∀ t s : Fin 11,
    (if steps (t+2) s then 1 else 0 : ℕ) + (if steps (t+5) s then 1 else 0) +
      (if steps (t+8) s then 1 else 0) + (if s=t then 1 else 0) ≤ 1 := by decide +kernel

private theorem eleven_mass {G : SimpleGraph V} {w : V → ℝ} {b : ℝ} (peak : OptimalPeak G b w)
    (tag : V → Fin 11) (near : NeighborTags (n := 10) G tag)
    (pos : ∀ t, 0<HomDefect.load tag w t) (t : Fin 11) : 6*b+HomDefect.load tag w t≤1 := by
  classical
  have vertex (s : Fin 11) : ∃ i, tag i=s ∧ 0<w i := by
    by_contra! h
    have eq : HomDefect.load tag w s=0 := sum_eq_zero fun i _ ↦ by
      by_cases a : tag i=s
      · simp [a,le_antisymm (h i a) (peak.1.1.1 i)]
      · simp [a]
    exact (pos s).ne' eq
  let mass (s : Fin 11) := ∑ i, if steps s (tag i) then w i else 0
  have test (s) : 2*b≤mass s := by
    obtain ⟨i,hi,wi⟩ := vertex s
    have lower := PeakDegree.degree_lower peak i wi
    apply lower.trans
    unfold PeakDegree.degree mass
    apply sum_le_sum
    intro j _
    by_cases e : G.Adj i j
    · have n : steps s (tag j) := by simpa [steps,hi] using near i j e
      simp [e,n]
    · by_cases n : steps s (tag j) <;> simp [e,n,peak.1.1.1]
  have cell (i : V) : (if steps (t+2) (tag i) then w i else 0) +
      (if steps (t+5) (tag i) then w i else 0) + (if steps (t+8) (tag i) then w i else 0) +
      (if tag i=t then w i else 0) ≤ w i := by
    have h := spaced t (tag i)
    by_cases a : steps (t+2) (tag i) <;> by_cases b : steps (t+5) (tag i) <;>
      by_cases c : steps (t+8) (tag i) <;> by_cases d : tag i=t <;>
      simp only [a,b,c,if_true,if_false] at h ⊢ <;>
        simp only [d,if_true,if_false] at h ⊢ <;> first | omega | linarith only [peak.1.1.1 i]
  have sum := sum_le_sum (s := univ) (fun i _ ↦ cell i)
  simp only [sum_add_distrib,peak.1.1.2] at sum
  have m : (∑ i, if tag i=t then w i else 0)=HomDefect.load tag w t := by
    unfold HomDefect.load
    apply sum_congr rfl
    intro i _
    by_cases e : tag i=t <;> simp [e]
  rw [m] at sum
  change mass (t+2)+mass (t+5)+mass (t+8)+HomDefect.load tag w t≤1 at sum
  linarith only [sum,test (t+2),test (t+5),test (t+8)]

private theorem ten_cap (G : SimpleGraph V) (tf : G.CliqueFree 3) (tag : V → Fin 10)
    (near : NeighborTags (n := 9) G tag) (w : V → ℝ) (m : Fin 10 → ℝ) (hm : m ∈ stdSimplex ℝ _)
    (z : Fin 10 → V → ℝ) (simplex : ∀ t, z t ∈ stdSimplex ℝ V)
    (supp : ∀ t i, tag i≠t → z t i=0) (mix : ∀ j, (∑ s, m s*z s j)=w j) (b : ℝ)
    (indiv : ∀ u, 2*b ≤ ∑ i, z u i*deg G w i) (t : Fin 10) : 7*b+m t≤1 := by
  classical
  let R := univ.filter fun u : Fin 10 ↦ u≠t ∧ u≠t-1 ∧ u≠t+1
  have card : R.card=7 := by
    have sizes : ∀ a : Fin 10, (univ.filter (fun u : Fin 10 ↦ u≠a ∧ u≠a-1 ∧ u≠a+1)).card=7 := by decide +kernel
    exact sizes t
  have cost (s) : (∑ u ∈ R, mass2 G (z u) (z s)) ≤ if s=t then 0 else 2 := by
    by_cases eq : s=t
    · rw [if_pos eq,eq]
      apply le_of_eq
      apply sum_eq_zero
      intro u hu
      obtain ⟨a,c,d⟩ := (mem_filter.mp hu).2
      exact mass_off G tag near z supp t u a c d
    · rw [if_neg eq]
      apply (sum_le_sum_of_subset_of_nonneg (subset_univ R) ?_).trans (column G tf tag near z simplex supp s)
      intro u _ _
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      by_cases e : G.Adj i j <;> simp [adj,e,mul_nonneg,(simplex u).1,(simplex s).1]
  have low := sum_le_sum (s := R) fun u _ ↦ indiv u
  have pay := sum_le_sum (s := univ) (fun s _ ↦ mul_le_mul_of_nonneg_left (cost s) (hm.1 s))
  simp only [mix_row G w m z mix] at low
  rw [sum_comm] at low
  simp only [←mul_sum,sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at low
  have rhs (s) : m s*(if s=t then 0 else 2) = m s*2 - (if s=t then m t*2 else 0) := by
    by_cases e : s=t <;> simp [e]
  simp only [rhs,sum_sub_distrib,←sum_mul,hm.2,one_mul,sum_ite_eq',mem_univ,if_true] at pay
  linarith only [low,pay]

private theorem small_product (m D : Fin 10 → ℝ) (hm : m ∈ stdSimplex ℝ _) (nn : ∀ t, 0≤D t)
    (sumD : (∑ t, D t)≤2) : ∃ t, m t*D t≤1/50 := by
  by_contra! h
  have lower (t) : 1/5<m t+D t/2 := by
    by_contra! le
    have f := mul_nonneg (sub_nonneg.mpr le) (show 0≤1/5+(m t+D t/2) by linarith only [hm.1 t,nn t])
    nlinarith only [f,h t,sq_nonneg (m t-D t/2)]
  have s := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun t _ ↦ lower t
  simp only [sum_add_distrib,←sum_div,hm.2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at s
  linarith only [s,sumD]

/-- For cyclic tags with a five-cut cover after each break, ten tags suffice
at every density. The degree lower bound at an extremum controls the average
density when every tag has positive mass. -/
theorem long_weighted {n : ℕ} (G : SimpleGraph V) (tf : G.CliqueFree 3) (tag : V → Fin (n+1))
    (near : NeighborTags G tag) (seam : Seam G tag) (long : 10≤n+1)
    (y : V → ℝ) (hy : y ∈ stdSimplex ℝ V) : value G y ≤ 2/25 := by
  classical
  obtain ⟨b,w,low,peak⟩ := exists_optimal_peak G y hy
  apply low.trans
  by_contra! bad
  let m := HomDefect.load tag w
  have hm : m ∈ stdSimplex ℝ _ := ⟨fun t ↦ sum_nonneg fun i _ ↦ by split <;> simp [peak.1.1.1],
    by simpa [m] using (HomDefect.sum_load tag w (fun _ ↦ 1)).trans (by simpa using peak.1.1.2)⟩
  by_cases positive : ∀ t, 0<m t
  · let z t i := if tag i=t then w i/m t else 0
    have supp (t i) (ne : tag i≠t) : z t i=0 := by simp [z,ne]
    have simplex (t) : z t ∈ stdSimplex ℝ V := by
      constructor
      · intro i
        by_cases h : tag i=t <;> simp [z,h,div_nonneg,(positive t).le,peak.1.1.1]
      · have e (i) : z t i=(if tag i=t then w i else 0)/m t := by by_cases h : tag i=t <;> simp [z,h]
        simp only [e,←sum_div]
        have eq : (∑ i, if tag i=t then w i else 0)=m t := by
          unfold m HomDefect.load
          apply sum_congr rfl
          intro j _
          by_cases h : tag j=t <;> simp [h]
        rw [eq,div_self (positive t).ne']
    have mix (i) : (∑ t, m t*z t i)=w i := by
      simp only [z,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
      field_simp [(positive (tag i)).ne']
    let D (t : Fin (n+1)) := ∑ i, z t i*deg G w i
    have sumD : (∑ t, D t)≤2 := mean_degree_sum G tf tag near w m hm z simplex supp mix
    have indiv (t) : 2*b≤D t := by
      have point (i) : z t i*(2*b)≤z t i*deg G w i := by
        rcases (peak.1.1.1 i).eq_or_lt with zero|wi
        · simp [z,←zero]
        have degEq : PeakDegree.degree G w i=deg G w i := by
          simp only [PeakDegree.degree,deg,adj,ite_mul,one_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left ((PeakDegree.degree_lower peak i wi).trans_eq degEq) ((simplex t).1 i)
      simpa only [←sum_mul,(simplex t).2,one_mul] using sum_le_sum (s := univ) (fun i _ ↦ point i)
    have dens : density G w=∑ t, m t*D t := by
      unfold density
      simp only [D,mul_sum]
      rw [sum_comm (f := fun t i ↦ m t*(z t i*deg G w i))]
      apply sum_congr rfl
      intro i _
      simp only [←mul_assoc,←sum_mul,mix]
    by_cases dozen : 12≤n+1
    · have size : (12:ℝ)≤(n+1:ℕ) := by exact_mod_cast dozen
      have limit (t) : D t ≤ 2-22*b := by
        have row (s) : 2*b+(if s=t then D t-2*b else 0) ≤ D s := by
          by_cases h : s=t <;> simp [h,indiv]
        have s := (sum_le_sum (s := univ) (fun u _ ↦ row u)).trans sumD
        simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          sum_ite_eq',mem_univ,if_true] at s
        nlinarith only [s,mul_nonneg (sub_nonneg.mpr size) (show 0≤b by linarith)]
      have lim := sum_le_sum (s := univ) (fun t _ ↦ mul_le_mul_of_nonneg_left (limit t) (hm.1 t))
      simp only [←sum_mul,hm.2,one_mul,←dens] at lim
      have hi := quarter G tag seam (by simpa using dozen) w peak.1.1.1
      linarith only [hi,lim,peak.2.1,bad]
    · by_cases eleven : n=10
      · subst n
        have cap (t : Fin 11) : m t≤13/25 := by
          have mass := eleven_mass peak tag near positive t
          change 6*b+m t≤1 at mass
          linarith only [bad,mass]
        have pay (t : Fin 11) : m t*(D t-2*b) ≤ (13/25)*(D t-2*b) :=
          mul_le_mul_of_nonneg_right (cap t) (sub_nonneg.mpr (indiv t))
        have budget := sum_le_sum (s := univ) (fun t _ ↦ pay t)
        simp only [mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,hm.2,one_mul,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←dens] at budget
        have hi := seam_loss G tag seam w peak.1.1.1
        rw [peak.2.1] at hi
        norm_num at hi
        nlinarith only [budget,sumD,hi,bad]
      · obtain rfl : n=9 := by omega
        have cap (t : Fin 10) : m t≤11/25 := by
          have capped := ten_cap G tf tag near w m hm z simplex supp mix b indiv t
          linarith only [bad,capped]
        have pay (t : Fin 10) : m t*(D t-2*b) ≤ (11/25)*(D t-2*b) :=
          mul_le_mul_of_nonneg_right (cap t) (sub_nonneg.mpr (indiv t))
        have budget := sum_le_sum (s := univ) (fun t _ ↦ pay t)
        simp only [mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,hm.2,one_mul,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←dens] at budget
        obtain ⟨t,light⟩ := small_product m D hm (fun s ↦ by linarith only [bad,indiv s]) sumD
        have chosen := single_loss G tag seam t w peak.1.1.1
        rw [peak.2.1] at chosen
        have small : 5*b ≤ density G w + 3*(m t*D t) := by
          apply chosen.trans_eq
          apply congrArg (fun x : ℝ ↦ density G w+3*x)
          rw [show m t*D t=∑ i, m t*(z t i*deg G w i) by simp only [D,mul_sum]]
          apply sum_congr rfl
          intro i _
          by_cases hi : tag i=t
          · simp only [hi,if_true,z]
            field_simp [(positive t).ne']
          · simp [hi,z]
        nlinarith only [budget,sumD,light,small,bad]
  · push Not at positive
    obtain ⟨t,small⟩ := positive
    exact bad.not_ge (empty_tag tf peak tag seam t (le_antisymm small (hm.1 t)))

open scoped Classical in
/-- The sharp finite deletion bound holds for every triangle-free graph mapping
into a cyclic arrangement of at least ten pentagons. -/
theorem finite_hom {n k : ℕ} (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (order : Fintype.card V=5*k) (F : SimpleGraph (Fin (n+1) × I)) (ft : F.CliqueFree 3)
    (f : G →g F) (cycles : ∀ t i, F.Adj (t,i) (t,i+1)) (links : Cyclic F) (long : 10≤n+1) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.IsBipartite ∧ (G.edgeFinset \ K.edgeFinset).card≤k^2 := by
  classical
  let tag (i : V) := (f i).1
  have near : NeighborTags G tag := by
    intro i j e
    exact links _ _ _ _ (f.map_rel e)
  have seam : Seam G tag := by
    intro t
    obtain ⟨c,h⟩ := cyclic_seam F ft cycles links t
    exact ⟨fun s i ↦ c s (f i),fun i j e eq ↦ h (f i) (f j) (f.map_rel e) eq⟩
  by_cases zero : k=0
  · subst k
    let : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using order)
    exact ⟨G,le_rfl,⟨fun i ↦ isEmptyElim i,fun {i} ↦ isEmptyElim i⟩,by simp⟩
  have good : LeafBridge.Good G k := by
    by_contra bad
    obtain ⟨b,w,large,peak⟩ := from_bad G k (Nat.pos_of_ne_zero zero) order bad
    have safe := long_weighted G tf tag near seam long w peak.1.1
    linarith only [safe,peak.2.1,large]
  obtain ⟨T,h⟩ := good
  obtain ⟨K,sub,bip,removed⟩ := OMA.R_Erdos23_erdos_23_R2.cut_graph G T
  exact ⟨K,sub,bip,removed.trans_le h⟩

#print axioms long_weighted
#print axioms finite_hom

#print axioms single_loss
#print axioms mean_degree_sum

#print axioms cyclic_seam
#print axioms cyclic_quarter

#print axioms seam_cover
#print axioms seam_loss
#print axioms quarter
end Erdos23.PentagonCycleCoupling
