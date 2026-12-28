import ATG.Core.ConstructivePrice
import ATG.Core.RealBridge
import ATG.Core.TensorSemiring
import ATG.Spectral.SupportFunctional
import ATG.Spectral.QuantumFreeATG

/-! Chapter XLI. Two-slice contractions, marginal entropies and ordered
four-copy character sums. All matrix coefficients are rational. -/
namespace ATG.Spectral.QuantumNetworkFlow
open Core.ConstructivePrice
open Core.TensorSemiring (rank_rows delta identity_minor)
set_option maxHeartbeats 800000

section Linear
variable {X Y : Type} [Indices X]

def row (A : Mat X Y) (v : X → Rat) (y : Y) :=
  total elems fun x => v x * A x y

private theorem row_add (A : Mat X Y) (u v : X → Rat) (y) :
    row A (fun x => u x + v x) y = row A u y + row A v y := by
  simp only [row,Rat.add_mul,total_add]

private theorem row_single [DecidableEq X] (A : Mat X Y) (i : X) (a : Rat) (y) :
    row A (fun x => if x = i then a else 0) y = a * A i y := by
  unfold row
  rw [total_single Indices.nodup (Indices.complete i) (by intro x _ ne; simp [ne])]
  simp

private theorem row_schur (A : Mat X Y) (v : X → Rat) (i j y) :
    row (schur A i j) v y = row A v y + (-(A i j)⁻¹ * A i y) * row A v j := by
  unfold row
  rw [← total_scale,← total_add]
  congr 1
  funext x
  simp only [schur,Rat.div_def]
  grind

def Dep (A : Mat X Y) (l : List X) :=
  ∃ v : X → Rat, Live v ∧ (∀ x, v x ≠ 0 → x ∈ l) ∧ ∀ y, row A v y = 0

/-- A Schur pivot removes one variable from a row relation. -/
private theorem drop_pivot [DecidableEq X] {A : Mat X Y} {i j} (nz : A i j ≠ 0)
    {l : List X} (nd : l.Nodup) (hi : i ∈ l) :
    Dep A l ↔ Dep (schur A i j) (l.erase i) := by
  constructor
  · rintro ⟨v,hv,s,k⟩
    let w (x : X) := v x + (if x = i then -v i else 0)
    have wi : w i = 0 := by simp [w]; grind
    have eq (y) : row A w y = -v i * A i y := by
      unfold w
      rw [row_add,row_single,k,Rat.zero_add]
    refine ⟨w,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro h
      have z (x) : w x = 0 := Classical.byContradiction (fun ne => h ⟨x,ne⟩)
      have e := eq j
      rw [show row A w j = 0 from total_zero (by simp [z]),eq_comm,Rat.mul_eq_zero] at e
      have vi : v i = 0 := by grind
      obtain ⟨x,hx⟩ := hv
      have := z x
      simp [w,vi,Rat.add_zero] at this
      exact hx this
    · intro x hx
      have ne : x ≠ i := by intro h; subst x; contradiction
      exact nd.mem_erase_iff.mpr ⟨ne,s x (by simpa [w,ne,Rat.add_zero] using hx)⟩
    · intro y
      rw [row_schur,eq,eq]
      have := Rat.mul_inv_cancel _ nz
      grind
  · rintro ⟨v,⟨x,hx⟩,s,k⟩
    let a := -(A i j)⁻¹ * row A v j
    refine ⟨fun t => v t + if t = i then a else 0,⟨x,?_⟩,?_,?_⟩
    · simp [(nd.mem_erase_iff.mp (s x hx)).1,Rat.add_zero,hx]
    · intro t ht
      by_cases e : t = i
      · exact e.symm ▸ hi
      exact (nd.mem_erase_iff.mp (s t (by simpa [e,Rat.add_zero] using ht))).2
    · intro y
      rw [row_add,row_single]
      have h := k y
      rw [row_schur] at h
      unfold a
      grind

private theorem dep_iff [DecidableEq X] {A : Mat X Y} {n} (h : Pivots A n)
    (l : List X) (nd : l.Nodup) (cover : ∀ i j, A i j ≠ 0 → i ∈ l) :
    Dep A l ↔ n < l.length := by
  induction h generalizing l with
  | zero z =>
    constructor
    · rintro ⟨_,⟨x,hx⟩,s,_⟩
      exact List.length_pos_of_mem (s x hx)
    · intro pos
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_pos pos)
      exact ⟨(delta · i), ⟨i,by simp [delta]⟩,fun x hx => by
        by_cases e : x = i
        · rwa [e]
        simp [delta,e] at hx,fun y => total_zero (by simp [z])⟩
  | @step A n i j nz _ ih =>
    have hi := cover i j nz
    have c (x y) (h : schur A i j x y ≠ 0) : x ∈ l.erase i := by
      apply nd.mem_erase_iff.mpr
      constructor
      · intro e
        subst x
        have := Rat.mul_inv_cancel _ nz
        simp only [schur,Rat.div_def] at h
        grind
      · by_cases e : A x y = 0
        · exact cover x j (by intro f; simp [schur,e,f,Rat.div_def,Rat.sub_self] at h)
        exact cover x y e
    rw [drop_pivot nz nd hi,ih _ (nd.erase i) c,List.length_erase_of_mem hi]
    omega

theorem rank_deficient [DecidableEq X] (A : Mat X Y) :
    matRank A < (elems (X := X)).length ↔ ∃ v, Live v ∧ ∀ y, row A v y = 0 := by
  rw [← dep_iff (pivots A) elems Indices.nodup (fun i _ _ => Indices.complete i)]
  exact ⟨fun ⟨v,h,_,k⟩ => ⟨v,h,k⟩,fun ⟨v,h,k⟩ => ⟨v,h,fun x _ => Indices.complete x,k⟩⟩

omit [Indices X] in
private theorem flip_factor {A : Mat X Y} {n} (h : HasFactorization A n) :
    HasFactorization (fun j i => A i j) n := by
  induction h with
  | zero z => exact .zero (fun _ _ => z ..)
  | add f g e _ ih => exact .add g f (fun x y => by rw [e,Rat.mul_comm]) ih

theorem wide_kernel [DecidableEq X] [Indices Y] [DecidableEq Y] (A : Mat X Y)
    (lt : (elems (X := Y)).length < (elems (X := X)).length) :
    ∃ v, Live v ∧ ∀ y, row A v y = 0 := by
  apply (rank_deficient A).mp
  have h := (pivots A).lower (flip_factor (pivots (fun j i => A i j)).factor)
  exact Nat.lt_of_le_of_lt h (Nat.lt_of_le_of_lt (rank_rows _) lt)
end Linear

section Pencil
variable {X Y D E : Type}

def stack (A B : Mat X Y) : Mat (Fin 2 × X) Y :=
  fun i => if i.1 = 0 then A i.2 else B i.2

private theorem row_stack [Indices X] (A B : Mat X Y) (v : Fin 2 × X → Rat) (y) :
    row (stack A B) v y =
    row A (fun x => v (0,x)) y + row B (fun x => v (1,x)) y := by
  change total (((elems (X := X)).map (Prod.mk (0 : Fin 2))) ++
    ((elems (X := X)).map (Prod.mk (1 : Fin 2)) ++ [])) (fun x => v x * stack A B x y) = _
  simp [total,row,List.map_map,Function.comp_def,stack]

def contracted (A B : Mat X D) (C F : Mat Y E) : Mat (X × Y) (D × E) :=
  fun x y => kron A C x y + kron B F x y

private theorem row_kron [Indices X] [Indices Y] (A : Mat X D) (C : Mat Y E)
    (v : X → Rat) (w : Y → Rat) (i j) :
    row (kron A C) (tmul v w) (i,j) = row A v i * row C w j := by
  unfold row
  rw [← total_grid]
  congr 1
  funext x
  simp only [tmul,kron]
  grind

private theorem expand_row [Indices X] [Indices Y] (A B : Mat X D) (C F : Mat Y E)
    (v : X → Rat) (w : Y → Rat) (i j) :
    row (contracted A B C F) (tmul v w) (i,j) =
      row A v i * row C w j + row B v i * row F w j := by
  rw [← row_kron,← row_kron]
  simp only [contracted,row,Rat.mul_add,total_add]

private theorem chain [Indices X] [Indices D] [DecidableEq X] [DecidableEq D]
    (A B : Mat X D)
    (lt : (elems (X := Fin 3 × D)).length < (elems (X := Fin 2 × X)).length) :
    ∃ x y, (Live x ∨ Live y) ∧ ∀ i, row B x i = 0 ∧ row A y i = 0 ∧ row A x i = row B y i := by
  let L : Mat X (Fin 3 × D) := fun t j =>
    if j.1 = 0 then B t j.2 else if j.1 = 1 then 0 else A t j.2
  let R : Mat X (Fin 3 × D) := fun t j =>
    if j.1 = 0 then 0 else if j.1 = 1 then A t j.2 else -B t j.2
  obtain ⟨v,⟨⟨b,t⟩,nz⟩,k⟩ := wide_kernel (stack L R) lt
  let x (t : X) := v (0,t)
  let y (t : X) := v (1,t)
  refine ⟨x,y,?_,fun i => ?_⟩
  · have h : b = 0 ∨ b = 1 := by omega
    rcases h with h|h
    · exact .inl ⟨t,by subst b; exact nz⟩
    exact .inr ⟨t,by subst b; exact nz⟩
  have h (b : Fin 3) := k (b,i)
  simp only [row_stack] at h
  have z : total elems (fun t => y t * -B t i) = (-1) * row B y i := by
    unfold row
    rw [← total_scale]
    congr 1
    funext t
    grind
  have f : total elems (fun _ : X => 0) = 0 := total_zero (by simp)
  have a := h 0
  have b' := h 1
  have c := h 2
  change row L x _ + row R y _ = 0 at a b' c
  simp [row,L,R,f,z,Rat.zero_add,Rat.add_zero] at a b' c
  exact ⟨a,b',by unfold row at *; grind⟩


private theorem nonzero_mix [Indices X] (A B : Mat X D) (x y : X → Rat) (p q : Y → Rat)
    (h : ∀ i, row B x i = 0 ∧ row A y i = 0 ∧ row A x i = row B y i)
    (i : D) (ne : row A x i ≠ 0) (hp : Live p ∨ Live q) :
    Live (fun t => tmul x p t + tmul y q t) := by
  apply Classical.byContradiction
  intro z
  have r (T : Mat X D) (j : Y) : row T x i * p j + row T y i * q j = 0 := by
    rw [Rat.mul_comm _ (p j),Rat.mul_comm _ (q j)]
    unfold row
    rw [← total_scale,← total_scale,← total_add]
    apply total_zero
    intro a _
    have e : x a * p j + y a * q j = 0 := Classical.byContradiction fun nz => z ⟨(a,j),nz⟩
    grind
  obtain ⟨u,v,w⟩ := h i
  rcases hp with ⟨j,hj⟩|⟨j,hj⟩
  · have := r A j
    rw [v,Rat.zero_mul,Rat.add_zero,Rat.mul_eq_zero] at this
    exact this.elim ne hj
  · have := r B j
    rw [u,Rat.zero_mul,Rat.zero_add,← w,Rat.mul_eq_zero] at this
    exact this.elim ne hj

/-- Dimension obstruction for a two-letter internal bond. -/
theorem pencil_defect [Indices X] [Indices Y] [Indices D] [Indices E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq D] [DecidableEq E]
    (A B : Mat X D) (C F : Mat Y E) (j : Y)
    (hu : (elems (X := Fin 3 × D)).length < (elems (X := Fin 2 × X)).length)
    (hv : (elems (X := E)).length < (elems (X := Fin 2 × Y)).length) :
    matRank (contracted A B C F) < (elems (X := X × Y)).length := by
  apply (rank_deficient _).mpr
  obtain ⟨x,y,hxy,h⟩ := chain A B hu
  by_cases t : ∃ i, row A x i ≠ 0
  · obtain ⟨i,ne⟩ := t
    obtain ⟨v,⟨⟨b,s⟩,nz⟩,k⟩ := wide_kernel (stack C F) hv
    let p (a : Y) := v (0,a)
    let q (a : Y) := v (1,a)
    have hp : Live p ∨ Live q := by
      have e : b = 0 ∨ b = 1 := by omega
      rcases e with e|e
      · exact .inl ⟨s,by subst b; exact nz⟩
      exact .inr ⟨s,by subst b; exact nz⟩
    refine ⟨_,nonzero_mix A B x y p q h i ne hp,?_⟩
    rintro ⟨a,c⟩
    have e := k c
    rw [row_stack] at e
    change row C p c + row F q c = 0 at e
    rw [row_add,expand_row,expand_row,(h a).1,(h a).2.1,← (h a).2.2]
    grind
  have z (i) : row A x i = 0 := Classical.byContradiction fun nz => t ⟨i,nz⟩
  obtain ⟨w,⟨s,ns⟩,hw⟩ : ∃ w, Live w ∧ ∀ i, row A w i = 0 ∧ row B w i = 0 := by
    rcases hxy with l|l
    · exact ⟨x,l,fun i => ⟨z i,(h i).1⟩⟩
    exact ⟨y,l,fun i => ⟨(h i).2.1,(h i).2.2.symm.trans (z i)⟩⟩
  refine ⟨tmul w (fun _ => 1),⟨(s,j),by simp [tmul,ns]⟩,?_⟩
  rintro ⟨a,c⟩
  rw [expand_row,(hw a).1,(hw a).2]
  grind
end Pencil

def minCut (a b c d e : Nat) := min (min (a*b) (d*e)) (min (a*c*e) (b*c*d))

theorem qmf_strictly_lt_mincut (A B : Mat (Fin 5) (Fin 3)) (C F : Mat (Fin 3) (Fin 5)) :
    matRank (contracted A B C F) < minCut 5 3 2 3 5 :=
  pencil_defect A B C F 0 (by decide) (by decide)


section Certificates
variable {X Y I J : Type}

private theorem restrictFactor {A : Mat X Y} {n} (h : HasFactorization A n)
    (f : I → X) (g : J → Y) : HasFactorization (fun i j => A (f i) (g j)) n := by
  induction h with
  | zero z => exact .zero (fun _ _ => z ..)
  | add u v e _ ih => exact .add (u ∘ f) (v ∘ g) (fun i j => e ..) ih

theorem minor_le [Indices X] [Indices I] (A : Mat X Y) (f : I → X) (g : J → Y) :
    matRank (fun i j => A (f i) (g j)) ≤ matRank A :=
  (pivots _).lower (restrictFactor (pivots A).factor f g)

private theorem triangular {n : Nat} (A : Mat (Fin n) (Fin n))
    (h : ∀ i j, i ≤ j → A i j = delta i j) : matRank A = n := by
  apply Nat.le_antisymm
  · exact Nat.le_trans (rank_rows _) (Nat.le_of_eq List.length_finRange)
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨v,⟨x,nx⟩,k⟩ := (rank_deficient A).mp (by
    change matRank A < (List.finRange n).length
    rwa [List.length_finRange])
  suffices ∀ m : Nat, ∀ i : Fin n, n - i.val = m → v i = 0 from nx (this _ x rfl)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i hi
    have t := k i
    unfold row at t
    rw [total_single Indices.nodup (Indices.complete i) (by
      intro j _ ne
      by_cases e : j ≤ i
      · simp [h j i e,delta,ne]
      simp [ih (n-j.val) (by omega) j rfl]),h i i (by omega)] at t
    simpa [delta] using t

def shift (s : Nat) (i : Fin 5) (j : Fin 3) : Rat :=
  if i.val = j.val + (if j.val = 0 then 0 else 1) + s then 1 else 0

def witness := contracted (shift 0) (shift 1) (fun j i => shift 0 i j) (fun j i => shift 1 i j)

private def row14 (i : Fin 14) : Fin 5 × Fin 3 :=
  let n := [0,1,2,3,5,6,7,8,9,13,10,11,12,14][i.val]!
  (Fin.ofNat 5 (n/3),Fin.ofNat 3 n)

private def col14 (i : Fin 14) : Fin 3 × Fin 5 :=
  let n := [0,2,3,1,4,5,7,8,6,13,12,9,11,14][i.val]!
  (Fin.ofNat 3 (n/5),Fin.ofNat 5 n)

theorem bridge_attained : matRank witness = 14 := by
  have ub : matRank witness < 15 := qmf_strictly_lt_mincut ..
  have lb := minor_le witness row14 col14
  rw [triangular _ (by decide +kernel)] at lb
  omega

/-- Route a common index on the middle edge. Unused letters are zero-padded. -/
def bridge {D B C : Type} [Indices C] (U : X → C → D → Rat)
    (V : B → C → Y → Rat) : Mat (X × B) (D × Y) :=
  fun x y => total elems fun t => U x.1 t y.1 * V x.2 t y.2

theorem bridge_two {D B : Type} (U : X → Fin 2 → D → Rat) (V : B → Fin 2 → Y → Rat) :
    bridge U V = contracted (fun x => U x 0) (fun x => U x 1)
      (fun y => V y 0) (fun y => V y 1) := by
  funext i j
  change total [0,1] (fun t => U i.1 t j.1 * V i.2 t j.2) = _
  simp [total,contracted,kron,Rat.add_zero]

abbrev LeftSite := Fin 5 → Fin 2 → Fin 3 → Rat
abbrev RightSite := Fin 3 → Fin 2 → Fin 5 → Rat

theorem qmf_exact :
    (∀ U : LeftSite, ∀ V : RightSite, matRank (bridge U V) ≤ 14) ∧
    (∃ U : LeftSite, ∃ V : RightSite, matRank (bridge U V) = 14) ∧
    minCut 5 3 2 3 5 = 15 := by
  refine ⟨fun U V => ?_,⟨fun i t j => shift t.val i j,fun i t j => shift t.val j i,?_⟩,rfl⟩
  · rw [bridge_two]
    exact Nat.le_of_lt_succ (qmf_strictly_lt_mincut ..)
  · rw [bridge_two]
    exact bridge_attained

theorem routed {a b c d e w : Nat}
    (f : Fin w → Fin a × Fin b) (g : Fin w → Fin d × Fin e) (mid : Fin w → Fin c)
    (u : Fin a → Fin c → Fin d → Bool) (v : Fin b → Fin c → Fin e → Bool)
    (h : ∀ i j t, (u (f i).1 t (g j).1 && v (f i).2 t (g j).2) = true ↔ i = j ∧ t = mid i) :
    ∃ U : Fin a → Fin c → Fin d → Rat, ∃ V : Fin b → Fin c → Fin e → Rat,
      w ≤ matRank (bridge U V) := by
  let U := fun x t y => if u x t y then (1 : Rat) else 0
  let V := fun x t y => if v x t y then (1 : Rat) else 0
  refine ⟨U,V,?_⟩
  have eq : matRank (fun i j => bridge U V (f i) (g j)) = w := by
    apply identity_minor _ id
    intro i j
    change total elems (fun t => U (f i).1 t (g j).1 * V (f i).2 t (g j).2) = delta i j
    rw [total_single Indices.nodup (Indices.complete (mid i)) (by
      intro t _ ne
      have := h i j t
      simp only [Bool.and_eq_true] at this
      unfold U V
      split <;> split <;> grind)]
    have := h i j (mid i)
    simp only [Bool.and_eq_true] at this
    unfold U V delta
    split <;> split <;> split <;> grind
  exact eq ▸ minor_le (bridge U V) f g

/-- 120 = 5 × 24. Five of the eight middle letters suffice. -/
theorem cube_gain :
    ∃ U : Fin (5^3) → Fin (2^3) → Fin (3^3) → Rat,
    ∃ V : Fin (3^3) → Fin (2^3) → Fin (5^3) → Rat,
    14^3 < matRank (bridge U V) ∧ 2880 ≤ matRank (bridge U V) := by
  have r := routed (a := 125) (b := 27) (c := 8) (d := 27) (e := 125) (w := 2880)
    (fun i => (⟨i.val / 24,by omega⟩,⟨i.val % 24,by omega⟩))
    (fun i => (⟨i.val / 24 % 24,by omega⟩,⟨i.val / 576 * 24 + i.val % 24,by omega⟩))
    (fun i => ⟨i.val / 576,by omega⟩)
    (fun x t y => decide (x.val = t.val * 24 + y.val))
    (fun x t y => decide (y.val = t.val * 24 + x.val))
    (by intro i j t; simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.ext_iff]; omega)
  obtain ⟨u,v,h⟩ := r
  exact ⟨u,v,Nat.lt_of_lt_of_le (by decide : 14^3 < 2880) h,h⟩
end Certificates


section Homogeneous
private theorem grid_size {X Y : Type} (xs : List X) (ys : List Y) :
    (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    change ((ys.map (Prod.mk x)) ++ grid xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- The balanced homogeneous bridge sends the quotient digit over the
central wire. The proof works for composite bases too. -/
theorem power_bridge (p m n : Nat) (hp : 1 < p) :
    ∃ U : Fin (p^(m+n)) → Fin (p^m) → Fin (p^n) → Rat,
    ∃ V : Fin (p^n) → Fin (p^m) → Fin (p^(m+n)) → Rat,
    matRank (bridge U V) = minCut (p^(m+n)) (p^n) (p^m) (p^n) (p^(m+n)) := by
  rw [Nat.pow_add]
  let b := p^n
  let c := p^m
  have hb : 0 < b := Nat.pow_pos (by omega)
  have hc : 0 < c := Nat.pow_pos (by omega)
  let f (i : Fin (c*b*b)) : Fin (c*b) × Fin b :=
    (⟨i.val / b,(Nat.div_lt_iff_lt_mul hb).mpr i.isLt⟩,⟨i.val % b,Nat.mod_lt _ hb⟩)
  let mid (i : Fin (c*b*b)) : Fin c :=
    ⟨(f i).1.val / b,(Nat.div_lt_iff_lt_mul hb).mpr (f i).1.isLt⟩
  let g (i : Fin (c*b*b)) : Fin b × Fin (c*b) :=
    (⟨(f i).1.val % b,Nat.mod_lt _ hb⟩,⟨b*(mid i).val + (f i).2.val,by
      have e := Nat.mul_le_mul_left b (mid i).isLt
      rw [Nat.mul_succ,Nat.mul_comm b c] at e
      omega⟩)
  have r := routed f g mid
    (fun x t y => decide (x.val = b*t.val + y.val))
    (fun x t y => decide (y.val = b*t.val + x.val))
    (by
      intro i j t
      simp only [g,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨a,d⟩
        have mt := congrArg (· / b) d
        simp only [Nat.mul_add_div hb,Nat.div_eq_of_lt (f i).2.isLt,
          Nat.div_eq_of_lt (f j).2.isLt,Nat.add_zero] at mt
        rw [← mt] at d a
        have s := Nat.add_left_cancel d
        change (f i).1.val = b * ((f j).1.val / b) + (f j).1.val % b at a
        rw [Nat.div_add_mod] at a
        have ij : i = j := by
          have u := Nat.div_add_mod i.val b
          have v := Nat.div_add_mod j.val b
          simp only [f] at a s
          rw [a,← s] at u
          exact Fin.ext (u.symm.trans v)
        exact ⟨ij,by subst j; exact Fin.ext mt.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨(Nat.div_add_mod _ b).symm,rfl⟩)
  obtain ⟨u,v,lo⟩ := r
  have hi := rank_rows (bridge u v)
  change matRank _ ≤ (grid (List.finRange (c*b)) (List.finRange b)).length at hi
  rw [grid_size,List.length_finRange,List.length_finRange] at hi
  refine ⟨u,v,?_⟩
  change matRank _ = minCut (c*b) b c b (c*b)
  have bound : c*b*b ≤ c*b*c*(c*b) := by
    rw [Nat.mul_assoc (c*b) c (c*b)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_left b hc)
      (Nat.le_mul_of_pos_left _ hc))
  unfold minCut
  rw [Nat.mul_comm b (c*b),Nat.mul_comm b c,Nat.min_self,Nat.min_eq_right bound,Nat.min_self]
  exact Nat.le_antisymm hi lo
end Homogeneous


noncomputable section
open Core.RealBridge SupportFunctional Lean.Grind
variable {A B : Type} {k : Nat}

abbrev Cut := List (Fin 4)
def grouped (cuts : Fin k → Cut) (x : Tuple 4 A) : Tuple k (List A) :=
  fun j => (cuts j).map x

def cutEntropy [DecidableEq A] (cuts : Fin k → Cut) (θ : Fin k → CReal) (P : Law 4 A) :=
  margEntropy θ (push (grouped cuts) P)

theorem cutEntropy_eq [DecidableEq A] (cuts : Fin k → Cut) (θ : Fin k → CReal) (P : Law 4 A) :
    cutEntropy cuts θ P = avg θ (fun j => entropy P (fun x => (cuts j).map x)) := by
  simp only [cutEntropy,margEntropy,entropy_push,leg,grouped]

private def splitList (l : List (A × B)) := (l.map Prod.fst,l.map Prod.snd)

private theorem split_inj (l r : List (A × B)) (h : splitList l = splitList r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [splitList]
  | cons x l ih =>
    cases r with
    | nil => simp [splitList] at h
    | cons y r =>
      simp only [splitList,Prod.mk.injEq,List.map_cons,List.cons.injEq] at h
      exact congr (congrArg List.cons (Prod.ext h.1.1 h.2.1)) (ih r (Prod.ext h.1.2 h.2.2))

private theorem split_pair (cuts : Fin k → Cut) (x : Tuple 4 A) (y : Tuple 4 B) :
    relabel (fun _ => splitList) (grouped cuts (pair x y)) =
      pair (grouped cuts x) (grouped cuts y) := by
  funext j
  simp [relabel,splitList,grouped,pair,List.map_map,Function.comp_def]

private theorem pair_law (cuts : Fin k → Cut) (P : Law 4 A) (Q : Law 4 B) :
    push (relabel fun _ => splitList) (push (grouped cuts) (independent P Q)) =
      independent (push (grouped cuts) P) (push (grouped cuts) Q) := by
  simp [push,independent,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,split_pair]

/-- No compatibility assumption on cuts is needed for independent laws. -/
theorem laminar_entropy_product_add [DecidableEq A] [DecidableEq B]
    (cuts : Fin k → Cut) (θ : Fin k → CReal) {P : Law 4 A} {Q : Law 4 B}
    {S : Supp 4 A} {T : Supp 4 B} (hp : On S P) (hq : On T Q) :
    cutEntropy cuts θ (independent P Q) = cutEntropy cuts θ P + cutEntropy cuts θ Q := by
  have p := hp.push (t := S.map (grouped cuts)) (grouped cuts)
    (fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩)
  have q := hq.push (t := T.map (grouped cuts)) (grouped cuts)
    (fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩)
  have e := margEntropy_product θ p q
  rw [← pair_law] at e
  simp only [margEntropy,entropy_injection (f := fun _ => splitList (A := A) (B := B))
    (fun _ => split_inj)] at e
  exact e

def cutZeta [DecidableEq A] (cuts : Fin k → Cut) (θ : Fin k → CReal) (S : Supp 4 A) :=
  zeta θ (S.map (grouped cuts))

theorem cutZeta_mul [DecidableEq A] [DecidableEq B] (cuts : Fin k → Cut)
    {θ : Fin k → CReal} (hθ : Simplex θ) (S : Supp 4 A) (T : Supp 4 B) :
    cutZeta cuts θ (tensor S T) = cutZeta cuts θ S * cutZeta cuts θ T := by
  unfold cutZeta
  rw [← zeta_mul hθ,← zeta_relabel hθ _ (f := fun _ => splitList) (fun _ => split_inj)]
  simp [tensor,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,split_pair]

private theorem map_inj {f : A → B} (h : ∀ x y, f x = f y → x = y)
    (l r : List A) (e : l.map f = r.map f) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons x xs ih =>
    cases r with
    | nil => simp at e
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at e
      exact congr (congrArg List.cons (h _ _ e.1)) (ih _ e.2)

theorem cutZeta_add [DecidableEq A] [DecidableEq B] (cuts : Fin k → Cut)
    (ne : ∀ j, cuts j ≠ []) {θ : Fin k → CReal} (hθ : Simplex θ)
    (S : Supp 4 A) (T : Supp 4 B) :
    cutZeta cuts θ (direct S T) = cutZeta cuts θ S + cutZeta cuts θ T := by
  let l := fun _ : Fin k => List.map (@Sum.inl A B)
  let r := fun _ : Fin k => List.map (@Sum.inr A B)
  have sep : SupportFunctional.IsBlock ((S.map (grouped cuts)).map (relabel l))
      ((T.map (grouped cuts)).map (relabel r)) := by
    intro x hx y hy j
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy'
    cases e : cuts j with
    | nil => exact False.elim (ne j e)
    | cons => simp [relabel,grouped,l,r,e]
  have d := zeta_add hθ (sep.active θ)
  rw [zeta_relabel hθ _ (f := l) (fun _ => map_inj (fun _ _ => Sum.inl.inj)),
      zeta_relabel hθ _ (f := r) (fun _ => map_inj (fun _ _ => Sum.inr.inj))] at d
  have a (x : Tuple 4 A) : grouped cuts (relabel (fun _ => @Sum.inl A B) x) =
      relabel l (grouped cuts x) := by
    funext i
    simp [grouped,relabel,l,Function.comp_def]
  have b (y : Tuple 4 B) : grouped cuts (relabel (fun _ => @Sum.inr A B) y) =
      relabel r (grouped cuts y) := by
    funext i
    simp [grouped,relabel,r,Function.comp_def]
  simpa [cutZeta,direct,List.map_map,Function.comp_def,a,b] using d



def crossing (I J : Cut) : Prop :=
  ∃ a b c d : Fin 4, a ∈ I ∧ a ∉ J ∧ b ∈ I ∧ b ∈ J ∧
    c ∉ I ∧ c ∈ J ∧ d ∉ I ∧ d ∉ J

def Laminar (cuts : Fin k → Cut) := ∀ i j, ¬crossing (cuts i) (cuts j)

def ghzCuts (i : Fin 2) : Cut := if i = 0 then [1,2] else [0,1]
def ringCuts (i : Fin 2) : Cut := if i = 0 then [0,1] else [0,2]

theorem ghz_cut_support {θ : Fin 2 → CReal} (hθ : Simplex θ) :
    cutZeta ghzCuts θ (diag 4 2) = ofRat 2 := by
  let f := fun _ : Fin 2 => fun i : Nat => [i,i]
  have e : (diag 4 2).map (grouped ghzCuts) = (diag 2 2).map (relabel f) := by
    have h (i : Nat) : grouped ghzCuts (fun _ => i) = relabel f (fun _ => i) := by
      funext j
      simp [grouped,ghzCuts,relabel,f]
      split <;> rfl
    simp [diag,List.map_map,Function.comp_def,h]
  rw [cutZeta,e,zeta_relabel hθ _ (fun _ x y h => by simp [f] at h; exact h),zeta_normalized hθ]
  rfl

/-! Ordered S₄ character sums. A permutation is its four images. -/
abbrev Perm4 := Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev Word := Fin 4 → Bool
abbrev Copies := Word → Word → Word → Word → Int

def perms : List Perm4 :=
  (elems (X := Perm4)).filter fun (a,b,c,d) =>
    a != b && a != c && a != d && b != c && b != d && c != d

def at4 {T : Type} (a b c d : T) (i : Fin 4) : T :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def perm (p : Perm4) := at4 p.1 p.2.1 p.2.2.1 p.2.2.2

def sgn (p : Perm4) : Int :=
  let (a,b,c,d) := p
  let s (x y : Fin 4) : Int := if x < y then 1 else -1
  s a b * s a c * s a d * s b c * s b d * s c d

def chi22 (p : Perm4) : Int :=
  let f := perm p
  let fixed (g : Fin 4 → Fin 4) : Int :=
    ((List.finRange 4).filter (fun i => g i == i)).length
  let x := fixed f
  (x*x - 4*x + fixed (f ∘ f)) / 2

def four (f : Bool → Bool → Bool → Bool → Int) : Copies :=
  fun a b c d =>
    let h (i) := f (a i) (b i) (c i) (d i)
    h 0 * h 1 * h 2 * h 3

def project (cut : Cut) (χ : Perm4 → Int) (T : Copies) : Copies :=
  fun a b c d => (perms.map fun p =>
    let move (j : Fin 4) (x : Word) := if j ∈ cut then x ∘ perm p else x
    χ p * T (move 0 a) (move 1 b) (move 2 c) (move 3 d)).sum

def ghz (a b c d : Bool) : Int := if a = b ∧ b = c ∧ c = d then 1 else 0
def w := at4 false false true true
def z := at4 false true false true

def ghzCoeff := project (ghzCuts 1) sgn (project (ghzCuts 0) chi22 (four ghz)) w z z w
def ringCoeff := project (ringCuts 1) sgn
  (project (ringCuts 0) sgn (four QuantumFreeATG.clusterSign)) z w w z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ordered_coefficients : perms.length = 24 ∧ ghzCoeff = -2 ∧ ringCoeff = 192 := by
  decide +kernel


def H22 := shannonH [half,half]
def Hsign := shannonH [ofRat (1/4),ofRat (1/4),ofRat (1/4),ofRat (1/4)]
def mean2 (a b : CReal) := half*a + half*b

theorem shape_entropies :
    H22 = rlog (ofRat 2) ∧ Hsign = rlog (ofRat 4) ∧ H22 < Hsign := by
  have a : rlog (ofRat (1/2)) = -rlog (ofRat 2) := by
    rw [log_fraction (by decide) (by decide)]
    change rlog 1 - _ = _
    rw [rlog_one]
    grind
  have b : rlog (ofRat (1/4)) = -rlog (ofRat 4) := by
    rw [log_fraction (by decide) (by decide)]
    change rlog 1 - _ = _
    rw [rlog_one]
    grind
  have h := half_twice
  unfold half at h
  have q : ofRat (1/4) + ofRat (1/4) = ofRat (1/2) := by rw [← ofRat_add]; exact congrArg ofRat (by decide +kernel)
  have u : H22 = rlog (ofRat 2) := by
    simp only [H22,shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,half,a]
    grind
  have v : Hsign = rlog (ofRat 4) := by
    simp only [Hsign,shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,b]
    grind
  refine ⟨u,v,?_⟩
  rw [u,v]
  apply Classical.byContradiction
  intro t
  have g := rexp_mono (show rlog (ofRat 4) ≤ rlog (ofRat 2) by grind)
  rw [rexp_rlog (ofRat_lt_iff.mpr (by decide)),rexp_rlog (ofRat_lt_iff.mpr (by decide))] at g
  exact (by decide : ¬ (4 : Rat) ≤ 2) (ofRat_le_iff.mp g)

/-- Finite witnesses: the first score is the weighted log-rank ceiling.
The second is attained by a nonzero ordered character product. -/
theorem nonlaminar_crossing_gap :
    ¬Laminar ghzCuts ∧ ¬Laminar ringCuts ∧
    (ghzCoeff ≠ 0 ∧ mean2 (rlog (ofRat 2)) (rlog (ofRat 2)) < mean2 H22 Hsign) ∧
    (ringCoeff ≠ 0 ∧ mean2 (rlog (ofRat 4)) (rlog (ofRat 2)) < mean2 Hsign Hsign) := by
  obtain ⟨u,v,h⟩ := shape_entropies
  have ph : 0 < half := ofRat_lt_iff.mpr (show (0:Rat) < 1/2 by decide +kernel)
  have e := mul_pos ph (show 0 < Hsign - H22 by grind)
  obtain ⟨_,a,b⟩ := ordered_coefficients
  refine ⟨fun l => l 0 1 ⟨2,1,0,3,by decide⟩,
          fun l => l 0 1 ⟨1,0,2,3,by decide⟩,⟨by rw [a]; decide,?_⟩,⟨by rw [b]; decide,?_⟩⟩
  · rw [show half * (Hsign - H22) = half * Hsign - half * H22 by grind] at e
    unfold mean2
    rw [← u]
    grind
  · unfold mean2
    rw [← u,← v]
    rw [show half * (Hsign - H22) = half * Hsign - half * H22 by grind] at e
    grind

theorem spectrum_cap {ps : List CReal} {n : Nat} (hp : Probability ps)
    (size : ps.length ≤ n) : shannonH ps ≤ rlog (ofRat (n : Rat)) := by
  have zero (p : List CReal) : meanCost p (List.replicate p.length 0) = 0 := by
    induction p with
    | nil => rfl
    | cons x xs ih =>
      simp only [meanCost,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,
        List.sum_cons] at *
      grind
  have h := gibbs_variational zero_lt_one hp
    (cs := List.replicate ps.length 0) (by simp)
  rw [zero,realPrice_shared_label,one_mul,one_mul] at h
  have p : 0 < ps.length := by have := hp.ne; cases ps <;> simp_all
  have g := rlog_mono (nat_pos (Nat.ne_of_gt p))
    (ofRat_le_iff.mpr (Rat.natCast_le_natCast.mpr size))
  grind

/-- Positive eigenvalue lists need not be uniform or arise from the same state. -/
theorem crossing_spectra {p q : List CReal} (hp : Probability p) (hq : Probability q)
    (b : q.length ≤ 2) :
    (p.length ≤ 2 → ghzCoeff ≠ 0 ∧ mean2 (shannonH p) (shannonH q) < mean2 H22 Hsign) ∧
    (p.length ≤ 4 → ringCoeff ≠ 0 ∧ mean2 (shannonH p) (shannonH q) < mean2 Hsign Hsign) := by
  have h : 0 ≤ half := ofRat_le_iff.mpr (show (0:Rat) ≤ 1/2 by decide +kernel)
  have y : half * shannonH q ≤ half * rlog (ofRat 2) := scale (spectrum_cap hq b) h
  obtain ⟨_,_,⟨g,u⟩,⟨r,v⟩⟩ := nonlaminar_crossing_gap
  constructor
  · intro t
    have x : half * shannonH p ≤ half * rlog (ofRat 2) := scale (spectrum_cap hp t) h
    exact ⟨g,by unfold mean2 at u ⊢; grind⟩
  · intro t
    have x : half * shannonH p ≤ half * rlog (ofRat 4) := scale (spectrum_cap hp t) h
    exact ⟨r,by unfold mean2 at v ⊢; grind⟩

/-- Full versus coordinatewise maximal support in one fixed ordered basis. -/
def squareWord (n : Nat) : Tuple 4 Nat := fun j =>
  if j = 1 then n%2 else if j = 3 then 1-n%2 else n/2

def squareSupport := (List.range 4).map squareWord

def frontier (S : Supp 4 Nat) := S.filter fun x =>
  S.all fun y => !((List.finRange 4).all fun i => decide (x i ≤ y i)) ||
    (List.finRange 4).all fun i => decide (y i ≤ x i)

private theorem square_score {θ : Fin 2 → CReal} (hθ : Simplex θ) (a n : Nat) :
    cutZeta ghzCuts θ ((List.range n).map fun i => squareWord (i+a)) = ofRat n := by
  let f := fun j : Fin 2 => fun i : Nat =>
    if j = 0 then [(i+a)%2,(i+a)/2] else [(i+a)/2,(i+a)%2]
  have e (i : Nat) : grouped ghzCuts (squareWord (i+a)) = relabel f (fun _ => i) := by
    funext j
    by_cases h : j = 0 <;> simp [grouped,ghzCuts,squareWord,relabel,f,h]
  have inj : ∀ j x y, f j x = f j y → x = y := by
    intro j x y h
    by_cases t : j = 0 <;> simp [f,t] at h <;> omega
  rw [cutZeta,← zeta_normalized hθ n,← zeta_relabel hθ (diag 2 n) inj]
  simp [diag,List.map_map,Function.comp_def,e]

theorem fixed_support_gap {θ : Fin 2 → CReal} (hθ : Simplex θ) :
    cutZeta ghzCuts θ (frontier squareSupport) = ofRat 2 ∧
    cutZeta ghzCuts θ squareSupport = ofRat 4 ∧
    cutZeta ghzCuts θ (frontier squareSupport) < cutZeta ghzCuts θ squareSupport := by
  have e : frontier squareSupport = (List.range 2).map fun i => squareWord (i+2) := by rfl
  have a : cutZeta ghzCuts θ (frontier squareSupport) = ofRat 2 := by
    rw [e,square_score hθ]; rfl
  have b : cutZeta ghzCuts θ squareSupport = ofRat 4 := square_score hθ 0 4
  exact ⟨a,b,by rw [a,b]; exact ofRat_lt_iff.mpr (by decide)⟩
end
end ATG.Spectral.QuantumNetworkFlow



