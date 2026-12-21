import Std

/-!
Six points, three missing distances, and octahedron comparison.
See strikes/strike_03_cat0_o3.md §§1–3. The Toyoda conclusion here is for
bijections. The additional five-point theorem for repetitions is separate.
The scalar assumptions are the standard library's ordered field interfaces
(all available for Rat). No completeness assumption is needed.
-/
namespace ATG.Geometry.ToyodaCounterexample
open Lean.Grind Std

abbrev Site := Fin 6
abbrev Matrix (n : Nat) (R : Type) := Fin n → Fin n → R

def p (i : Site) : Int := match i.val with
  | 0 => 2 | 1 => 1 | 2 => 0 | _ => -1

def r (i : Site) : Int := match i.val with
  | 0 => 1 | 1 => 0 | 2 => -3 | 3 => -1 | 4 => 1 | _ => 2

def Ω (i j : Site) := p i * p j + r i * r j

def D (i j : Site) : Int :=
  if i = j then 0 else 320000 - 10001 * (2 * (p i - p j)^2 + (r i - r j)^2)

theorem D_symm : ∀ i j, D i j = D j i := by decide +kernel
theorem D_diag_zero : ∀ i, D i i = 0 := by decide +kernel
theorem D_pos : ∀ i j, i ≠ j → 0 < D i j := by decide +kernel
theorem D_triangle : ∀ i j k, D i k ≤ D i j + D j k ∨
    (D i k - D i j - D j k)^2 ≤ 4 * D i j * D j k := by decide +kernel

def sumF {R : Type} [Semiring R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + sumF (fun i => f i.succ)

def quad {R : Type} [Semiring R] {n : Nat} (M : Matrix n R) (v : Fin n → R) :=
  sumF fun i => sumF fun j => v i * M i j * v j

def pairs {R : Type} [Add R] (f : Matrix 6 R) :=
  f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 +
  f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 2 3 + f 2 4 + f 2 5 + f 3 4 + f 3 5 + f 4 5

theorem omega_centered : sumF p = 0 ∧ sumF r = 0 := by decide +kernel

theorem omega_factor (v : Site → Int) :
    quad Ω v = (sumF fun i => v i * p i)^2 + (sumF fun i => v i * r i)^2 := by
  simp only [quad, sumF, Ω]
  grobner

theorem omega_psd (v : Site → Int) : 0 ≤ quad Ω v := by
  rw [omega_factor]
  exact Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)

abbrev demand (i j : Site) := i ≠ j ∧ i.val / 2 = j.val / 2

theorem omega_signs :
    Ω 0 1 = 2 ∧ Ω 2 3 = 3 ∧ Ω 4 5 = 3 ∧
    (∀ i j, i ≠ j → (if i.val / 2 = j.val / 2 then 0 < Ω i j else Ω i j ≤ 0)) := by
  decide +kernel

theorem omega_deficit : (pairs fun i j => Ω i j * D i j) = 384 := by decide +kernel

attribute [local instance] Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {X : Type}

open Field.IsOrdered OrderedRing

private theorem cast_le (x y : Int) (h : x ≤ y) : (x : R) ≤ (y : R) := by
  have hc := nonneg_intCast_of_nonneg (R := R) (y-x) (by omega)
  rw [Ring.intCast_sub] at hc
  grind_linarith

private theorem le_of_sq_le {x y : R} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply LinearOrder.le_of_not_lt
  intro hlt
  have := mul_pos (show 0 < x-y by grind) (show 0 < x+y by grind)
  grind

/-- In any ordered field containing the required roots, their nonnegative
values form a metric. No global square-root operation is assumed. -/
theorem D_sqrt_metric (d : Matrix 6 R) (hn : ∀ i j, 0 ≤ d i j)
    (hs : ∀ i j, (d i j)^2 = (D i j : R)) :
    (∀ i j, d i j = 0 ↔ i = j) ∧ (∀ i j, d i j = d j i) ∧
    (∀ i j k, d i k ≤ d i j + d j k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro h
      by_cases e : i = j
      · exact e
      have hp := pos_intCast_of_pos (R := R) _ (D_pos i j e)
      rw [← hs, h] at hp
      grind
    · rintro rfl
      have h := hs i i
      rw [D_diag_zero, Ring.intCast_zero] at h
      grind
  · intro i j
    apply IsPartialOrder.le_antisymm
    · apply le_of_sq_le (hn _ _)
      rw [hs, hs, D_symm i j]
      grind
    · apply le_of_sq_le (hn _ _)
      rw [hs, hs, D_symm i j]
      grind
  · intro i j k
    have h₁ := hn i j
    have h₂ := hn j k
    have hp := mul_nonneg h₁ h₂
    apply le_of_sq_le (by grind)
    rcases D_triangle i j k with h | h
    · have hc := cast_le (R := R) _ _ h
      rw [Ring.intCast_add, ← hs, ← hs, ← hs] at hc
      grind
    · have hc := cast_le (R := R) _ _ h
      simp only [Ring.intCast_pow, Ring.intCast_sub, Ring.intCast_mul, ← hs] at hc
      have h' := le_of_sq_le (show 0 ≤ 2*d i j*d j k by grind)
        (show ((d i k)^2 - (d i j)^2 - (d j k)^2)^2 ≤ (2*d i j*d j k)^2 by grind)
      grind

/-! ## The planar obstruction -/

def stress (T : Matrix 6 R) := pairs fun i j => (Ω i j : R) * T i j

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem stress_D : stress (fun i j => (D i j : R)) = 384 := by
  have h := congrArg (fun n : Int => (n : R)) omega_deficit
  rw [show ((384 : Int) : R) = 384 by grobner] at h
  simpa only [stress, pairs, Ring.intCast_add, Ring.intCast_mul] using h

/-- Squared CAT(0) comparison and constant-speed subsegment laws. -/
structure CAT0Data (R X : Type) [Field R] [LE R] [LT R] where
  sq : X → X → R
  interp : X → X → R → X
  symm : ∀ u v, sq u v = sq v u
  nonneg : ∀ u v, 0 ≤ sq u v
  start : ∀ u v, interp u v 0 = u
  finish : ∀ u v, interp u v 1 = v
  cat : ∀ w u v t, 0 ≤ t → t ≤ 1 →
    sq w (interp u v t) ≤ (1-t)*sq w u + t*sq w v - t*(1-t)*sq u v
  speed : ∀ u v s t, 0 ≤ s → s ≤ t → t ≤ 1 →
    sq (interp u v s) (interp u v t) = (t-s)^2 * sq u v
  subsegment : ∀ u v s t z, 0 ≤ s → s ≤ t → t ≤ 1 → 0 ≤ z → z ≤ 1 →
    interp (interp u v s) (interp u v t) z = interp u v ((1-z)*s+z*t)

variable (C : CAT0Data R X)

def delta (w u v : X) (t : R) :=
  (1-t)*C.sq w u + t*C.sq w v - t*(1-t)*C.sq u v - C.sq w (C.interp u v t)

theorem delta_nonneg (w u v : X) (t : R) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ delta C w u v t := by
  unfold delta
  have := C.cat w u v t ht ht'
  grind_linarith

theorem delta_concave (w u v : X) (s t z : R)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1-z)*delta C w u v s + z*delta C w u v t ≤ delta C w u v ((1-z)*s+z*t) := by
  have h := C.cat w (C.interp u v s) (C.interp u v t) z hz hz'
  rw [C.subsegment u v s t z hs hst ht hz hz', C.speed u v s t hs hst ht] at h
  unfold delta
  grind

private theorem ratio_bounds {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    0 ≤ a/b ∧ a/b ≤ 1 := by
  rw [← mul_le_mul_iff_of_pos_right hb (a := 0), ← mul_le_mul_iff_of_pos_right hb (b := 1),
    Field.div_mul_cancel (Preorder.ne_of_gt hb)]
  grind

/-- Both endpoint chords of the concave defect, equation (3). -/
theorem delta_bounds (w u v : X) (h k : R) (hh : 0 < h) (hl : h ≤ k) (hk : k < 1) :
    delta C w u v h ≤ ((1-h)/(1-k))*delta C w u v k ∧
    delta C w u v k ≤ (k/h)*delta C w u v h := by
  have d0 : delta C w u v 0 = 0 := by unfold delta; rw [C.start]; grobner
  have d1 : delta C w u v 1 = 0 := by unfold delta; rw [C.finish]; grobner
  have ph : 0 < 1-h := by grind
  have pk : 0 < 1-k := by grind
  have kp : 0 < k := by grind
  constructor
  · obtain ⟨l, u'⟩ := ratio_bounds (a := k-h) (by grind) (by grind) ph
    have hc := delta_concave C w u v h 1 _ (by grind) (by grind) (by grind) l u'
    have hm := Field.div_mul_cancel (x := k-h) (Preorder.ne_of_gt ph)
    rw [d1, show (1-(k-h)/(1-h))*h + (k-h)/(1-h)*1 = k by grobner] at hc
    have he : (1-(k-h)/(1-h))*(1-h) = 1-k := by grobner
    have hf := mul_le_mul_of_nonneg_right hc (Preorder.le_of_lt ph)
    rw [← mul_le_mul_iff_of_pos_right pk]
    have hr := Field.div_mul_cancel (x := 1-h) (Preorder.ne_of_gt pk)
    grind
  · obtain ⟨l, u'⟩ := ratio_bounds (Preorder.le_of_lt hh) hl kp
    have hc := delta_concave C w u v 0 k _ (by grind) (by grind) (by grind) l u'
    have hm := Field.div_mul_cancel (x := h) (Preorder.ne_of_gt kp)
    rw [d0, show (1-h/k)*0 + h/k*k = h by grobner] at hc
    have hf := mul_le_mul_of_nonneg_right hc (Preorder.le_of_lt kp)
    rw [← mul_le_mul_iff_of_pos_right hh]
    have hr := Field.div_mul_cancel (x := k) (Preorder.ne_of_gt hh)
    grind

/-- The rank-one functional for weights (a,1,-1,-1,-(a-1)).
The unused sixth point has weight zero. -/
def phi (x y z u v : X) (a : R) :=
  a*C.sq x y + C.sq z u + (a-1)*C.sq z v + (a-1)*C.sq u v -
  a*(C.sq x z + C.sq x u + (a-1)*C.sq x v) -
  (C.sq y z + C.sq y u + (a-1)*C.sq y v)

/-- Equation (4), specialized to the two weight systems of the certificate. -/
theorem two_against_three (x y z u v : X) (a h j : R)
    (weights : (a = 2 ∧ h = 1/2 ∧ j = 1/3) ∨ (a = 3 ∧ h = 2/3 ∧ j = 1/4)) :
    phi C x y z u v a ≤ a*delta C z u v h - a^2*delta C x u v h - a*delta C y u v h := by
  let q := C.interp u v h
  let m := C.interp q z j
  have hj : 0 ≤ j := by rcases weights with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> grind
  have hj' : j ≤ 1 := by rcases weights with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> grind
  have hx := C.cat x q z j hj hj'
  have hy := C.cat y q z j hj hj'
  have hm := C.cat m x y j hj hj'
  have hn := C.nonneg m (C.interp x y j)
  rw [C.symm m x, C.symm m y] at hm
  rw [C.symm q z] at hx hy
  unfold phi delta
  dsimp [m, q] at *
  rcases weights with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem stress_expansion (T : Matrix 6 R) :
    stress T = 2*T 0 1 - 3*T 0 2 - 3*T 0 3 - T 0 4 -
      T 1 3 - T 1 4 - T 1 5 + 3*T 2 3 - 3*T 2 4 - 6*T 2 5 - T 3 5 + 3*T 4 5 := by
  change ((2 : Int) : R)*T 0 1 + ((-3 : Int) : R)*T 0 2 + ((-3 : Int) : R)*T 0 3 +
    ((-1 : Int) : R)*T 0 4 + ((0 : Int) : R)*T 0 5 + ((0 : Int) : R)*T 1 2 +
    ((-1 : Int) : R)*T 1 3 + ((-1 : Int) : R)*T 1 4 + ((-1 : Int) : R)*T 1 5 +
    ((3 : Int) : R)*T 2 3 + ((-3 : Int) : R)*T 2 4 + ((-6 : Int) : R)*T 2 5 +
    ((0 : Int) : R)*T 3 4 + ((-1 : Int) : R)*T 3 5 + ((3 : Int) : R)*T 4 5 = _
  grobner

theorem planar_cat0_inequality (x : Site → X) :
    stress (fun i j => C.sq (x i) (x j)) ≤ 0 := by
  have hp := two_against_three C (x 0) (x 1) (x 3) (x 4) (x 5) 2 (1/2) (1/3)
    (.inl ⟨rfl,rfl,rfl⟩)
  have hr := two_against_three C (x 2) (x 3) (x 0) (x 4) (x 5) 3 (2/3) (1/4)
    (.inr ⟨rfl,rfl,rfl⟩)
  have h1 := delta_nonneg C (x 1) (x 4) (x 5) (1/2) (by grind) (by grind)
  have h2 := delta_nonneg C (x 2) (x 4) (x 5) (2/3) (by grind) (by grind)
  have h3 := (delta_bounds C (x 3) (x 4) (x 5) (1/2) (2/3) (by grind) (by grind) (by grind)).1
  have h0 := (delta_bounds C (x 0) (x 4) (x 5) (1/2) (2/3) (by grind) (by grind) (by grind)).2
  unfold phi at hp hr
  rw [C.symm (x 2) (x 0), C.symm (x 3) (x 0)] at hr
  rw [stress_expansion]
  grind

theorem D_not_cat0_embeddable :
    ¬ ∃ f : Site → X, ∀ i j, C.sq (f i) (f j) = (D i j : R) := by
  rintro ⟨f, hf⟩
  have h := planar_cat0_inequality C f
  simp only [hf, stress_D] at h
  grind

/-- No octahedron comparison even with a CAT(0) target. -/
theorem no_octahedron_comparison (x : Site → X)
    (diag : ∀ i j, demand i j → (D i j : R) ≤ C.sq (x i) (x j))
    (edge : ∀ i j, i ≠ j → ¬demand i j → C.sq (x i) (x j) ≤ (D i j : R)) : False := by
  have h := planar_cat0_inequality C x
  have e := stress_D (R := R)
  rw [stress_expansion] at h e
  have h01 := diag 0 1 (by decide)
  have h02 := edge 0 2 (by decide) (by decide)
  have h03 := edge 0 3 (by decide) (by decide)
  have h04 := edge 0 4 (by decide) (by decide)
  have h13 := edge 1 3 (by decide) (by decide)
  have h14 := edge 1 4 (by decide) (by decide)
  have h15 := edge 1 5 (by decide) (by decide)
  have h23 := diag 2 3 (by decide)
  have h24 := edge 2 4 (by decide) (by decide)
  have h25 := edge 2 5 (by decide) (by decide)
  have h35 := edge 3 5 (by decide) (by decide)
  have h45 := diag 4 5 (by decide)
  grind

/-! ## Fraction-free integer elimination -/

def B {n : Nat} (T : Matrix (n+1) Int) : Matrix n Int := fun i j =>
  T i.castSucc (Fin.last n) + T j.castSucc (Fin.last n) - T i.castSucc j.castSucc

def schur {n : Nat} (M : Matrix (n+1) Int) : Matrix n Int := fun i j =>
  M 0 0 * M i.succ j.succ - M 0 j.succ * M 0 i.succ

/-- Positive pivots and symmetric first row/column at every step.
No division or gcd reduction is needed in these dimensions. -/
def isIntPD : {n : Nat} → Matrix n Int → Bool
  | 0, _ => true
  | n+1, M => decide (0 < M 0 0) &&
      decide (∀ i : Fin n, M i.succ 0 = M 0 i.succ) && isIntPD (schur M)

def liftM {n : Nat} (M : Matrix n Int) : Matrix n R := fun i j => (M i j : R)

def PositiveDefinite {n : Nat} (M : Matrix n R) :=
  ∀ v : Fin n → R, (∃ i, v i ≠ 0) → 0 < quad M v

section Algebra
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n : Nat}

theorem sum_add (f g : Fin n → R) :
    (sumF fun i => f i + g i) = sumF f + sumF g := by
  induction n with
  | zero => simp only [sumF]; grobner
  | succ n ih =>
    simp only [sumF, ih (fun i => f i.succ) (fun i => g i.succ)]
    grobner

theorem sum_mul (a : R) (f : Fin n → R) :
    (sumF fun i => a * f i) = a * sumF f := by
  induction n with
  | zero => simp only [sumF]; grobner
  | succ n ih =>
    simp only [sumF, ih (fun i => f i.succ)]
    grobner

theorem sum_zero : (sumF fun _ : Fin n => (0 : R)) = 0 := by
  simpa only [Semiring.zero_mul] using sum_mul (0 : R) (fun _ : Fin n => (0 : R))

theorem sum_sub (f g : Fin n → R) :
    (sumF fun i => f i - g i) = sumF f - sumF g := by
  induction n with
  | zero => simp only [sumF]; grobner
  | succ n ih =>
    simp only [sumF, ih (fun i => f i.succ) (fun i => g i.succ)]
    grobner

theorem sum_congr {f g : Fin n → R} (e : ∀ i, f i = g i) : sumF f = sumF g :=
  congrArg sumF (funext e)

theorem pivot_identity (M : Matrix (n+1) Int) (v : Fin (n+1) → R)
    (hs : ∀ i : Fin n, M i.succ 0 = M 0 i.succ) :
    (M 0 0 : R) * quad (liftM M) v =
      ((M 0 0 : R)*v 0 + sumF (fun i : Fin n => (M 0 i.succ : R)*v i.succ))^2 +
      quad (liftM (schur M)) (fun i => v i.succ) := by
  let a := (M 0 0 : R)
  let f := fun i : Fin n => (M 0 i.succ : R)*v i.succ
  let g := fun i j : Fin n => v i.succ * (M i.succ j.succ : R) * v j.succ
  have q : quad (liftM M) v =
      a*v 0^2 + 2*v 0*sumF f + sumF (fun i => sumF (g i)) := by
    have row : ∀ i : Fin n, v 0 * (M 0 i.succ : R) * v i.succ = v 0 * f i :=
      fun i => by unfold f; grobner
    have col : ∀ i : Fin n, v i.succ * (M i.succ 0 : R) * v 0 = v 0 * f i :=
      fun i => by rw [hs]; unfold f; grobner
    simp only [quad, liftM, sumF, row, col, sum_add, sum_mul]
    unfold a g
    grobner
  have s : quad (liftM (schur M)) (fun i => v i.succ) =
      a * sumF (fun i => sumF (g i)) - (sumF f)^2 := by
    have term : ∀ i j : Fin n, v i.succ * (schur M i j : R) * v j.succ =
        a * g i j - f i * f j := by
      intro i j
      simp only [schur, Ring.intCast_sub, Ring.intCast_mul, a, g, f]
      grobner
    simp only [quad, liftM, term, sum_sub, sum_mul]
    rw [show (fun i => f i * sumF f) = fun i => sumF f * f i from
      funext fun _ => CommSemiring.mul_comm _ _, sum_mul]
    grobner
  rw [q, s]
  unfold a f
  grobner

end Algebra

theorem isIntPD_sound {n : Nat} (M : Matrix n Int) (ok : isIntPD M = true) :
    PositiveDefinite (liftM (R := R) M) := by
  induction n with
  | zero => rintro v ⟨i,_⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [isIntPD, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ha, hs⟩, ht⟩ := ok
    have h : (0 : R) < (M 0 0 : R) := pos_intCast_of_pos _ ha
    intro v hv
    rw [← mul_lt_mul_iff_of_pos_left h, pivot_identity M v hs, Semiring.mul_zero]
    by_cases nz : ∃ i : Fin n, v i.succ ≠ 0
    · have ht' := ih (schur M) ht (fun i => v i.succ) nz
      exact Preorder.lt_of_lt_of_le ht' (by
        have hsq := sq_nonneg (a := (M 0 0 : R)*v 0 +
          sumF (fun i : Fin n => (M 0 i.succ : R)*v i.succ))
        grind_linarith)
    · have hz : ∀ i : Fin n, v i.succ = 0 := by grind
      have hn : v 0 ≠ 0 := by
        obtain ⟨i,hi⟩ := hv
        cases i using Fin.cases with
        | zero => exact hi
        | succ i => exact False.elim (hi (hz i))
      simp only [quad, hz, Semiring.zero_mul, Semiring.mul_zero, sum_zero, Semiring.add_zero]
      apply sq_pos
      grind

/-! ## Integer certificates on quadruples and on the three omitted pairs -/

def four (a b c d : Site) (i : Fin 4) : Site :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

def restrictD {n : Nat} (σ : Fin n → Site) : Matrix n Int := fun i j => D (σ i) (σ j)

private theorem quad_checks : ∀ a b c d : Site, a < b → b < c → c < d →
    isIntPD (B (restrictD (four a b c d))) = true := by decide +kernel

theorem all_quadruples_euclidean (a b c d : Site) (ab : a < b) (bc : b < c) (cd : c < d) :
    PositiveDefinite (liftM (R := R) (B (restrictD (four a b c d)))) :=
  isIntPD_sound _ (quad_checks a b c d ab bc cd)

structure Holes where
  a : Site
  b : Site
  c : Site
  d : Site
  e : Site

/-- Canonical order for the edge ac and path d-b-e. -/
def holes (σ : Site → Site) : Holes :=
  ⟨min (σ 1) (σ 3), σ 2, max (σ 1) (σ 3), min (σ 4) (σ 5), max (σ 4) (σ 5)⟩

abbrev Row := Int × Int × Int

def row (i j : Site) : Row := (p i * p j, p i * r j + r i * p j, r i * r j)

def det3 (x y z : Row) : Int :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) -
  x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1) +
  x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)

def detW (h : Holes) := det3 (row h.a h.c) (row h.b h.d) (row h.b h.e)

def scale (h : Holes) : Int := (detW h).natAbs

abbrev samePair (i j x y : Site) := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

/-- Cramer's rule, with the common positive denominator cleared. -/
def completed (h : Holes) (i j : Site) : Int :=
  let x := row h.a h.c
  let y := row h.b h.d
  let z := row h.b h.e
  let t : Row := (8,0,16)
  scale h * D i j - 32 * (detW h).sign *
    (if samePair i j h.a h.c then det3 t y z
     else if samePair i j h.b h.d then det3 x t z
     else if samePair i j h.b h.e then det3 x y t
     else 0)

theorem completed_symm (h : Holes) (i j : Site) : completed h i j = completed h j i := by
  have flip (x y) : samePair i j x y ↔ samePair j i x y := by unfold samePair; grind
  simp only [completed, flip, D_symm i j]

/-- On a table known to be symmetric, only evaluate the upper triangle. -/
private def pivots : {n : Nat} → Matrix n Int → Bool
  | 0, _ => true
  | _+1, M => decide (0 < M 0 0) && pivots (schur M)

private theorem pivots_eq {n : Nat} (M : Matrix n Int) (hs : ∀ i j, M i j = M j i) :
    isIntPD M = pivots M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ i : Fin n, M i.succ 0 = M 0 i.succ := fun i => hs _ _
    have h' : ∀ i j, schur M i j = schur M j i := by
      intro i j
      unfold schur
      rw [hs i.succ j.succ, Int.mul_comm (M 0 j.succ)]
    simp only [isIntPD, pivots, decide_eq_true h, Bool.and_true, ih _ h']

private theorem completed_B_symm (h : Holes) :
    ∀ i j, B (completed h) i j = B (completed h) j i := by
  intro i j
  unfold B
  rw [completed_symm h i.castSucc j.castSucc, Int.add_comm]

-- Fix the edge (15 choices), then the center (4), then two leaves (3).
-- Testing inequalities before the next quantifier prunes invalid prefixes.
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
private theorem completion_checks :
    ∀ a c : Site, a < c → ∀ b : Site, b ≠ a → b ≠ c →
    ∀ d : Site, d ≠ a → d ≠ b → d ≠ c →
    ∀ e : Site, d < e → e ≠ a → e ≠ b → e ≠ c →
    detW ⟨a,b,c,d,e⟩ ≠ 0 ∧ pivots (B (completed ⟨a,b,c,d,e⟩)) = true := by
  decide +kernel

def Bijective (σ : Site → Site) :=
  (∀ i j, σ i = σ j → i = j) ∧ (∀ y, ∃ x, σ x = y)

abbrev Used (i j : Site) :=
  i < j ∧ ¬samePair i j 1 3 ∧ ¬samePair i j 2 4 ∧ ¬samePair i j 2 5

private theorem sorted_pair : ∀ i j : Site,
    (min i j = i ∧ max i j = j ∧ (i ≠ j → i < j)) ∨
    (min i j = j ∧ max i j = i ∧ (j ≠ i → j < i)) := by decide +kernel

private theorem canonical_check (σ : Site → Site) (hσ : Bijective σ) :
    detW (holes σ) ≠ 0 ∧ isIntPD (B (completed (holes σ))) = true := by
  have inj := hσ.1
  rw [pivots_eq _ (completed_B_symm _)]
  unfold holes
  rcases sorted_pair (σ 1) (σ 3) with ⟨h1,h3,lt13⟩ | ⟨h1,h3,lt13⟩ <;>
    rcases sorted_pair (σ 4) (σ 5) with ⟨h4,h5,lt45⟩ | ⟨h4,h5,lt45⟩ <;>
    rw [h1,h3,h4,h5] <;> apply completion_checks <;> grind

theorem completed_agrees (σ : Site → Site) (hσ : Bijective σ) (i j : Site) (h : Used i j) :
    completed (holes σ) (σ i) (σ j) = scale (holes σ) * D (σ i) (σ j) := by
  have inj := hσ.1
  have h13 := sorted_pair (σ 1) (σ 3)
  have h45 := sorted_pair (σ 4) (σ 5)
  unfold completed holes
  dsimp only
  rw [ite_eq_right (by unfold samePair; unfold Used samePair at h; grind),
      ite_eq_right (by unfold samePair; unfold Used samePair at h; grind),
      ite_eq_right (by unfold samePair; unfold Used samePair at h; grind)]
  simp

theorem all_180_completions_euclidean (σ : Site → Site) (hσ : Bijective σ) :
    detW (holes σ) ≠ 0 ∧ 0 < scale (holes σ) ∧
    (∀ i j, Used i j → completed (holes σ) (σ i) (σ j) = scale (holes σ) * D (σ i) (σ j)) ∧
    PositiveDefinite (liftM (R := R) (B (completed (holes σ)))) := by
  obtain ⟨hn,hp⟩ := canonical_check σ hσ
  exact ⟨hn, by unfold scale; omega, completed_agrees σ hσ, isIntPD_sound _ hp⟩

/-! ## Toyoda (1.2) in a Gram space

Labels 0,...,5 stand for x₀,x₁,y₀,y₁,z₀,z₁. First prove the polarized
identity in two scalar coordinates, then sum with the Gram entries.
-/

def lhs (T : Matrix 6 R) (a b c s t : R) :=
  s*t*a*((1-t)*(1-a)+(1-s)*t*b)*T 0 1 +
  s*(1-t)*t*(1-b)*b*T 2 3 + a*b*(1-c)*c*T 4 5

def rhs (T : Matrix 6 R) (a b c s t : R) :=
  (1-s)*t*a*b*(1-c)*T 0 4 + s*t*a*b*(1-c)*T 1 4 + (1-t)*a*b*(1-c)*T 3 4 +
  (1-s)*t*a*b*c*T 0 5 + s*t*a*b*c*T 1 5 + (1-t)*a*b*c*T 3 5 +
  s*(1-t)*t*(1-a)*(1-b)*T 0 2 + s*(1-t)*t*a*(1-b)*T 1 2 + (1-t)*t*(s-a)*b*T 0 3

def Toyoda (T : Matrix 6 R) (a b c s t : R) :=
  lhs T a b c s t ≤ rhs T a b c s t

def first (x : Site → R) (c s t : R) :=
  t*((1-s)*x 0 + s*x 1) + (1-t)*x 3 - ((1-c)*x 4 + c*x 5)

def second (x : Site → R) (a b : R) :=
  (1-a)*x 0 + a*x 1 - ((1-b)*x 2 + b*x 3)

variable {n : Nat}

def gramDist (G : Matrix n R) (x : Site → Fin n → R) : Matrix 6 R :=
  fun i j => quad G (fun k => x i k - x j k)

def PSD (G : Matrix n R) := ∀ v, 0 ≤ quad G v

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

set_option maxHeartbeats 2000000 in
private theorem polarized (u v : Site → R) (m a b c s t : R) :
    let T := fun i j => (u i - u j)*m*(v i - v j)
    rhs T a b c s t - lhs T a b c s t =
      a*b*(first u c s t*m*first v c s t) + s*(1-t)*t*(second u a b*m*second v a b) := by
  dsimp only [rhs, lhs, first, second]
  grobner

theorem toyoda_slack_identity (G : Matrix n R) (x : Site → Fin n → R) (a b c s t : R) :
    rhs (gramDist G x) a b c s t - lhs (gramDist G x) a b c s t =
    a*b*quad G (fun k => first (fun i => x i k) c s t) +
    s*(1-t)*t*quad G (fun k => second (fun i => x i k) a b) := by
  simp only [rhs, lhs, gramDist, quad, ← sum_mul, ← sum_add, ← sum_sub]
  apply sum_congr
  intro k
  apply sum_congr
  intro l
  exact polarized (fun i => x i k) (fun i => x i l) (G k l) a b c s t
end

theorem toyoda_gram (G : Matrix n R) (hg : PSD G) (x : Site → Fin n → R)
    (a b c s t : R) (ha : 0 ≤ a) (has : a ≤ s) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Toyoda (gramDist G x) a b c s t := by
  have h1 := mul_nonneg (mul_nonneg ha hb) (hg (fun k => first (fun i => x i k) c s t))
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ s by grind)
    (show 0 ≤ 1-t by grind)) ht) (hg (fun k => second (fun i => x i k) a b))
  have e := toyoda_slack_identity G x a b c s t
  unfold Toyoda
  grind_linarith

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Coordinate vertices with the last vertex at the origin. -/
def vertex (i : Fin (n+1)) (k : Fin n) : R := if i = k.castSucc then 1 else 0

private theorem pick (i : Fin (n+1)) (f : Fin (n+1) → R) (hf : f (Fin.last n) = 0) :
    (sumF fun k : Fin n => vertex i k * f k.castSucc) = f i := by
  induction n with
  | zero =>
    rw [show i = Fin.last 0 by omega, hf]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp [show ∀ k : Fin (n+1), (0 : Fin (n+2)) ≠ k.succ from fun k => (Fin.succ_ne_zero k).symm,
        sumF, vertex, Fin.castSucc_succ, Semiring.zero_mul, Semiring.one_mul,
        sum_zero, Semiring.add_zero]
    | succ i =>
      simpa [sumF, vertex, Fin.castSucc_succ, Semiring.zero_mul, Fin.succ_ne_zero,
        AddCommMonoid.zero_add] using
        ih i (fun k => f k.succ) hf

private theorem pick_diff (i j : Fin (n+1)) (f : Fin (n+1) → R) (hf : f (Fin.last n) = 0) :
    (sumF fun k : Fin n => (vertex i k - vertex j k) * f k.castSucc) = f i - f j := by
  rw [← pick i f hf, ← pick j f hf, ← sum_sub]
  apply sum_congr
  intro k
  grobner

/-- B is twice the anchored Gram, so distances in its quadratic form
are twice the entries of the original squared-distance table. -/
theorem anchored_realization (T : Matrix (n+1) Int) (hs : ∀ i j, T i j = T j i)
    (hz : ∀ i, T i i = 0) (i j : Fin (n+1)) :
    quad (liftM (R := R) (B T)) (fun k => vertex i k - vertex j k) = 2*(T i j : R) := by
  let o := Fin.last n
  let g := fun u v => (T u o : R) + (T v o : R) - (T u v : R)
  have gr (u) : g u o = 0 := by unfold g; rw [hz, Ring.intCast_zero]; grobner
  have gl (u) : g o u = 0 := by unfold g; rw [hs o u, hz, Ring.intCast_zero]; grobner
  have row (k : Fin n) :
      (sumF fun l => (vertex i k - vertex j k) * liftM (R := R) (B T) k l *
        (vertex i l - vertex j l)) =
      (vertex i k - vertex j k) * (g k.castSucc i - g k.castSucc j) := by
    rw [← pick_diff i j (g k.castSucc) (gr _), ← sum_mul]
    apply sum_congr
    intro l
    simp only [liftM, B, Ring.intCast_sub, Ring.intCast_add, g, o]
    grobner
  unfold quad
  simp only [row]
  have eq := pick_diff i j (fun k => g k i - g k j) (by
    change g o i - g o j = 0
    rw [gl, gl]; grobner)
  rw [eq]
  unfold g
  rw [hs j i, hz, hz, Ring.intCast_zero]
  grobner
end

theorem pd_psd {G : Matrix n R} (h : PositiveDefinite G) : PSD G := by
  intro v
  by_cases hv : ∃ i, v i ≠ 0
  · exact Preorder.le_of_lt (h v hv)
  · have hz : ∀ i, v i = 0 := by grind
    simp only [quad, hz, Semiring.zero_mul, sum_zero]
    grind

theorem completed_hollow (σ : Site → Site) (hσ : Bijective σ) (i : Site) :
    completed (holes σ) i i = 0 := by
  have inj := hσ.1
  have h13 := sorted_pair (σ 1) (σ 3)
  have h45 := sorted_pair (σ 4) (σ 5)
  unfold completed holes
  dsimp only
  rw [ite_eq_right (by unfold samePair; grind), ite_eq_right (by unfold samePair; grind),
    ite_eq_right (by unfold samePair; grind), D_diag_zero]
  simp

/-- Only the twelve entries with nonzero coefficient polynomials matter. -/
theorem toyoda_transfer (T U : Matrix 6 R) (m a b c s t : R) (hm : 0 < m)
    (h : ∀ i j, Used i j → T i j = m * U i j) (ht : Toyoda T a b c s t) :
    Toyoda U a b c s t := by
  unfold Toyoda lhs rhs at *
  rw [h 0 1 (by decide), h 2 3 (by decide), h 4 5 (by decide),
    h 0 4 (by decide), h 1 4 (by decide), h 3 4 (by decide),
    h 0 5 (by decide), h 1 5 (by decide), h 3 5 (by decide),
    h 0 2 (by decide), h 1 2 (by decide), h 0 3 (by decide)] at ht
  rw [← mul_le_mul_iff_of_pos_left hm]
  grind

/-- Every bijective labeling and the entire closed parameter region of (1.2). -/
theorem D_satisfies_toyoda_bijections (σ : Site → Site) (hσ : Bijective σ)
    (a b c s t : R) (ha : 0 ≤ a) (has : a ≤ s) (_hs : s ≤ 1)
    (hb : 0 ≤ b) (_hb' : b ≤ 1) (_hc : 0 ≤ c) (_hc' : c ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Toyoda (fun i j => (D (σ i) (σ j) : R)) a b c s t := by
  obtain ⟨_, hm, agree, hp⟩ := all_180_completions_euclidean (R := R) σ hσ
  have hg := toyoda_gram _ (pd_psd hp) (fun i => vertex (σ i)) a b c s t ha has hb ht ht'
  refine toyoda_transfer _ _ (2 * (scale (holes σ) : R)) a b c s t
    (mul_pos (by grind) (pos_intCast_of_pos _ hm)) ?_ hg
  intro i j hij
  unfold gramDist
  rw [anchored_realization _ (completed_symm _) (completed_hollow σ hσ),
    agree i j hij, Ring.intCast_mul]
  grobner

/-! ## Gram spaces as comparison targets -/

/-- A PSD form gives a CAT(0) comparison structure with affine interpolation.
This works even when vectors in the null space are at zero distance. -/
def gramCAT (G : Matrix n R) (hg : PSD G) : CAT0Data R (Fin n → R) where
  sq x y := quad G (fun i => x i - y i)
  interp x y t i := (1-t)*x i + t*y i
  symm x y := by
    apply sum_congr
    intro i
    apply sum_congr
    intro j
    grobner
  nonneg _ _ := hg _
  start _ _ := by funext i; grobner
  finish _ _ := by funext i; grobner
  cat w u v t _ _ := by
    apply PartialOrder.le_iff_lt_or_eq.mpr
    right
    simp only [quad, ← sum_mul, ← sum_add, ← sum_sub]
    apply sum_congr
    intro i
    apply sum_congr
    intro j
    grobner
  speed u v s t _ _ _ := by
    simp only [quad, ← sum_mul]
    apply sum_congr
    intro i
    apply sum_congr
    intro j
    grobner
  subsegment _ _ _ _ _ _ _ _ _ _ := by funext i; grobner

theorem no_gram_comparison (G : Matrix n R) (hg : PSD G) (x : Site → Fin n → R)
    (diag : ∀ i j, demand i j → (D i j : R) ≤ gramDist G x i j)
    (edge : ∀ i j, i ≠ j → ¬demand i j → gramDist G x i j ≤ (D i j : R)) : False :=
  no_octahedron_comparison (gramCAT G hg) x diag edge

end ATG.Geometry.ToyodaCounterexample
