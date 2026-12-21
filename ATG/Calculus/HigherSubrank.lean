import Std

/-!
# Restrictions of higher products and support covers

The two axes of B_s share a constant term. On each axis multiplication is
ordinary convolution through degree s. All ring identities use the standard
library's commutative ring class (in particular, they specialize to Int).
-/
namespace ATG.Calculus.HigherSubrank

open Lean.Grind

section Algebra
variable {R : Type} [CommRing R]

/-- Peel off the term of degree zero in the left factor. -/
def conv (f g : Nat → R) : Nat → R
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + conv (fun i => f (i+1)) g n

private theorem conv_right (f g : Nat → R) (n : Nat) :
    conv f g (n+1) = f (n+1) * g 0 + conv f (fun i => g (i+1)) n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    rw [conv, ih]
    simp only [conv]
    grind

theorem conv_comm (f g : Nat → R) (n : Nat) : conv f g n = conv g f n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    rw [conv, conv_right g f, ih]
    grind

private theorem conv_linear (a b : R) (f g h : Nat → R) (n : Nat) :
    conv (fun i => a * f i + b * g i) h n = a * conv f h n + b * conv g h n := by
  induction n generalizing f g with
  | zero => simp only [conv]; grind
  | succ n ih =>
    simp only [conv, ih]
    grind

theorem conv_assoc (f g h : Nat → R) (n : Nat) :
    conv (conv f g) h n = conv f (conv g h) n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    have shift : (fun i => conv f g (i+1)) =
        (fun i => f 0 * g (i+1) + 1 * conv (fun j => f (j+1)) g i) := by
      funext i
      rw [conv, Semiring.one_mul]
    rw [conv, shift, conv_linear, ih]
    simp only [conv]
    grind

private theorem conv_congr {f f' g : Nat → R} {n : Nat}
    (hf : ∀ i, i ≤ n → f i = f' i) : conv f g n = conv f' g n := by
  induction n generalizing f f' with
  | zero => rw [conv, conv, hf 0 (by omega)]
  | succ n ih =>
    rw [conv, conv, hf 0 (by omega), ih (f' := fun i => f' (i+1)) (by
      intro i hi
      exact hf (i+1) (by omega))]

private theorem conv_const (f g : Nat → R) (n : Nat)
    (hf : ∀ i, i < n → f (i+1) = 0) : conv f g n = f 0 * g n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [conv, ih _ (fun i hi => hf (i+1) (by omega)), hf 0 (by omega),
      Semiring.zero_mul, Semiring.add_zero]

inductive Axis where
  | x | y
  deriving DecidableEq

open Axis

/-- The two rows of `pos` store degrees 1 through s on the two axes. -/
structure Bs (R : Type) (s : Nat) where
  c : R
  pos : Axis → Fin s → R

variable {s : Nat}

/-- Zero extension outside the truncated range. -/
def coeff (p : Bs R s) (d : Axis) : Nat → R
  | 0 => p.c
  | n+1 => if h : n < s then p.pos d ⟨n,h⟩ else 0

theorem coeff_over (p : Bs R s) (d : Axis) {n : Nat} (hn : s < n) :
    coeff p d n = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [coeff, show ¬ n < s by omega]

theorem Bs.ext {p q : Bs R s}
    (h : ∀ d n, n ≤ s → coeff p d n = coeff q d n) : p = q := by
  have hc : p.c = q.c := h x 0 (Nat.zero_le s)
  have hp : p.pos = q.pos := by
    funext d i
    simpa [coeff, i.isLt] using h d (i.val+1) i.isLt
  cases p
  cases q
  congr

def Bone (s : Nat) : Bs R s := ⟨1, fun _ _ => 0⟩

def Bmul (s : Nat) (p q : Bs R s) : Bs R s :=
  ⟨p.c * q.c, fun d i => conv (coeff p d) (coeff q d) (i.val+1)⟩

theorem coeff_mul (p q : Bs R s) (d : Axis) {n : Nat} (hn : n ≤ s) :
    coeff (Bmul s p q) d n = conv (coeff p d) (coeff q d) n := by
  cases n with
  | zero => rfl
  | succ n => simp [coeff, Bmul, show n < s from hn]

theorem Bmul_comm (p q : Bs R s) : Bmul s p q = Bmul s q p := by
  apply Bs.ext
  intro d n hn
  rw [coeff_mul _ _ d hn, coeff_mul _ _ d hn, conv_comm]

theorem Bmul_assoc (p q r : Bs R s) :
    Bmul s (Bmul s p q) r = Bmul s p (Bmul s q r) := by
  apply Bs.ext
  intro d n hn
  rw [coeff_mul _ _ d hn, coeff_mul p _ d hn,
      conv_congr (fun i hi => coeff_mul p q d (Nat.le_trans hi hn)),
      conv_assoc, conv_comm (coeff p d), conv_comm (coeff p d)]
  exact conv_congr (fun i hi => (coeff_mul q r d (Nat.le_trans hi hn)).symm)

theorem Bone_mul (p : Bs R s) : Bmul s (Bone s) p = p := by
  apply Bs.ext
  intro d n hn
  rw [coeff_mul _ _ d hn, conv_const _ _ _ (by simp [coeff, Bone])]
  exact Semiring.one_mul _

theorem Bmul_one (p : Bs R s) : Bmul s p (Bone s) = p := by
  rw [Bmul_comm, Bone_mul]

def iterMul (s : Nat) (ps : List (Bs R s)) : Bs R s :=
  ps.foldl (Bmul s) (Bone s)

private theorem fold_mul (p : Bs R s) (ps : List (Bs R s)) :
    ps.foldl (Bmul s) p = Bmul s p (iterMul s ps) := by
  induction ps generalizing p with
  | nil => exact (Bmul_one p).symm
  | cons q qs ih =>
    simp only [iterMul, List.foldl_cons, Bone_mul]
    rw [ih, ih q, Bmul_assoc]

theorem iterMul_cons (p : Bs R s) (ps : List (Bs R s)) :
    iterMul s (p :: ps) = Bmul s p (iterMul s ps) := by
  unfold iterMul
  rw [List.foldl_cons, Bone_mul, fold_mul]
  rfl

theorem iterMul_append (ps qs : List (Bs R s)) :
    iterMul s (ps ++ qs) = Bmul s (iterMul s ps) (iterMul s qs) := by
  unfold iterMul
  rw [List.foldl_append, fold_mul]
  rfl

/-- A linear combination in the coordinate module. -/
def combine (a b : R) (p q : Bs R s) : Bs R s :=
  ⟨a * p.c + b * q.c, fun d i => a * p.pos d i + b * q.pos d i⟩

theorem coeff_combine (a b : R) (p q : Bs R s) (d : Axis) (n : Nat) :
    coeff (combine a b p q) d n = a * coeff p d n + b * coeff q d n := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : n < s <;> simp [coeff, combine, h, Semiring.mul_zero, Semiring.add_zero]

theorem Bmul_linear (a b : R) (p q r : Bs R s) :
    Bmul s (combine a b p q) r = combine a b (Bmul s p r) (Bmul s q r) := by
  apply Bs.ext
  intro d n hn
  rw [coeff_combine, coeff_mul _ _ d hn, coeff_mul _ _ d hn, coeff_mul _ _ d hn,
    funext (coeff_combine a b p q d), conv_linear]

def Bzero (s : Nat) : Bs R s := ⟨0, fun _ _ => 0⟩

theorem coeff_zero (d : Axis) (n : Nat) : coeff (Bzero s : Bs R s) d n = 0 := by
  cases n <;> simp [coeff, Bzero]

/-- The pure power on axis d, including degree zero and truncated powers. -/
def power (s : Nat) (d : Axis) (n : Nat) : Bs R s :=
  ⟨if n = 0 then 1 else 0, fun e i => if e = d ∧ i.val+1 = n then 1 else 0⟩

theorem power_zero (d : Axis) : power s d 0 = (Bone s : Bs R s) := by
  simp [power, Bone]

theorem power_over (d : Axis) {n : Nat} (hn : s < n) :
    power s d n = (Bzero s : Bs R s) := by
  have h (i : Fin s) : i.val+1 ≠ n := by omega
  simp [power, Bzero, h, show n ≠ 0 by omega]

private theorem coeff_power (d e : Axis) {a : Nat} (ha : 0 < a) {n : Nat} (hn : n ≤ s) :
    coeff (power s d a : Bs R s) e n = if e = d ∧ n = a then 1 else 0 := by
  cases n with
  | zero => simp [coeff, power, Nat.ne_of_gt ha, Ne.symm (Nat.ne_of_gt ha)]
  | succ n => simp [coeff, power, show n < s from hn]

private theorem conv_spike (f g : Nat → R) (a n : Nat)
    (hf : ∀ i, i ≤ n → f i = if i = a then 1 else 0) :
    conv f g n = if a ≤ n then g (n-a) else 0 := by
  induction n generalizing a f with
  | zero => cases a <;> simp [conv, hf 0 (by omega), Semiring.one_mul, Semiring.zero_mul]
  | succ n ih =>
    cases a with
    | zero =>
      rw [conv_const _ _ _ (fun i hi => by simp [hf (i+1) hi]), hf 0 (by omega)]
      simp [Semiring.one_mul]
    | succ a =>
      rw [conv, hf 0 (by omega), ih _ a (fun i hi => by simp [hf (i+1) (by omega)])]
      simp [Semiring.zero_mul]
      grind

/-- This single product rule includes mixed monomials and overflow on either axis. -/
theorem power_mul_power (d e : Axis) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    Bmul s (power s d a) (power s e b) =
      (if d = e then power s d (a+b) else Bzero s : Bs R s) := by
  apply Bs.ext
  intro u n hn
  rw [coeff_mul _ _ u hn]
  by_cases h : u = d
  · subst u
    rw [conv_spike _ _ a _ (fun i hi => by
      simp [coeff_power d d ha (Nat.le_trans hi hn)]),
      coeff_power e d hb (by omega)]
    by_cases he : d = e
    · subst e
      simp [coeff_power d d (Nat.add_pos_left ha b) hn]
      grind
    · simp [he, coeff_zero]
  · have hz (i) (hi : i ≤ n) : coeff (power s d a : Bs R s) u i = 0 := by
      simp [coeff_power d u ha (Nat.le_trans hi hn), h]
    rw [conv_const _ _ _ (fun i hi => hz (i+1) hi), hz 0 (by omega), Semiring.zero_mul]
    split <;> simp [coeff_power d u (Nat.add_pos_left ha b) hn, h, coeff_zero]

theorem power_mul_same (d : Axis) (a b : Nat) :
    Bmul s (power s d a) (power s d b) = (power s d (a+b) : Bs R s) := by
  cases a with
  | zero => simp [power_zero, Bone_mul]
  | succ a =>
    cases b with
    | zero => simp [power_zero, Bmul_one]
    | succ b => simp [power_mul_power d d (Nat.succ_pos a) (Nat.succ_pos b)]

/-- A factor b + a·d. Swapping the arguments on the y-axis gives the second insertion. -/
def line (s : Nat) (d : Axis) (a b : R) : Bs R s :=
  ⟨b, fun e i => if e = d ∧ i.val = 0 then a else 0⟩

def branchX (s : Nat) (a b : R) := line s x a b
def branchY (s : Nat) (a b : R) := line s y b a

theorem line_linear (d : Axis) (u v a b c r : R) :
    line s d (u*a + v*c) (u*b + v*r) = combine u v (line s d a b) (line s d c r) := by
  unfold line combine
  congr 1
  funext e i
  grind

theorem branchX_linear (u v a b c r : R) :
    branchX s (u*a + v*c) (u*b + v*r) =
      combine u v (branchX s a b) (branchX s c r) :=
  line_linear x u v a b c r

theorem branchY_linear (u v a b c r : R) :
    branchY s (u*a + v*c) (u*b + v*r) =
      combine u v (branchY s a b) (branchY s c r) :=
  line_linear y u v b a r c

def readout (t : Nat) (p : Bs R s) := (coeff p x s, coeff p y t)

theorem readout_linear (t : Nat) (u v : R) (p q : Bs R s) :
    readout t (combine u v p q) =
      (u*(readout t p).1 + v*(readout t q).1, u*(readout t p).2 + v*(readout t q).2) := by
  simp only [readout, coeff_combine]

theorem coeff_line_mul (d : Axis) (a b : R) (p : Bs R s) {n : Nat} (hn : n < s) :
    coeff (Bmul s (line s d a b) p) d (n+1) =
      b * coeff p d (n+1) + a * coeff p d n := by
  rw [coeff_mul _ _ d hn, conv, conv_const _ _ _ (by simp [coeff, line])]
  simp [coeff, line, show 0 < s by omega]

theorem coeff_other_mul {d e : Axis} (h : e ≠ d) (a b : R) (p : Bs R s)
    {n : Nat} (hn : n ≤ s) :
    coeff (Bmul s (line s d a b) p) e n = b * coeff p e n := by
  rw [coeff_mul _ _ e hn, conv_const _ _ _ (by simp [coeff, line, h])]
  rfl

/-- Leading coefficient and degree bound for every prefix length, even n > s. -/
theorem line_prefix (s n : Nat) (d : Axis) (as bs : List R)
    (ha : as.length = n) (hb : bs.length = n) :
    let p := iterMul s (List.zipWith (line s d) as bs)
    coeff p d n = (if n ≤ s then as.prod else 0) ∧
    ∀ m, n < m → coeff p d m = 0 := by
  induction n generalizing as bs with
  | zero =>
    simp only [List.length_eq_zero_iff] at ha hb
    subst as bs
    refine ⟨by simp [iterMul, coeff, Bone], ?_⟩
    intro m hm
    cases m with
    | zero => omega
    | succ m => simp [iterMul, coeff, Bone]
  | succ n ih =>
    cases as with
    | nil => simp at ha
    | cons a as =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        obtain ⟨top, above⟩ := ih as bs (by simpa using ha) (by simpa using hb)
        simp only [List.zipWith_cons_cons, iterMul_cons, List.prod_cons]
        constructor
        · by_cases h : n+1 ≤ s
          · rw [coeff_line_mul d a b _ h, above _ (by omega), top]
            simp [h, show n ≤ s by omega]
            grind
          · rw [coeff_over _ _ (by omega)]
            simp [h]
        · intro m hm
          by_cases h : s < m
          · exact coeff_over _ _ h
          cases m with
          | zero => omega
          | succ m =>
            rw [coeff_line_mul _ _ _ _ (by omega), above _ (by omega), above _ (by omega)]
            grind

theorem branchX_prefix (s n : Nat) (as bs : List R)
    (ha : as.length = n) (hb : bs.length = n) :
    let p := iterMul s (List.zipWith (branchX s) as bs)
    coeff p x n = (if n ≤ s then as.prod else 0) ∧
    ∀ m, n < m → coeff p x m = 0 :=
  line_prefix s n x as bs ha hb

theorem branchY_prefix (s n : Nat) (as bs : List R)
    (ha : as.length = n) (hb : bs.length = n) :
    let p := iterMul s (List.zipWith (branchY s) as bs)
    coeff p y n = (if n ≤ s then bs.prod else 0) ∧
    ∀ m, n < m → coeff p y m = 0 := by
  rw [List.zipWith_comm]
  exact line_prefix s n y bs as hb ha

/-- On the other axis the entire block just scales the remaining product. -/
theorem other_block {d e : Axis} (h : e ≠ d) (as bs : List R) (hl : as.length = bs.length)
    (p : Bs R s) {n : Nat} (hn : n ≤ s) :
    coeff (Bmul s (iterMul s (List.zipWith (line s d) as bs)) p) e n =
      bs.prod * coeff p e n := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [iterMul, Bone_mul, Semiring.one_mul]
    | cons => simp at hl
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      rw [List.zipWith_cons_cons, iterMul_cons, Bmul_assoc, coeff_other_mul h _ _ _ hn,
        ih bs (by simpa using hl), List.prod_cons, Semiring.mul_assoc]

private theorem prod_split (n : Nat) (l : List R) :
    (l.take n).prod * (l.drop n).prod = l.prod := by
  have aux (u v : List R) : (u ++ v).prod = u.prod * v.prod := by
    induction u with
    | nil => simp [Semiring.one_mul]
    | cons a u ih => simp [ih, Semiring.mul_assoc]
  rw [← aux, List.take_append_drop]

/-- The two coordinate products of the order s+t+1 unit tensor of size two.
The same identity holds when the second block is empty. -/
theorem sharp_local_restriction (s t : Nat) (_ht : 1 ≤ t) (hts : t ≤ s)
    (as bs : List R) (ha : as.length = s+t) (hb : bs.length = s+t) :
    let p := iterMul s (List.zipWith (branchX s) (as.take s) (bs.take s) ++
                       List.zipWith (branchY s) (as.drop s) (bs.drop s))
    coeff p x s = as.prod ∧ coeff p y t = bs.prod := by
  have a₁ : (as.take s).length = s := by rw [List.length_take, ha]; omega
  have b₁ : (bs.take s).length = s := by rw [List.length_take, hb]; omega
  have a₂ : (as.drop s).length = t := by rw [List.length_drop, ha]; omega
  have b₂ : (bs.drop s).length = t := by rw [List.length_drop, hb]; omega
  have hx := (branchX_prefix s s _ _ a₁ b₁).1
  have hy := (branchY_prefix s t _ _ a₂ b₂).1
  simp only [iterMul_append]
  constructor
  · rw [Bmul_comm, List.zipWith_comm (f := branchY s),
        show (fun b a : R => branchY s a b) = line s y from rfl,
        other_block (d := y) (e := x) (by decide) _ _ (b₂.trans a₂.symm) _ (Nat.le_refl s),
        hx, CommSemiring.mul_comm]
    simp [prod_split]
  · rw [show (branchX s : R → R → Bs R s) = line s x from rfl,
        other_block (d := x) (e := y) (by decide) _ _ (a₁.trans b₁.symm) _ hts, hy]
    simp [hts, prod_split]

theorem sharp_local_endpoint (s : Nat) (hs : 1 ≤ s) (as bs : List R)
    (ha : as.length = 2*s) (hb : bs.length = 2*s) :
    readout s (iterMul s (List.zipWith (branchX s) (as.take s) (bs.take s) ++
                          List.zipWith (branchY s) (as.drop s) (bs.drop s))) =
      (as.prod, bs.prod) := by
  obtain ⟨hx,hy⟩ := sharp_local_restriction s s hs (Nat.le_refl s) as bs (by omega) (by omega)
  exact Prod.ext hx hy

/-- Apply one binary insertion per input leg. -/
def applyLegs : List (R → R → Bs R s) → List R → List R → List (Bs R s)
  | f :: fs, a :: as, b :: bs => f a b :: applyLegs fs as bs
  | _, _, _ => []

omit [CommRing R] in
private theorem apply_block (f : R → R → Bs R s) (n : Nat) (fs : List (R → R → Bs R s))
    (as bs : List R) :
    applyLegs (List.replicate n f ++ fs) as bs =
      List.zipWith f (as.take n) (bs.take n) ++ applyLegs fs (as.drop n) (bs.drop n) := by
  induction n generalizing as bs with
  | zero => simp
  | succ n ih =>
    cases as <;> cases bs <;> simp [List.replicate_succ, applyLegs, ih]

/-- Existence of independent linear leg maps restricting the k-input product
to coordinatewise multiplication on two coordinates. -/
def SubrankAtLeastTwo (R : Type) [CommRing R] (s k : Nat) : Prop :=
  ∃ (fs : List (R → R → Bs R s)) (out : Bs R s → R × R),
    fs.length = k ∧
    (∀ f ∈ fs, ∀ u v a b c r, f (u*a + v*c) (u*b + v*r) = combine u v (f a b) (f c r)) ∧
    (∀ u v p q, out (combine u v p q) =
      (u*(out p).1 + v*(out q).1, u*(out p).2 + v*(out q).2)) ∧
    ∀ as bs : List R, as.length = k → bs.length = k →
      out (iterMul s (applyLegs fs as bs)) = (as.prod, bs.prod)

theorem sharp_local_subrank (s t : Nat) (ht : 1 ≤ t) (hts : t ≤ s) :
    SubrankAtLeastTwo R s (s+t) := by
  refine ⟨List.replicate s (branchX s) ++ List.replicate t (branchY s), readout t,
    by simp, ?_, readout_linear t, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hx | hy
    · rw [List.eq_of_mem_replicate hx]
      exact branchX_linear
    · rw [List.eq_of_mem_replicate hy]
      exact branchY_linear
  · intro as bs ha hb
    have a₂ : (as.drop s).length = t := by rw [List.length_drop, ha]; omega
    have b₂ : (bs.drop s).length = t := by rw [List.length_drop, hb]; omega
    rw [apply_block, ← List.append_nil (List.replicate t (branchY s)), apply_block]
    simp only [List.take_of_length_le (Nat.le_of_eq a₂), List.take_of_length_le (Nat.le_of_eq b₂),
      applyLegs, List.append_nil]
    obtain ⟨hx,hy⟩ := sharp_local_restriction s t ht hts as bs ha hb
    exact Prod.ext hx hy

theorem endpoint_subrank (s : Nat) (hs : 1 ≤ s) : SubrankAtLeastTwo R s (2*s) := by
  rw [Nat.two_mul]
  exact sharp_local_subrank s s hs (Nat.le_refl s)

end Algebra

/-! ## Four legs of the truncated line of length three

Reverse the output index. A basis product contributes one precisely when
the four degrees add to two. Deleting letter 2 leaves six binary words.
-/

abbrev Word := Fin 4 → Fin 3
abbrev Weights := Fin 4 → Fin 3 → Rat

def word (a b c d : Fin 3) : Word := fun m =>
  match m.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem word_eta (e : Word) : word (e 0) (e 1) (e 2) (e 3) = e := by
  funext m
  match m with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

def R3Support (e : Word) : Prop := (e 0).val + (e 1).val + (e 2).val + (e 3).val = 2

instance (e : Word) : Decidable (R3Support e) := by unfold R3Support; infer_instance

def R3entry (e : Word) : Nat := if R3Support e then 1 else 0

theorem R3_support_iff (e : Word) :
    R3entry e ≠ 0 ↔ (e 0).val + (e 1).val + (e 2).val + (e 3).val = 2 := by
  simp [R3entry, R3Support]

def edgeCost (w : Weights) (e : Word) : Rat :=
  w 0 (e 0) + w 1 (e 1) + w 2 (e 2) + w 3 (e 3)

def legCost (w : Weights) (m : Fin 4) : Rat := w m 0 + w m 1 + w m 2

def totalCost (w : Weights) : Rat :=
  legCost w 0 + legCost w 1 + legCost w 2 + legCost w 3

def halfCover : Weights := fun _ j => if j = 0 then 1/2 else 0

def zeroCount (e : Word) : Nat :=
  let z (i : Fin 3) : Nat := if i = 0 then 1 else 0
  z (e 0) + z (e 1) + z (e 2) + z (e 3)

theorem R3_two_zeros (e : Word) (he : R3Support e) : 2 ≤ zeroCount e := by
  unfold R3Support at he
  simp only [zeroCount]
  split <;> split <;> split <;> split <;> omega

theorem R3_cover_le_two :
    (∀ m j, 0 ≤ halfCover m j) ∧ totalCost halfCover = 2 ∧
    ∀ e, R3Support e → 1 ≤ edgeCost halfCover e := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro e he
  have aux : ∀ a b c d, 2 ≤ zeroCount (word a b c d) →
      1 ≤ edgeCost halfCover (word a b c d) := by decide +kernel
  simpa only [word_eta] using aux (e 0) (e 1) (e 2) (e 3) (by
    rw [word_eta]
    exact R3_two_zeros e he)

def binarySix : List Word :=
  [word 1 1 0 0, word 1 0 1 0, word 1 0 0 1,
   word 0 1 1 0, word 0 1 0 1, word 0 0 1 1]

local instance : DecidableEq Word := fun e f =>
  decidable_of_iff (∀ i, e i = f i) ⟨funext, fun h i => congrFun h i⟩

theorem binarySix_distinct : binarySix.length = 6 ∧ binarySix.Nodup := by decide

theorem binarySix_support (e : Word) (he : e ∈ binarySix) : R3Support e := by
  simp only [binarySix, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h|h|h|h|h|h <;> subst e <;> decide

/-- Equal total degrees force agreement at the one omitted coordinate. -/
theorem R3_no_single_change (e f : Word) (he : R3Support e) (hf : R3Support f)
    (m : Fin 4) (h : ∀ i, i ≠ m → e i = f i) : e m = f m := by
  unfold R3Support at he hf
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl|rfl|rfl|rfl <;> grind

theorem binarySix_diagonal (e f : Word) (he : e ∈ binarySix) (hf : f ∈ binarySix)
    (m : Fin 4) (h : ∀ i, i ≠ m → e i = f i) : e m = f m :=
  R3_no_single_change e f (binarySix_support e he) (binarySix_support f hf) m h

def uniformMass (e : Word) : Rat := if e ∈ binarySix then 1/6 else 0

theorem uniformMass_on (e : Word) (he : e ∈ binarySix) : uniformMass e = 1/6 := by
  simp [uniformMass, he]

theorem uniformMass_off (e : Word) (he : e ∉ binarySix) : uniformMass e = 0 := by
  simp [uniformMass, he]

def marginal (m : Fin 4) (j : Fin 3) : Rat :=
  (binarySix.map fun e => if e m = j then uniformMass e else 0).sum

theorem R3_probability :
    (∀ e ∈ binarySix, 0 < uniformMass e) ∧ (binarySix.map uniformMass).sum = 1 := by
  refine ⟨?_, by decide +kernel⟩
  intro e he
  rw [uniformMass_on e he]
  decide +kernel

theorem R3_marginals :
    ∀ m j, marginal m j = (if j = 2 then 0 else 1/2) ∧ marginal m j ≤ 1/2 := by
  decide +kernel

theorem binarySix_iff (e : Word) :
    e ∈ binarySix ↔ R3Support e ∧ ∀ m, (e m).val ≤ 1 := by
  have aux : ∀ a b c d, word a b c d ∈ binarySix ↔
      R3Support (word a b c d) ∧ ∀ m, (word a b c d m).val ≤ 1 := by decide
  simpa only [word_eta] using aux (e 0) (e 1) (e 2) (e 3)

/-- Inner product of two rows of the binary unfolding, counting common columns. -/
def gramEntry (m : Fin 4) (i j : Fin 3) : Nat :=
  (binarySix.map fun e => (binarySix.filter fun f =>
    decide (e m = i ∧ f m = j ∧ ∀ l, l ≠ m → e l = f l)).length).sum

theorem R3_gram : ∀ m i j, gramEntry m i j = if i = j ∧ i ≠ 2 then 3 else 0 := by
  decide +kernel

/-- Sum the six constraints. Each binary atom occurs three times, and
the four omitted weights at letter 2 can only increase the cost. -/
theorem R3_marginal_ge_two (w : Weights) (hn : ∀ m j, 0 ≤ w m j)
    (hc : ∀ e ∈ binarySix, 1 ≤ edgeCost w e) : 2 ≤ totalCost w := by
  have h₁ := hc (word 1 1 0 0) (by decide)
  have h₂ := hc (word 1 0 1 0) (by decide)
  have h₃ := hc (word 1 0 0 1) (by decide)
  have h₄ := hc (word 0 1 1 0) (by decide)
  have h₅ := hc (word 0 1 0 1) (by decide)
  have h₆ := hc (word 0 0 1 1) (by decide)
  have z₀ := hn 0 2
  have z₁ := hn 1 2
  have z₂ := hn 2 2
  have z₃ := hn 3 2
  simp only [edgeCost, word, Fin.val_zero, Fin.val_one] at h₁ h₂ h₃ h₄ h₅ h₆
  unfold totalCost legCost
  grind

/-! ### A lower bound independent of the basis

Restrict both copies of a tensor to letters 0 and 1, then pair them by
the alternating form on each leg. Two pure terms sharing a basis index
pair to zero. The pairing on the given tensor is six, so every expansion
must contain two terms with disjoint indices. This avoids needing an
analytic orbit-closure argument for this particular tensor.
-/
section Pairing
variable {R : Type} [CommRing R]

/-- Half the signed sum over complementary binary strings. -/
private def halfPair (u v : Word → R) : R :=
    u (word 0 0 0 0) * v (word 1 1 1 1)
  - u (word 0 0 0 1) * v (word 1 1 1 0)
  - u (word 0 0 1 0) * v (word 1 1 0 1)
  + u (word 0 0 1 1) * v (word 1 1 0 0)
  - u (word 0 1 0 0) * v (word 1 0 1 1)
  + u (word 0 1 0 1) * v (word 1 0 1 0)
  + u (word 0 1 1 0) * v (word 1 0 0 1)
  - u (word 0 1 1 1) * v (word 1 0 0 0)

def pairing (u v : Word → R) := halfPair u v + halfPair v u

private theorem pairing_comm (u v : Word → R) : pairing u v = pairing v u :=
  Semiring.add_comm _ _

private theorem pairing_add (u v z : Word → R) :
    pairing (fun e => u e + v e) z = pairing u z + pairing v z := by
  unfold pairing halfPair
  grind

private theorem pairing_zero (v : Word → R) : pairing (fun _ => 0) v = 0 := by
  unfold pairing halfPair
  grind

def R3tensor (R : Type) [CommRing R] (e : Word) : R := if R3Support e then 1 else 0

/-- The x-axis is the truncated polynomial line. The output index is
reversed, so letter i reads degree 2-i. -/
theorem R3_product_entry (e : Word) :
    coeff (iterMul 2 [power 2 .x (e 1).val, power 2 .x (e 2).val,
      power 2 .x (e 3).val] : Bs R 2) .x (2 - (e 0).val) = R3tensor R e := by
  have last (p : Bs R 2) : iterMul 2 [p] = p := by
    rw [iterMul_cons]
    exact Bmul_one p
  rw [iterMul_cons, iterMul_cons, last, power_mul_same, power_mul_same]
  unfold R3tensor R3Support
  by_cases h : 0 < (e 1).val + ((e 2).val + (e 3).val)
  · rw [coeff_power _ _ h (by omega)]
    grind
  · rw [show (e 1).val + ((e 2).val + (e 3).val) = 0 by omega, power_zero]
    cases hn : 2 - (e 0).val with
    | zero => simp [coeff, Bone, show (e 0).val + (e 1).val + (e 2).val + (e 3).val = 2 by omega]
    | succ n =>
      simp [coeff, Bone, show (e 0).val + (e 1).val + (e 2).val + (e 3).val ≠ 2 by omega]

theorem R3_pairing : pairing (R3tensor R) (R3tensor R) = (6 : R) := by
  unfold pairing halfPair R3tensor
  simp +decide only [ite_true, ite_false]
  grind

/-- v m j gives the three coordinates of vector j on leg m. -/
abbrev LegVectors (R : Type) := Fin 4 → Fin 3 → Fin 3 → R

def pureTerm (v : LegVectors R) (c : Word → R) (a e : Word) : R :=
  c a * v 0 (a 0) (e 0) * v 1 (a 1) (e 1) * v 2 (a 2) (e 2) * v 3 (a 3) (e 3)

def expansion (v : LegVectors R) (c : Word → R) : List Word → Word → R
  | [] => fun _ => 0
  | a :: as => fun e => pureTerm v c a e + expansion v c as e

private def minor (v : LegVectors R) (a b : Word) (m : Fin 4) : R :=
  v m (a m) 0 * v m (b m) 1 - v m (a m) 1 * v m (b m) 0

private theorem pairing_pure (v : LegVectors R) (c : Word → R) (a b : Word) :
    pairing (pureTerm v c a) (pureTerm v c b) =
      c a * c b * minor v a b 0 * minor v a b 1 * minor v a b 2 * minor v a b 3 := by
  unfold pairing halfPair pureTerm minor
  simp only [word, Fin.val_zero, Fin.val_one]
  grind

private theorem pairing_witness (v : LegVectors R) (c : Word → R) (as : List Word)
    (z : Word → R) (h : pairing (expansion v c as) z ≠ 0) :
    ∃ a ∈ as, pairing (pureTerm v c a) z ≠ 0 := by
  induction as with
  | nil => exact (h (pairing_zero z)).elim
  | cons a as ih =>
    rw [expansion, pairing_add] at h
    by_cases ha : pairing (pureTerm v c a) z = 0
    · obtain ⟨b, hb, hp⟩ := ih (fun ht => h (by rw [ha, ht, Semiring.add_zero]))
      exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- The expansion can use arbitrary leg vectors, even linearly dependent ones. -/
theorem R3_disjoint_terms (h6 : (6 : R) ≠ 0) (v : LegVectors R) (c : Word → R)
    (terms : List Word) (hex : expansion v c terms = R3tensor R) :
    ∃ a ∈ terms, ∃ b ∈ terms, c a ≠ 0 ∧ c b ≠ 0 ∧ ∀ m, a m ≠ b m := by
  have h : pairing (expansion v c terms) (expansion v c terms) ≠ 0 := by
    rw [hex, R3_pairing]
    exact h6
  obtain ⟨a, ha, hp⟩ := pairing_witness v c terms _ h
  rw [pairing_comm] at hp
  obtain ⟨b, hb, hab⟩ := pairing_witness v c terms _ hp
  rw [pairing_pure] at hab
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · intro hz
    simp [hz, Semiring.mul_zero, Semiring.zero_mul] at hab
  · intro hz
    simp [hz, Semiring.zero_mul] at hab
  · intro m hm
    have hz : minor v b a m = 0 := by unfold minor; rw [hm]; grind
    have hi : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hi with rfl|rfl|rfl|rfl <;>
      simp [hz, Semiring.mul_zero, Semiring.zero_mul] at hab

private theorem two_letters_le (w : Weights) (hn : ∀ m j, 0 ≤ w m j)
    (m : Fin 4) (i j : Fin 3) (h : i ≠ j) : w m i + w m j ≤ legCost w m := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have h₀ := hn m 0
  have h₁ := hn m 1
  have h₂ := hn m 2
  unfold legCost
  grind

/-- Every rational support cover in every coordinate expansion costs at least two. -/
theorem R3_all_bases_ge_two (h6 : (6 : R) ≠ 0) (v : LegVectors R) (c : Word → R)
    (terms : List Word) (hex : expansion v c terms = R3tensor R)
    (w : Weights) (hn : ∀ m j, 0 ≤ w m j)
    (hc : ∀ a ∈ terms, c a ≠ 0 → 1 ≤ edgeCost w a) : 2 ≤ totalCost w := by
  obtain ⟨a, ha, b, hb, ca, cb, hd⟩ := R3_disjoint_terms h6 v c terms hex
  have h₀ := two_letters_le w hn 0 _ _ (hd 0)
  have h₁ := two_letters_le w hn 1 _ _ (hd 1)
  have h₂ := two_letters_le w hn 2 _ _ (hd 2)
  have h₃ := two_letters_le w hn 3 _ _ (hd 3)
  have ea := hc a ha ca
  have eb := hc b hb cb
  unfold edgeCost at ea eb
  unfold totalCost
  grind

/-- A basis on each leg, expressed by invertibility of the synthesis maps. -/
def LegBases (v : LegVectors R) : Prop :=
  ∀ m, let synth := fun (a : Fin 3 → R) (i : Fin 3) =>
         a 0 * v m 0 i + a 1 * v m 1 i + a 2 * v m 2 i
       ∃ inv : (Fin 3 → R) → Fin 3 → R,
         (∀ a, inv (synth a) = a) ∧ (∀ a, synth (inv a) = a)

/-- Attainable rational cover costs, allowing independent bases on all legs.
The list represents a sparse coefficient array, with zero outside the list. -/
def R3CoverCost (R : Type) [CommRing R] (q : Rat) : Prop :=
  ∃ (v : LegVectors R) (c : Word → R) (terms : List Word) (w : Weights),
    LegBases v ∧ terms.Nodup ∧ expansion v c terms = R3tensor R ∧
    (∀ m j, 0 ≤ w m j) ∧ (∀ a ∈ terms, c a ≠ 0 → 1 ≤ edgeCost w a) ∧ totalCost w = q

private def standard (R : Type) [CommRing R] : LegVectors R :=
  fun _ j i => if i = j then 1 else 0

private theorem standard_bases : LegBases (standard R) := by
  intro m
  refine ⟨id, ?_, ?_⟩ <;> intro a <;> funext i <;>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals
    rcases hi with rfl|rfl|rfl <;> simp [standard] <;> grind

private theorem standard_term (c : Word → R) (a e : Word) :
    pureTerm (standard R) c a e = if e = a then c a else 0 := by
  have h : e 0 = a 0 → e 1 = a 1 → e 2 = a 2 → e 3 = a 3 → e = a := by
    intro h₀ h₁ h₂ h₃
    exact (word_eta e).symm.trans (by rw [h₀,h₁,h₂,h₃,word_eta])
  unfold pureTerm standard
  grind

private theorem standard_expansion (c : Word → R) (terms : List Word)
    (hn : terms.Nodup) (e : Word) :
    expansion (standard R) c terms e = if e ∈ terms then c e else 0 := by
  induction terms with
  | nil => simp [expansion]
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hn
    simp only [expansion, standard_term, ih hs, List.mem_cons]
    grind

def R3words : List Word :=
  word 2 0 0 0 :: word 0 2 0 0 :: word 0 0 2 0 :: word 0 0 0 2 :: binarySix

theorem R3words_iff (e : Word) : e ∈ R3words ↔ R3Support e := by
  have aux : ∀ a b c d, word a b c d ∈ R3words ↔ R3Support (word a b c d) := by decide
  simpa only [word_eta] using aux (e 0) (e 1) (e 2) (e 3)

/-- The minimum over bases is attained at two. The scalar assumption holds
over every characteristic-zero field. Weights and costs are rational. -/
theorem R3_stable_rank_eq_two (h6 : (6 : R) ≠ 0) :
    R3CoverCost R 2 ∧ ∀ q, R3CoverCost R q → 2 ≤ q := by
  constructor
  · obtain ⟨hn, ht, hc⟩ := R3_cover_le_two
    have hd : R3words.Nodup := by decide
    refine ⟨standard R, fun _ => 1, R3words, halfCover, standard_bases, hd, ?_, hn,
      fun e he _ => hc e ((R3words_iff e).mp he), ht⟩
    funext e
    simp only [standard_expansion _ _ hd, R3words_iff, R3tensor]
  · rintro q ⟨v, c, terms, w, _, _, hex, hn, hc, rfl⟩
    exact R3_all_bases_ge_two h6 v c terms hex w hn hc

end Pairing

/-! ## Covers of the truncated line in every arity -/

/-- The height used for k inputs and one output. -/
def coverHeight (s k : Nat) : Nat := if k+1 > 2*s then 1 else 2

/-- Natural subtraction already takes the positive part. -/
def coverWeight (H j : Nat) : Nat := H - j

theorem coverWeight_eq_max (H j : Nat) : coverWeight H j = max 0 (H-j) := by
  unfold coverWeight
  omega

/-- Before division, the same bound holds at every height. -/
theorem cover_sum (H : Nat) (js : List Nat) :
    js.length * H ≤ (js.map (coverWeight H)).sum + js.sum := by
  induction js with
  | nil => simp
  | cons i js ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    have hi : H ≤ coverWeight H i + i := by unfold coverWeight; omega
    omega

theorem truncated_line_cover (s k : Nat) (_hk : s+1 ≤ k)
    (i : Fin (k+1) → Nat) (hi : (List.ofFn i).sum = s) :
    let H := coverHeight s k
    (k+1) * H - s ≤ (List.ofFn fun m => max 0 (H - i m)).sum := by
  have h := cover_sum (coverHeight s k) (List.ofFn i)
  rw [List.length_ofFn, hi, List.map_ofFn] at h
  simp only [Function.comp_def, coverWeight_eq_max] at h
  exact Nat.sub_le_iff_le_add.mpr h

/-- The support uses labels 0 through s on all k+1 legs. -/
theorem truncated_line_support_cover (s k : Nat) (hk : s+1 ≤ k)
    (i : Fin (k+1) → Fin (s+1)) (hi : (List.ofFn fun m => (i m).val).sum = s) :
    let H := coverHeight s k
    0 < (k+1)*H - s ∧
    (k+1)*H - s ≤ (List.ofFn fun m => coverWeight H (i m).val).sum := by
  constructor
  · unfold coverHeight
    split <;> omega
  · simpa only [coverWeight_eq_max] using truncated_line_cover s k hk (fun m => (i m).val) hi

private theorem weight_tail (n H : Nat) :
    (List.ofFn fun i : Fin n => coverWeight H (i.val + H)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons]
    simp only [coverWeight, Nat.sub_eq_zero_of_le (Nat.le_add_left _ _)] at ih ⊢
    simpa using ih

/-- The unnormalized cost and the positive normalization divisor give
L/(L-s) or 3L/(2L-s), where L = k+1. -/
theorem truncated_line_cost (s k : Nat) (hk : s+1 ≤ k) :
    let H := coverHeight s k
    let L := k+1
    let cost := L * (List.ofFn fun j : Fin (s+1) => coverWeight H j.val).sum
    let divisor := L*H - s
    0 < divisor ∧ (cost, divisor) =
      if L > 2*s then (L, L-s) else (3*L, 2*L-s) := by
  dsimp only [coverHeight]
  split
  · rw [List.ofFn_succ, List.sum_cons]
    simp only [Fin.val_succ, Fin.val_zero]
    rw [weight_tail s 1]
    simp only [coverWeight, Nat.sub_zero, Nat.add_zero, Nat.mul_one]
    exact ⟨by omega, trivial⟩
  · cases s with
    | zero => omega
    | succ s =>
      rw [List.ofFn_succ, List.sum_cons, List.ofFn_succ, List.sum_cons]
      simp only [Fin.val_succ, Fin.val_zero]
      rw [weight_tail s 2]
      unfold coverWeight
      constructor
      · omega
      · congr 1 <;> omega

end ATG.Calculus.HigherSubrank
