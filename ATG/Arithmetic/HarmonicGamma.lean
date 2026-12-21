/-!
Finite arithmetic for the Laguerre denominators and Sondow's carry sum.
The two recurrences use natural numbers throughout. The final section treats
signed coefficients and weights in an abstract ordered ring.
-/
namespace ATG.Arithmetic.HarmonicGamma

/-! ## Pascal rows and Laguerre weights -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

def weight (n k : Nat) := (binom n k)^2 * fact k

def q (n : Nat) := sumRange (n + 1) (weight n)

theorem binom_pascal (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom_pascal, ih (k := k) (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom_pascal, ih, binom_eq_zero (Nat.lt_succ_self n)]

theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : k = n + 1
    · rw [he, Nat.sub_self, binom_self, binom]
    cases k with
    | zero => rw [Nat.sub_zero, binom_self, binom]
    | succ k =>
      rw [show n + 1 - (k + 1) = n - (k + 1) + 1 by omega, binom_pascal,
        binom_pascal, ih k (by omega), ih (k + 1) (by omega),
        show n - (k + 1) + 1 = n - k by omega, Nat.add_comm]

theorem binom_absorb_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [binom_eq_zero (by omega), binom_eq_zero (by omega), Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    rw [binom_pascal, Nat.mul_add, ih]
    cases k with
    | zero => simp [binom, Nat.add_comm]
    | succ k =>
      rw [Nat.add_mul (k + 1) 1, ih k, Nat.one_mul, Nat.add_right_comm, ← Nat.mul_add,
        ← binom_pascal, Nat.add_mul (n + 1) 1, Nat.one_mul]

theorem binom_absorb (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * binom n k = n * binom (n - 1) (k - 1) := by
  cases n <;> cases k <;> first | omega | exact binom_absorb_succ _ _

theorem weight_absorb_succ (n k : Nat) :
    (k + 1) * weight (n + 1) (k + 1) = (n + 1)^2 * weight n k := by
  unfold weight
  rw [fact]
  calc
    _ = ((k + 1) * binom (n + 1) (k + 1))^2 * fact k := by grind
    _ = _ := by rw [binom_absorb_succ, Nat.mul_pow, Nat.mul_assoc]

theorem weight_absorb (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * weight n k = n^2 * weight (n - 1) (k - 1) := by
  cases n <;> cases k <;> first | omega | exact weight_absorb_succ _ _

theorem q_zero : q 0 = 1 := rfl
theorem q_one : q 1 = 2 := rfl
theorem q_two : q 2 = 7 := rfl
theorem q_three : q 3 = 34 := rfl
theorem q_four : q 4 = 209 := rfl

/-- Shifting the nonzero indices down by one evaluates the first moment. -/
theorem weight_moment (j : Nat) :
    sumRange (j + 2) (fun k => k * weight (j + 1) k) = (j + 1)^2 * q j := by
  suffices ∀ l, sumRange (l + 1) (fun k => k * weight (j + 1) k) =
      (j + 1)^2 * sumRange l (weight j) from this (j + 1)
  intro l
  induction l with
  | zero => simp [sumRange]
  | succ l ih =>
    rw [sumRange_succ (l + 1), ih, weight_absorb_succ, sumRange_succ l, Nat.mul_add]

/-- Expand Pascal's square, keeping the first moment on the left.
Absorption evaluates the cross term without introducing a subtraction. -/
private theorem weight_step (n k : Nat) :
    weight (n + 1) (k + 1) + k * weight n k =
      weight n (k + 1) + (2 * n + 1) * weight n k := by
  have h := binom_absorb_succ n k
  rw [binom_pascal] at h
  unfold weight
  rw [binom_pascal, fact]
  grind

private theorem q_partial (n l : Nat) :
    sumRange (l + 1) (weight (n + 1)) + sumRange l (fun k => k * weight n k) =
      sumRange (l + 1) (weight n) + (2 * n + 1) * sumRange l (weight n) := by
  induction l with
  | zero => simp [sumRange, weight, binom, fact]
  | succ l ih =>
    rw [sumRange_succ (l + 1), sumRange_succ l (fun k => k * weight n k),
      sumRange_succ (l + 1) (weight n), Nat.add_add_add_comm, ih, weight_step,
      Nat.add_add_add_comm, ← Nat.mul_add, ← sumRange_succ l]

theorem q_step (j : Nat) :
    q (j + 2) + (j + 1)^2 * q j = 2 * (j + 2) * q (j + 1) := by
  have h := q_partial (j + 1) (j + 2)
  rw [weight_moment, sumRange_succ (j + 2) (weight (j + 1)),
    show weight (j + 1) (j + 2) = 0 by simp [weight, binom_eq_zero (Nat.lt_succ_self _)],
    Nat.add_zero] at h
  change q (j + 2) + _ = q (j + 1) + (2 * (j + 1) + 1) * q (j + 1) at h
  rw [h]
  grind

/-! ## Periodicity and coprimality -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The factorial supplies the factor needed for absorption, even when
the row index is composite. Only the constant term survives modulo n. -/
private theorem q_split (n : Nat) : ∃ a, q n = 1 + n * a := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    suffices ∀ l, ∃ a, sumRange (l + 1) (weight (n + 1)) = 1 + (n + 1) * a from
      this (n + 1)
    intro l
    induction l with
    | zero => exact ⟨0, by simp [sumRange, weight, binom, fact]⟩
    | succ l ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a + binom n l * binom (n + 1) (l + 1) * fact l, ?_⟩
      rw [sumRange_succ, ha, weight, fact]
      have := binom_absorb_succ n l
      grind

theorem q_mod_self (n : Nat) : q n % n = 1 % n := by
  obtain ⟨a, ha⟩ := q_split n
  rw [ha, Nat.add_mul_mod_self_left]

theorem q_coprime_succ (n : Nat) : Nat.gcd (q n) (q (n + 1)) = 1 := by
  induction n with
  | zero => rw [q_zero, Nat.gcd_one_left]
  | succ j ih =>
    have hc : Nat.Coprime (j + 1) (q (j + 1)) := by
      obtain ⟨a, ha⟩ := q_split (j + 1)
      rw [Nat.Coprime, ha, Nat.gcd_add_mul_left_right, Nat.gcd_one_right]
    have h := q_step j
    have hb : (j + 1)^2 * q j ≤ 2 * (j + 2) * q (j + 1) := by omega
    rw [Nat.eq_sub_of_add_eq h, Nat.gcd_mul_right_sub_right hb,
      (hc.pow_left 2).gcd_mul_left_cancel_right, Nat.gcd_comm, ih]

private theorem mul_congr_mod {a b c d p : Nat} (h : a % p = b % p) (g : c % p = d % p) :
    a * c % p = b * d % p := by
  rw [Nat.mul_mod, h, g, ← Nat.mul_mod]

private theorem cancel_mod {a b c d p : Nat} (hp : 0 < p)
    (h : (a + c) % p = (b + d) % p) (g : c % p = d % p) : a % p = b % p := by
  rw [← Nat.add_mod_mod, ← Nat.add_mod_mod b, g] at h
  have e := Nat.add_mod_eq_add_mod_right (p - d % p) h
  rwa [Nat.add_assoc, Nat.add_assoc b, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt d hp)),
    Nat.add_mod_right, Nat.add_mod_right] at e

private theorem q_mod_succ (p : Nat) (hp : 0 < p) : q (p + 1) % p = 2 % p := by
  cases p with
  | zero => omega
  | succ j =>
    have h := congrArg (fun x => x % (j + 1)) (q_step j)
    change (q (j + 2) + (j + 1)^2 * q j) % (j + 1) =
      2 * (j + 2) * q (j + 1) % (j + 1) at h
    rw [Nat.pow_two, Nat.mul_assoc, Nat.add_mul_mod_self_left] at h
    rw [h]
    have e : (j + 2) % (j + 1) = 1 % (j + 1) := Nat.add_mod_left (j + 1) 1
    simpa using mul_congr_mod (mul_congr_mod (a := 2) rfl e) (q_mod_self (j + 1))

/-- Two adjacent residues determine the next one by the additive recurrence. -/
theorem q_period (p : Nat) (hp : 0 < p) (j : Nat) : q (p + j) % p = q j % p := by
  suffices ∀ i, q (p + i) % p = q i % p ∧ q (p + i + 1) % p = q (i + 1) % p from
    (this j).1
  intro i
  induction i with
  | zero => exact ⟨q_mod_self p, q_mod_succ p hp⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have e (k : Nat) : (p + i + k) % p = (i + k) % p := by
      rw [Nat.add_assoc, Nat.add_mod_left]
    have sq : (p + i + 1)^2 % p = (i + 1)^2 % p := by
      rw [Nat.pow_two, Nat.pow_two]
      exact mul_congr_mod (e 1) (e 1)
    apply cancel_mod hp _ (mul_congr_mod sq ih.1)
    change (q (p + i + 2) + _) % p = (q (i + 2) + _) % p
    rw [q_step, q_step]
    exact mul_congr_mod (mul_congr_mod rfl (e 2)) ih.2

theorem q_mod (p : Nat) (hp : 0 < p) (n : Nat) : q n % p = q (n % p) % p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < p
    · rw [Nat.mod_eq_of_lt h]
    have he := q_period p hp (n - p)
    rw [Nat.add_sub_of_le (by omega : p ≤ n)] at he
    rw [he, ih (n - p) (by omega), ← Nat.mod_eq_sub_mod (by omega : n ≥ p)]

theorem q_mod_prime (p : Nat) (hp : IsPrime p) (n : Nat) : q n % p = q (n % p) % p :=
  q_mod p (Nat.lt_of_lt_of_le (by decide) hp.1) n

theorem q_mod_three_ne_zero (n : Nat) : q n % 3 ≠ 0 := by
  rw [q_mod 3 (by decide)]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

theorem q_mod_five_ne_zero (n : Nat) : q n % 5 ≠ 0 := by
  rw [q_mod 5 (by decide)]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

/-! ## Creative telescoping for the carry sum -/

def centralBinom (n : Nat) := binom (2 * n) n

def f (t s : Nat) := (binom (t + s) s)^2

def B (t : Nat) := sumRange (t + 1) (f t)

def G (t s : Nat) := s^2 * (2 * s + 3 * (t + 1)) * f t s

theorem f_succ_right (t s : Nat) :
    (s + 1)^2 * f t (s + 1) = (t + 1 + s)^2 * f t s := by
  unfold f
  rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.add_assoc, binom_absorb_succ,
    show t + s + 1 = t + 1 + s by omega]

theorem f_succ_left (t s : Nat) :
    (t + 1 + s)^2 * f t s = (t + 1)^2 * f (t + 1) s := by
  unfold f
  rw [binom_symm (t + s) s (by omega), binom_symm (t + 1 + s) s (by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel, ← Nat.mul_pow, ← Nat.mul_pow,
    show t + 1 + s = t + s + 1 by omega, binom_absorb_succ]

theorem G_step (t s : Nat) :
    G t (s + 1) + (t + 1)^3 * f t s =
      G t s + 2 * (t + 1)^2 * (2 * t + 3) * f (t + 1) s := by
  unfold G
  rw [Nat.mul_right_comm ((s + 1)^2), f_succ_right,
    Nat.mul_right_comm (2 * (t + 1)^2), Nat.mul_assoc 2 ((t + 1)^2),
    ← f_succ_left]
  grind

/-- Signed form of the same certificate with the common square factored out. -/
theorem G_step_int (t s : Nat) :
    (G t (s + 1) : Int) - G t s =
      ((t : Int) + 1)^2 * (2 * (2 * t + 3) * (f (t + 1) s : Int) -
        ((t : Int) + 1) * f t s) := by
  have h := congrArg Int.ofNat (G_step t s)
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    Int.cast_ofNat_Int] at h
  grind

theorem binom_half_central (a : Nat) (ha : 1 ≤ a) :
    2 * binom (2 * a - 1) a = centralBinom a := by
  cases a with
  | zero => omega
  | succ t =>
    unfold centralBinom
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.add_sub_cancel,
      binom_pascal (2 * t + 1), binom_symm (2 * t + 1) t (by omega),
      show 2 * t + 1 - t = t + 1 by omega, Nat.two_mul]

theorem G_endpoint (t : Nat) :
    4 * G t (t + 1) = 5 * (t + 1)^3 * (centralBinom (t + 1))^2 := by
  unfold G f
  rw [← binom_half_central (t + 1) (by omega),
    show 2 * (t + 1) - 1 = t + (t + 1) by omega]
  grind

theorem f_endpoint (a : Nat) : f a a = (centralBinom a)^2 := by
  rw [f, centralBinom, Nat.two_mul]

/-- The two interior copies of G cancel, leaving only the upper boundary. -/
private theorem G_sum (t l : Nat) :
    G t l + (t + 1)^3 * sumRange l (f t) =
      2 * (t + 1)^2 * (2 * t + 3) * sumRange l (f (t + 1)) := by
  induction l with
  | zero => simp [G, sumRange]
  | succ l ih =>
    rw [sumRange_succ, sumRange_succ, Nat.mul_add, Nat.mul_add, ← ih, ← Nat.add_assoc,
      Nat.add_right_comm, G_step, Nat.add_right_comm]

theorem B_step (t : Nat) :
    8 * (2 * t + 3) * B (t + 1) =
      4 * (t + 1) * B t + (21 * t + 29) * (centralBinom (t + 1))^2 := by
  have h := congrArg (fun x => 4 * x) (G_sum t (t + 1))
  rw [Nat.mul_add, G_endpoint] at h
  have hp : 0 < (t + 1)^2 := Nat.pow_pos (Nat.succ_pos _)
  apply Nat.eq_of_mul_eq_mul_left hp
  unfold B
  rw [sumRange_succ (t + 1), f_endpoint]
  grind

theorem B_zero : B 0 = 1 := rfl
theorem B_one : B 1 = 5 := rfl
theorem B_two : B 2 = 46 := rfl

/-! ## A finite prefix-sum certificate -/

/-- The fragment of ordered-ring arithmetic used below. No division,
completeness, or decidable comparison of weights is required. -/
class OrderedRing (R : Type) extends Zero R, Add R, Sub R, Mul R, LT R, LE R where
  intCast : Int → R
  cast_zero : intCast 0 = 0
  cast_add : ∀ a b, intCast (a + b) = intCast a + intCast b
  cast_pos : ∀ {a}, 0 < a → 0 < intCast a
  zero_add : ∀ a : R, 0 + a = a
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  sub_add_cancel : ∀ a b : R, a - b + b = a
  zero_mul : ∀ a : R, 0 * a = 0
  mul_zero : ∀ a : R, a * 0 = 0
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  le_refl : ∀ a : R, a ≤ a
  le_of_lt : ∀ {a b : R}, a < b → a ≤ b
  sub_pos : ∀ {a b : R}, b < a → 0 < a - b
  mul_pos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a * b
  add_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a + b
  add_pos_of_pos_of_nonneg : ∀ {a b : R}, 0 < a → 0 ≤ b → 0 < a + b

export OrderedRing (intCast)

instance : OrderedRing Int where
  intCast := id
  cast_zero := rfl
  cast_add _ _ := rfl
  cast_pos h := h
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  sub_add_cancel := Int.sub_add_cancel
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  add_mul := Int.add_mul
  mul_add := Int.mul_add
  le_refl := Int.le_refl
  le_of_lt := Int.le_of_lt
  sub_pos := Int.sub_pos_of_lt
  mul_pos := Int.mul_pos
  add_nonneg := Int.add_nonneg
  add_pos_of_pos_of_nonneg := Int.add_pos_of_pos_of_nonneg

instance : OrderedRing Rat where
  intCast := Int.cast
  cast_zero := Rat.intCast_zero
  cast_add := Rat.intCast_add
  cast_pos := Rat.intCast_pos.mpr
  zero_add := Rat.zero_add
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  sub_add_cancel _ _ := Rat.sub_add_cancel
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero
  add_mul := Rat.add_mul
  mul_add := Rat.mul_add
  le_refl _ := Rat.le_refl
  le_of_lt := Rat.le_of_lt
  sub_pos := (Rat.lt_iff_sub_pos _ _).mp
  mul_pos := Rat.mul_pos
  add_nonneg := Rat.add_nonneg
  add_pos_of_pos_of_nonneg := by
    intro a b ha hb
    grind

def sumRangeR {R : Type} [Zero R] [Add R] (n : Nat) (g : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => sumRangeR k g + g k

def prefixSum (h : Nat → Int) (k : Nat) : Int := sumRangeR k h

theorem prefixSum_succ (h : Nat → Int) (k : Nat) :
    prefixSum h (k + 1) = prefixSum h k + h k := rfl

variable {R : Type} [OrderedRing R]

open OrderedRing

private theorem add_swap (a b c : R) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b, ← add_assoc]

/-- Finite Abel summation, retaining the boundary term for any cutoff. -/
theorem prefix_abel (h : Nat → Int) (W : Nat → R) (k : Nat) :
    sumRangeR k (fun i => intCast (h i) * W i) =
      intCast (prefixSum h k) * W k +
        sumRangeR k (fun j => intCast (prefixSum h (j + 1)) * (W j - W (j + 1))) := by
  induction k with
  | zero => simp only [prefixSum, sumRangeR, cast_zero, zero_mul, zero_add]
  | succ k ih =>
    rw [sumRangeR, ih, add_swap, ← add_mul, ← cast_add, ← prefixSum_succ,
      sumRangeR, ← add_assoc, add_swap, ← mul_add, add_comm (W (k + 1)), sub_add_cancel]

private theorem sumRangeR_pos (g : Nat → R) (L : Nat)
    (hn : ∀ j < L, 0 ≤ g j) (hp : ∃ j < L, 0 < g j) : 0 < sumRangeR L g := by
  have nonneg (k : Nat) (hk : k ≤ L) : 0 ≤ sumRangeR k g := by
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact add_nonneg (ih (by omega)) (hn k hk)
  obtain ⟨j, hj, hp⟩ := hp
  suffices ∀ k, j < k → k ≤ L → 0 < sumRangeR k g from this L hj (Nat.le_refl _)
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkj hk
    rw [sumRangeR]
    by_cases e : k = j
    · subst k
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg hp (nonneg j (by omega))
    exact add_pos_of_pos_of_nonneg (ih (by omega) (by omega)) (hn k hk)

/-- A nonzero increment has at least one nonzero adjacent prefix. -/
theorem prefix_exists_pos (h : Nat → Int) (L : Nat) (hne : ∃ i < L, h i ≠ 0)
    (hn : ∀ j < L, 0 ≤ prefixSum h (j + 1)) : ∃ j < L, 0 < prefixSum h (j + 1) := by
  obtain ⟨i, hi, he⟩ := hne
  have hnext := hn i hi
  rw [prefixSum_succ] at hnext
  by_cases hz : prefixSum h i = 0
  · exact ⟨i, hi, by rw [prefixSum_succ]; omega⟩
  cases i with
  | zero => exact False.elim (hz rfl)
  | succ i =>
    have := hn i (by omega)
    exact ⟨i, by omega, by omega⟩

/-- A nonzero integer vector with nonnegative prefixes pairs positively
with strictly decreasing weights ending at zero. -/
theorem prefix_dot_pos (h : Nat → Int) (W : Nat → R) (L : Nat)
    (hne : ∃ i < L, h i ≠ 0) (hn : ∀ j < L, 0 ≤ prefixSum h (j + 1))
    (hd : ∀ j < L, W (j + 1) < W j) (hend : W L = 0) :
    0 < sumRangeR L (fun i => intCast (h i) * W i) := by
  rw [prefix_abel, hend, mul_zero, zero_add]
  apply sumRangeR_pos
  · intro j hj
    have hc := hn j hj
    by_cases hz : prefixSum h (j + 1) = 0
    · rw [hz, cast_zero, zero_mul]
      exact le_refl _
    exact le_of_lt (mul_pos (cast_pos (by omega)) (sub_pos (hd j hj)))
  · obtain ⟨j, hj, hp⟩ := prefix_exists_pos h L hne hn
    exact ⟨j, hj, mul_pos (cast_pos hp) (sub_pos (hd j hj))⟩

/-! ### Two-entry counterexamples -/

/-- Two entries followed by the zero boundary and a zero tail. -/
def intPair (a b : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | _ => 0

private theorem forall_two (P : Nat → Prop) : (∀ j < 2, P j) ↔ P 0 ∧ P 1 := by
  constructor
  · exact fun h => ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro h j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h.1
    · exact h.2

/-- A flat pair of positive weights can annihilate a nonzero vector. -/
theorem counterexample_equal_weights :
    let h := intPair 1 (-1)
    let W := intPair 1 1
    (∃ i < 2, h i ≠ 0) ∧ (∀ j < 2, 0 ≤ prefixSum h (j + 1)) ∧
    W 0 = W 1 ∧ 0 < W 1 ∧ W 2 = 0 ∧
    sumRangeR 2 (fun i => intCast (h i) * W i) = 0 := by
  refine ⟨⟨0, by decide, by decide⟩, ?_⟩
  simp only [forall_two]
  decide

/-- Strictly decreasing weights cannot give strict positivity for the zero vector. -/
theorem counterexample_zero_vector :
    let h := intPair 0 0
    let W := intPair 2 1
    (∀ i < 2, h i = 0) ∧ (∀ j < 2, 0 ≤ prefixSum h (j + 1)) ∧
    (∀ j < 2, W (j + 1) < W j) ∧ W 2 = 0 ∧
    sumRangeR 2 (fun i => intCast (h i) * W i) = 0 := by
  simp only [forall_two]
  decide

/-- Reversing the two positive weights makes the pairing strictly negative. -/
theorem counterexample_increasing_weights :
    let h := intPair 1 (-1)
    let W := intPair 1 2
    let dot := sumRangeR 2 (fun i => intCast (h i) * W i)
    (∃ i < 2, h i ≠ 0) ∧ (∀ j < 2, 0 ≤ prefixSum h (j + 1)) ∧
    0 < W 0 ∧ W 0 < W 1 ∧ W 2 = 0 ∧ dot = -1 ∧ dot < 0 := by
  refine ⟨⟨0, by decide, by decide⟩, ?_⟩
  simp only [forall_two]
  decide

end ATG.Arithmetic.HarmonicGamma
