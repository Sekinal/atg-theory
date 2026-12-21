/-! Mixed Littlewood at cutoff 65 and the dyadic Fibonacci lifting law.
The cycle certificates compute the exact minimum along each orbit.
All distances are scaled by the denominator of the starting point. -/
namespace ATG.Dynamics.MixedLittlewood

/-- The distance from n to the nearest multiple of q. -/
def distMod (n q : Nat) : Nat :=
  let r := n % q
  min r (q - r)

/-- Reduce a shift modulo a return time before doing the finite check. -/
private theorem reduce_shift (p t q k : Nat) (h : p^t % q = 1) :
    p^k % q = p^(k % t) % q := by
  have hpow (n : Nat) : (p^t)^n % q = 1 % q := by
    rw [Nat.pow_mod, h, Nat.one_pow]
  calc
    p^k % q = p^(k % t + t * (k / t)) % q := by rw [Nat.mod_add_div]
    _ = p^(k % t) % q := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, hpow, Nat.mul_mod_mod,
        Nat.mul_one, Nat.mod_mod]

private theorem reduce_distance (p t q a k m : Nat) (h : p^t % q = 1) :
    distMod (m * p^k * a) q = distMod (m * p^(k % t) * a) q := by
  have e : (m * p^k * a) % q = (m * p^(k % t) * a) % q := by
    rw [Nat.mul_mod, Nat.mul_mod m, reduce_shift p t q k h,
      ← Nat.mul_mod m, ← Nat.mul_mod]
  simp only [distMod, e]

/-- The binary seed is reduced, and the first return occurs at 36. -/
theorem binary_cycle :
    262145 = 2^18 + 1 ∧ Nat.gcd 27943 262145 = 1 ∧
    2^18 % 262145 = 262144 ∧ 2^36 % 262145 = 1 ∧
    (2^36 * 27943) % 262145 = 27943 ∧
    ∀ k : Fin 36, k.val ≠ 0 → (2^k.val * 27943) % 262145 ≠ 27943 := by
  decide +kernel

/-- In base three the orbit denominator is four times the score denominator. -/
theorem ternary_cycle :
    4 * 32285041 = 129140164 ∧ 129140164 = 3^17 + 1 ∧
    Nat.gcd 16601911 129140164 = 1 ∧ 3^17 % 129140164 = 129140163 ∧
    3^34 % 129140164 = 1 ∧ (3^34 * 16601911) % 129140164 = 16601911 ∧
    ∀ k : Fin 34, k.val ≠ 0 → (3^k.val * 16601911) % 129140164 ≠ 16601911 := by
  decide +kernel

/-- All 36 shifts and 33 odd moves, extended periodically to every shift. -/
theorem binary_bound (k m : Nat) (hm : m ≤ 65) (odd : m % 2 = 1) :
    27943 ≤ m * distMod (m * 2^k * 27943) 262145 := by
  have grid : ∀ i : Fin 36, ∀ j : Fin 66, j.val % 2 = 1 →
      27943 ≤ j.val * distMod (j.val * 2^i.val * 27943) 262145 := by
    decide +kernel
  rw [reduce_distance 2 36 _ _ _ _ (by decide)]
  exact grid ⟨_, Nat.mod_lt k (by decide)⟩ ⟨m, Nat.lt_succ_of_le hm⟩ odd

/-- All 34 shifts and 44 moves prime to three, with the score scaled by four. -/
theorem ternary_bound (k m : Nat) (hm : m ≤ 65) (unit : m % 3 ≠ 0) :
    4 * 3738977 ≤ m * distMod (m * 3^k * 16601911) 129140164 := by
  have grid : ∀ i : Fin 34, ∀ j : Fin 66, j.val % 3 ≠ 0 →
      4 * 3738977 ≤ j.val * distMod (j.val * 3^i.val * 16601911) 129140164 := by
    decide +kernel
  rw [reduce_distance 3 34 _ _ _ _ (by decide)]
  exact grid ⟨_, Nat.mod_lt k (by decide)⟩ ⟨m, Nat.lt_succ_of_le hm⟩ unit

/-- Equality witnesses (shift, move) are (0, 1) and (3, 2), respectively. -/
theorem scores_attained :
    1 * distMod (1 * 2^0 * 27943) 262145 = 27943 ∧
    2 * distMod (2 * 3^3 * 16601911) 129140164 = 4 * 3738977 := by
  decide

/-! Fibonacci matrix powers over the integers. -/

structure Mat where
  xx : Int
  xy : Int
  yx : Int
  yy : Int

def Mat.mul (x y : Mat) : Mat :=
  ⟨x.xx*y.xx + x.xy*y.yx, x.xx*y.xy + x.xy*y.yy,
   x.yx*y.xx + x.yy*y.yx, x.yx*y.xy + x.yy*y.yy⟩

def A : Mat := ⟨1, 1, 1, 0⟩

/-- The four entries of a I + b A. -/
def linear (a b : Int) : Mat := ⟨a + b, b, b, a⟩

theorem square (a b : Int) :
    (linear a b).mul (linear a b) = linear (a^2 + b^2) (b * (2*a + b)) := by
  simp only [Mat.mul, linear, Mat.mk.injEq]
  grind

/-- Exact finite valuation, so no convention for the valuation of zero is needed. -/
def ExactTwo (k : Nat) (b : Int) : Prop :=
  (2 : Int)^k ∣ b ∧ ¬ (2 : Int)^(k+1) ∣ b

private theorem exact_iff (k : Nat) (b : Int) :
    ExactTwo k b ↔ ∃ u : Int, b = 2^k * u ∧ u % 2 = 1 := by
  have nz : (2 : Int)^k ≠ 0 := Int.pow_ne_zero (by decide)
  constructor
  · rintro ⟨⟨u, rfl⟩, h⟩
    rw [Int.pow_succ, Int.mul_dvd_mul_iff_left nz, Int.dvd_iff_emod_eq_zero] at h
    exact ⟨u, rfl, by omega⟩
  · rintro ⟨u, rfl, hu⟩
    refine ⟨⟨u, rfl⟩, ?_⟩
    rw [Int.pow_succ, Int.mul_dvd_mul_iff_left nz, Int.dvd_iff_emod_eq_zero, hu]
    decide

/-- The new scalar is odd. The other coefficient gains precisely one factor
of two since (2a + b)/2 is odd. -/
theorem lift (a b : Int) (ha : a % 2 = 1) (hb : 4 ∣ b) :
    (a^2 + b^2) % 2 = 1 ∧
    ∀ k, ExactTwo k b → ExactTwo (k+1) (b * (2*a + b)) := by
  constructor
  · rw [Int.pow_succ a, Int.pow_succ b, Int.pow_one, Int.pow_one,
      Int.add_emod, Int.mul_emod, Int.mul_emod b, ha, show b % 2 = 0 by omega]
    decide
  · intro k hk
    obtain ⟨u, hu, odd⟩ := (exact_iff k b).mp hk
    have hv : ∃ v : Int, 2*a + b = 2*v ∧ v % 2 = 1 := ⟨a + b/2, by omega, by omega⟩
    obtain ⟨v, hv, odd'⟩ := hv
    apply (exact_iff _ _).mpr
    refine ⟨u*v, ?_, ?_⟩
    · rw [hv, hu, Int.pow_succ]
      grind
    · rw [Int.mul_emod, odd, odd']
      decide

/-- Powers of A starting at the identity. -/
def power : Nat → Mat
  | 0 => linear 1 0
  | n+1 => A.mul (power n)

private theorem power_add (m n : Nat) : power (m+n) = (power m).mul (power n) := by
  induction m with
  | zero => simp [power, linear, Mat.mul]
  | succ m ih =>
    rw [Nat.succ_add, power, ih, power]
    simp only [A, Mat.mul, Mat.mk.injEq]
    grind

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

/-- The first column of A^n is the consecutive Fibonacci pair. -/
theorem first_column (n : Nat) :
    (power n).xx = fib (n+1) ∧ (power n).yx = fib n := by
  induction n with
  | zero => decide
  | succ n ih => simp [power, Mat.mul, A, ih.1, ih.2, fib]

private theorem lifted_power (k : Nat) (hk : 3 ≤ k) :
    ∃ a b : Int, power (3 * 2^(k-2)) = linear a b ∧
      a % 2 = 1 ∧ 4 ∣ b ∧ ExactTwo k b := by
  induction hk with
  | refl => exact ⟨5, 8, rfl, by decide, by decide, by unfold ExactTwo; decide⟩
  | @step k hk ih =>
    obtain ⟨a, b, h, ha, hb, val⟩ := ih
    obtain ⟨odd, next⟩ := lift a b ha hb
    refine ⟨a^2 + b^2, b * (2*a + b), ?_, odd, Int.dvd_mul_of_dvd_left hb, next k val⟩
    change 3 ≤ k at hk
    rw [show k.succ - 2 = (k-2)+1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
      Nat.mul_two, power_add, h, square]

/-- Starting with A^6 = 5 I + 8 A, each doubling of the index lifts the
exact dyadic valuation of the Fibonacci number by one. -/
theorem fibonacci_valuation (k : Nat) (hk : 3 ≤ k) :
    (2 : Int)^k ∣ fib (3 * 2^(k-2)) ∧ ¬ (2 : Int)^(k+1) ∣ fib (3 * 2^(k-2)) := by
  obtain ⟨a, b, h, _, _, val⟩ := lifted_power k hk
  rw [← (first_column _).2, h]
  exact val

end ATG.Dynamics.MixedLittlewood
