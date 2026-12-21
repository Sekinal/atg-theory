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

namespace ATG.Dynamics.MixedLittlewood

/-! ## Reflection on a finite cycle -/

/-- Commutation is expressed on the graph of the reflection, so no successor
function needs to be specified outside the orbit. -/
theorem reflection_antipodal {X : Type _} {t : Nat} (ht : 1 < t)
    (r : Fin t → X) (inj : Function.Injective r) (inv : X → X)
    (invol : ∀ x, inv (inv x) = x)
    (closed : ∀ i, ∃ j, inv (r i) = r j)
    (step : ∀ i j, inv (r i) = r j →
      inv (r ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩) =
        r ⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩)
    (moved : inv (r ⟨0, by omega⟩) ≠ r ⟨0, by omega⟩) :
    2 ∣ t ∧ ∀ k : Fin t, inv (r k) =
      r ⟨(k.val + t / 2) % t, Nat.mod_lt _ (by omega)⟩ := by
  let phase (n : Nat) : Fin t := ⟨n % t, Nat.mod_lt _ (by omega)⟩
  have rep (i : Fin t) : phase i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  let z : Fin t := ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := closed z
  have translate (n : Nat) : inv (r (phase n)) = r (phase (n + j.val)) := by
    induction n with
    | zero => rw [Nat.zero_add, rep, show phase 0 = z from rep z, hj]
    | succ n ih =>
      have h := step _ _ ih
      simp only [phase, Nat.mod_add_mod] at h ⊢
      rw [show n.succ + j.val = n + j.val + 1 by omega]
      exact h
  have twice : (j.val + j.val) % t = 0 := by
    have h := translate j.val
    rw [rep, ← hj, invol] at h
    exact congrArg Fin.val (inj h.symm)
  have pos : j.val ≠ 0 := fun e => moved (hj.trans (congrArg r (Fin.ext e)))
  have ge := Nat.le_of_dvd (by omega : 0 < j.val + j.val) (Nat.dvd_of_mod_eq_zero twice)
  rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)] at twice
  refine ⟨⟨j.val, by omega⟩, fun k => ?_⟩
  have h := translate k.val
  rw [rep, show j.val = t / 2 by omega] at h
  exact h

/-- A collision before the first return would propagate to an earlier return. -/
private theorem first_return_injective {t : Nat} (f : Nat → Nat)
    (propagate : ∀ i j n, f i = f j → f (i+n) = f (j+n))
    (back : f t = f 0) (first : ∀ k, 0 < k → k < t → f k ≠ f 0) :
    Function.Injective (fun i : Fin t => f i.val) := by
  have sep (i j : Fin t) (lt : i.val < j.val) (e : f i.val = f j.val) : False := by
    have h := propagate _ _ (t - j.val) e
    rw [Nat.add_sub_of_le (Nat.le_of_lt j.isLt), back] at h
    exact first _ (by omega) (by omega) h
  intro i j e
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => sep j i h e.symm)
    (Nat.le_of_not_gt fun h => sep i j h e)

private theorem orbit_add (a p q i n : Nat) :
    (a * p^(i+n)) % q = ((a * p^i) % q * p^n) % q := by
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mod_mul_mod]

/-- A reduced seed on a reflection-closed orbit forces a half-period power
of minus one. The period is specified by its first positive return. -/
theorem reflection_divisibility {p a q t : Nat} (hq : 2 < q) (ht : 1 < t)
    (unit : Nat.gcd a q = 1) (back : (a * p^t) % q = a % q)
    (first : ∀ k, 0 < k → k < t → (a * p^k) % q ≠ a % q)
    (closed : ∀ i : Fin t, ∃ j : Fin t, q - (a * p^i.val) % q = (a * p^j.val) % q)
    (moved : q - a % q ≠ a % q) :
    2 ∣ t ∧ q ∣ p^(t / 2) + 1 := by
  let f (n : Nat) := (a * p^n) % q
  let r (i : Fin t) := f i.val
  let inv (b : Nat) := if b ≤ q then q - b else b
  have bound (i) : r i < q := Nat.mod_lt _ (by omega)
  have pos (i) : 0 < r i := by
    obtain ⟨j, hj⟩ := closed i
    change q - r i = r j at hj
    have := bound j
    omega
  have refl_eq (i) : inv (r i) = q - r i := ite_eq_left (Nat.le_of_lt (bound i))
  have origin : f 0 = a % q := by simp [f]
  have inj : Function.Injective r := by
    apply first_return_injective f
    · intro i j n e
      unfold f at *
      rw [orbit_add, orbit_add a p q j, e]
    · rw [origin]; exact back
    · rw [origin]; exact first
  let next (i : Fin t) : Fin t := ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have advance (i) : r (next i) = (r i * p) % q := by
    have h : f (i.val + 1) = (r i * p) % q := by
      unfold f
      rw [orbit_add, Nat.pow_one]
    change f ((i.val + 1) % t) = _
    by_cases lt : i.val + 1 < t
    · rw [Nat.mod_eq_of_lt lt, h]
    · rw [← h, show i.val + 1 = t by omega, Nat.mod_self, origin]
      exact back.symm
  have commute (i j) (e : inv (r i) = r j) : inv (r (next i)) = r (next j) := by
    rw [refl_eq] at e ⊢
    symm
    rw [advance j, Nat.mod_eq_sub_iff (pos _) (Nat.le_of_lt (bound _)), advance]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod, ← Nat.add_mul,
      show r j + r i = q by have := bound i; omega, Nat.mul_mod_right]
  let z : Fin t := ⟨0, by omega⟩
  have hz : r z = a % q := origin
  have hinv (x) : inv (inv x) = x := by
    unfold inv
    split
    · split <;> omega
    · rfl
  have range_inv (i) : ∃ j, inv (r i) = r j := by rw [refl_eq]; exact closed i
  have hz' : inv (r z) ≠ r z := by rw [refl_eq, hz]; exact moved
  obtain ⟨even, h⟩ := reflection_antipodal ht r inj inv hinv range_inv commute hz'
  have half := h z
  rw [refl_eq, hz, show z.val = 0 from rfl, Nat.zero_add] at half
  change q - a % q = (a * p^(t / 2 % t)) % q at half
  rw [Nat.mod_eq_of_lt (by omega : t / 2 < t)] at half
  refine ⟨even, (show Nat.Coprime a q from unit).symm.dvd_of_dvd_mul_left ?_⟩
  rw [Nat.mul_add, Nat.mul_one, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← half,
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (by omega))), Nat.mod_self]

/-! ## Exact running scores on the two named orbits -/

/-- A minimum over the entire orbit, including an admissible attaining move. -/
def RunningMinimum (p a q B score : Nat) : Prop :=
  (∀ k m : Nat, m ≤ B → m % p ≠ 0 → score ≤ m * distMod (m * p^k * a) q) ∧
  ∃ k m : Nat, m ≤ B ∧ m % p ≠ 0 ∧ m * distMod (m * p^k * a) q = score

/-- Enumerate only odd moves, first 1 through 195, then 197 through 439. -/
theorem binary_survival (k m : Nat) (hm : m ≤ 196) (odd : m % 2 = 1) :
    27943 ≤ m * distMod (m * 2^k * 27943) 262145 := by
  have grid : ∀ i : Fin 36, ∀ j : Fin 98,
      let n := 2 * j.val + 1
      27943 ≤ n * distMod (n * 2^i.val * 27943) 262145 := by
    decide +kernel
  rw [reduce_distance 2 36 _ _ _ _ (by decide)]
  have h := grid ⟨_, Nat.mod_lt k (by decide)⟩ ⟨m / 2, by omega⟩
  dsimp only at h
  rwa [show 2 * (m / 2) + 1 = m by omega] at h

theorem binary_first_loss :
    (2^17 * 27943) % 262145 = 117101 ∧
    (197 : Int) * 117101 - 88 * 262145 = 137 ∧
    197 * distMod (197 * 2^17 * 27943) 262145 = 26989 ∧ 26989 < 27943 := by
  decide +kernel

theorem binary_plateau (k m : Nat) (hm : m ≤ 440) (odd : m % 2 = 1) :
    26989 ≤ m * distMod (m * 2^k * 27943) 262145 := by
  by_cases early : m ≤ 196
  · exact Nat.le_trans (by decide : 26989 ≤ 27943) (binary_survival k m early odd)
  have grid : ∀ i : Fin 36, ∀ j : Fin 122,
      let n := 2 * j.val + 197
      26989 ≤ n * distMod (n * 2^i.val * 27943) 262145 := by
    decide +kernel
  rw [reduce_distance 2 36 _ _ _ _ (by decide)]
  have h := grid ⟨_, Nat.mod_lt k (by decide)⟩ ⟨(m - 197) / 2, by omega⟩
  dsimp only at h
  rwa [show 2 * ((m - 197) / 2) + 197 = m by omega] at h

theorem binary_drop :
    (2^7 * 27943) % 262145 = 168819 ∧
    (441 : Int) * 168819 - 284 * 262145 = -1 ∧
    441 * distMod (441 * 2^7 * 27943) 262145 = 441 := by
  decide +kernel

theorem binary_phase_unit (k : Nat) : Nat.gcd (2^k * 27943) 262145 = 1 :=
  ((show Nat.Coprime 2 262145 by decide).pow_left k).mul_left binary_cycle.2.1

private theorem unit_distance {q b m : Nat} (unit : Nat.Coprime b q)
    (pos : 0 < m) (lt : m < q) : 1 ≤ distMod (m * b) q := by
  have nz := Nat.emod_pos_of_not_dvd (show ¬ q ∣ m * b from
    fun h => Nat.not_le_of_lt lt (Nat.le_of_dvd pos (unit.symm.dvd_of_dvd_mul_right h)))
  have := Nat.mod_lt (m * b) (by omega : 0 < q)
  exact Nat.le_min.mpr ⟨nz, by omega⟩

theorem binary_universal_bound (k m : Nat) (hm : m < 262145) (odd : m % 2 = 1) :
    441 ≤ m * distMod (m * 2^k * 27943) 262145 := by
  by_cases early : m ≤ 440
  · exact Nat.le_trans (by decide : 441 ≤ 26989) (binary_plateau k m early odd)
  rw [Nat.mul_assoc m]
  exact Nat.le_trans (by omega : 441 ≤ m)
    (Nat.le_mul_of_pos_right m (unit_distance (binary_phase_unit k) (by omega) hm))

theorem binary_zero (k : Nat) :
    262145 * distMod (262145 * 2^k * 27943) 262145 = 0 := by
  simp [distMod, Nat.mul_assoc]

/-- The four exact binary plateaus, including extinction at the denominator. -/
theorem binary_running_minimum (B : Nat) (hB : 1 ≤ B) :
    RunningMinimum 2 27943 262145 B
      (if B < 197 then 27943 else if B < 441 then 26989 else if B < 262145 then 441 else 0) := by
  split
  · exact ⟨fun k m hm odd => binary_survival k m (by omega) (by omega),
      0, 1, hB, by decide, scores_attained.1⟩
  split
  · exact ⟨fun k m hm odd => binary_plateau k m (by omega) (by omega),
      17, 197, by omega, by decide, binary_first_loss.2.2.1⟩
  split
  · exact ⟨fun k m hm odd => binary_universal_bound k m (by omega) (by omega),
      7, 441, by omega, by decide, binary_drop.2.2⟩
  · exact ⟨fun _ _ _ _ => Nat.zero_le _, 0, 262145, by omega, by decide, binary_zero 0⟩

theorem ternary_survival (k m : Nat) (hm : m ≤ 69) (unit : m % 3 ≠ 0) :
    4 * 3738977 ≤ m * distMod (m * 3^k * 16601911) 129140164 := by
  by_cases early : m ≤ 65
  · exact ternary_bound k m early unit
  have grid : ∀ i : Fin 34, ∀ j : Fin 2,
      let n := 67 + j.val
      4 * 3738977 ≤ n * distMod (n * 3^i.val * 16601911) 129140164 := by
    decide +kernel
  rw [reduce_distance 3 34 _ _ _ _ (by decide)]
  have h := grid ⟨_, Nat.mod_lt k (by decide)⟩ ⟨m - 67, by omega⟩
  dsimp only at h
  rwa [show 67 + (m - 67) = m by omega] at h

theorem ternary_first_loss :
    (70 : Int) * 16601911 - 9 * 129140164 = -127706 ∧
    70 * distMod (70 * 3^0 * 16601911) 129140164 = 8939420 ∧
    8939420 < 4 * 3738977 := by
  decide +kernel

/-- At cutoff one only the seed is needed. Move two wins at phase three
until the first loss of the cutoff-65 score at move seventy. -/
theorem ternary_running_minimum (B : Nat) (hB : 1 ≤ B) (top : B ≤ 70) :
    RunningMinimum 3 16601911 129140164 B
      (if B = 1 then 16601911 else if B < 70 then 4 * 3738977 else 8939420) := by
  split
  · refine ⟨?_, 0, 1, hB, by decide, by decide⟩
    intro k m hm unit
    have grid : ∀ i : Fin 34,
        16601911 ≤ 1 * distMod (1 * 3^i.val * 16601911) 129140164 := by decide +kernel
    rw [show m = 1 by omega, reduce_distance 3 34 _ _ _ _ (by decide)]
    exact grid ⟨_, Nat.mod_lt k (by decide)⟩
  split
  · exact ⟨fun k m hm unit => ternary_survival k m (by omega) unit,
      3, 2, by omega, by decide, scores_attained.2⟩
  refine ⟨?_, 0, 70, by omega, by decide, ternary_first_loss.2.1⟩
  intro k m hm unit
  by_cases early : m ≤ 69
  · exact Nat.le_trans (Nat.le_of_lt ternary_first_loss.2.2) (ternary_survival k m early unit)
  have grid : ∀ i : Fin 34,
      8939420 ≤ 70 * distMod (70 * 3^i.val * 16601911) 129140164 := by decide +kernel
  rw [show m = 70 by omega, reduce_distance 3 34 _ _ _ _ (by decide)]
  exact grid ⟨_, Nat.mod_lt k (by decide)⟩

/-! ## The antipodal grid above 2^r + 1

At each cubing the whole modulus gains a factor of three. Tracking the
exact power of three at the same time will rule out shorter periods. -/

/-- Writing x = 3b + 2 gives (x² - x + 1)/3 = 3(b² + b) + 1. -/
private theorem cube_factor (x : Nat) (hx : 3 ∣ x + 1) :
    ∃ c : Nat, x^3 + 1 = (x + 1) * 3 * c ∧ Nat.Coprime 3 c := by
  let b := x / 3
  have e : x = 3 * b + 2 := by unfold b; omega
  refine ⟨1 + 3 * (b^2 + b), ?_, ?_⟩
  · rw [e]
    grind
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.add_mul_mod_self_left]
    decide

private theorem grid_valuation {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (j : Nat) :
    let x := (2^r)^(3^j)
    3^j * (2^r + 1) ∣ x + 1 ∧ 3^(j+1) ∣ x + 1 ∧ ¬ 3^(j+2) ∣ x + 1 := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.dvd_refl, true_and]
    have h := reduce_shift 2 6 9 r (by decide)
    rcases hr with h1 | h5
    · rw [h1] at h
      omega
    · rw [h5] at h
      omega
  | succ j ih =>
    obtain ⟨whole, lo, hi⟩ := ih
    obtain ⟨c, factor, unit⟩ := cube_factor _
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ j+1)) lo)
    dsimp only
    rw [Nat.pow_succ 3 j, Nat.pow_mul, factor]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_right_comm]
      exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_right whole 3) c
    · rw [Nat.pow_succ]
      exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_right lo 3) c
    · intro h
      have h' := (unit.pow_left (j.succ + 2)).dvd_of_dvd_mul_right h
      rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_right (by decide)] at h'
      exact hi h'

/-- The exact 3-adic valuation of the lifted plus power is j + 1. -/
theorem three_adic_lift {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (j : Nat) :
    3^(j+1) ∣ (2^r)^(3^j) + 1 ∧ ¬ 3^(j+2) ∣ (2^r)^(3^j) + 1 :=
  (grid_valuation hr j).2

private theorem return_iff {x q : Nat} (hx : 0 < x) (hq : 1 < q) :
    x % q = 1 ↔ q ∣ x - 1 := by
  constructor
  · intro h
    exact h ▸ (Nat.dvd_sub_mod (n := q) x)
  · intro h
    calc
      x % q = (x - 1 + 1) % q := by rw [Nat.sub_add_cancel hx]
      _ = 1 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hq]

private theorem square_sub_one (x : Nat) :
    x^2 - 1 = (x + 1) * (x - 1) := by
  rw [Nat.mul_sub_one, Nat.add_mul, Nat.one_mul, Nat.pow_two]
  omega

private theorem grid_size (r j : Nat) : 1 < 3^j * (2^r + 1) := by
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le (by omega : 1 < 2^r + 1)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

private theorem grid_period {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (j : Nat) :
    2^(2*r*3^j) % (3^j * (2^r + 1)) = 1 := by
  rw [show 2*r*3^j = r*3^j*2 by grind, Nat.pow_mul, Nat.pow_mul,
    return_iff (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos (by decide)))) (grid_size r j),
    square_sub_one]
  exact Nat.dvd_mul_right_of_dvd (grid_valuation hr j).1 _

/-- The preceding period fails upstairs. The minus factor of the square
is a unit at three, so a return would contradict the exact valuation. -/
private theorem grid_nonreturn {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (j : Nat) :
    2^(2*r*3^j) % (3^(j+1) * (2^r + 1)) ≠ 1 := by
  let x := (2^r)^(3^j)
  have xp : 0 < x := Nat.pow_pos (Nat.pow_pos (by decide))
  have base : 3 ∣ 2^r + 1 := by simpa using (three_adic_lift hr 0).1
  have divides : 3^(j+2) ∣ 3^(j+1) * (2^r + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ base
  have h3 : 3 ∣ x + 1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ j+1)) (three_adic_lift hr j).1
  have unit : Nat.Coprime 3 (x - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show (x - 1) % 3 = 1 by omega]
    decide
  intro h
  rw [show 2*r*3^j = r*3^j*2 by grind, Nat.pow_mul, Nat.pow_mul] at h
  change x^2 % _ = 1 at h
  rw [return_iff (Nat.pow_pos xp) (grid_size r (j+1)), square_sub_one] at h
  exact (three_adic_lift hr j).2
    ((unit.pow_left (j+2)).dvd_of_dvd_mul_right (Nat.dvd_trans divides h))

/-- For a known period T it suffices to exclude returns in the first half.
If a return k falls in the second half, T % k = T - k is also a return. -/
private theorem period_dvd {q T : Nat} (pos : 0 < T) (back : 2^T % q = 1)
    (short : ∀ k, 0 < k → 2*k ≤ T → 2^k % q ≠ 1)
    (n : Nat) (hn : 2^n % q = 1) : T ∣ n := by
  rw [reduce_shift 2 T q n back] at hn
  apply Nat.dvd_of_mod_eq_zero
  let k := n % T
  have lt : k < T := Nat.mod_lt _ pos
  change k = 0
  by_cases ne : k = 0
  · exact ne
  exfalso
  by_cases small : 2*k ≤ T
  · exact short k (by omega) small hn
  have h := reduce_shift 2 k q T hn
  rw [Nat.mod_eq_sub_mod (by omega : T ≥ k), Nat.mod_eq_of_lt (by omega : T-k < k)] at h
  exact short (T-k) (by omega) (by omega) (h.symm.trans back)

private theorem grid_order_dvd {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (j n : Nat)
    (hn : 2^n % (3^j * (2^r + 1)) = 1) : 2*r*3^j ∣ n := by
  have rp : 0 < r := by omega
  induction j generalizing n with
  | zero =>
    apply period_dvd (by simp; omega) (grid_period hr 0) _ n hn
    intro k hk half
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at half ⊢
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ r)
    have gt := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | succ j ih =>
    have pos : 0 < 2*r*3^(j+1) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    apply period_dvd pos (grid_period hr _) _ n hn
    intro k hk half back
    have divides := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (Nat.le_succ j)) (2^r + 1)
    have down : 2^k % (3^j * (2^r + 1)) = 1 := by
      rw [← Nat.mod_mod_of_dvd _ divides, back, Nat.mod_eq_of_lt (grid_size r j)]
    rw [Nat.pow_succ, ← Nat.mul_assoc] at half
    have eq := Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt hk) (ih k down) (by omega)
    exact grid_nonreturn hr j (eq ▸ back)

/-- The half-turn is minus one and the return exponents are exactly the
multiples of 2rd. Level zero includes the order downstairs. -/
theorem lifted_grid_order {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (j : Nat) :
    let d := 3^j
    let q := d * (2^r + 1)
    2^(r*d) % q = q - 1 ∧ ∀ n : Nat, 2^n % q = 1 ↔ 2*r*d ∣ n := by
  dsimp only
  constructor
  · rw [Nat.pow_mul, Nat.mod_eq_sub_iff (by decide) (Nat.le_of_lt (grid_size r j))]
    exact (grid_valuation hr j).1
  · intro n
    refine ⟨grid_order_dvd hr j n, fun h => ?_⟩
    rw [reduce_shift 2 _ _ n (grid_period hr j), Nat.mod_eq_zero_of_dvd h,
      Nat.pow_zero, Nat.mod_eq_of_lt (grid_size r j)]

/-- Cancel a unit seed from a return to its starting residue. -/
private theorem cancel_return {a x q : Nat} (unit : Nat.Coprime a q) (hx : 0 < x)
    (hq : 1 < q) (h : a * x % q = a % q) : x % q = 1 := by
  apply (return_iff hx hq).mpr
  apply unit.symm.dvd_of_dvd_mul_left
  have hd := Nat.dvd_sub (Nat.dvd_sub_mod (n := q) (a*x)) (Nat.dvd_sub_mod (n := q) a)
  rw [h] at hd
  rw [Nat.mul_sub_one, show a*x - a = a*x - a % q - (a - a % q) by
    have := Nat.mod_le a q
    omega]
  exact hd

/-- If an injection missed a point, adjoining it to the image would give
a list of d+1 distinct elements in Fin d. -/
private theorem fin_onto {d : Nat} (f : Fin d → Fin d) (inj : Function.Injective f)
    (m : Fin d) : ∃ i, f i = m := by
  have nd : ((List.finRange d).map f).Nodup :=
    (List.nodup_finRange d).map f (fun _ _ ne e => ne (inj e))
  by_cases mem : m ∈ (List.finRange d).map f
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp mem
    exact ⟨i, hi⟩
  have tooMany := (List.nodup_cons.mpr ⟨mem, nd⟩).length_le_of_subset
    (l₂ := List.finRange d) (fun {_} _ => List.mem_finRange _)
  simp at tooMany
  omega

private theorem fill_fiber {d b a : Nat} (hb : 0 < b) (f : Fin d → Nat)
    (inj : Function.Injective f) (bound : ∀ i, f i < d*b)
    (same : ∀ i, f i % b = a % b) (m : Nat) (hm : m < d) :
    ∃ i, f i = a % b + m*b := by
  let index (i) : Fin d := ⟨f i / b, (Nat.div_lt_iff_lt_mul hb).mpr (bound i)⟩
  have splitLift (i) : f i = a % b + (index i).val * b := by
    rw [← same i, Nat.mul_comm]
    exact (Nat.mod_add_div _ _).symm
  have distinct : Function.Injective index := by
    intro i j e
    apply inj
    rw [splitLift i, splitLift j, e]
  obtain ⟨i, hi⟩ := fin_onto index distinct ⟨m, hm⟩
  exact ⟨i, by rw [splitLift i, hi]⟩

/-- The phases spaced 2r apart enumerate the entire fiber over the seed.
At s = 1 this also describes the singleton fiber downstairs. -/
theorem lifted_grid_fiber {r : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (s a : Nat)
    (unit : Nat.gcd a (3^(s-1) * (2^r + 1)) = 1) :
    let d := 3^(s-1)
    let b := 2^r + 1
    let q := d * b
    let residue := fun j : Fin d => (2^(2*r*j.val) * a) % q
    Function.Injective residue ∧ (∀ j, residue j % b = a % b) ∧
      ∀ m, m < d → ∃ j : Fin d, residue j = a % b + m*b := by
  intro d b q residue
  have hq : 1 < q := grid_size r (s-1)
  have hb : 0 < b := Nat.succ_pos _
  have order : ∀ n, 2^n % q = 1 ↔ 2*r*d ∣ n := (lifted_grid_order hr (s-1)).2
  let f (n : Nat) := a * (2^(2*r))^n % q
  have origin : f 0 = a % q := by simp [f]
  have inj : Function.Injective residue := by
    have eq : residue = fun i : Fin d => f i.val := by
      funext i
      unfold residue f
      rw [Nat.pow_mul 2 (2*r), Nat.mul_comm _ a]
    rw [eq]
    apply first_return_injective f
    · intro i j n e
      unfold f at *
      rw [orbit_add, orbit_add a _ _ j, e]
    · rw [origin]
      unfold f
      rw [← Nat.pow_mul, ← Nat.mul_mod_mod, (order _).mpr (Nat.dvd_refl _), Nat.mul_one]
    · intro k hk lt e
      rw [origin] at e
      unfold f at e
      rw [← Nat.pow_mul] at e
      have ret := cancel_return unit (Nat.pow_pos (by decide)) hq e
      have h := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2*r) ((order _).mp ret)
      exact Nat.not_le_of_lt lt (Nat.le_of_dvd hk h)
  have same (i) : residue i % b = a % b := by
    have down : 2^(2*r*i.val) % b = 1 := by
      have h := (lifted_grid_order hr 0).2 (2*r*i.val)
      simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one] at h
      exact h.mpr (Nat.dvd_mul_right _ _)
    unfold residue
    rw [Nat.mod_mod_of_dvd _ (show b ∣ q from Nat.dvd_mul_left _ _),
      ← Nat.mod_mul_mod, down, Nat.one_mul]
  exact ⟨inj, same, fill_fiber hb residue inj (fun _ => Nat.mod_lt _ (by omega : 0 < q)) same⟩

/-- Clearing a strict threshold preserves strictness even at equality
in the grid bound. -/
private theorem strict_hit {d q z u v : Nat} (hq : 0 < q)
    (hit : 2*d*z ≤ q) (threshold : v < 2*d*u) : v*z < u*q := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2*d)
  calc
    2*d*(v*z) = v*(2*d*z) := Nat.mul_left_comm _ _ _
    _ ≤ v*q := Nat.mul_le_mul_left _ hit
    _ < 2*d*u*q := Nat.mul_lt_mul_of_pos_right threshold hq
    _ = 2*d*(u*q) := Nat.mul_assoc _ _ _

/-- Choose the closer of the bottom and top lifts. The same phase hits the
m = 1 hole for every rational threshold strictly above 1/(2d). -/
theorem lifted_grid_hit {r s : Nat} (hr : r % 6 = 1 ∨ r % 6 = 5) (hs : 2 ≤ s)
    (a : Nat) (unit : Nat.gcd a (3^(s-1) * (2^r + 1)) = 1) :
    let d := 3^(s-1)
    let q := d * (2^r + 1)
    ∃ j : Nat, j < d ∧ 2*d * distMod (2^(2*r*j) * a) q ≤ q ∧
      ∀ u v : Nat, 2*d*u > v → v * distMod (2^(2*r*j) * a) q < u*q := by
  intro d q
  let b := 2^r + 1
  have hd : 1 < d := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : 0 < s-1)
  have hq : 0 < q := Nat.lt_trans (by decide : 0 < 1) (grid_size r (s-1))
  have fiber := (lifted_grid_fiber hr s a unit).2.2
  have near : ∃ j : Fin d, 2 * distMod (2^(2*r*j.val) * a) q ≤ b := by
    by_cases low : 2 * (a % b) ≤ b
    · obtain ⟨j, hj⟩ := fiber 0 (by omega)
      refine ⟨j, ?_⟩
      change (2^(2*r*j.val) * a) % q = a % b + 0*b at hj
      unfold distMod
      rw [hj, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)) low
    · obtain ⟨j, hj⟩ := fiber (d-1) (by omega)
      refine ⟨j, ?_⟩
      change (2^(2*r*j.val) * a) % q = a % b + (d-1)*b at hj
      unfold distMod
      have top : q = b + (d-1)*b := by
        rw [Nat.add_comm, ← Nat.succ_mul, show (d-1).succ = d by omega]
      rw [hj, top]
      simp only [Nat.add_sub_add_right]
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))
      have := Nat.pow_pos (n := r) (by decide : 0 < 2)
      omega
  obtain ⟨j, hj⟩ := near
  have hit : 2*d * distMod (2^(2*r*j.val) * a) q ≤ q := by
    rw [Nat.mul_comm 2 d, Nat.mul_assoc]
    exact Nat.mul_le_mul_left d hj
  exact ⟨j.val, j.isLt, hit, fun _ _ h => strict_hit hq hit h⟩

end ATG.Dynamics.MixedLittlewood
