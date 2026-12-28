import Std

/-! Coefficient identities for Chapter XXV. All series operations at n use
only coefficients through n. The determinant is characterized by Newton's
trace recurrence, with constant term one. -/
namespace ATG.Spectral.SpectralZeta

abbrev FPS := Nat → Int

def one : FPS
  | 0 => 1
  | _+1 => 0

def geom (r : Int) : FPS := fun n => r^n
def scale (r : Int) (f : FPS) : FPS := fun n => r * f n
def sub (f g : FPS) : FPS := fun n => f n - g n

def shift (f : FPS) : FPS
  | 0 => 0
  | n+1 => f n

/-- Cauchy product, peeling off the summand with left index zero. -/
def mul (f g : FPS) : FPS
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + mul (fun i => f (i+1)) g n

theorem zero_mul (g : FPS) (n : Nat) : mul (fun _ => 0) g n = 0 := by
  induction n with
  | zero => simp [mul]
  | succ n ih => simp [mul, ih]

theorem one_mul (g : FPS) : mul one g = g := by
  funext n
  cases n <;> simp [mul, one, zero_mul]

theorem shift_mul (f g : FPS) (n : Nat) : mul (shift f) g (n+1) = mul f g n := by
  simp [mul, shift]

theorem sub_mul (f h g : FPS) (n : Nat) :
    mul (sub f h) g n = mul f g n - mul h g n := by
  induction n generalizing f h with
  | zero => simp [mul, sub, Int.sub_mul]
  | succ n ih =>
    simp only [mul]
    have e := ih (fun i => f (i+1)) (fun i => h (i+1))
    unfold sub at e ⊢
    rw [e, Int.sub_mul]
    omega

def linear (r : Int) : FPS := sub one (shift (scale r one))

theorem linear_mul (r : Int) (g : FPS) (n : Nat) :
    mul (linear r) g (n+1) = g (n+1) - r*g n := by
  rw [linear, sub_mul, one_mul, shift_mul]
  cases n <;> simp [mul, scale, one, zero_mul]

theorem geom_inverse (r : Int) : mul (linear r) (geom r) = one := by
  funext n
  cases n with
  | zero => simp [mul, linear, sub, one, shift, geom]
  | succ n =>
    rw [linear_mul]
    simp [one, geom, Int.pow_succ, Int.mul_comm]

/-- Polynomial version of (q^N - 1)/(q - 1), also defined at q=1. -/
def projective (q : Int) : Nat → Int
  | 0 => 0
  | N+1 => projective q N + q^N

theorem clear_projective (q : Int) (N : Nat) :
    (q-1)*projective q N = q^N - 1 := by
  induction N with
  | zero => simp [projective]
  | succ N ih =>
    rw [projective, Int.mul_add, ih, Int.pow_succ]
    grind

def Z (q : Int) (N : Nat) : FPS :=
  mul (linear q) (scale (projective q N) (geom (q^N)))

theorem Z_N_coeff (q : Int) (N : Nat) :
    Z q N 0 = projective q N ∧
    ∀ d : Nat, Z q N (d+1) = projective q N * (q^N-q) * (q^N)^d := by
  constructor
  · simp [Z, mul, linear, sub, shift, one, scale, geom]
  · intro d
    rw [Z, linear_mul]
    simp only [scale, geom, Int.pow_succ]
    grind

theorem proj_zeta_identity (q : Int) (N : Nat) :
    mul (linear (q^N)) (Z q N) = scale (projective q N) (linear q) := by
  funext n
  obtain ⟨h, hs⟩ := Z_N_coeff q N
  cases n with
  | zero => simp [mul, linear, sub, one, shift, scale, h]
  | succ n =>
    rw [linear_mul, hs]
    cases n with
    | zero =>
      rw [h]
      simp [scale, linear, sub, one, shift]
      grind
    | succ n =>
      rw [hs]
      simp [scale, linear, sub, one, shift, Int.pow_succ]
      grind

theorem proj_zeta_cleared (q : Int) (N : Nat) :
    scale (q-1) (mul (linear (q^N)) (Z q N)) = scale (q^N-1) (linear q) := by
  rw [proj_zeta_identity]
  funext n
  simp only [scale, ← Int.mul_assoc, clear_projective]

def rank1 (q : Int) := mul (Z q 2) (Z q 2)
def rank2 (q : Int) := sub (Z q 4) (rank1 q)
def pureSeries (q : Int) := mul (Z q 2) (rank1 q)
def pairSeries (q : Int) := scale 3 (mul (Z q 2) (rank2 q))

theorem rank1_plus_rank2 (q : Int) :
    (fun n => rank1 q n + rank2 q n) = Z q 4 := by
  funext n
  simp [rank2, sub]
  omega

theorem pure_coeff_deg1 (q : Int) :
    pureSeries q 1 = 3*(q+1)^3*(q^2-q) := by
  simp [pureSeries, rank1, mul, (Z_N_coeff q 2).1, (Z_N_coeff q 2).2, projective]
  grind

theorem pair_coeff_deg0 (q : Int) :
    pairSeries q 0 = 3*(q+1)*(projective q 4 - (q+1)^2) := by
  simp [pairSeries, scale, rank2, sub, rank1, mul, (Z_N_coeff q 2).1,
    (Z_N_coeff q 4).1, projective]
  grind

theorem pair_coeff_deg1 (q : Int) :
    pairSeries q 1 = 3*((q+1)*(projective q 4*(q^4-q) - 2*(q+1)^2*(q^2-q)) +
      (q+1)*(q^2-q)*(projective q 4 - (q+1)^2)) := by
  simp [pairSeries, scale, rank2, sub, rank1, mul, (Z_N_coeff q 2).1,
    (Z_N_coeff q 4).1, (Z_N_coeff q 2).2, (Z_N_coeff q 4).2, projective]
  grind

theorem binary_values :
    pureSeries 2 1 = 162 ∧ pureSeries 2 2 = 972 ∧
    pairSeries 2 0 = 54 ∧ pairSeries 2 1 = 1674 := by decide

theorem shell_sum_deg1 :
    (162+1674+7614+55320 : Int) = 64770 ∧
    pureSeries 2 1 + pairSeries 2 1 + 7614 + 55320 = Z 2 8 1 := by decide


/-! Finite matrix powers on the indices 0,...,L-1. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_const (L : Nat) (f : Nat → Int) (c : Int)
    (h : ∀ i, i < L → f i = c) : total L f = L*c := by
  induction L with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih (fun i hi => h i (by omega)), h n (by omega)]
    simp [Int.add_mul]

theorem total_pick (L j : Nat) (f : Nat → Int) (hj : j < L) :
    total L (fun k => if j = k then f k else 0) = f j := by
  induction L with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : j = n
    · subst j
      rw [total_const n _ 0 (by intro i hi; simp [Nat.ne_of_gt hi])]
      simp
    · rw [ih (by omega)]
      simp [h]

abbrev Matrix := Nat → Nat → Int

def power (L : Nat) (A : Matrix) : Nat → Matrix
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j => total L (fun k => A i k * power L A n k j)

def trace (L : Nat) (A : Matrix) (n : Nat) : Int :=
  total L (fun i => power L A n i i)

def cycle (L : Nat) : Matrix := fun i j => if (i+1)%L = j then 1 else 0

theorem cycle_power {L : Nat} (hL : L > 0) (n i j : Nat) (hi : i < L) :
    power L (cycle L) n i j = if (i+n)%L = j then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [power, Nat.mod_eq_of_lt hi]
  | succ n ih =>
    have pick (P : Prop) [Decidable P] (x : Int) : (if P then 1 else 0) * x = if P then x else 0 := by split <;> simp
    simp only [power, cycle, pick]
    rw [total_pick L ((i+1)%L) (fun k => power L (cycle L) n k j) (Nat.mod_lt _ hL)]
    rw [ih _ (Nat.mod_lt _ hL), Nat.mod_add_mod, show i+1+n = i+n.succ by omega]

theorem return_iff {L i : Nat} (hi : i < L) (n : Nat) :
    (i+n)%L = i ↔ L ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod]
  have h := Nat.mod_lt n (show L > 0 by omega)
  by_cases small : i + n%L < L
  · rw [Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : i + n%L ≥ L),
        Nat.mod_eq_of_lt (by omega : i + n%L - L < L)]
    omega

theorem cycle_trace {L : Nat} (hL : L > 0) (n : Nat) :
    trace L (cycle L) n = if L ∣ n then (L : Int) else 0 := by
  unfold trace
  rw [total_const L _ (if L ∣ n then 1 else 0) (by
    intro i hi
    simp only [cycle_power hL n i i hi, return_iff hi])]
  split <;> simp

theorem cycle_trace_iff {L : Nat} (hL : L > 0) (n : Nat) :
    trace L (cycle L) n = (L : Int) ↔ L ∣ n := by
  rw [cycle_trace hL]
  split <;> omega

def Increasing (L : Nat) (A : Matrix) (r : Nat → Nat) : Prop :=
  ∀ i j, i < L → j < L → A i j ≠ 0 → r i < r j

theorem increasing_power {L : Nat} {A : Matrix} {r : Nat → Nat}
    (h : Increasing L A r) (n i j : Nat) (hi : i < L) (hj : j < L)
    (small : r j < r i + n) : power L A n i j = 0 := by
  induction n generalizing i with
  | zero =>
    have ne : i ≠ j := by intro e; subst j; omega
    simp [power, ne]
  | succ n ih =>
    simp only [power]
    rw [total_const L _ 0, Int.mul_zero]
    intro k hk
    by_cases z : A i k = 0
    · simp [z]
    · have lt := h i k hi hk z
      rw [ih k hk (by omega), Int.mul_zero]

theorem dag_trace {L : Nat} {A : Matrix} {r : Nat → Nat}
    (h : Increasing L A r) (n : Nat) : trace L A (n+1) = 0 := by
  unfold trace
  rw [total_const L _ 0, Int.mul_zero]
  exact fun i hi => increasing_power h _ i i hi hi (by omega)

/-! D' = -D * sum_{n>=0} tr(A^(n+1)) z^n. This integral formulation
does not require a division operation on coefficients. -/
def IsDet (t D : FPS) : Prop :=
  D 0 = 1 ∧ ∀ n : Nat, ((n+1 : Nat) : Int) * D (n+1) =
    -mul D (fun i => t (i+1)) n

theorem mul_prefix (f h g : FPS) (n : Nat) (e : ∀ k, k ≤ n → f k = h k) :
    mul f g n = mul h g n := by
  induction n generalizing f h with
  | zero => simp [mul, e 0 (by omega)]
  | succ n ih =>
    simp only [mul, e 0 (by omega)]
    rw [ih (fun i => f (i+1)) (fun i => h (i+1)) (by
      intro k hk
      exact e _ (by omega))]

theorem det_unique {t D E : FPS} (hD : IsDet t D) (hE : IsDet t E) : D = E := by
  have agree (n : Nat) : ∀ k, k ≤ n → D k = E k := by
    induction n with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      rw [this, hD.1, hE.1]
    | succ n ih =>
      intro k hk
      by_cases small : k ≤ n
      · exact ih k small
      have eq : k = n+1 := by omega
      rw [eq]
      have z : ((n+1 : Nat) : Int) * (D (n+1) - E (n+1)) = 0 := by
        rw [Int.mul_sub, hD.2, hE.2, mul_prefix D E _ n ih, Int.sub_self]
      rcases Int.mul_eq_zero.mp z with bad | good <;> omega
  exact funext fun n => agree n n (Nat.le_refl n)

def monomial (L : Nat) : FPS := fun n => if n = L then 1 else 0

theorem mono_mul (L : Nat) (g : FPS) (n : Nat) :
    mul (monomial L) g n = if L ≤ n then g (n-L) else 0 := by
  induction L generalizing n with
  | zero =>
    have eq : monomial 0 = one := by
      funext i
      cases i <;> simp [monomial, one]
    simp [eq, one_mul]
  | succ L ih =>
    have eq : monomial (L+1) = shift (monomial L) := by
      funext i
      cases i <;> simp [monomial, shift]
    cases n with
    | zero => simp [mul, monomial]
    | succ n => simp [eq, shift_mul, ih]

def cycleFactor (L : Nat) : FPS := sub one (monomial L)

theorem cycle_det {L : Nat} (hL : L > 0) :
    IsDet (trace L (cycle L)) (cycleFactor L) := by
  constructor
  · simp [cycleFactor, sub, one, monomial, Nat.ne_of_lt hL]
  · intro n
    rw [cycleFactor, sub_mul, one_mul, mono_mul]
    by_cases large : L ≤ n
    · have iff_dvd : L ∣ n-L+1 ↔ L ∣ n+1 := by
        conv => rhs; rw [show n+1 = n-L+1+L by omega]
        simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
      simp [sub, one, monomial, large, cycle_trace hL, iff_dvd,
        show n+1 ≠ L by omega]
    · by_cases eq : n+1 = L
      · simp [sub, one, monomial, large, cycle_trace hL, eq]
      · have nd : ¬ L ∣ n+1 := fun h => by
          have := Nat.le_of_dvd (show 0 < n+1 by omega) h
          omega
        simp [sub, one, monomial, large, cycle_trace hL, eq, nd]

/-- The reciprocal of the normalized determinant counts multiples of L. -/
def cycleSeries (L : Nat) : FPS := fun n => if L ∣ n then 1 else 0

theorem cycle_zeta {L : Nat} {D : FPS} (hL : L > 0)
    (hD : IsDet (trace L (cycle L)) D) : mul D (cycleSeries L) = one := by
  rw [det_unique hD (cycle_det hL)]
  funext n
  rw [cycleFactor, sub_mul, one_mul, mono_mul]
  cases n with
  | zero => simp [cycleSeries, one, Nat.ne_of_gt hL]
  | succ n =>
    by_cases h : L ≤ n+1
    · have same : L ∣ n+1-L ↔ L ∣ n+1 := by
        conv => rhs; rw [← Nat.sub_add_cancel h]
        simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
      simp [h, one, cycleSeries, same]
    · have nd : ¬ L ∣ n+1 := fun d => h (Nat.le_of_dvd (by omega) d)
      simp [h, one, cycleSeries, nd]

theorem dag_det {L : Nat} {A : Matrix} {r : Nat → Nat}
    (h : Increasing L A r) : IsDet (trace L A) one := by
  constructor
  · rfl
  · intro n
    rw [one_mul]
    simp [one, dag_trace h]

theorem dag_zeta {L : Nat} {A : Matrix} {r : Nat → Nat} {D : FPS}
    (h : Increasing L A r) (hD : IsDet (trace L A) D) : mul D one = one := by
  rw [det_unique hD (dag_det h), one_mul]

end ATG.Spectral.SpectralZeta
