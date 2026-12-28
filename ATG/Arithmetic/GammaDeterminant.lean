import Std

/-! Finite Laguerre reduction over the rationals. All matrix bounds are explicit.
The two components of a dual number record a value and its first variation. -/
namespace ATG.Arithmetic.GammaDeterminant

def sumQ (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumQ f k + f k

theorem sum_congr {f g : Nat → Rat} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumQ f n = sumQ g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumQ, sumQ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sum_head (f : Nat → Rat) (n : Nat) :
    sumQ f (n+1) = f 0 + sumQ (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [sumQ]; grind
  | succ n ih => rw [sumQ, ih, Rat.add_assoc]; rfl

@[simp] theorem sum_zero (n : Nat) : sumQ (fun _ => 0) n = 0 := by
  induction n <;> simp_all [sumQ] <;> grind

theorem sum_add (f g : Nat → Rat) (n : Nat) :
    sumQ (fun k => f k + g k) n = sumQ f n + sumQ g n := by
  induction n <;> simp only [sumQ] <;> grind

theorem sum_mul (f : Nat → Rat) (n : Nat) (c : Rat) :
    sumQ (fun k => c * f k) n = c * sumQ f n := by
  induction n <;> simp only [sumQ] <;> grind

theorem sum_lin (f g : Nat → Rat) (n : Nat) (c : Rat) :
    sumQ (fun k => f k - c * g k) n = sumQ f n - c * sumQ g n := by
  induction n <;> simp only [sumQ] <;> grind

private theorem sum_cut_lt {f : Nat → Rat} {m n : Nat} (h : m ≤ n)
    (z : ∀ k, m ≤ k → k < n → f k = 0) : sumQ f n = sumQ f m := by
  induction h with
  | refl => rfl
  | step hk ih =>
    rw [sumQ, z _ hk (by omega), Rat.add_zero, ih (fun k hk hlt => z k hk (by omega))]

theorem sum_cut {f : Nat → Rat} {m n : Nat} (h : m ≤ n)
    (z : ∀ k, m ≤ k → f k = 0) : sumQ f n = sumQ f m := by
  exact sum_cut_lt h (fun k hk _ => z k hk)

def harm (m : Nat) : Rat := sumQ (fun k => 1 / ((k + 1 : Nat) : Rat)) m

theorem harm_step (m : Nat) : harm (m+1) = harm m + 1 / (m+1 : Rat) := by
  unfold harm
  rw [sumQ, Rat.natCast_add]
  rfl

abbrev Dual := Rat × Rat
def ofRat (q : Rat) : Dual := (q, 0)
def eps : Dual := (0, 1)

scoped instance : Add Dual := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
scoped instance : Mul Dual := ⟨fun x y => (x.1*y.1, x.2*y.1 + x.1*y.2)⟩
scoped instance : OfNat Dual 1 := ⟨ofRat 1⟩
scoped instance : OfNat Dual 0 := ⟨ofRat 0⟩

private theorem dadd (x y : Dual) : x+y = (x.1+y.1,x.2+y.2) := rfl
private theorem dmul (x y : Dual) : x*y = (x.1*y.1,x.2*y.1+x.1*y.2) := rfl
private theorem done : (1 : Dual) = (1,0) := rfl
private theorem dzero : (0 : Dual) = (0,0) := rfl

local macro "dual_ring" : tactic => `(tactic|
  (apply Prod.ext <;> simp only [dadd, dmul, ofRat, done, dzero, eps] <;> grind))

def binomDual : Nat → Dual → Dual
  | 0, _ => 1
  | r+1, x => binomDual r x * (x + ofRat (r+1)) * ofRat (1 / (r+1))

def binomQ (a : Nat) : Nat → Rat
  | 0 => 1
  | r+1 => binomQ a r * (a+r+1 : Rat) / (r+1)

theorem binomDual_nat_eps (a r : Nat) :
    binomDual r (a, 1) = (binomQ a r, binomQ a r * (harm (a+r) - harm a)) := by
  induction r with
  | zero => simp [binomDual, binomQ, done]; grind
  | succ r ih =>
    rw [binomDual, ih, binomQ, ← Nat.add_assoc, harm_step, Rat.natCast_add]
    have : (a+r+1 : Rat) ≠ 0 := by grind
    dual_ring

theorem binomDual_nat (a r : Nat) : binomDual r (ofRat a) = ofRat (binomQ a r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [binomDual, ih, binomQ]; dual_ring

def sumD (f : Nat → Dual) (n : Nat) : Dual :=
  (sumQ (fun k => (f k).1) n, sumQ (fun k => (f k).2) n)

private theorem dsum_congr {f g : Nat → Dual} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumD f n = sumD g n := by
  apply Prod.ext <;> apply sum_congr <;> intro k hk <;> rw [h k hk]

private theorem dsum_last (f : Nat → Dual) (n : Nat) :
    sumD f (n+1) = sumD f n + f n := rfl

private theorem dsum_head (f : Nat → Dual) (n : Nat) :
    sumD f (n+1) = f 0 + sumD (fun k => f (k+1)) n := by
  simp only [sumD, sum_head, dadd]

private theorem dsum_mul (c : Dual) (f : Nat → Dual) (n : Nat) :
    c * sumD f n = sumD (fun k => c * f k) n := by
  simp only [sumD, dmul, sum_add, sum_mul]

private theorem dsum_add (f g : Nat → Dual) (n : Nat) :
    sumD f n + sumD g n = sumD (fun k => f k + g k) n := by
  simp only [sumD, dadd, sum_add]

private theorem absorb (k : Nat) (x : Dual) :
    ofRat (k+1) * binomDual (k+1) x = (x + ofRat (k+1)) * binomDual k x := by
  rw [binomDual]
  have : (k+1 : Rat) ≠ 0 := by grind
  dual_ring

private theorem cancelD {c : Rat} (hc : c ≠ 0) {u v : Dual}
    (h : ofRat c * u = ofRat c * v) : u = v := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [dmul, ofRat] at h₁ h₂
  apply Prod.ext <;> grind

/-- Split the total degree between the two factors, then shift each summation. -/
theorem binomDual_conv (x y : Dual) (r : Nat) :
    binomDual r (x+y+1) = sumD (fun k => binomDual k x * binomDual (r-k) y) (r+1) := by
  induction r with
  | zero => simp only [sumD, sumQ, Nat.sub_zero, binomDual]; dual_ring
  | succ r ih =>
    let F := fun k => binomDual k x * binomDual (r+1-k) y
    let L := fun k : Nat => ofRat k * F k
    let R := fun k => ofRat ↑(r+1-k) * F k
    apply cancelD (c := r+1) (by grind)
    rw [absorb, ih]
    have splitSum : ofRat (r+1) * sumD F (r+2) = sumD L (r+2) + sumD R (r+2) := by
      rw [dsum_mul, dsum_add]
      apply dsum_congr
      intro k hk
      have : (↑(r+1-k) : Rat) + k = r+1 := by
        rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]
        grind
      unfold L R
      dual_ring
    have lz : L 0 = 0 := by unfold L; dual_ring
    have rz : R (r+1) = 0 := by unfold R; rw [Nat.sub_self]; dual_ring
    rw [splitSum, dsum_head L, dsum_last R, lz, rz,
      show ∀ z : Dual, 0 + z = z from fun z => by dual_ring,
      show ∀ z : Dual, z + 0 = z from fun z => by dual_ring, dsum_add, dsum_mul]
    apply dsum_congr
    intro k hk
    simp only [L, R, F, Nat.succ_sub_succ_eq_sub,
      show r+1-k = r-k+1 by omega, Rat.natCast_add, show (↑(1:Nat) : Rat) = 1 by rfl]
    have e : (↑(r-k) : Rat) + k = r := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]
    have hx := absorb k x
    have hy := absorb (r-k) y
    conv =>
      rhs; lhs
      rw [show ∀ c u v : Dual, c * (u*v) = (c*u)*v from fun _ _ _ => by dual_ring, hx]
    conv =>
      rhs; rhs
      rw [show ∀ c u v : Dual, c * (u*v) = u*(c*v) from fun _ _ _ => by dual_ring, hy]
    dual_ring

private theorem firstFactor (r : Nat) (x : Dual) :
    ofRat (r+1) * binomDual (r+1) x = (x+1) * binomDual r (x+1) := by
  induction r with
  | zero => rw [absorb, binomDual, binomDual]; dual_ring
  | succ r ih =>
    rw [absorb]
    apply cancelD (c := r+1) (by grind)
    calc
      _ = (x + ofRat (↑(r+1)+1)) * (ofRat (r+1) * binomDual (r+1) x) := by dual_ring
      _ = _ := by
        rw [ih]
        conv =>
          rhs
          rw [show ∀ c u v : Dual, c * (u*v) = u*(c*v) from fun _ _ _ => by dual_ring, absorb]
        dual_ring

theorem binomDual_pascal (r : Nat) (x : Dual) :
    binomDual (r+1) (x+1) = binomDual (r+1) x + binomDual r (x+1) := by
  apply cancelD (c := r+1) (by grind)
  rw [absorb, show ∀ c u v : Dual, c*(u+v) = c*u+c*v from fun _ _ _ => by dual_ring,
    firstFactor]
  dual_ring

def sign (r : Nat) : Rat := (-1)^r
@[simp] theorem sign_zero : sign 0 = 1 := rfl
theorem sign_succ (r : Nat) : sign (r+1) = -sign r := by
  unfold sign
  rw [Rat.pow_succ]
  grind

theorem sign_add (i j : Nat) : sign (i+j) = sign i * sign j := by
  induction j with
  | zero => rw [Nat.add_zero, sign_zero, Rat.mul_one]
  | succ j ih => rw [← Nat.add_assoc, sign_succ, ih, sign_succ]; grind

theorem sign_sq (i : Nat) : sign i * sign i = 1 := by
  induction i with
  | zero => rw [sign_zero, Rat.mul_one]
  | succ i ih => rw [sign_succ]; grind

theorem reflect_binom (x : Dual) (r : Nat) :
    binomDual r (ofRat (-(r : Rat)-1) + x) =
      ofRat (sign r) * binomDual r (ofRat (-1) * x) := by
  induction r with
  | zero => rw [binomDual, binomDual, sign_zero]; dual_ring
  | succ r ih =>
    apply cancelD (c := r+1) (by grind)
    rw [firstFactor, show ofRat (-↑(r+1)-1) + x + 1 = ofRat (-↑r-1) + x by dual_ring,
      ih, sign_succ]
    conv => rhs; rw [show ∀ c u v : Dual, c * (u*v) = u*(c*v) from fun _ _ _ => by dual_ring, absorb]
    dual_ring

/-! ### Rising binomials and finite differences -/

theorem binomQ_ne (a r : Nat) : binomQ a r ≠ 0 := by
  induction r with
  | zero => rw [binomQ]; grind
  | succ r ih =>
    rw [binomQ]
    have : (a+r+1 : Rat) ≠ 0 := by grind
    have : (r+1 : Rat) ≠ 0 := by grind
    grind

@[simp] theorem binomQ_zero (r : Nat) : binomQ 0 r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [binomQ, ih]
    have : (r+1 : Rat) ≠ 0 := by grind
    grind

theorem binomQ_first (a r : Nat) :
    (r+1 : Rat) * binomQ a (r+1) = (a+1 : Rat) * binomQ (a+1) r := by
  have h := firstFactor r (ofRat a)
  rw [show ofRat ↑a + 1 = ofRat ↑(a+1) by dual_ring, binomDual_nat, binomDual_nat] at h
  have e := congrArg Prod.fst h
  simp only [dmul, ofRat] at e
  grind

theorem binomQ_symm (a r : Nat) : binomQ a r = binomQ r a := by
  induction a generalizing r with
  | zero => rw [binomQ_zero, binomQ]
  | succ a ih =>
    have h := binomQ_first a r
    rw [binomQ, ih] at h
    rw [binomQ.eq_2 r a] -- last factor on the right
    have : (a+1 : Rat) ≠ 0 := by grind
    have : (r+1 : Rat) ≠ 0 := by grind
    grind

theorem binomQ_split (a i d : Nat) :
    binomQ a i * binomQ (a+i) d = binomQ i d * binomQ a (i+d) := by
  induction d with
  | zero => rw [Nat.add_zero, binomQ, binomQ, Rat.mul_one, Rat.one_mul]
  | succ d ih =>
    rw [← Nat.add_assoc, binomQ.eq_2 _ _, binomQ.eq_2 _ _, binomQ.eq_2 _ _]
    have : (i+d+1 : Rat) ≠ 0 := by grind
    grind

abbrev Mat := Nat → Nat → Rat
def mm (n : Nat) (A B : Mat) : Mat :=
  fun i j => sumQ (fun k => A i k * B k j) n
def tr (A : Mat) : Mat := fun i j => A j i
def EqN (n : Nat) (A B : Mat) : Prop := ∀ i j, i < n → j < n → A i j = B i j
def ident : Mat := fun i j => if i = j then 1 else 0

def mass (a : Nat) : Mat := fun i j => binomQ (a+j) i
def moment (a : Nat) : Mat := fun i j => mass a i j * harm (a+i+j)
def U (a : Nat) : Mat := fun i r =>
  if r ≤ i then sign r * binomQ (a+r) (i-r) else 0
def W := U 0
def kernel (a : Nat) : Mat := fun i j =>
  if i = j then harm (a+i)
  else if j < i then -1 / (↑(i-j) : Rat)
  else -binomQ a i / (↑(j-i) * binomQ a j)

theorem U_diag (a i : Nat) : U a i i = sign i := by
  simp [U, binomQ, Rat.mul_one]

theorem W_entry (i d : Nat) : W (i+d) i = sign i * binomQ i d := by
  simp [W, U]

theorem W_pascal (j k : Nat) : W (j+1) (k+1) = W j (k+1) - W j k := by
  by_cases h : j < k
  · simp [W, U, show ¬ k+1 ≤ j+1 by omega, show ¬ k+1 ≤ j by omega, Nat.not_le.mpr h]
    grind
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [W_entry, show k+d+1 = k+1+d by omega, W_entry, sign_succ]
  cases d with
  | zero =>
    simp [W, U, binomQ]
    grind
  | succ d =>
    rw [show k+(d+1) = k+1+d by omega, W_entry, sign_succ]
    have e := binomDual_pascal d (ofRat k)
    rw [show ofRat ↑k + 1 = ofRat ↑(k+1) by dual_ring, binomDual_nat, binomDual_nat,
      binomDual_nat] at e
    simp only [dadd, ofRat, Prod.mk.injEq] at e
    grind

/-- Ordinary Pascal coefficients, including zeros beyond the triangle. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | j+1, k+1 => choose j k + choose j (k+1)

theorem W_choose (j k : Nat) : W j k = sign k * choose j k := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp [W, U, choose, Rat.mul_zero]
  | succ j ih =>
    cases k with
    | zero => simp [W, U, choose]
    | succ k => rw [W_pascal, ih, ih, choose, sign_succ]; grind

theorem binomQ_choose (a r : Nat) : binomQ a r = choose (a+r) r := by
  have h := W_choose (r+a) r
  rw [W_entry, Nat.add_comm r a, binomQ_symm r a] at h
  have := sign_sq r
  grind

def diff (j : Nat) (f : Nat → Rat) := sumQ (fun k => W j k * f k) (j+1)

theorem diff_zero (f : Nat → Rat) : diff 0 f = f 0 := by
  simp only [diff, sumQ, W, U_diag, sign_zero]
  grind

theorem diff_step (j : Nat) (f : Nat → Rat) :
    diff (j+1) f = diff j (fun k => f k - f (k+1)) := by
  have e : ∀ j, W j 0 = 1 := by intro i; simp [W, U]
  unfold diff
  rw [sum_head, e]
  have h : (fun k => W (j+1) (k+1) * f (k+1)) =
      fun k => W j (k+1) * f (k+1) - 1 * (W j k * f (k+1)) := by
    funext k; rw [W_pascal]; grind
  rw [h, sum_lin]
  have p := sum_head (fun k => W j k * f k) j
  rw [e] at p
  have z : W j (j+1) = 0 := by simp [W, U, Nat.not_succ_le_self]
  rw [show (fun k => W j k * (f k - f (k+1))) =
    fun k => W j k * f k - 1 * (W j k * f (k+1)) by funext k; grind, sum_lin]
  have q := sumQ.eq_2 (fun k => W j (k+1) * f (k+1)) j
  rw [z] at q
  grind

private theorem diff_const (j : Nat) (c : Rat) :
    diff j (fun _ => c) = if j = 0 then c else 0 := by
  cases j with
  | zero => rw [diff_zero, ite_eq_left rfl]
  | succ j => rw [diff_step]; simp [diff, Rat.sub_self, Rat.mul_zero]

private theorem diff_harm (m d : Nat) (hd : 1 ≤ d) :
    diff d (fun k => harm (m+k)) = -1 / (d * binomQ m d) := by
  cases d with
  | zero => omega
  | succ d =>
    clear hd
    induction d generalizing m with
    | zero =>
      rw [diff_step, diff_zero, Nat.add_zero, harm_step, binomQ, binomQ]
      grind
    | succ d ih =>
      have recStep : diff (d+1+1) (fun k => harm (m+k)) =
          diff (d+1) (fun k => harm (m+k)) - diff (d+1) (fun k => harm (m+1+k)) := by
        rw [diff_step, show (fun k => harm (m+k) - harm (m+(k+1))) =
          fun k => harm (m+k) - harm (m+1+k) by funext k; rw [show m+(k+1) = m+1+k by omega]]
        unfold diff
        rw [show (fun k => W (d+1) k * (harm (m+k) - harm (m+1+k))) =
          fun k => W (d+1) k * harm (m+k) - 1 * (W (d+1) k * harm (m+1+k)) by
            funext k; grind, sum_lin, Rat.one_mul]
      rw [recStep, ih, ih]
      have e := binomQ_first m (d+1)
      have p := binomQ.eq_2 m (d+1)
      have := binomQ_ne m (d+1)
      have := binomQ_ne (m+1) (d+1)
      have := binomQ_ne m (d+1+1)
      have : (d+1 : Rat) ≠ 0 := by grind
      have : (d+2 : Rat) ≠ 0 := by grind
      grind

/-- Product of the next d integers, starting just above m. -/
def rising (m : Nat) : Nat → Rat
  | 0 => 1
  | d+1 => rising m d * (m+d+1 : Rat)

theorem rising_binom (m d : Nat) : rising m d = rising 0 d * binomQ m d := by
  induction d with
  | zero => rw [rising, rising, binomQ, Rat.mul_one]
  | succ d ih =>
    rw [rising, rising, binomQ, ih]
    have : (d+1 : Rat) ≠ 0 := by grind
    grind

/-- Here rising 0 (d-1) is (d-1)! and W d k is the signed Pascal coefficient. -/
theorem alt_harmonic_sum (m d : Nat) (hd : 1 ≤ d) :
    sumQ (fun k => W d k * harm (m+k)) (d+1) = -rising 0 (d-1) / rising m d := by
  change diff d _ = _
  rw [diff_harm m d hd, rising_binom m]
  have nz : ∀ k, rising 0 k ≠ 0 := by
    intro k
    induction k with
    | zero => rw [rising]; grind
    | succ k ih => rw [rising, Ne, Rat.mul_eq_zero]; grind
  cases d with
  | zero => omega
  | succ d =>
    rw [Nat.succ_sub_one, rising]
    have := nz d
    grind

private theorem sum_skip {f : Nat → Rat} (i n : Nat) (h : ∀ k, k < i → f k = 0) :
    sumQ f (i+n) = sumQ (fun k => f (i+k)) n := by
  induction n with
  | zero => exact (sum_congr (g := fun _ => 0) h).trans (sum_zero i)
  | succ n ih => rw [← Nat.add_assoc, sumQ, ih]; rfl

theorem W_nested (i d k : Nat) (hk : k ≤ d) :
    W (i+d) (i+k) * W (i+k) i = binomQ i d * W d k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← Nat.add_assoc, W_entry, W_entry, W_entry, sign_add]
  have := sign_sq i
  have := binomQ_split i k l
  grind

private theorem weighted (i d : Nat) (f : Nat → Rat) :
    diff (i+d) (fun k => W k i * f k) = binomQ i d * diff d (fun k => f (i+k)) := by
  unfold diff
  rw [Nat.add_assoc, sum_skip i (d+1), ← sum_mul]
  · apply sum_congr
    intro k hk
    rw [← Rat.mul_assoc, W_nested i d k (by omega), Rat.mul_assoc]
  · intro k hk
    simp [W, U, Nat.not_le.mpr hk, Rat.zero_mul, Rat.mul_zero]

private theorem weighted_lt (i j : Nat) (h : j < i) (f : Nat → Rat) :
    diff j (fun k => W k i * f k) = 0 := by
  unfold diff
  rw [← sum_zero (j+1)]
  apply sum_congr
  intro k hk
  simp [W, U, show ¬ i ≤ k by omega, Rat.zero_mul, Rat.mul_zero]

theorem W_involution (n : Nat) : EqN n (mm n W W) ident := by
  intro j i hj _
  unfold mm ident
  rw [sum_cut (m := j+1) hj]
  · change diff j (fun k => W k i) = _
    rw [show (fun k => W k i) = fun k => W k i * 1 by simp [Rat.mul_one]]
    by_cases h : j < i
    · rw [weighted_lt i j h, ite_eq_right (by omega)]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [weighted, diff_const]
    cases d with
    | zero => rw [Nat.add_zero, ite_eq_left rfl, ite_eq_left rfl, binomQ, Rat.mul_one]
    | succ d => rw [ite_eq_right (by omega), ite_eq_right (by omega), Rat.mul_zero]
  · intro k hk; simp [W, U, show ¬ k ≤ j by omega, Rat.zero_mul]

private def upper (a : Nat) : Mat := fun i j =>
  diff j (fun k => W k i * harm (a+k))

private theorem upper_entry (a i d : Nat) :
    upper a i (i+d) = if d = 0 then harm (a+i)
      else -binomQ a i / (↑d * binomQ a (i+d)) := by
  unfold upper
  rw [weighted]
  simp only [← Nat.add_assoc]
  split
  · subst d; rw [diff_zero, Nat.add_zero, binomQ, Rat.one_mul]
  · rw [diff_harm (a+i) d (by omega)]
    have := binomQ_split a i d
    have := binomQ_ne a i
    have := binomQ_ne i d
    grind

/-! ### Reduction of both pairings

Keep U fixed and vary only the exponent in the mass matrix. Reflection
turns each row of U into a convolution with a single fixed argument. -/

private def S (i j : Nat) := ofRat (sign i) * binomDual i ((j-i : Rat), 1)

private theorem reflected_U (a i k : Nat) (hk : k ≤ i) :
    ofRat (U a i k) = ofRat (sign i) * binomDual (i-k) (ofRat (-↑a-↑i-1)) := by
  have e : (↑(i-k) : Rat) + k = i := by rw [← Rat.natCast_add, Nat.sub_add_cancel hk]
  have s := sign_add (i-k) k
  rw [Nat.sub_add_cancel hk] at s
  have sq := sign_sq (i-k)
  rw [U, ite_eq_left hk,
    show ofRat (-↑a-↑i-1) = ofRat (-↑(i-k)-1) + ofRat (-↑(a+k)) by dual_ring,
    reflect_binom, show ofRat (-1) * ofRat (-↑(a+k)) = ofRat ↑(a+k) by dual_ring,
    binomDual_nat]
  dual_ring

private theorem transformD (a i j : Nat) :
    sumD (fun k => ofRat (U a i k) * binomDual k (↑(a+j), 1)) (i+1) = S i j := by
  unfold S
  rw [show ((j-i : Rat), (1 : Rat)) = (↑(a+j), (1 : Rat)) + ofRat (-↑a-↑i-1) + 1 by
        dual_ring, binomDual_conv, dsum_mul]
  apply dsum_congr
  intro k hk
  rw [reflected_U a i k (by omega)]
  dual_ring

private theorem S_base (i : Nat) :
    S (i+1) 0 = (0, -1 / (i+1 : Rat)) := by
  have e := reflect_binom eps i
  rw [show ofRat (-↑i-1) + eps = ((↑(0:Nat)-↑(i+1) : Rat), (1 : Rat)) by dual_ring] at e
  have h : ∀ r, (binomDual r (ofRat (-1) * eps)).1 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [binomDual]
      simp only [dmul, dadd, ofRat, eps] at ih ⊢
      have : (r+1 : Rat) ≠ 0 := by grind
      grind
  have p := h i
  simp only [dmul, ofRat, eps] at p
  have := sign_sq i
  unfold S
  rw [binomDual, e, sign_succ]
  dual_ring

private theorem S_step (i j : Nat) : S (i+1) (j+1) = S (i+1) j + ofRat (-1) * S i j := by
  unfold S
  let x : Dual := (↑j-↑(i+1),1)
  rw [show ((↑(j+1)-↑(i+1) : Rat), (1 : Rat)) = x+1 by unfold x; dual_ring,
    binomDual_pascal, show x+1 = ((↑j-↑i : Rat), (1 : Rat)) by unfold x; dual_ring,
    sign_succ]
  unfold x
  dual_ring

private theorem S_fst (i j : Nat) : (S i j).1 = W j i := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [S, binomDual, W, U_diag, dmul, ofRat, done, Rat.mul_one]
    | succ i => rw [S_base]; simp [W, U]
  | succ j ih =>
    cases i with
    | zero => simp [S, binomDual, W, U, dmul, ofRat, done, Rat.mul_one]
    | succ i =>
      rw [S_step, W_pascal]
      simp only [dadd, dmul, ofRat, ih]
      grind

private theorem S_diff (i j : Nat) :
    diff j (fun k => (S i k).2) = if j < i then -1 / (↑(i-j) : Rat) else 0 := by
  induction j generalizing i with
  | zero =>
    rw [diff_zero]
    cases i with
    | zero => simp [S, dmul, ofRat, binomDual, done]; grind
    | succ i => rw [S_base, ite_eq_left (by omega), Nat.sub_zero]; simp only; grind
  | succ j ih =>
    cases i with
    | zero =>
      simp only [S, binomDual]
      rw [diff_const, ite_eq_right (by omega), ite_eq_right (by omega)]
    | succ i =>
      rw [diff_step, show (fun k => (S (i+1) k).2 - (S (i+1) (k+1)).2) =
        fun k => (S i k).2 by
          funext k; rw [S_step]; simp only [dadd, dmul, ofRat]; grind, ih]
      simp

private theorem transform (a n i j : Nat) (hi : i < n) :
    (mm n (U a) (mass a) i j,
     mm n (U a) (moment a) i j - harm (a+j) * mm n (U a) (mass a) i j) = S i j := by
  unfold mm
  rw [← sum_lin, ← transformD a i j]
  have cut (f : Nat → Rat) (hz : ∀ k, i < k → f k = 0) :
      sumQ f n = sumQ f (i+1) := sum_cut hi hz
  rw [cut _ (by intro k hk; simp [U, Nat.not_le.mpr hk, Rat.zero_mul]),
      cut (fun k => U a i k * moment a k j - harm (a+j) * (U a i k * mass a k j))
        (by intro k hk; simp [U, Nat.not_le.mpr hk, Rat.zero_mul, Rat.mul_zero, Rat.sub_self])]
  apply Prod.ext <;> apply sum_congr <;> intro k _ <;>
    simp only [binomDual_nat_eps, dmul, ofRat, moment, mass,
      show a+k+j = a+j+k by omega] <;> grind

theorem mass_congruence (a n : Nat) :
    EqN n (mm n (mm n (U a) (mass a)) (tr W)) ident := by
  intro i j hi hj
  rw [show ident i j = ident j i by simp [ident, eq_comm], ← W_involution n j i hj hi]
  apply sum_congr
  intro k _
  have h := congrArg Prod.fst (transform a n i k hi)
  simp only [S_fst] at h
  rw [h, tr, Rat.mul_comm]

theorem harmonic_congruence (a n : Nat) :
    EqN n (mm n (mm n (U a) (moment a)) (tr W)) (kernel a) := by
  intro i j hi hj
  have h : mm n (mm n (U a) (moment a)) (tr W) i j =
      diff j (fun k => (S i k).2) + upper a i j := by
    unfold upper diff
    rw [← sum_add]
    change sumQ (fun k => mm n (U a) (moment a) i k * W j k) n = _
    rw [sum_cut (m := j+1) hj]
    · apply sum_congr
      intro k _
      have p := congrArg Prod.fst (transform a n i k hi)
      have q := congrArg Prod.snd (transform a n i k hi)
      simp only [S_fst] at p q
      grind
    · intro k hk; simp [W, U, show ¬ k ≤ j by omega, Rat.mul_zero]
  rw [h, S_diff, kernel]
  by_cases hj' : j < i
  · rw [ite_eq_left hj', ite_eq_right (by omega), ite_eq_left hj',
        upper, weighted_lt i j hj', Rat.add_zero]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj')
  rw [ite_eq_right hj', Rat.zero_add, upper_entry, ite_eq_right hj']
  simp

def pencil (a : Nat) (t : Rat) : Mat := fun i j => moment a i j - t * mass a i j
def subScalar (K : Mat) (t : Rat) : Mat := fun i j => K i j - if i = j then t else 0

theorem pencil_congruence (a n : Nat) (t : Rat) :
    EqN n (mm n (mm n (U a) (pencil a t)) (tr W)) (subScalar (kernel a) t) := by
  intro i j hi hj
  have p (i k : Nat) : mm n (U a) (pencil a t) i k =
      mm n (U a) (moment a) i k - t * mm n (U a) (mass a) i k := by
    unfold mm
    rw [← sum_lin]
    apply sum_congr
    intro r _
    unfold pencil
    grind
  rw [subScalar, ← harmonic_congruence a n i j hi hj,
    show (if i = j then t else 0) = t * ident i j by unfold ident; split <;> grind,
    ← mass_congruence a n i j hi hj]
  unfold mm
  rw [← sum_lin]
  apply sum_congr
  intro k _
  have := p i k
  unfold mm at this
  grind

/-! ### Laplace expansion

The continuation receives a selected column and the list with that occurrence
deleted. Passing over a column reverses the sign. -/

abbrev Row := Nat → Rat

def pick : List Nat → (Nat → List Nat → Rat) → Rat
  | [], _ => 0
  | x::xs, f => f x xs - pick xs (fun y ys => f y (x::ys))

def lap : List Row → List Nat → Rat
  | [], cs => if cs = [] then 1 else 0
  | f::fs, cs => pick cs (fun j js => f j * lap fs js)

def minor (A : Mat) (rs cs : List Nat) := lap (rs.map A) cs
def det (n : Nat) (A : Mat) := minor A (List.range n) (List.range n)

private theorem pick_congr {cs : List Nat} {f g : Nat → List Nat → Rat}
    (h : ∀ j js, j ∈ cs → (∀ k, k ∈ js → k ∈ cs) → f j js = g j js) :
    pick cs f = pick cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [pick, pick, h x xs (by simp) (fun _ hk => List.mem_cons_of_mem _ hk)]
    apply congrArg (_ - ·)
    apply ih
    intro j js hj hs
    apply h j (x::js) (by simp [hj])
    intro k hk
    simp only [List.mem_cons] at hk ⊢
    exact hk.imp_right (hs k)

private theorem pick_lin (cs : List Nat) (f g : Nat → List Nat → Rat) (c : Rat) :
    pick cs (fun j js => f j js + c * g j js) = pick cs f + c * pick cs g := by
  induction cs generalizing f g with
  | nil => simp only [pick]; grind
  | cons x xs ih =>
    rw [pick, pick, pick, ih (fun j js => f j (x::js)) (fun j js => g j (x::js))]
    grind

private theorem pick_scale (cs : List Nat) (f : Nat → List Nat → Rat) (c : Rat) :
    pick cs (fun j js => c * f j js) = c * pick cs f := by
  induction cs generalizing f with
  | nil => simp only [pick]; grind
  | cons x xs ih => rw [pick, pick, ih (fun j js => f j (x::js))]; grind

private theorem pick_sub (cs : List Nat) (f g : Nat → List Nat → Rat) :
    pick cs (fun j js => f j js - g j js) = pick cs f - pick cs g := by
  induction cs generalizing f g with
  | nil => simp only [pick]; grind
  | cons x xs ih =>
    rw [pick, pick, pick, ih (fun j js => f j (x::js)) (fun j js => g j (x::js))]
    grind

private theorem pick_zero (cs : List Nat) : pick cs (fun _ _ => 0) = 0 := by
  induction cs <;> simp_all [pick, Rat.sub_self]

/-- Two deletions from the same list anticommute. -/
private theorem pick_swap (cs : List Nat) (f : Nat → Nat → List Nat → Rat) :
    pick cs (fun i is => pick is (fun j js => f i j js)) =
    -pick cs (fun j js => pick js (fun i is => f i j is)) := by
  induction cs generalizing f with
  | nil => simp only [pick]; grind
  | cons x xs ih =>
    simp only [pick, pick_sub]
    have := ih (fun i j js => f i j (x::js))
    grind

/-- Independent deletions commute. -/
private theorem pick_comm (rs cs : List Nat) (f : Nat → List Nat → Nat → List Nat → Rat) :
    pick rs (fun i is => pick cs (fun j js => f i is j js)) =
    pick cs (fun j js => pick rs (fun i is => f i is j js)) := by
  induction rs generalizing f with
  | nil => simp only [pick, pick_zero]
  | cons x xs ih =>
    simp only [pick, pick_sub]
    rw [ih (fun i is j js => f i (x::is) j js)]

theorem lap_row_linear (pre suf : List Row) (cs : List Nat) (f g : Row) (c : Rat) :
    lap (pre ++ (fun j => f j + c * g j) :: suf) cs =
    lap (pre ++ f::suf) cs + c * lap (pre ++ g::suf) cs := by
  induction pre generalizing cs with
  | nil =>
    simp only [List.nil_append, lap]
    rw [← pick_lin]
    apply pick_congr
    intros; grind
  | cons x xs ih =>
    simp only [List.cons_append, lap, ih]
    rw [← pick_lin]
    apply pick_congr
    intros; grind

theorem lap_row_scale (pre suf : List Row) (cs : List Nat) (f : Row) (c : Rat) :
    lap (pre ++ (fun j => c * f j) :: suf) cs = c * lap (pre ++ f::suf) cs := by
  induction pre generalizing cs with
  | nil =>
    simp only [List.nil_append, lap]
    rw [← pick_scale]
    apply pick_congr
    intros; grind
  | cons x xs ih =>
    simp only [List.cons_append, lap, ih]
    rw [← pick_scale]
    apply pick_congr
    intros; grind

theorem lap_swap (pre suf : List Row) (cs : List Nat) (f g : Row) :
    lap (pre ++ f::g::suf) cs = -lap (pre ++ g::f::suf) cs := by
  induction pre generalizing cs with
  | nil =>
    simp only [List.nil_append, lap, ← pick_scale]
    rw [pick_swap cs (fun i j js => f i * (g j * lap suf js))]
    apply congrArg Neg.neg
    apply pick_congr
    intros
    apply pick_congr
    intros; grind
  | cons x xs ih =>
    simp only [List.cons_append, lap, ih]
    rw [show ∀ q : Rat, -q = -1*q from fun _ => by grind, ← pick_scale]
    apply pick_congr
    intros; grind

theorem lap_repeated (pre suf : List Row) (cs : List Nat) (f : Row) (h : f ∈ pre) :
    lap (pre ++ f::suf) cs = 0 := by
  rw [← List.reverse_reverse pre] at h ⊢
  generalize pre.reverse = l at h ⊢
  induction l generalizing suf with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.reverse_cons] at h ⊢
    simp only [List.mem_append, List.mem_singleton] at h
    simp only [List.append_assoc, List.singleton_append]
    rw [lap_swap xs.reverse suf cs x f]
    rcases h with h|rfl
    · rw [ih _ h]; grind
    · have := lap_swap xs.reverse suf cs f f
      grind

theorem minor_row (A : Mat) (r : Nat) (rs cs : List Nat) :
    minor A (r::rs) cs = pick cs (fun j js => A r j * minor A rs js) := rfl

theorem minor_col (A : Mat) (c : Nat) (rs cs : List Nat) :
    minor A rs (c::cs) = pick rs (fun i is => A i c * minor A is cs) := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    rw [minor_row, pick, pick]
    apply congrArg (A r c * minor A rs cs - ·)
    simp only [ih, minor_row, ← pick_scale]
    rw [pick_comm cs rs (fun j js i is => A r j * (A i c * minor A is js))]
    apply pick_congr
    intros
    apply pick_congr
    intros; grind

theorem minor_transpose (A : Mat) (rs cs : List Nat) :
    minor A rs cs = minor (tr A) cs rs := by
  induction rs generalizing cs with
  | nil => cases cs <;> rfl
  | cons r rs ih =>
    rw [minor_row, minor_col]
    apply pick_congr
    intro j js _ _
    rw [ih, tr]

theorem det_transpose (n : Nat) (A : Mat) : det n (tr A) = det n A :=
  (minor_transpose A _ _).symm

theorem minor_congr {A B : Mat} {rs cs : List Nat}
    (h : ∀ i j, i ∈ rs → j ∈ cs → A i j = B i j) :
    minor A rs cs = minor B rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    rw [minor_row, minor_row]
    apply pick_congr
    intro j js hj hs
    rw [h r j (by simp) hj, ih (cs := js)]
    exact fun i k hi hk => h i k (List.mem_cons_of_mem _ hi) (hs k hk)

theorem det_congr {n : Nat} {A B : Mat} (h : EqN n A B) : det n A = det n B :=
  minor_congr fun i j hi hj => h i j (List.mem_range.mp hi) (List.mem_range.mp hj)

private theorem lap_row_sum (pre suf : List Row) (cs : List Nat) (A : Mat)
    (f : Row) (n : Nat) :
    lap (pre ++ (fun j => sumQ (fun k => f k * A k j) n) :: suf) cs =
    sumQ (fun k => f k * lap (pre ++ A k :: suf) cs) n := by
  induction n with
  | zero =>
    simp only [sumQ]
    have h := lap_row_scale pre suf cs f 0
    simpa only [Rat.zero_mul] using h
  | succ n ih =>
    simp only [sumQ]
    rw [lap_row_linear pre suf cs (fun j => sumQ (fun k => f k * A k j) n) (A n), ih]

def diagProd (L : Mat) : Nat → Rat
  | 0 => 1
  | n+1 => diagProd L n * L n n

def Lower (n : Nat) (L : Mat) : Prop := ∀ i j, i < j → j < n → L i j = 0

/-- Expand the last transformed row first. All earlier rows already occur
in the prefix, so only its diagonal coefficient contributes. -/
theorem det_lower_mul (n : Nat) (L A : Mat) (hl : Lower n L) :
    det n (mm n L A) = diagProd L n * det n A := by
  let cs := List.range n
  have step (m : Nat) (hm : m ≤ n) (tail : List Row) :
      lap ((List.range m).map (mm n L A) ++ tail) cs =
      diagProd L m * lap ((List.range m).map A ++ tail) cs := by
    induction m generalizing tail with
    | zero => rw [diagProd, Rat.one_mul]; rfl
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, diagProd]
      rw [ih (by omega)]
      unfold mm
      rw [lap_row_sum _ _ _ A (L m), sum_cut_lt (m := m+1) hm]
      · rw [sumQ]
        have z : sumQ (fun k => L m k * lap ((List.range m).map A ++ A k :: tail) cs) m = 0 := by
          rw [← sum_zero m]
          apply sum_congr
          intro k hk
          rw [lap_repeated _ _ _ _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩),
            Rat.mul_zero]
        rw [z, Rat.zero_add, Rat.mul_assoc]
      · intro k hk hn
        rw [hl m k hk hn, Rat.zero_mul]
  simpa only [List.append_nil, det, minor, cs] using step n (Nat.le_refl _) []

private theorem pick_vanish {cs : List Nat} {f : Nat → List Nat → Rat}
    (h : ∀ j js, j ∈ cs → f j js = 0) : pick cs f = 0 :=
  (pick_congr (g := fun _ _ => 0) (fun j js hj _ => h j js hj)).trans (pick_zero _)

theorem det_ident (n : Nat) : det n ident = 1 := by
  have h (m s : Nat) : minor ident (List.range' s m) (List.range' s m) = 1 := by
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_succ, minor_row, pick, ih, pick_vanish]
      · simp [ident, Rat.mul_one]; grind
      · intro j js hj
        obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hj
        rw [ident, ite_eq_right (by omega), Rat.zero_mul]
  unfold det
  rw [List.range_eq_range', h]

theorem det_lower (n : Nat) (L : Mat) (hl : Lower n L) : det n L = diagProd L n := by
  have e : EqN n (mm n L ident) L := by
    intro i j _ hj
    unfold mm
    rw [sum_cut (m := j+1) hj, sumQ]
    · have z : sumQ (fun k => L i k * ident k j) j = 0 := by
        rw [← sum_zero j]
        apply sum_congr
        intro k hk
        rw [ident, ite_eq_right (by omega), Rat.mul_zero]
      rw [z, ident, ite_eq_left rfl, Rat.mul_one, Rat.zero_add]
    · intro k hk
      rw [ident, ite_eq_right (by omega), Rat.mul_zero]
  rw [← det_congr e, det_lower_mul n L ident hl, det_ident, Rat.mul_one]

theorem det_unit_lower (n : Nat) (L : Mat) (hl : Lower n L)
    (hu : ∀ i, i < n → L i i = 1) : det n L = 1 := by
  rw [det_lower n L hl]
  suffices ∀ m, m ≤ n → diagProd L m = 1 from this n (Nat.le_refl _)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih => rw [diagProd, hu m hm, Rat.mul_one, ih (by omega)]

theorem det_upper (n : Nat) (A : Mat) (h : Lower n (tr A)) :
    det n A = diagProd A n := by
  rw [← det_transpose, det_lower n _ h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [diagProd, diagProd, ih]; rfl

theorem det_unit_upper (n : Nat) (A : Mat) (h : Lower n (tr A))
    (hu : ∀ i, i < n → A i i = 1) : det n A = 1 := by
  rw [← det_transpose, det_unit_lower n _ h hu]

theorem det_right (n : Nat) (L A : Mat) (hl : Lower n L) :
    det n (mm n A (tr L)) = diagProd L n * det n A := by
  have e : tr (mm n A (tr L)) = mm n L (tr A) := by
    funext i j
    apply sum_congr
    intro k _
    exact Rat.mul_comm _ _
  rw [← det_transpose, e, det_lower_mul n L (tr A) hl, det_transpose]

theorem U_lower (a n : Nat) : Lower n (U a) := by
  intro i j hij _
  rw [U, ite_eq_right (by omega)]

theorem pencil_det (a n : Nat) (t : Rat) :
    det n (pencil a t) = det n (subScalar (kernel a) t) := by
  have signs : diagProd W n * diagProd (U a) n = 1 := by
    induction n with
    | zero => rw [diagProd, diagProd, Rat.mul_one]
    | succ n ih =>
      rw [diagProd, diagProd, U_diag, show W n n = sign n from U_diag 0 n]
      have := sign_sq n
      grind
  rw [← det_congr (pencil_congruence a n t), det_right n W _ (U_lower 0 n),
    det_lower_mul n _ _ (U_lower a n), ← Rat.mul_assoc, signs, Rat.one_mul]

/-! ### Pairing consecutive sizes -/

def pair2 (a b : Rat) : Mat := fun i j =>
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a)

theorem pair2_det (a b : Rat) : det 2 (pair2 a b) = a^2 + b^2 := by
  simp [det, minor, List.range_succ, lap, pick, pair2]
  grind

private theorem square_pos (a : Rat) (h : a ≠ 0) : 0 < a^2 := by
  by_cases hp : 0 < a
  · exact Rat.pow_pos hp
  have := Rat.pow_pos (n := 2) (show 0 < -a by grind)
  grind

theorem paired_pos (a b : Rat) (h : a ≠ 0 ∨ b ≠ 0) : 0 < a^2 + b^2 := by
  by_cases ha : a = 0
  · have := square_pos b (h.resolve_left (by grind))
    grind
  have := square_pos a ha
  by_cases hb : b = 0
  · grind
  have := square_pos b hb
  grind

theorem pair2_nonzero (a b : Rat) (h : a ≠ 0 ∨ b ≠ 0) : det 2 (pair2 a b) ≠ 0 := by
  rw [pair2_det]
  have := paired_pos a b h
  grind

/-- Exchange two rows across an arbitrary intervening list. -/
theorem lap_exchange (pre mid suf : List Row) (cs : List Nat) (f g : Row) :
    lap (pre ++ f :: (mid ++ g :: suf)) cs = -lap (pre ++ g :: (mid ++ f :: suf)) cs := by
  induction mid generalizing pre with
  | nil => exact lap_swap pre suf cs f g
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [lap_swap pre _ cs f x, lap_swap pre _ cs g x]
    have h := ih (pre ++ [x])
    simp only [List.append_assoc, List.singleton_append] at h
    grind

private theorem pick_length {cs : List Nat} {f g : Nat → List Nat → Rat}
    (h : ∀ j js, js.length + 1 = cs.length → f j js = g j js) :
    pick cs f = pick cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [pick, pick, h x xs rfl]
    apply congrArg (g x xs - ·)
    apply ih
    intro j js hj
    exact h j (x::js) (by simp [hj])

private theorem pick_append (cs ds : List Nat) (f : Nat → List Nat → Rat)
    (hz : ∀ j js, j ∈ ds → f j js = 0) :
    pick (cs ++ ds) f = pick cs (fun j js => f j (js ++ ds)) := by
  induction cs generalizing f with
  | nil => exact pick_vanish hz
  | cons x xs ih =>
    rw [List.cons_append, pick, pick, ih _ (fun j js hj => hz j (x::js) hj)]
    rfl

private theorem lap_append (fs gs : List Row) (cs ds : List Nat)
    (hl : cs.length = fs.length) (hz : ∀ f, f ∈ fs → ∀ j, j ∈ ds → f j = 0) :
    lap (fs ++ gs) (cs ++ ds) = lap fs cs * lap gs ds := by
  induction fs generalizing cs with
  | nil =>
    have : cs = [] := by simpa using hl
    subst cs
    simp [lap, Rat.one_mul]
  | cons f fs ih =>
    rw [List.cons_append, lap, lap, pick_append]
    · rw [Rat.mul_comm (pick cs _), ← pick_scale]
      apply pick_length
      intro j js hj
      rw [ih js (by simp at hl; omega) (fun g hg => hz g (by simp [hg]))]
      grind
    · intro j js hj
      rw [hz f (by simp) j hj, Rat.zero_mul]

private theorem pick_map (f : Nat → List Nat → Rat) (s : Nat → Nat) (cs : List Nat) :
    pick (cs.map s) f = pick cs (fun j js => f (s j) (js.map s)) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, pick, pick, ih]
    rfl

private theorem lap_map (A B : Mat) (s : Nat → Nat) (rs cs : List Nat)
    (h : ∀ i j, i ∈ rs → j ∈ cs → A i (s j) = B i j) :
    lap (rs.map A) (cs.map s) = minor B rs cs := by
  induction rs generalizing cs with
  | nil => cases cs <;> rfl
  | cons r rs ih =>
    rw [List.map_cons, lap, pick_map, minor_row]
    apply pick_congr
    intro j js hj hs
    rw [h r j (by simp) hj, ih js]
    exact fun i k hi hk => h i k (by simp [hi]) (hs k hk)

/-- Block triangular factorization, allowing an arbitrary lower left corner. -/
theorem det_block_lower (m n : Nat) (X A B : Mat)
    (ha : EqN m X A)
    (hb : ∀ i j, i < n → j < n → X (m+i) (m+j) = B i j)
    (hz : ∀ i j, i < m → j < n → X i (m+j) = 0) :
    det (m+n) X = det m A * det n B := by
  unfold det minor
  rw [List.range_add, List.map_append, List.map_map, lap_append]
  · rw [lap_map (X ∘ (m+·)) B (m+·) _ _ (fun i j hi hj =>
        hb i j (List.mem_range.mp hi) (List.mem_range.mp hj))]
    exact congrArg (· * det n B) (det_congr ha)
  · simp
  · intro f hf k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact hz i j (List.mem_range.mp hi) (List.mem_range.mp hj)

theorem det_block_upper (m n : Nat) (X A B : Mat)
    (ha : EqN m X A)
    (hb : ∀ i j, i < n → j < n → X (m+i) (m+j) = B i j)
    (hz : ∀ i j, i < n → j < m → X (m+i) j = 0) :
    det (m+n) X = det m A * det n B := by
  rw [← det_transpose, det_block_lower m n (tr X) (tr A) (tr B), det_transpose, det_transpose]
  · exact fun i j hi hj => ha j i hj hi
  · exact fun i j hi hj => hb j i hj hi
  · exact fun i j hi hj => hz j i hj hi

private def twoRows (n : Nat) (X : Mat) (f g : Row) : Mat := fun i j =>
  if i = n then f j else if i = n+1+n then g j else X i j

private theorem twoRows_det (n : Nat) (X : Mat) (f g : Row) :
    det (n+1+(n+1)) (twoRows n X f g) =
    lap ((List.range n).map X ++ f :: ((List.range n).map (fun i => X (n+1+i)) ++ [g]))
      (List.range (n+1+(n+1))) := by
  unfold det minor
  apply congrArg (lap · _)
  rw [List.range_add, List.map_append, List.map_map, List.range_succ (n := n),
    List.map_append, List.map_append]
  have a : (List.range n).map (twoRows n X f g) = (List.range n).map X := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    funext j
    simp [twoRows, show i ≠ n by omega, show i ≠ n+1+n by omega]
  have b : (List.range n).map (twoRows n X f g ∘ (n+1+·)) =
      (List.range n).map (fun i => X (n+1+i)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    funext j
    simp [twoRows, show n+1+i ≠ n by omega, show i ≠ n by omega]
  rw [a, b]
  simp
  constructor <;> funext j <;> simp [twoRows]

private def copies (m : Nat) (A : Mat) : Mat := fun i j =>
  if i < m then (if j < m then A i j else 0)
  else (if j < m then 0 else A (i-m) (j-m))

private def border (n : Nat) (A : Mat) : Mat := fun i j =>
  if i = n then ident n j else A i j

private theorem border_det (n : Nat) (A : Mat) : det (n+1) (border n A) = det n A := by
  rw [det_block_upper n 1 _ A ident, det_ident, Rat.mul_one]
  · intro i j hi hj; simp [border, show i ≠ n by omega]
  · intro i j hi hj
    rw [show i = 0 by omega, show j = 0 by omega]
    simp [border, ident]
  · intro i j hi hj
    rw [show i = 0 by omega]
    simp [border, ident, show n ≠ j by omega]

/-- Two copies of an (n+1)-square matrix with +1 and -1 coupling their last coordinates. -/
def paired (n : Nat) (A : Mat) : Mat :=
  let X := copies (n+1) A
  twoRows n X (fun j => X n j + ident (n+1+n) j)
    (fun j => X (n+1+n) j - ident n j)

private theorem twoRows_expand (n : Nat) (X : Mat) (u v w z : Row) :
    let D := fun f g => det (n+1+(n+1)) (twoRows n X f g)
    let p := fun j => u j + v j
    let q := fun j => w j - z j
    D p q = D u q + D p w - D u w + D z v := by
  dsimp only
  let pre := (List.range n).map X
  let mid := (List.range n).map (fun i => X (n+1+i))
  let cs := List.range (n+1+(n+1))
  have add (g : Row) := lap_row_linear pre (mid ++ [g]) cs u v 1
  have sub := lap_row_linear (pre ++ v::mid) [] cs w z (-1)
  have swap := lap_exchange pre mid [] cs v z
  have p := add w
  have q := add (fun j => w j - z j)
  simp only [List.append_assoc, List.cons_append, Rat.one_mul,
    show ∀ a b : Rat, a + -1 * b = a - b from fun _ _ => by grind] at sub p q
  simp only [twoRows_det]
  unfold pre mid cs at sub p q swap
  grind

theorem paired_det (n : Nat) (A : Mat) :
    det (n+1+(n+1)) (paired n A) = (det (n+1) A)^2 + (det n A)^2 := by
  let X := copies (n+1) A
  let u := X n
  let w := X (n+1+n)
  let v := ident (n+1+n)
  let z := ident n
  let D := fun f g => det (n+1+(n+1)) (twoRows n X f g)
  have lo (g : Row) (hg : ∀ j, j < n+1 → g (n+1+j) = A n j) :
      D u g = det (n+1) A * det (n+1) A := by
    apply det_block_lower
    · intro i j hi hj; simp [twoRows, u, X, copies, hi, hj, show i ≠ n+1+n by omega]; grind
    · intro i j hi hj
      by_cases e : i = n
      · subst i; simpa [twoRows, show n+1+n ≠ n by omega] using hg j hj
      simp [twoRows, X, copies, e, show n+1+i ≠ n by omega]; grind
    · intro i j hi hj
      simp [twoRows, u, X, copies, hi, show i ≠ n+1+n by omega]; grind
  have diag : D u w = det (n+1) A * det (n+1) A := by
    apply lo
    intro j _
    simp [w, X, copies]; grind
  have lower : D u (fun j => w j - z j) = det (n+1) A * det (n+1) A := by
    apply lo
    intro j _
    simp [w, z, X, copies, ident, show n ≠ n+1+j by omega]
    grind
  have upperBlock : D (fun j => u j + v j) w = det (n+1) A * det (n+1) A := by
    apply det_block_upper
    · intro i j hi hj
      simp [twoRows, u, v, X, copies, ident, hi, hj, show i ≠ n+1+n by omega,
        show n+1+n ≠ j by omega]; grind
    · intro i j hi hj
      simp [twoRows, w, X, copies, show n+1+i ≠ n by omega]; grind
    · intro i j hi hj
      simp [twoRows, w, X, copies, hj, show n+1+i ≠ n by omega]; grind
  have cross : D z v = det n A * det n A := by
    rw [← border_det n A]
    apply det_block_lower
    · intro i j hi hj
      simp [twoRows, z, border, X, copies, hi, hj, show i ≠ n+1+n by omega]
    · intro i j hi hj
      simp [twoRows, v, border, X, copies, ident, show n+1+i ≠ n by omega]; grind
    · intro i j hi hj
      simp [twoRows, z, X, copies, ident, hi, show n ≠ n+1+j by omega,
        show i ≠ n+1+n by omega]; grind
  change D (fun j => u j + v j) (fun j => w j - z j) = _
  have e := twoRows_expand n X u v w z
  dsimp only at e
  unfold D at *
  grind

def pairedPencil (n : Nat) (t : Rat) := paired n (subScalar (kernel 0) t)

theorem paired_pencil_det (n : Nat) (t : Rat) :
    det (n+1+(n+1)) (pairedPencil n t) =
      (det (n+1) (pencil 0 t))^2 + (det n (pencil 0 t))^2 := by
  rw [pairedPencil, paired_det, pencil_det, pencil_det]

theorem paired_pencil_pos (n : Nat) (t : Rat)
    (h : det (n+1) (pencil 0 t) ≠ 0 ∨ det n (pencil 0 t) ≠ 0) :
    0 < det (n+1+(n+1)) (pairedPencil n t) := by
  rw [paired_pencil_det]
  exact paired_pos _ _ h

/-! ### Exact checks -/

theorem kernel_zero (i j : Nat) :
    kernel 0 i j = if i = j then harm i else -1 / (↑(i-j + (j-i)) : Rat) := by
  unfold kernel
  split
  · rw [Nat.zero_add]
  · split
    · rw [Nat.sub_eq_zero_of_le (show j ≤ i by omega), Nat.add_zero]
    · rw [Nat.sub_eq_zero_of_le (show i ≤ j by omega), Nat.zero_add, binomQ_zero,
        binomQ_zero, Rat.mul_one]

/-- Conjugation by the alternating diagonal gives the literal inverse convention. -/
def literalKernel : Mat := fun i j => sign i * kernel 0 i j * sign j

theorem kernel_signs :
    kernel 0 0 1 = -1 ∧ kernel 0 0 2 = -1/2 ∧
    literalKernel 0 1 = 1 ∧ literalKernel 0 2 = -1/2 := by
  simp [literalKernel, kernel_zero, sign]
  grind

theorem shifted_upper : kernel 1 0 1 = -1/2 := by
  simp [kernel, binomQ]
  grind

theorem shifted_two :
    mm 2 (mm 2 (U 1) (moment 1)) (tr W) 0 1 = -1/2 :=
  (harmonic_congruence 1 2 0 1 (by decide) (by decide)).trans shifted_upper

theorem det_empty (A : Mat) : det 0 A = 1 := rfl

theorem pencil_three (t : Rat) :
    det 3 (pencil 0 t) = (-11 + 3*t + 10*t^2 - 4*t^3)/4 := by
  rw [pencil_det]
  simp [det, minor, List.range_succ, lap, pick, subScalar, kernel_zero, harm, sumQ]
  grind


/-! ### The size 2p regression

Represent a residue by an integer y and a witness for (x-y)/p with
denominator prime to p. This avoids choosing modular inverses. -/

def Residue (p : Nat) (x y : Rat) : Prop :=
  ∃ (z a : Int) (b : Nat), y = ↑z ∧ p.Coprime b ∧ (x-y)*b = (p : Rat)*a

private theorem res_int (p : Nat) (z : Int) : Residue p z z :=
  ⟨z, 0, 1, rfl, Nat.coprime_one_right _, by grind⟩

private theorem res_zero (p : Nat) : Residue p 0 0 := by
  simpa only [Rat.intCast_zero] using res_int p 0

private theorem res_one (p : Nat) : Residue p 1 1 := by
  simpa only [Rat.intCast_one] using res_int p 1

private theorem res_sub {p : Nat} {x y u v : Rat} (h : Residue p x y) (g : Residue p u v) :
    Residue p (x-u) (y-v) := by
  obtain ⟨z,a,b,rfl,hb,e⟩ := h
  obtain ⟨w,c,d,rfl,hd,f⟩ := g
  refine ⟨z-w, a*d-c*b, b*d, by grind, hb.mul_right hd, ?_⟩
  grind

private theorem res_mul {p : Nat} {x y u v : Rat} (h : Residue p x y) (g : Residue p u v) :
    Residue p (x*u) (y*v) := by
  obtain ⟨z,a,b,rfl,hb,e⟩ := h
  obtain ⟨w,c,d,rfl,hd,f⟩ := g
  refine ⟨z*w, a*w*d+c*z*b+p*a*c, b*d, by grind, hb.mul_right hd, ?_⟩
  grind

private theorem res_add {p : Nat} {x y u v : Rat} (h : Residue p x y) (g : Residue p u v) :
    Residue p (x+u) (y+v) := by
  obtain ⟨z,a,b,rfl,hb,e⟩ := h
  obtain ⟨w,c,d,rfl,hd,f⟩ := g
  refine ⟨z+w, a*d+c*b, b*d, by grind, hb.mul_right hd, ?_⟩
  grind

private theorem res_pick {p : Nat} {cs : List Nat} {f g : Nat → List Nat → Rat}
    (h : ∀ j js, j ∈ cs → (∀ k, k ∈ js → k ∈ cs) → Residue p (f j js) (g j js)) :
    Residue p (pick cs f) (pick cs g) := by
  induction cs generalizing f g with
  | nil => exact res_zero p
  | cons x xs ih =>
    rw [pick, pick]
    apply res_sub (h x xs (by simp) (fun _ hk => List.mem_cons_of_mem _ hk))
    apply ih
    intro j js hj hs
    apply h j (x::js) (by simp [hj])
    intro k hk
    simp only [List.mem_cons] at hk ⊢
    exact hk.imp_right (hs k)

theorem det_residue {p n : Nat} {A B : Mat}
    (h : ∀ i j, i < n → j < n → Residue p (A i j) (B i j)) :
    Residue p (det n A) (det n B) := by
  have aux (rs cs : List Nat) (hr : ∀ i, i ∈ rs → i < n) (hc : ∀ j, j ∈ cs → j < n) :
      Residue p (minor A rs cs) (minor B rs cs) := by
    induction rs generalizing cs with
    | nil => cases cs with
      | nil => exact res_one p
      | cons => exact res_zero p
    | cons i rs ih =>
      rw [minor_row, minor_row]
      apply res_pick
      intro j js hj hs
      exact res_mul (h i j (hr i (by simp)) (hc j hj))
        (ih js (fun k hk => hr k (by simp [hk])) (fun k hk => hc k (hs k hk)))
  exact aux _ _ (fun _ => List.mem_range.mp) (fun _ => List.mem_range.mp)

/-- The reduced matrix has off-diagonal pairs (i,p+i) with coefficient -1,
and a diagonal 1 on the second half. -/
def pairedReduction (p : Nat) : Mat := fun i j =>
  if i = j then (if i < p then 0 else 1)
  else if i-j + (j-i) = p then -1 else 0

private theorem lap_halves (pre mid : List Row) (cs : List Nat)
    (fs gs : List Row) (h : fs.length = gs.length) :
    lap (pre ++ fs ++ mid ++ gs) cs = sign fs.length * lap (pre ++ gs ++ mid ++ fs) cs := by
  induction fs generalizing pre mid gs with
  | nil =>
    have : gs = [] := by simpa using h.symm
    simp [this, Rat.one_mul]
  | cons f fs ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have s := lap_exchange pre (fs ++ mid) gs cs f g
      have t := ih (pre ++ [g]) (mid ++ [f]) gs h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
        sign_succ] at s t ⊢
      grind

private theorem det_halves (p : Nat) (A : Mat) :
    det (p+p) A = sign p * det (p+p) (fun i => if i < p then A (p+i) else A (i-p)) := by
  let B := fun i => if i < p then A (p+i) else A (i-p)
  have a : (List.range p).map B = (List.range p).map (A ∘ (p+·)) := by
    apply List.map_congr_left
    intro i hi
    simp [B, List.mem_range.mp hi]
  have b : (List.range p).map (B ∘ (p+·)) = (List.range p).map A := by
    apply List.map_congr_left
    intro i _
    simp [B, show ¬ p+i < p by omega]
  have s := lap_halves [] [] (List.range (p+p)) ((List.range p).map A)
    ((List.range p).map (A ∘ (p+·))) (by simp)
  change det (p+p) A = sign p * det (p+p) B
  simp only [det, minor, List.range_add, List.map_append, List.map_map, a, b,
    List.nil_append, List.append_nil, List.length_map, List.length_range] at s ⊢
  exact s

theorem pairedReduction_det (p : Nat) : det (p+p) (pairedReduction p) = sign p := by
  let D : Mat := fun i j => if i = j then -1 else 0
  have d : det p D = sign p := by
    rw [det_lower p D (by intro i j hij _; simp [D, show i ≠ j by omega])]
    induction p with
    | zero => rfl
    | succ p ih => rw [diagProd, ih, sign_succ]; simp [D]; grind
  rw [det_halves, det_block_upper p p _ D D, d, sign_sq, Rat.mul_one]
  · intro i j hi hj
    simp only [ite_eq_left hi, pairedReduction, D]
    grind
  · intro i j hi hj
    simp only [ite_eq_right (show ¬ p+i < p by omega), Nat.add_sub_cancel_left, pairedReduction, D]
    grind
  · intro i j hi hj
    simp only [ite_eq_right (show ¬ p+i < p by omega), Nat.add_sub_cancel_left, pairedReduction]
    grind

/-- Primality in divisor form, with no dependence on a number theory library. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem small_coprime {p k : Nat} (hp : Prime p) (hk : 0 < k)
    (hlt : k < p+p) (hne : k ≠ p) : p.Coprime k := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h|h
  · exact h
  have e : p ∣ k := h ▸ Nat.gcd_dvd_right p k
  have := Nat.le_of_dvd hk e
  have := Nat.le_of_dvd (show 0 < k-p by omega) (Nat.dvd_sub e (Nat.dvd_refl p))
  omega

private theorem res_recip {p k : Nat} (hp : Prime p) (hk : 0 < k) (hlt : k < p+p) :
    Residue p (↑p * (1 / (k : Rat))) (if k = p then 1 else 0) := by
  have : (k : Rat) ≠ 0 := fun e => (Nat.ne_of_gt hk) (Rat.natCast_eq_zero_iff.mp e)
  split
  · subst k
    rw [show (p : Rat) * (1 / ↑p) = 1 by grind]
    exact res_one p
  · rename_i hne
    exact ⟨0, 1, k, by grind, small_coprime hp hk hlt hne, by grind⟩

private theorem res_harm {p : Nat} (hp : Prime p) (i : Nat) (hi : i < p+p) :
    Residue p (p * harm i) (if i < p then 0 else 1) := by
  induction i with
  | zero =>
    have := hp.1
    rw [ite_eq_left (by omega), show harm 0 = 0 by rfl, Rat.mul_zero]
    exact res_zero p
  | succ i ih =>
    have e := res_add (ih (by omega)) (res_recip (k := i+1) hp (by omega) hi)
    rw [show (if i < p then (0 : Rat) else 1) + (if i+1 = p then 1 else 0) =
        (if i+1 < p then 0 else 1) by grind] at e
    rw [harm_step, Rat.mul_add]
    rw [Rat.natCast_add, show (↑(1:Nat) : Rat) = 1 by rfl] at e
    exact e

theorem kernel_residue {p : Nat} (hp : Prime p) (i j : Nat) (hi : i < p+p) (hj : j < p+p) :
    Residue p (p * kernel 0 i j) (pairedReduction p i j) := by
  rw [kernel_zero, pairedReduction]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
    exact res_harm hp i hi
  rw [ite_eq_right h, ite_eq_right h]
  have e := res_sub (res_zero p)
    (res_recip (k := i-j+(j-i)) hp (by omega) (by omega))
  rw [show (0 : Rat) - p * (1 / (↑(i-j+(j-i)) : Rat)) =
        p * (-1 / (↑(i-j+(j-i)) : Rat)) by grind,
      show (0 : Rat) - (if i-j+(j-i) = p then 1 else 0) =
        (if i-j+(j-i) = p then -1 else 0) by grind] at e
  exact e

theorem det_scale (n : Nat) (c : Rat) (A : Mat) :
    det n (fun i j => c * A i j) = c^n * det n A := by
  have aux (rs cs : List Nat) : minor (fun i j => c * A i j) rs cs =
      c^rs.length * minor A rs cs := by
    induction rs generalizing cs with
    | nil => cases cs <;> simp [minor, lap] <;> grind
    | cons i rs ih =>
      rw [minor_row, minor_row, List.length_cons, Rat.pow_succ, ← pick_scale]
      apply pick_congr
      intro j js _ _
      rw [ih]
      grind
  unfold det
  rw [aux, List.length_range]

/-- The scaled determinant has residue (-1)^p. The proof also works for p = 2. -/
theorem paired_prime_regression {p : Nat} (hp : Prime p) :
    Residue p ((p : Rat)^(2*p) * det (2*p) (kernel 0)) ((-1 : Rat)^p) := by
  rw [Nat.two_mul, ← det_scale]
  change Residue p _ (sign p)
  rw [← pairedReduction_det]
  exact det_residue (kernel_residue hp)

theorem paired_odd_prime {p : Nat} (hp : Prime p) (ho : p % 2 = 1) :
    Residue p ((p : Rat)^(2*p) * det (2*p) (kernel 0)) (-1) := by
  have e : sign p = -1 := by
    rw [show p = p/2+p/2+1 by omega, sign_succ, sign_add, sign_sq]
  rw [← e]
  exact paired_prime_regression hp

end ATG.Arithmetic.GammaDeterminant
