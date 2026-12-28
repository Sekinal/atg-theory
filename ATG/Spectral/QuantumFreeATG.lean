import Std

/-! Chapter XXVIII. Integral moment, commutator and flattening certificates. -/
namespace ATG.Spectral.QuantumFreeATG

def fact : Nat → Nat
  | 0 => 1
  | m+1 => (m+1) * fact m

/-- The product of the first m odd numbers. -/
def doubleFact : Nat → Nat
  | 0 => 1
  | m+1 => (2*m+1) * doubleFact m

/-- Pascal's recursion in the two step counts. -/
def paths : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => paths a (b+1) + paths (a+1) b

def centralBinom (m : Nat) := paths m m

/-- Subtract the reflected paths that cross below the diagonal. -/
def catalan : Nat → Nat
  | 0 => 1
  | m+1 => centralBinom (m+1) - paths (m+2) m

theorem fact_succ (m : Nat) : fact (m+1) = (m+1) * fact m := rfl

theorem fact_pos (m : Nat) : 0 < fact m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

theorem doubleFact_pos (m : Nat) : 0 < doubleFact m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem paths_fact (a b : Nat) : fact a * fact b * paths a b = fact (a+b) := by
  induction a generalizing b with
  | zero => simp [paths, fact]
  | succ a ih =>
    induction b with
    | zero => simp [paths, fact]
    | succ b jh =>
      rw [paths, Nat.mul_add]
      calc
        _ = (a+1) * (fact a * fact (b+1) * paths a (b+1)) +
            (b+1) * (fact (a+1) * fact b * paths (a+1) b) := by
              simp only [fact]
              ac_rfl
        _ = _ := by
          rw [ih, jh, show a+1+b = a+(b+1) by omega, ← Nat.add_mul,
              show a+1+(b+1) = a+(b+1)+1 by omega, fact]

theorem catalan_central (m : Nat) : (m+1) * catalan m = centralBinom m := by
  cases m with
  | zero => simp [catalan, centralBinom, paths]
  | succ m =>
    have h : (m+2) * paths (m+2) m = (m+1) * centralBinom (m+1) := by
      apply Nat.mul_left_cancel (Nat.mul_pos (fact_pos (m+1)) (fact_pos m))
      unfold centralBinom
      calc
        _ = fact (m+2) * fact m * paths (m+2) m := by rw [fact_succ (m+1)]; ac_rfl
        _ = fact (m+1) * fact (m+1) * paths (m+1) (m+1) := by
          rw [paths_fact, paths_fact, show m+2+m = m+1+(m+1) by omega]
        _ = _ := by rw [fact_succ m]; ac_rfl
    rw [catalan, Nat.mul_sub, h, Nat.succ_mul (m+1), Nat.add_sub_cancel_left]

theorem even_fact (m : Nat) : fact (m+m) = fact m * (2^m * doubleFact m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m+1+(m+1) = m+m+1+1 by omega, fact, fact, ih, doubleFact,
        Nat.pow_succ, fact_succ m, show m+m+1+1 = 2*(m+1) by omega,
        show m+m+1 = 2*m+1 by omega]
    ac_rfl

theorem catalan_factorial (m : Nat) :
    (m+1) * fact m * catalan m = 2^m * doubleFact m := by
  apply Nat.mul_left_cancel (fact_pos m)
  calc
    _ = fact m * fact m * ((m+1) * catalan m) := by ac_rfl
    _ = _ := by rw [catalan_central, centralBinom, paths_fact, even_fact]

theorem moment_ratio (m : Nat) :
    fact (m+1) * catalan m = 2^m * doubleFact m := by
  rw [fact, catalan_factorial]

theorem pow_le_fact (m : Nat) : 2^m ≤ fact (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_comm, fact_succ (m+1)]
    exact Nat.mul_le_mul (by omega) ih

theorem catalan_le_doubleFact (m : Nat) : catalan m ≤ doubleFact m := by
  apply Nat.le_of_mul_le_mul_left _ (fact_pos (m+1))
  rw [moment_ratio]
  exact Nat.mul_le_mul_right _ (pow_le_fact m)

theorem catalan_lt_doubleFact (m : Nat) (hm : 2 ≤ m) : catalan m < doubleFact m := by
  cases m with
  | zero => omega
  | succ n =>
    apply Nat.lt_of_mul_lt_mul_left (a := fact (n+2))
    rw [moment_ratio]
    apply Nat.mul_lt_mul_of_pos_right _ (doubleFact_pos _)
    rw [Nat.pow_succ, Nat.mul_comm, fact_succ (n+1)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 2 < n+2)
      (Nat.pow_pos (by decide))) (Nat.mul_le_mul_left _ (pow_le_fact n))

/-- The unrooted ratios decrease strictly after m = 1. -/
theorem ratio_decay (m : Nat) (hm : 0 < m) :
    catalan (m+1) * doubleFact m < catalan m * doubleFact (m+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a := fact (m+2))
  rw [← Nat.mul_assoc, moment_ratio, Nat.pow_succ, ← Nat.mul_assoc (fact (m+2)),
      fact_succ (m+1), Nat.mul_assoc (m+2), moment_ratio]
  have h := Nat.mul_lt_mul_of_pos_right (by omega : 2 < m+2)
    (Nat.mul_pos (Nat.pow_pos (a := 2) (n := m) (by decide))
      (Nat.mul_pos (doubleFact_pos m) (doubleFact_pos (m+1))))
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-! ## Gaussian integers and the Pauli calculation -/

abbrev GI := Int × Int
def plus (z w : GI) : GI := (z.1 + w.1, z.2 + w.2)
def minus (z w : GI) : GI := (z.1 - w.1, z.2 - w.2)
def times (z w : GI) : GI := (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
def conj (z : GI) : GI := (z.1, -z.2)

structure Mat where
  a : GI
  b : GI
  c : GI
  d : GI
  deriving DecidableEq

def mul (x y : Mat) : Mat :=
  ⟨plus (times x.a y.a) (times x.b y.c), plus (times x.a y.b) (times x.b y.d),
   plus (times x.c y.a) (times x.d y.c), plus (times x.c y.b) (times x.d y.d)⟩

def dagger (x : Mat) : Mat := ⟨conj x.a, conj x.c, conj x.b, conj x.d⟩
def trace (x : Mat) := plus x.a x.d
def frobeniusSq (x : Mat) := trace (mul (dagger x) x)

def sub (x y : Mat) : Mat :=
  ⟨minus x.a y.a, minus x.b y.b, minus x.c y.c, minus x.d y.d⟩

def comm (x y : Mat) := sub (mul x y) (mul y x)
def zeroMat : Mat := ⟨(0,0), (0,0), (0,0), (0,0)⟩
def pauliX : Mat := ⟨(0,0), (1,0), (1,0), (0,0)⟩
def pauliZ : Mat := ⟨(1,0), (0,0), (0,0), (-1,0)⟩

theorem pauli_commutator :
    comm pauliX pauliZ = ⟨(0,0), (-2,0), (2,0), (0,0)⟩ := by decide

theorem pauli_commutator_frobenius :
    frobeniusSq (comm pauliX pauliZ) = (8,0) := by decide

theorem commuting_zero_defect (x y : Mat) (h : comm x y = zeroMat) :
    frobeniusSq (comm x y) = (0,0) := by rw [h]; decide

theorem commuting_zero_of_mul (x y : Mat) (h : mul x y = mul y x) :
    frobeniusSq (comm x y) = (0,0) := by
  apply commuting_zero_defect
  simp [comm, h, sub, minus, zeroMat]

/-- The two normalized traces have fourth derivatives 1+6+1 and 4.
Dividing their difference by 4! gives the gap. -/
theorem pauli_quartic_gap :
    (1+6+1 : Int) * 3 = 24 ∧ (4 : Int) * 6 = 24 ∧
    (1+6+1 - 4 : Int) * 6 = 24 ∧ (0 : Int) < 1+6+1 - 4 ∧
    (frobeniusSq (comm pauliX pauliZ)).1 * 6 = 24 * 2 := by decide

/-! ## Computational-basis flattenings. The common scalar 1/4 is suppressed. -/

def edgeParity (a b c d : Bool) : Bool :=
  (a && b) ^^ (b && c) ^^ (c && d) ^^ (d && a)

def sign (b : Bool) : Int := if b then -1 else 1

def clusterSign (x0 x1 x2 x3 : Bool) : Int := sign (edgeParity x0 x1 x2 x3)

theorem cluster_parity_factor (a b c d : Bool) :
    edgeParity a b c d = ((a ^^ c) && (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

abbrev Pair := Bool × Bool
abbrev Flat := Pair → Pair → Int

def diag02 (x y : Pair) := clusterSign x.1 y.1 x.2 y.2
def side01 (x y : Pair) := clusterSign x.1 x.2 y.1 y.2
def side03 (x y : Pair) := clusterSign x.1 y.1 y.2 x.2
def parity (x : Pair) := x.1 ^^ x.2
def evenRow (x : Pair) : Int := if parity x then 0 else 1
def oddRow (x : Pair) : Int := if parity x then 1 else 0
def outer (u v : Pair → Int) : Flat := fun x y => u x * v y

theorem diagonal_factor (x y : Pair) :
    diag02 x y = outer evenRow (fun _ => 1) x y +
      outer oddRow (fun z => sign (parity z)) x y := by
  unfold diag02 clusterSign
  rw [cluster_parity_factor]
  change sign (parity x && parity y) = _
  simp only [outer, evenRow, oddRow]
  cases parity x <;> cases parity y <;> decide

def p00 : Pair := (false,false)
def p01 : Pair := (false,true)
def p10 : Pair := (true,false)
def p11 : Pair := (true,true)
def minor (M : Flat) := M p00 p00 * M p01 p01 - M p00 p01 * M p01 p00

theorem diagonal_rank_two :
    (∃ u v s t, ∀ x y, diag02 x y = outer u v x y + outer s t x y) ∧
    minor diag02 = -2 ∧ minor diag02 ≠ 0 :=
  ⟨⟨evenRow, fun _ => 1, oddRow, fun z => sign (parity z), diagonal_factor⟩, by decide⟩

def gram (M : Flat) (x y : Pair) :=
  M x p00 * M y p00 + M x p01 * M y p01 + M x p10 * M y p10 + M x p11 * M y p11

/-- The scaled transpose is a right inverse after division by four. -/
theorem adjacent_rank_four (x y : Pair) :
    gram side01 x y = (if x = y then 4 else 0) ∧
    gram side03 x y = (if x = y then 4 else 0) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  unfold gram side01 side03 clusterSign
  simp only [cluster_parity_factor]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Trace out three bits. The other sites follow by cyclic relabeling. -/
def oneGram (a b : Bool) : Int :=
  let term (c d e : Bool) := clusterSign a c d e * clusterSign b c d e
  let pair (c d : Bool) := term c d false + term c d true
  pair false false + pair false true + pair true false + pair true true

theorem cluster_cyclic (a b c d : Bool) :
    clusterSign a b c d = clusterSign b c d a := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem singleton_rank_two (a b : Bool) :
    oneGram a b = (if a = b then 8 else 0) := by
  cases a <;> cases b <;> decide

theorem w_ratio_certificates :
    3^3 > 2 * 2^3 ∧ (32 : Nat) > 27 ∧ 2^3 * 2^2 = 32 ∧ 3^3 = 27 := by decide

end ATG.Spectral.QuantumFreeATG
