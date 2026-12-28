import Std

/-! Chapter XXIII. Rational price coordinates on live arrays.
Analytic inputs (log constants and the geometric jet budget) are parameters. -/
namespace ATG.Arithmetic.GaloisDescent

structure Layout (T S : Type) where
  restricts : T → T → Prop
  tensor : T → T → T
  label : S → Nat → T
  block : Nat → T → T

-- Right action x · g = g⁻¹ x on the argument, so pullback is a left action.
structure Action {T S : Type} (G : Type) (L : Layout T S) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  unit : ∀ g, mul one g = g ∧ mul g one = g
  inverse : ∀ g, mul (inv g) g = one ∧ mul g (inv g) = one
  act : T → G → T
  identity : ∀ x, act x one = x
  compose : ∀ x g h, act (act x g) h = act x (mul g h)
  res : ∀ x y g, L.restricts x y → L.restricts (act x g) (act y g)
  prod : ∀ x y g, act (L.tensor x y) g = L.tensor (act x g) (act y g)
  fixed : ∀ s n g, act (L.label s n) g = L.label s n
  copies : ∀ n x g, act (L.block n x) g = L.block n (act x g)

variable {T S G : Type} {L : Layout T S} {W : S → Rat} {lg : Nat → Rat}

structure Price {T S : Type} (L : Layout T S) (W : S → Rat) (lg : Nat → Rat) where
  val : T → Rat
  mono : ∀ x y, L.restricts x y → val y ≤ val x
  add : ∀ x y, val (L.tensor x y) = val x + val y
  width : ∀ s n, 0 < n → val (L.label s n) = W s * lg n

def pull (A : Action G L) (g : G) (P : Price L W lg) : Price L W lg where
  val x := P.val (A.act x g)
  mono x y h := P.mono _ _ (A.res x y g h)
  add x y := by rw [A.prod, P.add]
  width s n hn := by rw [A.fixed, P.width s n hn]

theorem pull_one (A : Action G L) (P : Price L W lg) :
    pull A A.one P = P := by
  cases P
  simp [pull, A.identity]

theorem pull_mul (A : Action G L) (g h : G) (P : Price L W lg) :
    pull A g (pull A h P) = pull A (A.mul g h) P := by
  simp [pull, A.compose]

theorem pullCopies (A : Action G L) (g : G) (P : Price L W lg) (s : S)
    (copies : ∀ x n, 1 ≤ n → P.val (L.block n x) = P.val x + W s * lg n)
    (x : T) (n : Nat) (hn : 1 ≤ n) :
    (pull A g P).val (L.block n x) = (pull A g P).val x + W s * lg n := by
  simp only [pull, A.copies, copies _ n hn]

theorem logInt (x width logD : Int) (sq : x + x = x + width * logD) :
    x = width * logD := by omega

theorem squarePrice (P : Price L W lg) (x : T) (s : S) (d : Nat) (hd : 1 ≤ d)
    (forward : L.restricts (L.tensor x x) (L.block d x))
    (backward : L.restricts (L.block d x) (L.tensor x x))
    (copies : ∀ n, 1 ≤ n → P.val (L.block n x) = P.val x + W s * lg n) :
    P.val x = W s * lg d := by
  have h := Rat.le_antisymm (P.mono _ _ forward) (P.mono _ _ backward)
  rw [copies d hd, P.add] at h
  grind

theorem coordinate (f d : Rat) (h : f*f = d*f) (pos : 0 < f) : f = d := by
  have z : (f-d)*f = 0 := by grind
  have e := (Rat.mul_eq_zero.mp z).resolve_right (Rat.ne_of_gt pos)
  grind

private theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have hn : 0 ≤ -x := by grind
  have := Rat.mul_nonneg hn hn
  grind

-- After isolating the radical, compare (ad+bc)^2 to 4abcd.
theorem gibbs (a b c d : Rat) :
    let lhs := (a*d + b*c)*(a*d + b*c)
    let rhs := 4*a*b*c*d
    lhs - rhs = (a*d-b*c)*(a*d-b*c) ∧ rhs ≤ lhs ∧
      (rhs < lhs ↔ a*d ≠ b*c) := by
  dsimp
  have id : (a*d + b*c)*(a*d + b*c) - 4*a*b*c*d =
      (a*d-b*c)*(a*d-b*c) := by grind
  have nn := square_nonneg (a*d-b*c)
  have z := @Rat.mul_eq_zero (a*d-b*c) (a*d-b*c)
  grind

-- For nonnegative rational roots u,v,s,t of the four entries this is
-- the original comparison squared once, before isolating the radical.
theorem gibbsRoots (u v s t : Rat) :
    let lhs := (u*u+v*v)*(s*s+t*t)
    let rhs := (u*s+v*t)*(u*s+v*t)
    rhs ≤ lhs ∧ (rhs < lhs ↔ u*t ≠ v*s) := by
  dsimp
  have id : (u*u+v*v)*(s*s+t*t) - (u*s+v*t)*(u*s+v*t) =
      (u*t-v*s)*(u*t-v*s) := by grind
  have nn := square_nonneg (u*t-v*s)
  have z := @Rat.mul_eq_zero (u*t-v*s) (u*t-v*s)
  grind

namespace Binary

abbrev V := Bool × Bool
abbrev V4 := V × V
def zero : V := (false, false)
def plus (a b : V) : V := (a.1 ^^ b.1, a.2 ^^ b.2)
def scale (t : Bool) (v : V) : V := (t && v.1, t && v.2)
def dot (l x : V) : Bool := (l.1 && x.1) ^^ (l.2 && x.2)
def term (l r out x y : V) : V := scale (dot l x && dot r y) out

-- X^2 = 1 + X.
def mu (a b : V) : V :=
  ((a.1 && b.1) ^^ (a.2 && b.2),
   (a.1 && b.2) ^^ (a.2 && b.1) ^^ (a.2 && b.2))

def one : V := (true, false)
def X : V := (false, true)
def both : V := (true, true)

theorem rankThree (x y : V) :
    mu x y = plus (plus (term one one both x y) (term X X one x y))
                    (term both both X x y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  revert a b c d
  decide

-- Kill the first summand by a nonzero x. The other summand has at most
-- one nonzero output, whereas multiplication by x separates 1 and X.
theorem noRankTwo (l r u m s v : V)
    (h : ∀ x y, mu x y = plus (term l r u x y) (term m s v x y)) : False := by
  let x : V := if l = zero then one else (l.2,l.1)
  have hx : dot l x = false ∧ mu x one ≠ zero ∧ mu x X ≠ zero ∧ mu x one ≠ mu x X := by
    dsimp [x]
    clear h
    rcases l with ⟨a,b⟩
    revert a b
    decide
  have only (y : V) (hy : mu x y ≠ zero) : mu x y = v := by
    have e := h x y
    unfold term at e
    rw [hx.1, Bool.false_and] at e
    cases he : (dot m x && dot s y)
    · rw [he] at e
      exact False.elim (hy e)
    · rw [he] at e
      simpa [plus, scale] using e
  exact hx.2.2.2 ((only one hx.2.1).trans (only X hx.2.2.1).symm)

-- Column order 1⊗1,1⊗X,X⊗1,X⊗X. Rows 1001,0111,1101,0110.
def M : V4 → V4
  | ((a,b),(c,d)) => ((a ^^ d, b ^^ c ^^ d), (a ^^ b ^^ d, b ^^ c))
-- Rows 1101,1010,1011,0101.
def Minv : V4 → V4
  | ((a,b),(c,d)) => ((a ^^ b ^^ d, a ^^ c), (a ^^ c ^^ d, b ^^ d))

def add4 (x y : V4) : V4 := (plus x.1 y.1, plus x.2 y.2)

-- Additivity is linearity over the prime field of order two.
set_option maxRecDepth 4096 in
theorem linear (x y : V4) : M (add4 x y) = add4 (M x) (M y) := by
  rcases x with ⟨⟨a,b⟩,c,d⟩
  rcases y with ⟨⟨e,f⟩,g,h⟩
  revert a b c d e f g h
  decide

theorem inverse (x : V4) : Minv (M x) = x ∧ M (Minv x) = x := by
  rcases x with ⟨⟨a,b⟩,c,d⟩
  revert a b c d
  decide

-- x = 1⊗x.1 + X⊗x.2, with convolution reduced in the first factor.
def square (x y : V4) : V4 :=
  let bd := mu x.2 y.2
  (plus (mu x.1 y.1) bd, plus (plus (mu x.1 y.2) (mu x.2 y.1)) bd)
def blocks (x y : V4) : V4 := (mu x.1 y.1, mu x.2 y.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem intertwines (x y : V4) : M (square x y) = blocks (M x) (M y) := by
  rcases x with ⟨⟨a,b⟩,c,d⟩
  rcases y with ⟨⟨e,f⟩,g,h⟩
  revert a b c d e f g h
  decide

end Binary

namespace Ensemble

-- One complete list of conjugates per place, in any order.
structure Orbit where
  loss : List Rat
  live : 0 < loss.length

def mean (v : Orbit) : Rat := v.loss.sum / v.loss.length
def lengthUsed (unit : Rat) (v : Orbit) : Rat :=
  v.loss.sum / (unit * v.loss.length)

private theorem permSum {a b : List Rat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem rootChoice (v w : Orbit) (h : v.loss.Perm w.loss) : mean v = mean w := by
  unfold mean
  rw [permSum h, h.length_eq]

theorem cancel {I : Type} (xs : List I) (shift : I → I) (f : I → Rat)
    (perm : (xs.map shift).Perm xs) :
    (xs.map fun i => f (shift i) - f i).sum = 0 := by
  have diff (ys : List I) :
      (ys.map fun i => f (shift i) - f i).sum =
      ((ys.map shift).map f).sum - (ys.map f).sum := by
    induction ys with
    | nil => simp; grind
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      grind
  rw [diff, permSum (perm.map f)]
  grind

theorem localMean (unit : Rat) (hu : 0 < unit) (v : Orbit) :
    mean v = unit * lengthUsed unit v := by
  have hd := Rat.natCast_pos.mpr v.live
  have a : mean v * v.loss.length = v.loss.sum :=
    Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have b : lengthUsed unit v * (unit * v.loss.length) = v.loss.sum :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hu hd))
  have z : (mean v - unit * lengthUsed unit v) * v.loss.length = 0 := by grind
  have := (Rat.mul_eq_zero.mp z).resolve_right (Rat.ne_of_gt hd)
  grind

-- VI's geometric interpolation bound, on any finite list including infinity.
theorem adelic (unit D : Rat) (hu : 0 < unit) (vs : List Orbit)
    (jets : (vs.map (lengthUsed unit)).sum ≤ D) :
    (vs.map mean).sum ≤ unit * D := by
  have eq (ws : List Orbit) :
      (ws.map mean).sum = unit * (ws.map (lengthUsed unit)).sum := by
    induction ws with
    | nil => simp
    | cons v ws ih =>
      simp only [List.map_cons, List.sum_cons, localMean unit hu v, ih]
      grind
  rw [eq]
  exact Rat.mul_le_mul_of_nonneg_left jets (Rat.le_of_lt hu)

end Ensemble
end ATG.Arithmetic.GaloisDescent
