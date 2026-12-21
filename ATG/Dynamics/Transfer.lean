import ATG.Calculus.Canonical

/-! Chapters XIV and XVIII. Cleared branch equations, binary carries
and convex interpolation of squared distances. -/
namespace ATG.Dynamics.Transfer

structure Branch where
  a : Nat
  e : Nat
  r : Int

def exponent (f : Branch → Nat) (bs : List Branch) := (bs.map f).sum

/-- Each tail translation acquires the first denominator, and the
head translation acquires all subsequent numerator factors. -/
def offset (p q d : Int) : List Branch → Int
  | [] => 0
  | b::bs => d*b.r*q^(exponent Branch.e bs) + p^b.a * offset p q d bs

inductive Path (p q d : Int) : Int → List Branch → Int → Prop
  | nil (x) : Path p q d x [] x
  | step {x y z b bs} (edge : p^b.a*y = q^b.e*x + d*b.r)
      (tail : Path p q d y bs z) : Path p q d x (b::bs) z

variable {p q d x y : Int} {bs : List Branch}

theorem compose (path : Path p q d x bs y) :
    p^(exponent Branch.a bs)*y = q^(exponent Branch.e bs)*x + offset p q d bs := by
  induction path with
  | nil => simp [offset, exponent]
  | @step x u z b bs edge _ ih =>
    have factor (f : Branch → Nat) : exponent f (b::bs) = f b + exponent f bs := by
      simp [exponent]
    rw [factor, factor, Int.pow_add, Int.pow_add, offset, Int.mul_assoc, ih]
    have h := congrArg (fun t => q^(exponent Branch.e bs) * t) edge
    grind

theorem periodic (cycle : Path p q d x bs x) :
    (p^(exponent Branch.a bs) - q^(exponent Branch.e bs))*x = offset p q d bs := by
  have := compose cycle
  grind

theorem return_divides (cycle : Path p q d x bs x) :
    (p^(exponent Branch.a bs) - q^(exponent Branch.e bs)) ∣ offset p q d bs :=
  ⟨x, (periodic cycle).symm⟩

theorem binary_ternary (k m : Nat) (cycle : Path 2 3 d x bs x)
    (hk : exponent Branch.a bs = k) (hm : exponent Branch.e bs = m) :
    (2^k - 3^m : Int) ∣ offset 2 3 d bs := by
  rw [← hk, ← hm]
  exact return_divides cycle

def odd : Branch := ⟨1,1,1⟩
def even : Branch := ⟨1,0,0⟩

theorem ooe : Path 2 3 1 (-5) [odd,odd,even] (-5) :=
  .step (y := -7) (by decide) (.step (y := -10) (by decide)
    (.step (y := -5) (by decide) (.nil _)))

theorem ooe_coefficients :
    ((2 : Int)^3-3^2)*(-5) = 5 ∧ offset 2 3 1 [odd,odd,even] = 3+2 ∧
    offset 2 3 1 [odd,even,odd] = 4+3 ∧ offset 2 3 1 [even,odd,odd] = 6+4 := by
  decide +kernel

def bit (x n : Nat) := x / 2^n % 2

/-- A carry enters position n precisely when the low block is all ones. -/
theorem carry (x n : Nat) :
    (x+1) / 2^n = x / 2^n + if x % 2^n + 1 = 2^n then 1 else 0 := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  have h := Nat.div_add_mod x (2^n)
  have r := Nat.mod_lt x pos
  rw [show x+1 = (x % 2^n + 1) + 2^n * (x / 2^n) by omega, Nat.add_mul_div_left _ _ pos]
  split
  next e => rw [e, Nat.div_self pos, Nat.add_comm]
  next e => rw [Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_zero]

theorem digit_increment (x n : Nat) :
    bit (x+1) n = if x % 2^n + 1 = 2^n then 1 - bit x n else bit x n := by
  unfold bit
  rw [carry]
  split <;> omega

namespace Plane
abbrev Point := Rat × Rat
def mix (t : Rat) (x y : Point) : Point :=
  ((1-t)*x.1+t*y.1, (1-t)*x.2+t*y.2)
def sq (x y : Point) := (x.1-y.1)^2 + (x.2-y.2)^2

theorem segment (x y z t : Rat) :
    ((1-t)*x+t*y-z)^2 = (1-t)*(x-z)^2 + t*(y-z)^2 - t*(1-t)*(x-y)^2 := by
  grind

theorem variance (x y z : Point) (t : Rat) :
    sq (mix t x y) z = (1-t)*sq x z + t*sq y z - t*(1-t)*sq x y := by
  unfold sq mix
  grind

theorem midpoint (x y z : Point) :
    4*sq (mix (1/2) x y) z + sq x y = 2*(sq x z + sq y z) := by
  rw [variance]
  grind

theorem contraction (a b c d : Point) (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) :
    sq (mix t a b) (mix t c d) ≤ (1-t)*sq a c + t*sq b d := by
  have wt := Rat.mul_nonneg lo (show 0 ≤ 1-t by grind)
  have gap := Rat.mul_nonneg wt (Rat.add_nonneg
    (Calculus.square_nonneg (a.1-c.1-(b.1-d.1)))
    (Calculus.square_nonneg (a.2-c.2-(b.2-d.2))))
  unfold sq mix
  grind

end Plane
end ATG.Dynamics.Transfer
