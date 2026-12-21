import Std

/-! Chapter X. Four-point tests and finite products. -/
namespace ATG.Geometry.SpectralMetrics

variable {X : Type}

structure Ultra (d : X → X → Rat) : Prop where
  nonneg : ∀ i j, 0 ≤ d i j
  symm : ∀ i j, d i j = d j i
  strong : ∀ i j k, d i k ≤ max (d i j) (d j k)

variable {d : X → X → Rat}

theorem strict_triangle (u : Ultra d) (x y z : X) (xy : 0 < d x y) (yz : 0 < d y z) :
    d x z < d x y + d y z := by
  have h := u.strong x y z
  rw [Rat.max_def] at h
  split at h <;> grind

/-- One of the other pairings dominates coordinatewise after a swap. -/
def Dominated (a b c e : Rat) := (a ≤ c ∧ b ≤ e) ∨ (a ≤ e ∧ b ≤ c)

private theorem split_edge (u : Ultra d) (x y z : X) :
    d x z ≤ d x y ∨ d x z ≤ d y z := by
  have h := u.strong x y z
  rw [Rat.max_def] at h
  split at h <;> grind

theorem pairing (u : Ultra d) (w x y z : X) :
    Dominated (d w y) (d x z) (d w x) (d y z) ∨
    Dominated (d w y) (d x z) (d x y) (d z w) := by
  have h₁ := split_edge u w x y
  have h₂ := split_edge u w z y
  have h₃ := split_edge u x w z
  have h₄ := split_edge u x y z
  rw [u.symm w z, u.symm z y] at h₂
  rw [u.symm x w, u.symm w z] at h₃
  unfold Dominated
  grind

def TopTie (a b c : Rat) :=
  (a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)

private theorem tie {a b c : Rat} (ha : a ≤ b ∨ a ≤ c)
    (hb : b ≤ c ∨ b ≤ a) (hc : c ≤ a ∨ c ≤ b) : TopTie a b c := by
  unfold TopTie
  grind

private theorem four (u : Ultra d) (f : Rat → Rat → Rat)
    (mono : ∀ a b c e, 0 ≤ a → 0 ≤ b → Dominated a b c e → f a b ≤ f c e)
    (w x y z : X) :
    TopTie (f (d w y) (d x z)) (f (d w x) (d y z)) (f (d x y) (d z w)) := by
  have bound (i j k l : X) :
      f (d i k) (d j l) ≤ f (d i j) (d k l) ∨
      f (d i k) (d j l) ≤ f (d j k) (d l i) :=
    (pairing u i j k l).imp (mono _ _ _ _ (u.nonneg _ _) (u.nonneg _ _))
      (mono _ _ _ _ (u.nonneg _ _) (u.nonneg _ _))
  apply tie (bound w x y z)
  · have h := bound w y x z
    rw [u.symm y x] at h
    exact h.symm
  · have h := bound x w y z
    rw [u.symm w z, u.symm x w, u.symm z x] at h
    exact h.symm

theorem four_sums (u : Ultra d) (w x y z : X) :
    TopTie (d w y+d x z) (d w x+d y z) (d x y+d z w) :=
  four u (· + ·) (by unfold Dominated; grind) w x y z

theorem four_products (u : Ultra d) (w x y z : X) :
    TopTie (d w y*d x z) (d w x*d y z) (d x y*d z w) := by
  refine four u (· * ·) ?_ w x y z
  intro a b c e ha hb dom
  have step (p q : Rat) (hp : a ≤ p) (hq : b ≤ q) : a*b ≤ p*q :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hp hb)
      (Rat.mul_le_mul_of_nonneg_left hq (Rat.le_trans ha hp))
  rcases dom with h | h
  · exact step c e h.1 h.2
  · rw [Rat.mul_comm c e]; exact step e c h.1 h.2

theorem ptolemy (u : Ultra d) (w x y z : X) :
    d w y*d x z ≤ d w x*d y z + d x y*d z w := by
  have h := four_products u w x y z
  have := Rat.mul_nonneg (u.nonneg w x) (u.nonneg y z)
  have := Rat.mul_nonneg (u.nonneg x y) (u.nonneg z w)
  unfold TopTie at h
  grind

abbrev Grid := Fin 2 × Fin 3

def gap (a b : Nat) : Rat := ↑(a-b + (b-a))

def supDist (p q : Grid) := max (gap p.1 q.1) (gap p.2 q.2)

/-- Both middle sites are midpoints, violating the squared comparison
with the other midpoint as observer. -/
theorem product_obstruction :
    let a : Grid := (0,0)
    let b : Grid := (0,2)
    let m : Grid := (0,1)
    let z : Grid := (1,1)
    supDist a b = 2 ∧ supDist a m = 1 ∧ supDist m b = 1 ∧
    supDist z a = 1 ∧ supDist z b = 1 ∧ supDist z m = 1 ∧
    4*supDist z m^2 + supDist a b^2 > 2*(supDist z a^2 + supDist z b^2) := by
  decide +kernel

namespace Stars
abbrev Tip := Fin 7

def left (i : Tip) := decide (i.val < 3)
def contrast (i : Tip) : Rat := if left i then 4 else -3

def dist (s : Rat) (i j : Tip) :=
  if i = j then 0 else if left i = left j then 2 else s

def sum7 (f : Tip → Rat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

def energy (s : Rat) := sum7 fun i => sum7 fun j => contrast i * contrast j * dist s i j

/-- Two stars of unit radius. A missing tip is the center. -/
def star (p q : Option Tip) : Rat :=
  if p = q then 0 else if p.isSome && q.isSome then 2 else 1

def first (i : Tip) := if left i then some i else none
def second (i : Tip) := if left i then none else some i
def height (i : Tip) : Rat := if left i then 0 else 1/70

/-- 99² = 2·70² + 1. A short extra line coordinate realizes a rational
table in the Euclidean product of the two stars and a line. -/
theorem realization : ∀ i j, dist (99/70) i j ^ 2 =
    star (first i) (first j) ^ 2 + star (second i) (second j) ^ 2 +
      (height i - height j)^2 := by decide +kernel

theorem metric :
    (∀ i j, dist (99/70) i j = 0 ↔ i = j) ∧
    (∀ i j, dist (99/70) i j = dist (99/70) j i) ∧
    (∀ i j k, dist (99/70) i k ≤ dist (99/70) i j + dist (99/70) j k) := by
  decide +kernel

theorem negative_type_failure :
    sum7 contrast = 0 ∧ energy (99/70) = 24/35 ∧ 0 < energy (99/70) := by
  decide +kernel

end Stars
end ATG.Geometry.SpectralMetrics
