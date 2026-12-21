import Std

/-! Chapter IV in exact rational coordinates. The projected tripod problem uses
u = cos C and r = length of the resultant. Its feasibility equations avoid
square roots and trigonometry. -/
namespace ATG.Calculus

theorem square_nonneg (a : Rat) : 0 ≤ a^2 := by
  by_cases h : 0 ≤ a
  · exact Rat.pow_nonneg h
  have hn : 0 ≤ -a := by grind
  have hp := Rat.pow_nonneg (n := 2) hn
  grind

private theorem square_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  have := Rat.mul_le_mul_of_nonneg_left h ha
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans ha h)
  grind

namespace Tripod

structure Weights (x y z : Rat) : Prop where
  xy : y ≤ x
  yz : z ≤ y
  pos : 0 < z

structure Feasible (x y r u : Rat) : Prop where
  radius : 0 ≤ r
  lower : -1 ≤ u
  upper : u ≤ 1
  cosine : r^2 = x^2 + y^2 - 2*x*y*u

def score (x y z r u : Rat) := (x + y + z + r + z*u) / 2

def omega (x y z : Rat) := x + y + ((x+y)*z-x*y)^2 / (4*x*y*z)

variable {x y z r u : Rat}

theorem completion (z : Rat) (h : Feasible x y r u) :
    4*x*y*z*(score x y z r u - (x+y)) + (z*r-x*y)^2 = ((x+y)*z-x*y)^2 := by
  have e : 2*score x y z r u = x+y+z+r+z*u := by unfold score; grind
  have := h.cosine
  grind

theorem Weights.den_pos (w : Weights x y z) : 0 < 4*x*y*z := by
  have hy : 0 < y := by have := w.pos; have := w.yz; grind
  have hx : 0 < x := by have := w.xy; grind
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) hx) hy) w.pos

theorem gap (w : Weights x y z) (h : Feasible x y r u) :
    (omega x y z - score x y z r u)*(4*x*y*z) = (z*r-x*y)^2 := by
  have e := completion z h
  have d : ((x+y)*z-x*y)^2 / (4*x*y*z) * (4*x*y*z) = ((x+y)*z-x*y)^2 :=
    Rat.div_mul_cancel (Rat.ne_of_gt w.den_pos)
  unfold omega
  grind

theorem upper_bound (w : Weights x y z) (h : Feasible x y r u) :
    score x y z r u ≤ omega x y z := by
  have e := gap w h
  have := square_nonneg (z*r-x*y)
  have hn : 0 ≤ omega x y z - score x y z r u := by
    apply Rat.le_of_mul_le_mul_right _ w.den_pos
    rw [Rat.zero_mul,e]
    assumption
  grind

theorem contact_iff (w : Weights x y z) (h : Feasible x y r u) :
    score x y z r u = omega x y z ↔ z*r = x*y := by
  have e := gap w h
  constructor
  · intro eq
    have a : (z*r-x*y)*(z*r-x*y) = 0 := by grind
    have := Rat.mul_eq_zero.mp a
    grind
  · intro eq
    have a : (omega x y z - score x y z r u)*(4*x*y*z) = 0 := by grind
    have := Rat.mul_eq_zero.mp a
    have := w.den_pos
    grind

/-- The contact solution r = xy/z lies in the resultant interval. -/
theorem contact_exists (w : Weights x y z) (branch : x*y ≤ (x+y)*z) :
    ∃ r u, Feasible x y r u ∧ z*r = x*y := by
  have hy : 0 < y := by have := w.pos; have := w.yz; grind
  have hx : 0 < x := by have := w.xy; grind
  let R := x*y/z
  have hr : R*z = x*y := Rat.div_mul_cancel (Rat.ne_of_gt w.pos)
  have lo : x ≤ R := by
    apply Rat.le_of_mul_le_mul_right _ w.pos
    rw [hr]
    exact Rat.mul_le_mul_of_nonneg_left w.yz (Rat.le_of_lt hx)
  have hi : R ≤ x+y := Rat.le_of_mul_le_mul_right (by rw [hr]; exact branch) w.pos
  have hr0 : 0 ≤ R := Rat.le_trans (Rat.le_of_lt hx) lo
  have sl := square_mono (a := x-y) (b := R) (by have := w.xy; grind) (by grind)
  have sh := square_mono hr0 hi
  let U := (x^2+y^2-R^2)/(2*x*y)
  have hp : 0 < 2*x*y := Rat.mul_pos (Rat.mul_pos (by decide) hx) hy
  have hu : U*(2*x*y) = x^2+y^2-R^2 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  refine ⟨R,U,⟨hr0,?_,?_,?_⟩,by rw [Rat.mul_comm,hr]⟩
  · apply Rat.le_of_mul_le_mul_right _ hp
    grind
  · apply Rat.le_of_mul_le_mul_right _ hp
    grind
  · grind

theorem optimum (w : Weights x y z) (branch : x*y ≤ (x+y)*z) :
    (∀ r u, Feasible x y r u → score x y z r u ≤ omega x y z) ∧
    ∃ r u, Feasible x y r u ∧ score x y z r u = omega x y z := by
  obtain ⟨r,u,h,e⟩ := contact_exists w branch
  exact ⟨fun _ _ p => upper_bound w p, r,u,h,(contact_iff w h).mpr e⟩

theorem square_case : omega 1 1 1 = 9/4 := by decide +kernel

theorem dual_threshold (z : Rat) : (1+1)*z = 1*1 ↔ z = 1/2 := by grind

/-- On the other branch the endpoint r = x+y, u = -1 is optimal. -/
theorem boundary_optimum (w : Weights x y z) (branch : (x+y)*z ≤ x*y) :
    (∀ r u, Feasible x y r u → score x y z r u ≤ x+y) ∧
    Feasible x y (x+y) (-1) ∧ score x y z (x+y) (-1) = x+y := by
  have hz := w.pos
  have hy := w.yz
  have hx := w.xy
  have pos : 0 < x+y := by grind
  refine ⟨?_,⟨by grind,by decide,by decide,by grind⟩,by unfold score; grind⟩
  intro r u h
  have mul := Rat.mul_pos (show 0 < 2*x by grind) (show 0 < y by grind)
  have ub := Rat.mul_le_mul_of_nonneg_left h.lower (Rat.le_of_lt mul)
  have cosine := h.cosine
  have bound : r ≤ x+y := by
    apply Classical.byContradiction
    intro ne
    have gt : x+y < r := by grind
    have p := Rat.mul_lt_mul_of_pos_left gt pos
    have q := Rat.mul_lt_mul_of_pos_right gt (show 0 < r by grind)
    grind
  have b := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt hz)
  have sq := square_mono (a := x*y-(x+y)*z) (b := x*y-z*r) (by grind) (by grind)
  have flip (a b : Rat) : (a-b)^2 = (b-a)^2 := by grind
  rw [flip (x*y) ((x+y)*z), flip (x*y) (z*r)] at sq
  have e := completion z h
  have zero : 4*x*y*z*(score x y z r u - (x+y)) ≤ 0 := by
    apply (Rat.add_le_add_right (c := (z*r-x*y)^2)).mp
    rw [e, Rat.zero_add]
    exact sq
  have diff : score x y z r u - (x+y) ≤ 0 := by
    apply Rat.le_of_mul_le_mul_left _ w.den_pos
    rw [Rat.mul_zero]
    exact zero
  grind

end Tripod

namespace Euclidean

structure Triangle (u v w : Rat) : Prop where
  side₁ : u ≤ v+w
  side₂ : v ≤ w+u
  side₃ : w ≤ u+v
  positive : 0 < u+v+w

def score (a b c u v w : Rat) := (a*u+b*v+c*w)/((u+v+w)/2)

theorem slack (a b c u v w : Rat) :
    (a+b)*(u+v+w) - 2*(a*u+b*v+c*w) =
      (a-c)*(v+w-u) + (b-c)*(w+u-v) := by grind

theorem upper_bound {a b c u v w : Rat} (weights : Tripod.Weights a b c)
    (t : Triangle u v w) : score a b c u v w ≤ a+b := by
  have h₁ := t.side₁
  have h₂ := t.side₂
  have h₃ := weights.xy
  have h₄ := weights.yz
  have p := Rat.mul_nonneg (show 0 ≤ a-c by grind) (show 0 ≤ v+w-u by grind)
  have q := Rat.mul_nonneg (show 0 ≤ b-c by grind) (show 0 ≤ w+u-v by grind)
  have s := slack a b c u v w
  have hp := t.positive
  have d : 0 < (u+v+w)/2 := (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by grind)
  apply Rat.le_of_mul_le_mul_right _ d
  unfold score
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
  grind

theorem attained (a b c : Rat) : Triangle 1 1 0 ∧ score a b c 1 1 0 = a+b := by
  constructor
  · constructor <;> decide +kernel
  · unfold score; grind

theorem square_separation {u v w : Rat} (t : Triangle u v w) :
    score 1 1 1 u v w ≤ 2 ∧ (2 : Rat) < Tripod.omega 1 1 1 := by
  have h := upper_bound (a := 1) (b := 1) (c := 1) ⟨by decide,by decide,by decide⟩ t
  rw [Tripod.square_case]
  exact ⟨by grind, by decide +kernel⟩

end Euclidean

namespace LeviCivita
abbrev Axis := Fin 3

/-- Oriented volume on the three coordinate vectors. -/
def eps (i j k : Axis) : Rat :=
  if i = j ∨ j = k ∨ k = i then 0
  else if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1 else -1

theorem cyclic : ∀ i j k, eps i j k = eps j k i := by decide +kernel

theorem antisymmetric : ∀ i j k, eps i j k = -eps j i k ∧
    eps i j k = -eps i k j ∧ eps i j k = -eps k j i := by decide +kernel

theorem support : ∀ i j k, eps i j k ≠ 0 ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i := by decide +kernel

theorem normalized : eps 0 1 2 = 1 := by decide +kernel

def delta (i j : Axis) : Rat := if i = j then 1 else 0

/-- Contraction of two alternating tensors gives the antisymmetrizer. -/
theorem contraction : ∀ i j p q,
    eps i j 0 * eps p q 0 + eps i j 1 * eps p q 1 + eps i j 2 * eps p q 2 =
      delta i p * delta j q - delta i q * delta j p := by decide +kernel

/-- The mode selects which leg is contracted with the coefficient vector. -/
def slice (m i j k : Axis) : Rat :=
  if m = 0 then eps i j k else if m = 1 then eps k i j else eps j k i

def flatten (m : Axis) (a : Axis → Rat) (j k : Axis) :=
  a 0 * slice m 0 j k + a 1 * slice m 1 j k + a 2 * slice m 2 j k

def readBack (A : Axis → Axis → Rat) (i : Axis) :=
  if i = 0 then A 1 2 else if i = 1 then A 2 0 else A 0 1

theorem slice_eq (m i j k : Axis) : slice m i j k = eps i j k := by
  unfold slice
  split
  · rfl
  split
  · exact cyclic k i j
  · exact (cyclic i j k).symm

/-- A concrete left inverse, hence an identity minor of order three in every mode. -/
theorem left_inverse (m : Axis) (a : Axis → Rat) : readBack (flatten m a) = a := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases hi with h | h | h <;> subst i <;>
    simp [readBack, flatten, slice_eq, eps, Rat.add_zero, Rat.zero_add]

/-- Full row rank means no nontrivial linear relation exists among the three rows. -/
def RankThree (m : Axis) := ∀ a : Axis → Rat, (∀ j k, flatten m a j k = 0) → ∀ i, a i = 0

theorem flattening_rank (m : Axis) : RankThree m := by
  intro a h i
  rw [← left_inverse m a]
  simp [readBack,h]

end LeviCivita
end ATG.Calculus
