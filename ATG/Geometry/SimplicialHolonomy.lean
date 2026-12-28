import Std

/-! Chapter XXIV. Lists index sites by position. All arithmetic is rational. -/
namespace ATG.SimplicialHolonomy

variable {α : Type}

-- Skip / take the next position. In mobius a skipped position costs a minus,
-- in alt a taken one does. The empty sublist has zero width.
def mobius : List α → (List α → Rat) → Rat
  | [], f => f []
  | x :: xs, f => mobius xs (fun ys => f (x :: ys)) - mobius xs f

def alt : List α → (List α → Rat) → Rat
  | [], f => f []
  | x :: xs, f => alt xs f - alt xs (fun ys => f (x :: ys))

def curvature (xs : List α) (f : List α → Rat) := alt xs f - f xs

theorem mobius_sign (xs : List α) (f : List α → Rat) :
    mobius xs f = (-1 : Rat)^xs.length * alt xs f := by
  induction xs generalizing f with
  | nil => simp [mobius, alt]
  | cons x xs ih =>
    rw [mobius, alt, ih, ih, List.length_cons, Rat.pow_succ]
    grind

private theorem alt_sub (xs : List α) (f g : List α → Rat) :
    alt xs (fun ys => f ys - g ys) = alt xs f - alt xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [alt, ih]
    grind

private theorem alt_add (xs : List α) (f g : List α → Rat) :
    alt xs (fun ys => f ys + g ys) = alt xs f + alt xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [alt, ih]
    grind

private theorem alt_scale (xs : List α) (a : Rat) (f : List α → Rat) :
    alt xs (fun ys => a * f ys) = a * alt xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [alt, ih]
    grind

private theorem alt_zero (xs : List α) : alt xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [alt] <;> grind

def inside (u : α → Bool) (xs : List α) : Rat := if xs.all u then 1 else 0

private theorem alt_inside (xs : List α) (u : α → Bool) :
    alt xs (inside u) = inside (fun x => !(u x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [alt]
    cases h : u x with
    | false =>
      have e : (fun ys => inside u (x :: ys)) = (fun _ => 0) := by
        funext ys
        simp [inside, h]
      rw [e, alt_zero, ih]
      simp [inside, h] <;> grind
    | true =>
      have e : (fun ys => inside u (x :: ys)) = inside u := by
        funext ys
        simp [inside, h]
      rw [e]
      simp [inside, h] <;> grind

-- Inclusion-exclusion with an empty-list correction.
def cut (u : α → Bool) (xs : List α) : Rat :=
  inside (fun _ => true) xs - inside u xs - inside (fun x => !(u x)) xs +
    inside (fun _ => false) xs

theorem cut_indicator (u : α → Bool) (xs : List α) :
    cut u xs = if xs.any u && xs.any (fun x => !(u x)) then 1 else 0 := by
  cases xs with
  | nil => simp [cut, inside] <;> grind
  | cons x xs =>
    have ht : xs.all (fun _ => true) = true := by simp
    simp only [cut, inside, List.any_eq_not_all_not, Bool.not_not, List.all_cons, ht]
    grind

theorem cut_alt (xs : List α) (u : α → Bool) :
    alt xs (cut u) = cut u xs := by
  unfold cut
  rw [alt_add, alt_sub, alt_sub, alt_inside, alt_inside, alt_inside, alt_inside]
  simp only [Bool.not_true, Bool.not_false, Bool.not_not]
  grind

theorem cut_mobius_exact (xs : List α) (u : α → Bool) :
    mobius xs (cut u) = (-1 : Rat)^xs.length * cut u xs := by
  rw [mobius_sign, cut_alt]

def mixture : List (Rat × (α → Bool)) → List α → Rat
  | [], _ => 0
  | (a,u) :: rest, xs => a * cut u xs + mixture rest xs

theorem cut_curvature_zero (xs : List α) (cs : List (Rat × (α → Bool))) :
    curvature xs (mixture cs) = 0 := by
  suffices alt xs (mixture cs) = mixture cs xs by unfold curvature; grind
  induction cs with
  | nil => exact alt_zero xs
  | cons c rest ih =>
    obtain ⟨a,u⟩ := c
    change alt xs (fun ys => a * cut u ys + mixture rest ys) = _
    rw [alt_add, alt_scale, cut_alt, ih]
    rfl

def contact (xs : List Nat) : Rat :=
  match xs.length with
  | 0 | 1 => 0
  | 2 => 2
  | _ => 8 / 3

theorem contact_gap :
    curvature [0,1,2] contact = 2/3 ∧ curvature [0,1,2] contact ≠ 0 := by
  decide +kernel

theorem tensor_ratio : (2 : Rat)^3 / (3^3 / 2^2) = 32/27 ∧ (32 : Rat)/27 > 1 := by
  decide +kernel

-- First-row Laplace expansions, with the missing chords of the square zero.
def det3 (a b c d e f g h i : Rat) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def square (a b c d x y z t X Y Z T : Rat) :=
  a * det3 b y 0 Y c z 0 Z d -
  x * det3 X y 0 0 c z t Z d -
  T * det3 X b y 0 Y c t 0 Z

def matching4 (a b c d x y z t σ : Rat) :=
  a*b*c*d + σ*(x^2*c*d + y^2*a*d + z^2*a*b + t^2*b*c) +
    x^2*z^2 + y^2*t^2

theorem bosonic_triangle_defect (a b c x y z : Rat) :
    det3 a (-x) (-z) (-x) b (-y) (-z) (-y) c =
      a*b*c - a*y^2 - b*z^2 - c*x^2 - 2*x*y*z := by
  unfold det3
  grind

theorem fermionic_triangle_zero_defect (a b c x y z : Rat) :
    det3 a x z (-x) b y (-z) (-y) c =
      a*b*c + a*y^2 + b*z^2 + c*x^2 := by
  unfold det3
  grind

theorem bosonic_square_defect (a b c d x y z t : Rat) :
    square a b c d (-x) (-y) (-z) (-t) (-x) (-y) (-z) (-t) =
      matching4 a b c d x y z t (-1) - 2*x*y*z*t := by
  unfold square det3 matching4
  grind

theorem fermionic_square_defect (a b c d x y z t : Rat) :
    square a b c d x y z t (-x) (-y) (-z) (-t) =
      matching4 a b c d x y z t 1 - 2*x*y*z*t := by
  unfold square det3 matching4
  grind

theorem kasteleyn_square (x y z t : Rat) :
    square 0 0 0 0 x y z (-t) (-x) (-y) (-z) t = (x*z + y*t)^2 := by
  unfold square det3
  grind

-- Entries are listed in traversal order. Reversing a skew walk both
-- reverses the list and negates each entry.
def walkProduct : List Rat → Rat
  | [] => 1
  | a :: xs => a * walkProduct xs

private theorem walk_append (xs ys : List Rat) :
    walkProduct (xs ++ ys) = walkProduct xs * walkProduct ys := by
  induction xs <;> simp_all [walkProduct] <;> grind

theorem reversal (xs : List Rat) :
    walkProduct (xs.reverse.map Neg.neg) =
      (if xs.length % 2 = 0 then 1 else -1) * walkProduct xs := by
  induction xs with
  | nil => simp [walkProduct]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.map_append, walk_append, ih, List.map_cons,
      List.map_nil, walkProduct, List.length_cons]
    split <;> split <;> first | omega | grind

theorem odd_cycle_reversal_cancellation (xs : List Rat) (h : xs.length % 2 = 1) :
    walkProduct xs + walkProduct (xs.reverse.map Neg.neg) = 0 := by
  rw [reversal, h]
  grind

-- Sets are predicates. This implication also holds on infinite carriers
-- if the width laws are given on all subsets.
def join (A B : α → Prop) := fun x => A x ∨ B x
def meet (A B : α → Prop) := fun x => A x ∧ B x

theorem diversity_triangle (W : (α → Prop) → Rat)
    (nonneg : ∀ X, 0 ≤ W X)
    (mono : ∀ X Y, (∀ x, X x → Y x) → W X ≤ W Y)
    (submod : ∀ X Y, (∃ x, X x ∧ Y x) →
      W (join X Y) + W (meet X Y) ≤ W X + W Y)
    (A B C : α → Prop) (h : ∃ x, B x) :
    W (join A C) ≤ W (join A B) + W (join B C) := by
  obtain ⟨x,hx⟩ := h
  have h₁ := submod (join A B) (join B C) ⟨x, Or.inr hx, Or.inl hx⟩
  have h₂ := mono (join A C) (join (join A B) (join B C)) (by unfold join; grind)
  have h₃ := nonneg (meet (join A B) (join B C))
  grind only

end ATG.SimplicialHolonomy
