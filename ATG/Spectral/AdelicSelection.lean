import Std

namespace ATG.Spectral.AdelicSelection

-- One row of a Walsh expansion. true marks an odd use of the edge.
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons {m} : Bool → Bits m → Bits (m+1)

def zeroBits : (m : Nat) → Bits m
  | 0 => .nil
  | m+1 => .cons false (zeroBits m)

abbrev Term (m : Nat) := Int × Bits m

def chi : {m : Nat} → Bits m → Bits m → Int
  | 0, _, _ => 1
  | _+1, .cons i b, .cons j s =>
    (if i && j then -1 else 1) * chi b s

def cube : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m+1, f => cube m (fun s => f (.cons false s)) +
              cube m (fun s => f (.cons true s))

def evenMask : {m : Nat} → Bits m → Bool
  | 0, _ => true
  | _+1, .cons i b => !i && evenMask b

theorem moment {m : Nat} (b : Bits m) (a : Int) :
    cube m (fun s => a * chi b s) =
      2^m * (if evenMask b then a else 0) := by
  induction m generalizing a with
  | zero => cases b; simp [cube, chi, evenMask]
  | succ m ih =>
    cases b with
    | cons i b =>
      cases i <;> simp [cube, chi, evenMask, ih, Int.pow_succ]
      · grind
      · have h := ih b (-a)
        simp only [Int.neg_mul, Int.mul_neg] at h ⊢
        rw [h]
        grind

theorem linear (m : Nat) (f g : Bits m → Int) :
    cube m (fun s => f s + g s) = cube m f + cube m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cube]
    rw [ih (fun s => f (.cons false s)) (fun s => g (.cons false s)),
        ih (fun s => f (.cons true s)) (fun s => g (.cons true s))]
    omega

def det {m} (ts : List (Term m)) (s : Bits m) :=
  (ts.map fun t => t.1 * chi t.2 s).sum

def matching {m} (ts : List (Term m)) :=
  (ts.map fun t => if evenMask t.2 then t.1 else 0).sum

theorem sign_average {m} (ts : List (Term m)) :
    cube m (det ts) = 2^m * matching ts := by
  induction ts with
  | nil =>
    have hz := moment (zeroBits m) 0
    change cube m (fun _ => 0) = 2^m * 0
    simpa using hz
  | cons t ts ih =>
    change cube m (fun s => t.1 * chi t.2 s + det ts s) =
      2^m * ((if evenMask t.2 then t.1 else 0) + matching ts)
    rw [linear _ (fun s => t.1 * chi t.2 s) (det ts), moment, ih, Int.mul_add]

def parity : {m : Nat} → Bits m → Bits m → Bits m
  | 0, _, _ => .nil
  | _+1, .cons i b, .cons j c => .cons (i != j) (parity b c)

theorem paired {m} (b c : Bits m) : evenMask (parity b c) = true ↔ b = c := by
  induction m with
  | zero => cases b; cases c; simp [parity, evenMask]
  | succ m ih =>
    cases b with
    | cons i b =>
      cases c with
      | cons j c => cases i <;> cases j <;> simp [parity, evenMask, ih]

structure Row (m : Nat) where
  coeff : Int
  up : Bits m
  down : Bits m

def terms {m} (rs : List (Row m)) : List (Term m) :=
  rs.map fun r => (r.coeff, parity r.up r.down)

open Classical in
noncomputable def involutions {m} (rs : List (Row m)) :=
  (rs.map fun r => if r.up = r.down then r.coeff else 0).sum

theorem leibniz_average {m} (rs : List (Row m)) :
    cube m (det (terms rs)) = 2^m * involutions rs := by
  rw [sign_average]
  induction rs with
  | nil => simp [matching, terms, involutions]
  | cons r rs ih =>
    simp only [matching, terms, involutions, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]
    have hp := paired r.up r.down
    grind

theorem price_bound (mass cap loss : Rat) (h : mass ≤ cap) (hl : 0 ≤ loss) :
    mass * loss ≤ cap * loss := Rat.mul_le_mul_of_nonneg_right h hl

theorem two_classes (p d : Rat) (h : 2*p ≤ d) (k : 2*(1-p) ≤ d) :
    1 ≤ d := by grind

theorem triangle (a b c x y z : Int) :
    a*(b*c-y*y)-x*(x*c-y*z)+z*(x*y-b*z) =
    a*b*c-a*y*y-b*z*z-c*x*x+2*x*y*z := by grind

theorem obstruction (m u t : Int) (h : t ≠ 0) :
    ¬ (m+u+2*t = m ∧ m+u-2*t = m) := by omega

def total {α : Type} (xs : List α) (f : α → Rat) := (xs.map f).sum

theorem game {α : Type} (xs : List α) (p u loss : α → Rat) (cap : Rat)
    (hp : ∀ i ∈ xs, p i ≤ cap * u i)
    (h : ∀ i ∈ xs, 0 ≤ loss i) :
    total xs (fun i => p i * loss i) ≤ cap * total xs (fun i => u i * loss i) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have hh := price_bound _ _ _ (hp i (by simp)) (h i (by simp))
    have ht := ih (fun j hj => hp j (by simp [hj])) (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons] at ht ⊢
    grind

theorem forced (d s p : Rat) (hs : 0 < s)
    (budget : p*(d*s) ≤ s) : p*d ≤ 1 := by
  apply Classical.byContradiction; intro h
  have hh := Rat.mul_lt_mul_of_pos_right (show 1 < p*d by grind) hs
  grind

theorem gauge (i j k x y z : Int) (hi : i*i=1) (hj : j*j=1) (hk : k*k=1) :
    (i*x*j)*(j*y*k)*(k*z*i) = x*y*z := by
  calc
    _ = (i*i)*(j*j)*(k*k)*(x*y*z) := by grind
    _ = _ := by rw [hi,hj,hk]; simp

theorem merge (r i j x : Int) :
    (r-(1-x)*i)*(r-(1-x)*j) - r*(r-(1-x)*(i+j)) = (1-x)^2*i*j := by grind

theorem wrap (r i j x : Int) :
    (r-(1-x)*i)*(r-(1-x)*j) - x*r*(r-(1-x)*(i+j-r)) =
    (1-x)^2*(r-i)*(r-j) := by grind

theorem cut_bound (r D n B : Nat) (k L loss score : Int)
    (hl : 0 ≤ L)
    (budget : n ≤ r*D) (localLoss : loss ≤ L*n)
    (slope : k + L*r ≤ B) (bill : score = (B:Int)*D-loss) :
    k*D ≤ score := by
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr budget) hl
  have h2 := Int.mul_le_mul_of_nonneg_right slope (Int.natCast_nonneg D)
  simp only [Int.natCast_mul] at h1
  grind

theorem northcott (D : Nat) (k score bound : Int)
    (hk : 0 < k) (lb : k*D ≤ score) (ub : score ≤ bound) :
    D ≤ bound.toNat := by
  have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg D)
  omega

end ATG.Spectral.AdelicSelection
