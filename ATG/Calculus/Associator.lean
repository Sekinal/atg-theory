import ATG.Calculus.LieOctonion

/-! Chapters XIII and XVI. The compact octonion table, without division
by two, and weighted contractions of the oriented Fano plane. -/
namespace ATG.Calculus.Octonion
open Lean.Grind
variable {R : Type} [CommRing R]

def lin (a b : R) (x y : Octonion R) : Octonion R :=
  ⟨a*x.r+b*y.r, a*x.i+b*y.i, a*x.j+b*y.j, a*x.k+b*y.k,
   a*x.l+b*y.l, a*x.il+b*y.il, a*x.jl+b*y.jl, a*x.kl+b*y.kl⟩

def assoc (x y z : Octonion R) := lin 1 (-1) ((x*y)*z) (x*(y*z))

def inner (x y : Octonion R) :=
  x.r*y.r + x.i*y.i + x.j*y.j + x.k*y.k + x.l*y.l +
  x.il*y.il + x.jl*y.jl + x.kl*y.kl

def four (x y z w : Octonion R) := inner (assoc x y z) w

def neg (x : Octonion R) : Octonion R :=
  ⟨-x.r,-x.i,-x.j,-x.k,-x.l,-x.il,-x.jl,-x.kl⟩

private theorem mul_left (a b : R) (x y z : Octonion R) :
    lin a b x y * z = lin a b (x*z) (y*z) := by
  change mul (lin a b x y) z = lin a b (mul x z) (mul y z)
  unfold mul lin
  congr 1 <;> grind

private theorem mul_right (a b : R) (x y z : Octonion R) :
    z * lin a b x y = lin a b (z*x) (z*y) := by
  change mul z (lin a b x y) = lin a b (mul z x) (mul z y)
  unfold mul lin
  congr 1 <;> grind

private theorem interchange (a b : R) (x y z w : Octonion R) :
    lin 1 (-1) (lin a b x y) (lin a b z w) =
    lin a b (lin 1 (-1) x z) (lin 1 (-1) y w) := by
  unfold lin
  congr 1 <;> grind

theorem trilinear (a b : R) (x y z w : Octonion R) :
    assoc (lin a b x y) z w = lin a b (assoc x z w) (assoc y z w) ∧
    assoc z (lin a b x y) w = lin a b (assoc z x w) (assoc z y w) ∧
    assoc z w (lin a b x y) = lin a b (assoc z w x) (assoc z w y) := by
  unfold assoc
  simp only [mul_left, mul_right, interchange, and_self]

private theorem inner_left (a b : R) (x y z : Octonion R) :
    inner (lin a b x y) z = a*inner x z + b*inner y z := by
  unfold inner lin
  grind

theorem quadrilinear (a b : R) (x y z w v : Octonion R) :
    four (lin a b x y) z w v = a*four x z w v + b*four y z w v ∧
    four z (lin a b x y) w v = a*four z x w v + b*four z y w v ∧
    four z w (lin a b x y) v = a*four z w x v + b*four z w y v ∧
    four z w v (lin a b x y) = a*four z w v x + b*four z w v y := by
  unfold four
  have h := trilinear a b x y z w
  rw [h.1, h.2.1, h.2.2, inner_left, inner_left, inner_left]
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold inner lin
  grind

def scalar (s : R) : Octonion R := ⟨s,0,0,0,0,0,0,0⟩

private theorem cancel (x : Octonion R) : lin 1 (-1) x x = scalar 0 := by
  unfold lin scalar
  congr 1 <;> grind

private theorem diagonal (x z : Octonion R) :
    assoc x x z = scalar 0 ∧ assoc z x x = scalar 0 := by
  unfold assoc
  rw [left_alternative, right_alternative]
  exact ⟨cancel _, cancel _⟩

private theorem polar {u v : Octonion R}
    (h : lin 1 1 (lin 1 1 (scalar 0) u) (lin 1 1 v (scalar 0)) = scalar 0) :
    u = neg v := by
  cases u
  simp only [lin, scalar, neg, Octonion.mk.injEq] at *
  grind

/-- Polarize the two alternative laws. No characteristic restriction. -/
theorem assoc_swaps (x y z : Octonion R) :
    assoc x y z = neg (assoc y x z) ∧ assoc x y z = neg (assoc x z y) := by
  constructor
  · have h := (diagonal (lin 1 1 x y) z).1
    rw [(trilinear ..).1, (trilinear ..).2.1, (trilinear ..).2.1,
      (diagonal x z).1, (diagonal y z).1] at h
    exact polar h
  · have h := (diagonal (lin 1 1 y z) x).2
    rw [(trilinear ..).2.1, (trilinear ..).2.2, (trilinear ..).2.2,
      (diagonal y x).2, (diagonal z x).2] at h
    exact polar h

private theorem inner_neg (x y : Octonion R) : inner (neg x) y = -inner x y := by
  unfold inner neg
  grind

set_option maxHeartbeats 6000000 in
private theorem last_swap (x y z w : Octonion R) : four x y z w = -four x y w z := by
  change inner (lin 1 (-1) (mul (mul x y) z) (mul x (mul y z))) w =
    -inner (lin 1 (-1) (mul (mul x y) w) (mul x (mul y w))) z
  unfold inner lin mul
  grind

/-- Adjacent transpositions generate all permutations of the four sites. -/
theorem four_swaps (x y z w : Octonion R) :
    four x y z w = -four y x z w ∧ four x y z w = -four x z y w ∧
    four x y z w = -four x y w z := by
  refine ⟨?_,?_,last_swap ..⟩
  · unfold four
    rw [(assoc_swaps ..).1, inner_neg]
  · unfold four
    rw [(assoc_swaps ..).2, inner_neg]

theorem real_zero (s : R) (x y z : Octonion R) :
    four (scalar s) x y z = 0 ∧ four x (scalar s) y z = 0 ∧
    four x y (scalar s) z = 0 ∧ four x y z (scalar s) = 0 := by
  have h : four x y z (scalar s) = 0 := by
    change inner (lin 1 (-1) (mul (mul x y) z) (mul x (mul y z))) (scalar s) = 0
    unfold inner scalar lin mul
    grind
  have a := (four_swaps x y (scalar s) z).2.2
  have b := (four_swaps x (scalar s) y z).2.1
  have c := (four_swaps (scalar s) x y z).1
  grind

def e₃ : Octonion Int := ⟨0,0,0,1,0,0,0,0⟩
def e₅ : Octonion Int := ⟨0,0,0,0,0,1,0,0⟩
def e₆ : Octonion Int := ⟨0,0,0,0,0,0,1,0⟩
def e₇ : Octonion Int := ⟨0,0,0,0,0,0,0,1⟩

theorem nonzero : four e₁ e₂ e₄ e₇ = 2 ∧ four e₁ e₂ e₄ e₇ ≠ 0 := by decide +kernel

theorem seven_terms :
    four e₁ e₂ e₄ e₇ = 2 ∧ four e₁ e₂ e₅ e₆ = -2 ∧
    four e₁ e₃ e₄ e₆ = -2 ∧ four e₁ e₃ e₅ e₇ = -2 ∧
    four e₂ e₃ e₄ e₅ = 2 ∧ four e₂ e₃ e₆ e₇ = -2 ∧
    four e₄ e₅ e₆ e₇ = -2 := by decide +kernel

/-- Seven nonzero entries with distinct labels at every site. The
diagonal minor below is for the 1|3 flattening. -/
def at7 {α : Type} (a b c d e f g : α) : Fin 7 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g

def basis := at7 e₁ e₂ e₃ e₄ e₅ e₆ e₇

theorem seven_diagonal : ∀ i j : Fin 7,
    four (basis i) (at7 e₂ e₁ e₆ e₅ e₇ e₄ e₃ j)
      (at7 e₄ e₅ e₁ e₂ e₃ e₇ e₆ j) (at7 e₇ e₆ e₄ e₃ e₁ e₅ e₂ j) =
        if i = j then 2 else 0 := by decide +kernel

namespace Fano
abbrev Index := Fin 7

/-- For each ordered input pair, record the output, line and sign.
Rows and columns are zero based. The diagonal is masked by weight. -/
structure Edge where
  out : Index
  line : Index
  positive : Bool

def edge : Index → Index → Edge := at7
  (at7 ⟨0,0,false⟩ ⟨2,0,true⟩ ⟨1,0,false⟩ ⟨4,1,true⟩ ⟨3,1,false⟩ ⟨6,4,false⟩ ⟨5,4,true⟩)
  (at7 ⟨2,0,false⟩ ⟨1,0,false⟩ ⟨0,0,true⟩ ⟨5,2,true⟩ ⟨6,5,true⟩ ⟨3,2,false⟩ ⟨4,5,false⟩)
  (at7 ⟨1,0,true⟩ ⟨0,0,false⟩ ⟨2,0,false⟩ ⟨6,3,true⟩ ⟨5,6,false⟩ ⟨4,6,true⟩ ⟨3,3,false⟩)
  (at7 ⟨4,1,false⟩ ⟨5,2,false⟩ ⟨6,3,false⟩ ⟨3,0,false⟩ ⟨0,1,true⟩ ⟨1,2,true⟩ ⟨2,3,true⟩)
  (at7 ⟨3,1,true⟩ ⟨6,5,false⟩ ⟨5,6,true⟩ ⟨0,1,false⟩ ⟨4,0,false⟩ ⟨2,6,false⟩ ⟨1,5,true⟩)
  (at7 ⟨6,4,true⟩ ⟨3,2,true⟩ ⟨4,6,false⟩ ⟨1,2,false⟩ ⟨2,6,true⟩ ⟨5,0,false⟩ ⟨0,4,false⟩)
  (at7 ⟨5,4,false⟩ ⟨4,5,true⟩ ⟨3,3,true⟩ ⟨2,3,false⟩ ⟨1,5,false⟩ ⟨0,4,true⟩ ⟨6,0,false⟩)

def weight (c : Index → R) (i j : Index) : R :=
  if i = j then 0 else if (edge i j).positive then c (edge i j).line else -c (edge i j).line

def tensor (c : Index → R) (i j k : Index) : R :=
  if (edge i j).out = k then weight c i j else 0

/-- Agreement with the imaginary part of the imported multiplication. -/
theorem compact_table : ∀ i j k, tensor (fun _ => (1 : Int)) i j k =
    inner (basis i * basis j) (basis k) := by decide +kernel

private def signLine (i j k : Index) : Option (Index × Bool) :=
  if (edge i j).out = k then
    if i = j then none else some ((edge i j).line,(edge i j).positive)
  else none

private theorem rotate : ∀ i j k, signLine i j k = signLine j k i := by decide +kernel

private theorem decode (c : Index → R) (i j k : Index) :
    tensor c i j k = (signLine i j k).elim 0
      (fun p => if p.2 then c p.1 else -c p.1) := by
  unfold tensor signLine weight
  split
  · split <;> rfl
  · rfl

theorem cyclic (c : Index → R) (i j k : Index) :
    tensor c i j k = tensor c j k i := by
  rw [decode, decode, rotate]

def sum (f : Index → R) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

/-- The three incident lines at each point in order 123, 145, 246,
347, 176, 257, 365. -/
def incident (i : Index) : Index × Index × Index :=
  at7 (0,1,4) (0,2,5) (0,3,6) (1,2,3) (1,5,6) (2,4,6) (3,4,5) i

def mass (c : Index → R) (i : Index) :=
  let (l,m,n) := incident i
  c l ^ 2 + c m ^ 2 + c n ^ 2

private theorem cases7 : ∀ i : Index, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
    i = 4 ∨ i = 5 ∨ i = 6 := by decide +kernel

private theorem spike (p : Index) (a : R) :
    sum (fun k => if p = k then a else 0) = a := by
  rcases cases7 p with h|h|h|h|h|h|h <;> subst p <;>
    simp +decide only [sum, ↓reduceIte] <;> grind

private theorem unique : ∀ i j k, (edge i k).out = (edge j k).out → i = j := by
  decide +kernel

private theorem along (c : Index → R) (i j k : Index) :
    sum (fun l => tensor c i k l * tensor c j k l) =
      if i = j then weight c i k ^ 2 else 0 := by
  split
  next h =>
    subst j
    rw [← spike (edge i k).out (weight c i k ^ 2)]
    apply congrArg sum
    funext l
    unfold tensor
    split <;> grind
  next h =>
    have ne : (edge i k).out ≠ (edge j k).out := fun e => h (unique i j k e)
    have zero : (fun l => tensor c i k l * tensor c j k l) = (fun _ => (0 : R)) := by
      funext l
      unfold tensor
      split <;> split <;> grind
    rw [zero]
    unfold sum
    grind

theorem row_mass (c : Index → R) (i : Index) :
    sum (fun j => weight c i j ^ 2) = 2 * mass c i := by
  rcases cases7 i with h|h|h|h|h|h|h <;> subst i <;>
    simp +decide only [sum, weight, edge, at7, mass, incident, ↓reduceIte] <;> grind

def gram (c : Index → R) (i j : Index) :=
  sum fun k => sum fun l => tensor c i k l * tensor c j k l

theorem marginal (c : Index → R) (i j : Index) :
    gram c i j = if i = j then 2 * mass c i else 0 := by
  simp only [gram, along]
  by_cases h : i = j
  · simp only [h, ↓reduceIte, row_mass]
  · simp only [h, ↓reduceIte, sum]
    grind

/-- Contracting either of the other two legs gives the same matrix. -/
theorem all_legs (c : Index → R) (i j : Index) :
    (sum fun k => sum fun l => tensor c l i k * tensor c l j k) = gram c i j ∧
    (sum fun k => sum fun l => tensor c k l i * tensor c k l j) = gram c i j := by
  unfold gram
  constructor <;> apply congrArg sum <;> funext k <;> apply congrArg sum <;> funext l
  · rw [cyclic c l i k, cyclic c l j k]
  · rw [cyclic c k l i, cyclic c k l j, cyclic c l i k, cyclic c l j k]

theorem uniform (c : R) (i j : Index) :
    gram (fun _ => c) i j = if i = j then 6*c^2 else 0 := by
  rw [marginal]
  unfold mass
  split <;> grind

theorem frobenius (c : R) :
    (sum fun i => sum fun j => sum fun k => tensor (fun _ => c) i j k ^ 2) = 42*c^2 := by
  have e (i : Index) : (sum fun j => sum fun k => tensor (fun _ => c) i j k ^ 2) = 6*c^2 := by
    have h := uniform c i i
    simp only [gram, ↓reduceIte] at h
    rw [← h]
    apply congrArg sum
    funext j
    apply congrArg sum
    funext k
    grind
  simp only [e]
  unfold sum
  grind

end Fano
end ATG.Calculus.Octonion
