import Std

/-! Chapter VII. The polynomial identities are proved over an arbitrary
commutative ring, including the integral and characteristic-two tables. -/
namespace ATG.Calculus
open Lean.Grind

structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

structure Triple (R : Type) where
  x : R
  y : R
  z : R

variable {R : Type} [CommRing R]

def Mat2.mm (p q : Mat2 R) : Mat2 R :=
  ⟨p.a*q.a+p.b*q.c, p.a*q.b+p.b*q.d, p.c*q.a+p.d*q.c, p.c*q.b+p.d*q.d⟩

def Mat2.trace (p : Mat2 R) := p.a + p.d

namespace Restriction

abbrev Mat3 (R : Type) := Triple (Triple R)

/-- The six signed permutations in one Levi-Civita contraction. -/
def volume (u v w : Triple R) :=
  u.x*v.y*w.z + u.y*v.z*w.x + u.z*v.x*w.y -
  u.x*v.z*w.y - u.y*v.x*w.z - u.z*v.y*w.x

/-- Contract the row indices, then the column indices, independently. -/
def epsSquare (p q z : Mat3 R) :=
  volume p.x q.y z.z + volume p.y q.z z.x + volume p.z q.x z.y -
  volume p.x q.z z.y - volume p.y q.x z.z - volume p.z q.y z.x

/-- Integral substitutions on the three arguments (transposes of the leg maps). -/
def A (m : Mat2 R) : Mat3 R :=
  ⟨⟨0,m.d,m.a⟩, ⟨-m.d,0,m.c⟩, ⟨m.b,m.d,m.b⟩⟩

def B (m : Mat2 R) : Mat3 R :=
  ⟨⟨0,-m.d,m.c⟩, ⟨m.d,0,m.d⟩, ⟨m.a,m.b,m.c⟩⟩

def C (m : Mat2 R) : Mat3 R :=
  ⟨⟨-m.d,m.b,0⟩, ⟨m.c,-m.a,0⟩, ⟨0,0,0⟩⟩

def combine₂ (s t : R) (m n : Mat2 R) : Mat2 R :=
  ⟨s*m.a+t*n.a, s*m.b+t*n.b, s*m.c+t*n.c, s*m.d+t*n.d⟩

def combine₃ (s t : R) (m n : Mat3 R) : Mat3 R :=
  let row (u v : Triple R) := Triple.mk (s*u.x+t*v.x) (s*u.y+t*v.y) (s*u.z+t*v.z)
  ⟨row m.x n.x, row m.y n.y, row m.z n.z⟩

theorem linear (s t : R) (m n : Mat2 R) :
    A (combine₂ s t m n) = combine₃ s t (A m) (A n) ∧
    B (combine₂ s t m n) = combine₃ s t (B m) (B n) ∧
    C (combine₂ s t m n) = combine₃ s t (C m) (C n) := by
  simp only [A, B, C, combine₂, combine₃, Triple.mk.injEq]
  grind

/-- Equality as trilinear forms, for all three matrix arguments. -/
theorem integral_restriction (x y z : Mat2 R) :
    epsSquare (A x) (B y) (C z) = ((x.mm y).mm z).trace := by
  unfold epsSquare A B C volume Mat2.trace Mat2.mm
  grind

end Restriction

structure Octonion (R : Type) where
  r : R
  i : R
  j : R
  k : R
  l : R
  il : R
  jl : R
  kl : R

namespace Octonion

/-- Fano orientation 123, 145, 246, 347, 176, 257, 365. -/
def mul (x y : Octonion R) : Octonion R :=
  ⟨x.r*y.r - x.i*y.i - x.j*y.j - x.k*y.k - x.l*y.l - x.il*y.il - x.jl*y.jl - x.kl*y.kl,
   x.r*y.i + x.i*y.r + x.j*y.k - x.k*y.j + x.l*y.il - x.il*y.l + x.kl*y.jl - x.jl*y.kl,
   x.r*y.j + x.j*y.r + x.k*y.i - x.i*y.k + x.l*y.jl - x.jl*y.l + x.il*y.kl - x.kl*y.il,
   x.r*y.k + x.k*y.r + x.i*y.j - x.j*y.i + x.l*y.kl - x.kl*y.l + x.jl*y.il - x.il*y.jl,
   x.r*y.l + x.l*y.r + x.il*y.i - x.i*y.il + x.jl*y.j - x.j*y.jl + x.kl*y.k - x.k*y.kl,
   x.r*y.il + x.il*y.r + x.i*y.l - x.l*y.i + x.kl*y.j - x.j*y.kl + x.k*y.jl - x.jl*y.k,
   x.r*y.jl + x.jl*y.r + x.j*y.l - x.l*y.j + x.i*y.kl - x.kl*y.i + x.il*y.k - x.k*y.il,
   x.r*y.kl + x.kl*y.r + x.k*y.l - x.l*y.k + x.jl*y.i - x.i*y.jl + x.j*y.il - x.il*y.j⟩

def norm (x : Octonion R) :=
  x.r^2 + x.i^2 + x.j^2 + x.k^2 + x.l^2 + x.il^2 + x.jl^2 + x.kl^2

instance : Mul (Octonion R) := ⟨mul⟩

set_option maxHeartbeats 4000000 in
theorem hurwitz (x y : Octonion R) : norm (x*y) = norm x * norm y := by
  change norm (mul x y) = _
  unfold norm mul
  grind

set_option maxHeartbeats 2000000 in
theorem left_alternative (x y : Octonion R) : x * (x * y) = (x * x) * y := by
  change mul x (mul x y) = mul (mul x x) y
  unfold mul
  congr 1 <;> grind

set_option maxHeartbeats 2000000 in
theorem right_alternative (x y : Octonion R) : (y * x) * x = y * (x * x) := by
  change mul (mul y x) x = mul y (mul x x)
  unfold mul
  congr 1 <;> grind

def e₁ : Octonion Int := ⟨0,1,0,0,0,0,0,0⟩
def e₂ : Octonion Int := ⟨0,0,1,0,0,0,0,0⟩
def e₄ : Octonion Int := ⟨0,0,0,0,1,0,0,0⟩

theorem non_associative : (e₁ * e₂) * e₄ ≠ e₁ * (e₂ * e₄) := by
  intro h
  have bad := congrArg kl h
  exact (by decide : (1 : Int) ≠ -1) bad

/-- The seven free imaginary coordinates. -/
abbrev Imag (R : Type) [CommRing R] := {x : Octonion R // x.r = 0}

def X₇ (x y : Imag R) : Imag R :=
  ⟨{mul x.val y.val with r := 0}, rfl⟩

def opposite (x : Imag R) : Imag R :=
  ⟨⟨0,-x.val.i,-x.val.j,-x.val.k,-x.val.l,-x.val.il,-x.val.jl,-x.val.kl⟩,rfl⟩

def dot (x y : Imag R) :=
  x.val.i*y.val.i + x.val.j*y.val.j + x.val.k*y.val.k + x.val.l*y.val.l +
  x.val.il*y.val.il + x.val.jl*y.val.jl + x.val.kl*y.val.kl

theorem antisymmetric (x y : Imag R) : X₇ x y = opposite (X₇ y x) := by
  apply Subtype.ext
  simp only [X₇, opposite, mul, x.property, y.property, Octonion.mk.injEq]
  grind

theorem orthogonal (x y : Imag R) : dot (X₇ x y) x = 0 ∧ dot (X₇ x y) y = 0 := by
  simp only [dot, X₇, mul, x.property, y.property]
  grind

end Octonion

namespace Sl₂

/-- Coordinates in the ordered basis E₁₂, E₂₁, H. -/
def matrix (u : Triple R) : Mat2 R := ⟨u.z,u.x,u.y,-u.z⟩

def comm (x y : Mat2 R) : Mat2 R :=
  let p := x.mm y
  let q := y.mm x
  ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩

def bracket (u v : Triple R) : Triple R :=
  let p := comm (matrix u) (matrix v)
  ⟨p.b,p.c,p.a⟩

theorem bracket_matrix (u v : Triple R) :
    matrix (bracket u v) = comm (matrix u) (matrix v) := by
  simp only [matrix, bracket, comm, Mat2.mm, Mat2.mk.injEq]
  grind

def pairing (u : Triple R) : Triple R := ⟨u.y,u.x,2*u.z⟩

theorem trace_pairing (u v : Triple R) :
    ((matrix u).mm (matrix v)).trace =
      (pairing u).x*v.x + (pairing u).y*v.y + (pairing u).z*v.z := by
  unfold matrix Mat2.mm Mat2.trace pairing
  grind

theorem trace_bracket (u v w : Triple R) :
    ((comm (matrix u) (matrix v)).mm (matrix w)).trace = 2 * Restriction.volume u v w := by
  unfold comm matrix Mat2.mm Mat2.trace Restriction.volume
  grind

/-- The trace identification when two is a unit. -/
theorem pairing_inverse (half : R) (h : 2*half = 1) (u : Triple R) :
    let inv := fun v : Triple R => Triple.mk v.y v.x (half*v.z)
    inv (pairing u) = u ∧ pairing (inv u) = u := by
  cases u
  simp only [pairing, Triple.mk.injEq]
  grind

theorem pairing_not_onto_int : ¬ ∃ u : Triple Int, pairing u = ⟨0,0,1⟩ := by
  rintro ⟨u,h⟩
  have h₂ : 2*u.z = 1 := congrArg Triple.z h
  omega

/-- No nontrivial linear functional kills all outputs, even integrally. -/
theorem full_rank (a b c : Int)
    (h : ∀ u v : Triple Int, a*(bracket u v).x + b*(bracket u v).y + c*(bracket u v).z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx := h ⟨0,0,1⟩ ⟨1,0,0⟩
  have hy := h ⟨0,0,1⟩ ⟨0,1,0⟩
  have hz := h ⟨1,0,0⟩ ⟨0,1,0⟩
  simp [bracket, comm, matrix, Mat2.mm] at hx hy hz
  omega

abbrev F₂ := Fin 2

private theorem collapse (u v : Triple F₂) :
    bracket u v = ⟨0,0,u.x*v.y-u.y*v.x⟩ := by
  simp only [bracket, comm, matrix, Mat2.mm, Triple.mk.injEq]
  grind

/-- The image is exactly the scalar line, including its nonzero generator. -/
theorem image_char_two (w : Triple F₂) :
    (∃ u v, bracket u v = w) ↔ ∃ a, w = ⟨0,0,a⟩ := by
  constructor
  · rintro ⟨u,v,rfl⟩
    exact ⟨_,collapse u v⟩
  · rintro ⟨a,rfl⟩
    refine ⟨⟨1,0,0⟩,⟨0,a,0⟩,?_⟩
    rw [collapse]
    simp <;> grind

theorem central_char_two (u v w : Triple F₂) : bracket (bracket u v) w = ⟨0,0,0⟩ := by
  rw [collapse, collapse]
  simp <;> grind

end Sl₂
end ATG.Calculus
