import ATG.Calculus.LieOctonion
import ATG.Calculus.Canonical

/-! Chapters XII and XVII. Integral changes of basis and the alternating
operator tuple. A tensor is viewed as a family of fibers on the active leg. -/
namespace ATG.Arithmetic.GITCapacity
open ATG.Calculus

abbrev V₂ := Int × Int
abbrev V₃ := Triple Int
abbrev M₂ := Mat2 Int
abbrev M₃ := Restriction.Mat3 Int

def unimodular (d : Int) := d = 1 ∨ d = -1

def act₂ (g : M₂) (v : V₂) : V₂ := (g.a*v.1 + g.b*v.2, g.c*v.1 + g.d*v.2)
def det₂ (g : M₂) := g.a*g.d - g.b*g.c
def adj₂ (g : M₂) : M₂ := ⟨g.d,-g.b,-g.c,g.a⟩
def scale₂ (s : Int) (v : V₂) : V₂ := (s*v.1,s*v.2)
def inv₂ (g : M₂) : M₂ := Restriction.combine₂ (det₂ g) 0 (adj₂ g) g

theorem inverse₂ (g : M₂) (h : unimodular (det₂ g)) (v : V₂) :
    act₂ (inv₂ g) (act₂ g v) = v ∧ act₂ g (act₂ (inv₂ g) v) = v := by
  have formula (s : Int) :
      let f := Restriction.combine₂ s 0 (adj₂ g) g
      act₂ f (act₂ g v) = scale₂ (s*det₂ g) v ∧
      act₂ g (act₂ f v) = scale₂ (s*det₂ g) v := by
    simp only [act₂, scale₂, adj₂, det₂, Restriction.combine₂, Prod.mk.injEq]
    grind
  have hyp := formula (det₂ g)
  change act₂ (inv₂ g) _ = _ ∧ act₂ g (act₂ (inv₂ g) v) = _ at hyp
  rw [show det₂ g * det₂ g = 1 by rcases h with h|h <;> rw [h] <;> decide] at hyp
  simpa [scale₂] using hyp

def dot (a v : V₃) := a.x*v.x + a.y*v.y + a.z*v.z
def act₃ (g : M₃) (v : V₃) : V₃ := ⟨dot g.x v, dot g.y v, dot g.z v⟩
def det₃ (g : M₃) := Restriction.volume g.x g.y g.z
def scale₃ (s : Int) (v : V₃) : V₃ := ⟨s*v.x,s*v.y,s*v.z⟩

def adj₃ (g : M₃) : M₃ :=
  let a := g.x
  let b := g.y
  let c := g.z
  ⟨⟨b.y*c.z-b.z*c.y, a.z*c.y-a.y*c.z, a.y*b.z-a.z*b.y⟩,
   ⟨b.z*c.x-b.x*c.z, a.x*c.z-a.z*c.x, a.z*b.x-a.x*b.z⟩,
   ⟨b.x*c.y-b.y*c.x, a.y*c.x-a.x*c.y, a.x*b.y-a.y*b.x⟩⟩

def inv₃ (g : M₃) : M₃ := Restriction.combine₃ (det₃ g) 0 (adj₃ g) g

set_option maxHeartbeats 1000000 in
theorem inverse₃ (g : M₃) (h : unimodular (det₃ g)) (v : V₃) :
    act₃ (inv₃ g) (act₃ g v) = v ∧ act₃ g (act₃ (inv₃ g) v) = v := by
  have formula (s : Int) :
      let f := Restriction.combine₃ s 0 (adj₃ g) g
      act₃ f (act₃ g v) = scale₃ (s*det₃ g) v ∧
      act₃ g (act₃ f v) = scale₃ (s*det₃ g) v := by
    simp only [act₃, dot, scale₃, adj₃, det₃, Restriction.volume, Restriction.combine₃,
      Triple.mk.injEq]
    grind
  have hyp := formula (det₃ g)
  change act₃ (inv₃ g) _ = _ ∧ act₃ g (act₃ (inv₃ g) v) = _ at hyp
  rw [show det₃ g * det₃ g = 1 by rcases h with h|h <;> rw [h] <;> decide] at hyp
  simpa [scale₃] using hyp

def divides₂ (m : Nat) (v : V₂) := (m : Int) ∣ v.1 ∧ (m : Int) ∣ v.2
def divides₃ (m : Nat) (v : V₃) := (m : Int) ∣ v.x ∧ (m : Int) ∣ v.y ∧ (m : Int) ∣ v.z

private theorem forward₂ (g : M₂) (m : Nat) (v : V₂) (h : divides₂ m v) :
    divides₂ m (act₂ g v) := by
  rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨⟨g.a*a+g.b*b, ?_⟩, ⟨g.c*a+g.d*b, ?_⟩⟩ <;> unfold act₂ <;> grind

private theorem forward₃ (g : M₃) (m : Nat) (v : V₃) (h : divides₃ m v) :
    divides₃ m (act₃ g v) := by
  rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  have row (r : V₃) : (m : Int) ∣ dot r v := by
    refine ⟨dot r ⟨a,b,c⟩, ?_⟩
    unfold dot
    grind
  exact ⟨row g.x,row g.y,row g.z⟩

theorem content₂ (g : M₂) (h : unimodular (det₂ g)) (m : Nat) (v : V₂) :
    divides₂ m (act₂ g v) ↔ divides₂ m v := by
  refine ⟨fun hv => ?_, forward₂ g m v⟩
  have back := forward₂ (inv₂ g) m _ hv
  rwa [(inverse₂ g h v).1] at back

theorem content₃ (g : M₃) (h : unimodular (det₃ g)) (m : Nat) (v : V₃) :
    divides₃ m (act₃ g v) ↔ divides₃ m v := by
  refine ⟨fun hv => ?_, forward₃ g m v⟩
  have back := forward₃ (inv₃ g) m _ hv
  rwa [(inverse₃ g h v).1] at back

theorem tensor₂ {I : Type} (g : M₂) (h : unimodular (det₂ g)) (m : Nat) (T : I → V₂) :
    (∀ i, divides₂ m (act₂ g (T i))) ↔ ∀ i, divides₂ m (T i) :=
  forall_congr' fun i => content₂ g h m (T i)

theorem tensor₃ {I : Type} (g : M₃) (h : unimodular (det₃ g)) (m : Nat) (T : I → V₃) :
    (∀ i, divides₃ m (act₃ g (T i))) ↔ ∀ i, divides₃ m (T i) :=
  forall_congr' fun i => content₃ g h m (T i)

namespace Alternating
open LeviCivita

def sum3 (f : Axis → Rat) := f 0 + f 1 + f 2

def gramRight (i j : Axis) := sum3 fun k => sum3 fun r => eps r i k * eps r j k
def gramLeft (i j : Axis) := sum3 fun k => sum3 fun r => eps i r k * eps j r k

theorem balanced : ∀ i j, gramRight i j = 2 * delta i j ∧
    gramLeft i j = 2 * delta i j := by decide +kernel

theorem frobenius :
    (sum3 fun i => sum3 fun j => sum3 fun k => (eps i j k)^2) = 6 := by decide +kernel

def pencil (a b c : Rat) (i j : Axis) := a*eps i j 0 + b*eps i j 1 + c*eps i j 2
def row (A : Axis → Axis → Rat) (i : Axis) : Triple Rat := ⟨A i 0,A i 1,A i 2⟩

theorem singular (a b c : Rat) :
    let A := pencil a b c
    Restriction.volume (row A 0) (row A 1) (row A 2) = 0 := by
  have rows : row (pencil a b c) 0 = ⟨0,c,-b⟩ ∧
      row (pencil a b c) 1 = ⟨-c,0,a⟩ ∧ row (pencil a b c) 2 = ⟨b,-a,0⟩ := by
    simp +decide only [row, pencil, eps, Triple.mk.injEq, ↓reduceIte]
    grind
  simp only [rows.1, rows.2.1, rows.2.2, Restriction.volume]
  grind

/-- Kernel equations for the size-two substitution (I, E₁₂, E₂₁). -/
theorem blowup_injective (x y z : Rat × Rat)
    (first : ((0,y.1) : Rat × Rat) = (z.2,0))
    (second : z = (0,x.1)) (third : y = (x.2,0)) :
    x = (0,0) ∧ y = (0,0) ∧ z = (0,0) := by
  cases x
  grind

/-- Apply the signed slices to the two coordinates of a block vector.
The two scalar rows of each 2×2 block use I, E₁₂ and E₂₁. -/
def blowup (v : Axis → Rat × Rat) (i : Axis) : Rat × Rat :=
  (sum3 fun j => eps i j 0 * (v j).1 + eps i j 1 * (v j).2,
   sum3 fun j => eps i j 0 * (v j).2 + eps i j 2 * (v j).1)

theorem full_blowup (v : Axis → Rat × Rat) (ker : ∀ i, blowup v i = (0,0)) :
    ∀ i, v i = (0,0) := by
  have a := ker 0
  have b := ker 1
  have c := ker 2
  simp +decide only [blowup, sum3, eps, ↓reduceIte, Prod.mk.injEq] at a b c
  have h := blowup_injective (v 0) (v 1) (v 2)
    (by simp only [Prod.mk.injEq]; grind)
    (by apply Prod.ext <;> grind)
    (by apply Prod.ext <;> grind)
  intro i
  have cases : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases i with e|e|e <;> rw [e] <;> grind

end Alternating

/-- The four slices E₁₁, E₁₂, E₂₃ and E₃₃. -/
def shrunk (i : Fin 4) : M₃ :=
  let zero : V₃ := ⟨0,0,0⟩
  let e : V₃ := ⟨0,0,1⟩
  if i = 0 then ⟨⟨1,0,0⟩,zero,zero⟩ else if i = 1 then ⟨⟨0,1,0⟩,zero,zero⟩
  else if i = 2 then ⟨zero,e,zero⟩ else ⟨zero,zero,e⟩

theorem shrunk_plane (a b : Int) (i : Fin 4) :
    act₃ (shrunk i) ⟨a,b,0⟩ = ⟨if i = 0 then a else if i = 1 then b else 0,0,0⟩ := by
  unfold shrunk
  by_cases h : i = 0
  · simp [h, act₃, dot]
  by_cases k : i = 1
  · simp [k, act₃, dot]
  simp only [h, k, ↓reduceIte]
  split <;> simp [act₃, dot]

end ATG.Arithmetic.GITCapacity
