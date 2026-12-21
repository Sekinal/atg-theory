import ATG.Core.Layout
import ATG.Calculus.Canonical

/-! Chapter XI. Integer bounds in exponentiated coordinates, wire errors,
and the differential of the warm direct law. -/
namespace ATG.Spectral.InformationGeometry

/-- Multiplicative recurrence for a binomial row. -/
def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => binom n k * (n-k) / (k+1)

/-- Bisect a bracket for the least integer whose cube covers N. -/
def bisect (N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    let mid := (lo+hi)/2
    if N ≤ mid^3 then bisect N fuel lo mid else bisect N fuel mid hi

def product47 (i j : Nat) := binom 47 i * binom 47 j * binom 47 (47-i-j)

def ceiling47 (i j : Nat) := bisect (product47 i j) 47 0 (2^47)

def triangleSum (f : Nat → Nat → Nat) :=
  ((List.range 48).map fun i => ((List.range (48-i)).map (f i)).sum).sum

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem copies47 :
    triangleSum ceiling47 = 136391786695617 ∧
    136391786695617 < 140737488355328 ∧ 140737488355328 = 2^47 := by
  decide +kernel

/-- At scale three take exp(47 P / 3). The patch value 3 log 2
requires 2^47, while the restriction bounds this coordinate above. -/
theorem no_gluing (value : Rat) (localValue : value = 2^47)
    (globalBound : value ≤ (triangleSum ceiling47 : Rat)) : False := by
  rw [copies47.1, localValue] at globalBound
  exact (by decide +kernel : ¬ (2 : Rat)^47 ≤ (136391786695617 : Nat)) globalBound

/- Check both sides of every cube bracket, independently of the search. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem ceilings_exact (i j : Nat) (h : i+j ≤ 47) :
    (ceiling47 i j - 1)^3 < product47 i j ∧ product47 i j ≤ (ceiling47 i j)^3 := by
  have cert : (List.range 48).all (fun a => (List.range (48-a)).all (fun b =>
      decide ((ceiling47 a b - 1)^3 < product47 a b ∧
        product47 a b ≤ (ceiling47 a b)^3))) = true := by decide +kernel
  have row := List.all_eq_true.mp cert i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_range.mpr (by omega)))

/-- The two observers see the same midpoint. The last diagonal
is bounded by the path through it. -/
theorem quadrilateral {a b c d u v x y : Rat}
    (first : 4*x^2 + u^2 ≤ 2*(a^2+b^2))
    (second : 4*y^2 + u^2 ≤ 2*(c^2+d^2))
    (path : v ≤ x+y) (hv : 0 ≤ v) :
    u^2 + v^2 ≤ a^2+b^2+c^2+d^2 := by
  have sq := Rat.mul_nonneg (show 0 ≤ x+y-v by grind) (show 0 ≤ x+y+v by grind)
  have diff := Calculus.square_nonneg (x-y)
  grind

theorem cycle_impossible (x y : Rat)
    (first : 4*x^2 + 2^2 ≤ 2*(1^2+1^2))
    (second : 4*y^2 + 2^2 ≤ 2*(1^2+1^2))
    (path : 2 ≤ x+y) : False := by
  have bad : (8 : Rat) ≤ 4 := by
    have := quadrilateral (a := 1) (b := 1) (c := 1) (d := 1) (u := 2)
      first second path (by decide)
    grind
  exact (by decide : ¬ (8 : Rat) ≤ 4) bad

/-- Completing the square gives the positive threshold 3√2 - 4. -/
theorem wire_threshold (ε : Rat) :
    (2*(2-ε)^2 ≤ 4*(1+ε)^2 ↔ 2*ε^2+16*ε ≥ 4) ∧
    (2*(2-ε)^2 ≤ 4*(1+ε)^2 ↔ 18 ≤ (ε+4)^2) := by grind

private theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y+x by grind)
  grind

/-- A wire error controls every side from above and both diagonals
from below. No bound on any higher width enters the obstruction. -/
theorem perturbation {a b c d u v ε : Rat}
    (quad : u^2+v^2 ≤ a^2+b^2+c^2+d^2)
    (ha : 0 ≤ a ∧ a ≤ 1+ε) (hb : 0 ≤ b ∧ b ≤ 1+ε)
    (hc : 0 ≤ c ∧ c ≤ 1+ε) (hd : 0 ≤ d ∧ d ≤ 1+ε)
    (hu : 2-ε ≤ u) (hv : 2-ε ≤ v) : 18 ≤ (ε+4)^2 := by
  by_cases small : ε ≤ 2
  · apply (wire_threshold ε).2.mp
    have := sq_mono ha.1 ha.2
    have := sq_mono hb.1 hb.2
    have := sq_mono hc.1 hc.2
    have := sq_mono hd.1 hd.2
    have := sq_mono (by grind) hu
    have := sq_mono (by grind) hv
    grind
  · have := sq_mono (x := 6) (y := ε+4) (by decide) (by grind)
    grind

theorem wire_counterexample :
    let ε : Rat := 1/4
    0 ≤ ε ∧ 2*(2-ε)^2 ≤ 4*(1+ε)^2 ∧ 3*ε^2+12*ε < 4 := by decide +kernel

variable {I : Type}

def tangent (is : List I) (μ δ : I → Rat) := total is fun i => μ i * δ i

theorem tangent_constant (is : List I) (μ δ : I → Rat) (a : Rat)
    (mass : total is μ = 1) (shift : ∀ i ∈ is, δ i = a) : tangent is μ δ = a := by
  have eq : tangent is μ δ = a * total is μ := by
    rw [← total_scale]
    unfold tangent total
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [shift i hi, Rat.mul_comm]
  rw [eq, mass, Rat.mul_one]

theorem tangent_linear (is : List I) (μ δ η : I → Rat) (s t : Rat) :
    tangent is μ (fun i => s*δ i + t*η i) = s*tangent is μ δ + t*tangent is μ η := by
  unfold tangent
  rw [← total_scale, ← total_scale, ← total_add]
  unfold total
  congr 1
  apply List.map_congr_left
  intros
  grind

theorem tangent_mono (is : List I) (μ δ η : I → Rat)
    (pos : ∀ i ∈ is, 0 ≤ μ i) (le : ∀ i ∈ is, δ i ≤ η i) :
    tangent is μ δ ≤ tangent is μ η := by
  unfold tangent
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    rw [total_cons, total_cons]
    simp only [List.forall_mem_cons] at pos le
    have := Rat.mul_le_mul_of_nonneg_left le.1 pos.1
    have := ih pos.2 le.2
    grind

end ATG.Spectral.InformationGeometry
