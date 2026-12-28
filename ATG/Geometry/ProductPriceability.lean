import ATG.Geometry.ProductMetricFrontier
import ATG.Geometry.SimplicialHolonomy

/-! Chapter XXXVIII. Ordered energies, cut widths, and finite width certificates. -/
namespace ATG.Geometry.ProductPriceability

open ATG.Geometry.ProductMetricFrontier ATG.SimplicialHolonomy

def starWeight (i : Fin 4) : Int := if i = 0 then -3 else 1

theorem star3_not_2negtype :
    let xs : List (Fin 4) := [0,1,2,3]
    let q := (xs.map fun i => (xs.map fun j =>
      starWeight i * starWeight j * starSq i j).sum).sum
    (xs.map starWeight).sum = 0 ∧ q = 6 ∧ 0 < q := by decide +kernel

def starDist (i j : Fin 4) : Rat :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

def tip (k i : Fin 4) := i == k

private theorem starCuts : ∀ i j : Fin 4, starDist i j =
    cut (tip 1) [i,j] + (cut (tip 2) [i,j] + cut (tip 3) [i,j]) := by
  decide +kernel

abbrev Cuts (X : Type) := List (Rat × (X → Bool))
def Positive {X : Type} (cs : Cuts X) := ∀ c ∈ cs, 0 ≤ c.1

def gridCuts : Cuts Grid :=
  [(1,tip 1 ∘ Prod.fst),(1,tip 2 ∘ Prod.fst),(1,tip 3 ∘ Prod.fst),
   (1,tip 1 ∘ Prod.snd),(1,tip 2 ∘ Prod.snd),(1,tip 3 ∘ Prod.snd)]

theorem l1_product_cut_metric :
    Positive gridCuts ∧
    (∀ x y : Grid, mixture gridCuts [x,y] = starDist x.1 y.1 + starDist x.2 y.2) ∧
    (∀ s, curvature s (mixture gridCuts) = 0) := by
  refine ⟨?_, ?_, fun s => cut_curvature_zero s _⟩
  · simp [Positive, gridCuts]; decide
  · intro x y
    rw [starCuts, starCuts]
    simp only [gridCuts, mixture, cut_indicator, List.any_cons, List.any_nil,
      Function.comp_apply, Rat.one_mul, Rat.add_zero, Rat.add_assoc]
    rfl

variable {X : Type}

def total (xs : List X) (w : X → Rat) := (xs.map w).sum
def energy (xs : List X) (w : X → Rat) (d : X → X → Rat) :=
  total xs fun i => total xs fun j => w i * w j * d i j

private theorem linear (xs : List X) (a : Rat) (f g : X → Rat) :
    total xs (fun i => a * f i + g i) = a * total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; decide +kernel
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

private theorem scale (xs : List X) (a : Rat) (f : X → Rat) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

private theorem zero_total (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total] <;> decide +kernel

def side (w : X → Rat) (u : X → Bool) (i : X) := if u i then w i else 0

private theorem cut_energy (xs : List X) (w : X → Rat) (u : X → Bool) :
    energy xs w (fun i j => cut u [i,j]) =
    2 * total xs (side w u) * (total xs w - total xs (side w u)) := by
  let f := side w u
  have h (i j : X) : w i * w j * cut u [i,j] =
      f i * w j + (w i - 2*f i) * f j := by
    rw [cut_indicator]
    cases hi : u i <;> cases hj : u j <;> simp [f, side, hi, hj] <;> grind
  have e (i : X) : total xs (fun j => w i * w j * cut u [i,j]) =
      (total xs w - 2 * total xs f) * f i + total xs f * w i := by
    simp only [h]
    rw [linear xs (f i) w (fun j => (w i - 2*f i)*f j), scale]
    grind
  unfold energy
  simp only [e]
  rw [linear xs _ f (fun i => total xs f * w i), scale]
  change _ = 2 * total xs f * (total xs w - total xs f)
  grind

def wire (cs : Cuts X) (i j : X) := mixture cs [i,j]
def mass (cs : Cuts X) := total cs Prod.fst

private theorem mix_energy (xs : List X) (w : X → Rat) (a : Rat)
    (u : X → Bool) (cs : Cuts X) :
    energy xs w (wire ((a,u)::cs)) =
    a * (2 * total xs (side w u) * (total xs w - total xs (side w u))) +
      energy xs w (wire cs) := by
  rw [← cut_energy]
  have h (i j : X) : w i * w j * wire ((a,u)::cs) i j =
      a * (w i * w j * cut u [i,j]) + w i * w j * wire cs i j := by
    simp only [wire, mixture]
    grind
  simp only [energy, h, linear]

private theorem nil_energy (xs : List X) (w : X → Rat) :
    energy xs w (wire []) = 0 := by simp [energy, wire, mixture, zero_total]

private theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem cut_metric_1negtype (xs : List X) (w : X → Rat) (hw : total xs w = 0)
    (cs : Cuts X) (hc : Positive cs) : energy xs w (wire cs) ≤ 0 := by
  induction cs with
  | nil => rw [nil_energy]; exact Rat.le_refl
  | cons c cs ih =>
    obtain ⟨a,u⟩ := c
    have ha : 0 ≤ a := hc (a,u) (by simp)
    have h := Rat.mul_nonneg ha (square (total xs (side w u)))
    have := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    rw [mix_energy, hw]
    grind

/-- Twice the ordered energy is four times the unordered pair sum.
The algebra works even for signed weights of total one. -/
theorem copositive_width_lower_bound (xs : List X) (p : X → Rat)
    (hp : total xs p = 1) (cs : Cuts X) (hc : Positive cs) :
    2 * energy xs p (wire cs) ≤ mass cs := by
  induction cs with
  | nil => simp [nil_energy, mass, total]
  | cons c cs ih =>
    obtain ⟨a,u⟩ := c
    have ha : 0 ≤ a := hc (a,u) (by simp)
    have h := Rat.mul_nonneg ha (square (1 - 2 * total xs (side p u)))
    have := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    have m : mass ((a,u)::cs) = a + mass cs := by simp [mass,total]
    rw [mix_energy, hp, m]
    grind

private theorem sumRows (xs : List X) (w : X → Int) (q : X → X → Nat)
    (r : Nat → Rat) :
    ((ordered xs w q).map fun t => (t.1 : Rat) * r t.2).sum =
      energy xs (fun i => w i) (fun i j => r (q i j)) := by
  have aux (ys : List X) :
      ((ys.flatMap fun i => xs.map fun j => (w i * w j, q i j)).map
        fun t => (t.1 : Rat) * r t.2).sum =
      total ys (fun i => total xs fun j => (w i : Rat) * w j * r (q i j)) := by
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp [total, List.map_map, Function.comp_def, Rat.intCast_mul]
  exact aux xs

/-- Even allowing independent rational choices in the XXXV root brackets
(one per squared distance), no nonnegative cut representation is possible. -/
theorem g34_no_cut_width (cs : Cuts (Nat × Nat)) (hc : Positive cs)
    (r : Nat → Rat) (hr : ∀ q, inBracket 70 q (r q)) :
    ¬ ∀ i ∈ axes, ∀ j ∈ axes, wire cs i j = r (axisSq i j) := by
  intro he
  have h := cert_positive D34_violation.2 r hr
  rw [sumRows] at h
  have zero : total axes (fun i => (axisWeight i : Rat)) = 0 := by decide +kernel
  have bound := cut_metric_1negtype axes _ zero cs hc
  have eq : energy axes (fun i => (axisWeight i : Rat)) (wire cs) =
      energy axes (fun i => (axisWeight i : Rat)) (fun i j => r (axisSq i j)) := by
    unfold energy total
    congr 1
    apply List.map_congr_left
    intro i hi
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [he i hi j hj]
  rw [eq] at bound
  exact absurd h (Rat.not_lt.mpr bound)

private theorem total_mono (xs : List X) (f g : X → Rat)
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

/-- Transfer the finite uniform tests to any dominating table on the marks. -/
theorem uniform_lower (xs : List X) (u : Rat) (d e : X → X → Rat)
    (h : ∀ i ∈ xs, ∀ j ∈ xs, d i j ≤ e i j) :
    2 * energy xs (fun _ => u) d ≤ 2 * energy xs (fun _ => u) e := by
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply total_mono
  intro i hi
  apply total_mono
  intro j hj
  exact Rat.mul_le_mul_of_nonneg_left (h i hi j hj) (square u)

/-- Corner distances rounded down in thousandths. -/
def lowerCorner (x y : Nat × Nat) : Rat :=
  if x = y then 0 else if x.1 = y.1 ∨ x.2 = y.2 then 2 else 2828/1000

def corners (b : Nat) : List (Nat × Nat) :=
  [1,2,3].flatMap fun i => (List.range b).map fun j => (i,j+1)

def rimLower (i j : Nat) : Rat :=
  match i - j + (j - i) with
  | 0 => 0
  | 1 | 5 => 1
  | 2 | 4 => 1732/1000
  | _ => 2

set_option maxHeartbeats 1000000 in
theorem rational_pair_bounds :
    2828 * 2828 < 8 * 1000 * 1000 ∧ 1732 * 1732 < 3 * 1000 * 1000 ∧
    total (corners 3) (fun _ => 1/9) = 1 ∧ total (corners 4) (fun _ => 1/12) = 1 ∧
    total (List.range 6) (fun _ => 1/6) = 1 ∧
    2 * energy (corners 3) (fun _ => 1/9) lowerCorner = 2*(8 + 4*2828/1000)/9 ∧
    2 * energy (corners 4) (fun _ => 1/12) lowerCorner = 2*(10 + 6*2828/1000)/12 ∧
    2 * energy (List.range 6) (fun _ => 1/6) rimLower = 2*(2 + 1732/1000)/3 := by
  decide +kernel

/-- W3 minimax witness at cross distance t/10^6. Units are 1/(18·10^6).
Index 4b+a stands for a first-arm and b second-arm tips. -/
def axial (t : Int) (a b : Nat) : Int :=
  let coeff : List (Int × Int) :=
    [(0,0),(0,0),(36,0),(28,18),
     (0,0),(0,18),(18,18),(-97,108),
     (36,0),(18,18),(0,36),(-82,99),
     (41,9),(5,36),(-31,63),(-67,90),
     (-16,54),(-52,81),(-52,81),(-52,81)]
  let p := coeff[4*b+a]?.getD (0,0)
  1000000*p.1 + t*p.2

/-- All one-element gains and nonempty-base diamonds, modulo arm symmetry. -/
def diamonds (w : Nat → Nat → Int) : Bool :=
  (List.range 4).all fun a => (List.range 5).all fun b =>
    let x := w a b
    let y := w (a+1) b
    let z := w a (b+1)
    decide (0 ≤ x ∧ (a < 3 → x ≤ y) ∧ (b < 4 → x ≤ z) ∧
      (0 < a+b → ((a < 2 → x + w (a+2) b ≤ y+y) ∧
        (b < 3 → x + w a (b+2) ≤ z+z) ∧
        (a < 3 → b < 4 → x + w (a+1) (b+1) ≤ y+z))))

def widthTest (t : Int) : Bool :=
  let w := axial t
  diamonds w && decide
    (w 0 0 = 0 ∧ w 1 0 = 0 ∧ w 0 1 = 0 ∧
     w 2 0 = 36000000 ∧ w 0 2 = 36000000 ∧ w 1 1 = 18*t ∧
     w 3 0 ≤ 54000000 ∧ w 0 3 ≤ 54000000 ∧
     w 2 1 ≤ 18000000 + 18*t ∧ w 1 2 ≤ 18000000 + 18*t)

theorem submodular_width_certificate :
    1414213^2 < 2 * 1000000^2 ∧ 2 * 1000000^2 < 1414214^2 ∧
    widthTest 1414213 = true ∧ widthTest 1414214 = true := by
  decide +kernel

end ATG.Geometry.ProductPriceability
