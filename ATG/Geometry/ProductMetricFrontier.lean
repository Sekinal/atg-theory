import Std

/-! Chapter XXXV. Finite squared-distance comparisons and arithmetic certificates. -/
namespace ATG.Geometry.ProductMetricFrontier

/-- The Reshetnyak quadrilateral inequality on marked points. -/
def Quad {X : Type} (q : X → X → Int) : Prop :=
  ∀ a b c d, q a c + q b d ≤ q a b + q b c + q c d + q d a

def productSq {X Y : Type} (u : X → X → Int) (v : Y → Y → Int)
    (x y : X × Y) := u x.1 y.1 + v x.2 y.2

theorem cat0_product {X Y : Type} {u : X → X → Int} {v : Y → Y → Int}
    (hu : Quad u) (hv : Quad v) : Quad (productSq u v) := by
  intro a b c d
  have := hu a.1 b.1 c.1 d.1
  have := hv a.2 b.2 c.2 d.2
  unfold productSq
  omega

/-- At synchronized marked midpoints, with the fractions cleared. -/
def MidpointBound {X : Type} (q : X → X → Int) (a b m : X) : Prop :=
  ∀ z, 4*q z m + q a b ≤ 2*q z a + 2*q z b

theorem midpoint_product {X Y : Type} {u : X → X → Int} {v : Y → Y → Int}
    {a b m : X × Y} (hu : MidpointBound u a.1 b.1 m.1)
    (hv : MidpointBound v a.2 b.2 m.2) : MidpointBound (productSq u v) a b m := by
  intro z
  have := hu z.1
  have := hv z.2
  unfold productSq
  omega

def starSq {n : Nat} (i j : Fin n) : Int :=
  if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1 else 4

abbrev Grid := Fin 4 × Fin 4
def d33_sq : Grid → Grid → Int := productSq starSq starSq

theorem d33_symm (x y : Grid) : d33_sq x y = d33_sq y x := by
  unfold d33_sq productSq starSq
  grind

theorem d33_hollow (x : Grid) : d33_sq x x = 0 := by
  simp [d33_sq, productSq, starSq]

theorem d33_nonneg (x y : Grid) : 0 ≤ d33_sq x y := by
  unfold d33_sq productSq starSq
  grind

theorem d33_cat0 : Quad d33_sq := by
  have h : Quad (@starSq 4) := by unfold Quad; decide +kernel
  exact cat0_product h h

private theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

private theorem square_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hx)
    (Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans hx h))

/-- A necessary fragment of a line times a tree metric. -/
structure Book {X : Type} (q : X → X → Int) (s : X → Rat) (t : X → X → Rat) : Prop where
  dist : ∀ i j, (s i - s j)*(s i - s j) + t i j*t i j = (q i j : Rat)
  pos : ∀ i j, 0 ≤ t i j
  tri : ∀ i j k, t i j ≤ t i k + t j k
  tree : ∀ i j k l, t i j + t k l ≤ t i k + t j l ∨ t i j + t k l ≤ t i l + t j k

section
variable {X : Type} {q : X → X → Int} {s : X → Rat} {t : X → X → Rat}

private theorem opposite (h : Book q s t) {i j o : X}
    (hi : q i o = 1) (hj : q j o = 1) (hij : q i j = 4) :
    s i + s j = 2*s o := by
  have a := h.dist i o
  have b := h.dist j o
  have c := h.dist i j
  rw [hi] at a
  rw [hj] at b
  rw [hij] at c
  have u := square_mono (h.pos i j) (h.tri i j o)
  have v := sq_nonneg (t i o - t j o)
  have w := sq_nonneg (s i + s j - 2*s o)
  have e : (s i + s j - 2*s o)*(s i + s j - 2*s o) = 0 := by grind
  have := Rat.mul_eq_zero.mp e
  grind

private theorem tripod (h : Book q s t) {i j k o : X}
    (hi : q i o = 1) (hj : q j o = 1) (hk : q k o = 1)
    (a : q i j = 4) (b : q i k = 4) (c : q j k = 4) :
    s i = s o ∧ s j = s o := by
  have := opposite h hi hj a
  have := opposite h hi hk b
  have := opposite h hj hk c
  grind

private theorem along (h : Book q s t) {i j : X} (a : s i = s j) (b : q i j = 4) :
    2 ≤ t i j := by
  have u := h.dist i j
  rw [a, b] at u
  have v := h.pos i j
  have w : (t i j - 2)*(t i j + 2) = 0 := by grind
  have := Rat.mul_eq_zero.mp w
  grind

private theorem across (h : Book q s t) {i j : X} (b : q i j = 2) :
    t i j < 2 := by
  have u := h.dist i j
  rw [b] at u
  have := sq_nonneg (s i - s j)
  by_cases r : 2 ≤ t i j
  · have := square_mono (by decide : (0 : Rat) ≤ 2) r
    grind
  · grind

/-- The common center and two triples of axial tips suffice. -/
theorem D33_no_book_embedding (h : Book q s t) (o i j k l m n : X)
    (hi : q i o = 1) (hj : q j o = 1) (hk : q k o = 1)
    (hl : q l o = 1) (hm : q m o = 1) (hn : q n o = 1)
    (a : q i j = 4) (b : q i k = 4) (c : q j k = 4)
    (d : q l m = 4) (e : q l n = 4) (f : q m n = 4)
    (il : q i l = 2) (im : q i m = 2) (jl : q j l = 2) (jm : q j m = 2) :
    False := by
  obtain ⟨u,v⟩ := tripod h hi hj hk a b c
  obtain ⟨w,z⟩ := tripod h hl hm hn d e f
  have := along h (u.trans v.symm) a
  have := along h (w.trans z.symm) d
  have := across h il
  have := across h im
  have := across h jl
  have := across h jm
  have := h.tree i j l m
  grind
end

theorem D33_no_1d_book : ¬ ∃ s t, Book d33_sq s t := by
  rintro ⟨s,t,h⟩
  apply D33_no_book_embedding h (0,0) (1,0) (2,0) (3,0) (0,1) (0,2) (0,3)
  all_goals decide

/-- Integer lower bounds for the ordered form. A term (w,q) means w √q. -/
def lower (M : Nat) (term : Int × Nat) : Int :=
  let (w,q) := term
  let r := (q*M*M).sqrt
  w * (if w < 0 then (r : Int) + 1 else (r : Int))

def bracket (M : Nat) (term : Int × Nat) : Bool :=
  let q := term.2*M*M
  let r := q.sqrt
  decide (r*r ≤ q ∧ q < (r+1)*(r+1))

def cert (M : Nat) (terms : List (Int × Nat)) (value : Int) : Prop :=
  terms.all (bracket M) = true ∧ (terms.map (lower M)).sum = value ∧ 0 < value

instance (M : Nat) (terms : List (Int × Nat)) (value : Int) :
    Decidable (cert M terms value) := by unfold cert; infer_instance

/-- Transfer of the integer bound to arbitrary rational values inside the
scaled intervals. The brackets themselves are checked by integer squaring. -/
def inBracket (M : Nat) (q : Nat) (x : Rat) : Prop :=
  let r : Int := (q*M*M).sqrt
  (r : Rat) ≤ x ∧ x ≤ (r : Rat) + 1

theorem lower_sound (M : Nat) (w : Int) (q : Nat) (x : Rat)
    (hx : inBracket M q x) :
    (lower M (w,q) : Rat) ≤ (w : Rat)*x := by
  unfold inBracket at hx
  dsimp only [lower]
  rw [Rat.intCast_mul]
  split
  · rename_i neg
    have h : (w : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr (show w ≤ 0 by omega)
    have t := Rat.mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ -(w : Rat) by grind)
    rw [Rat.intCast_add]
    grind
  · rename_i pos
    have h : 0 ≤ (w : Rat) := Rat.intCast_le_intCast.mpr (show 0 ≤ w by omega)
    exact Rat.mul_le_mul_of_nonneg_left hx.1 h

theorem cert_positive {M : Nat} {terms : List (Int × Nat)} {value : Int}
    (h : cert M terms value) (x : Nat → Rat)
    (hx : ∀ q, inBracket M q (x q)) :
    0 < (terms.map fun t => (t.1 : Rat) * x t.2).sum := by
  have aux (ts : List (Int × Nat)) :
      ((ts.map (lower M)).sum : Rat) ≤ (ts.map fun t => (t.1 : Rat) * x t.2).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Rat.intCast_add]
      have ht := lower_sound M t.1 t.2 (x t.2) (hx t.2)
      grind
  have a := aux terms
  rw [h.2.1] at a
  have b : (0 : Rat) < value := Rat.intCast_lt_intCast.mpr h.2.2
  grind

def ordered {X : Type} (xs : List X) (w : X → Int) (q : X → X → Nat) :=
  xs.flatMap fun x => xs.map fun y => (w x * w y, q x y)

/-- The 15 anchored contrasts for the 16-site grid. A strict test on these
also covers the grid obtained by deleting the last row of the first star. -/
def gridPoints : List Grid :=
  [0,1,2,3].flatMap fun i => [0,1,2,3].map fun j => (i,j)

def approx (x y : Grid) : Int := ((d33_sq x y).toNat * 1000000).sqrt

/-- Subtract 15 times the entry error bound of 3 in units of 1/1000. -/
def guarded : List (List Int) :=
  gridPoints.tail.map fun x => gridPoints.tail.map fun y =>
    approx x (0,0) + approx y (0,0) - approx x y - (if x = y then 45 else 0)

/-- Fraction-free leading minors. Check exact divisibility at each step. -/
def positivePivots : Nat → Int → List (List Int) → Bool
  | 0, _, rows => rows.isEmpty
  | n+1, prev, (p :: top) :: rows =>
    let products := rows.map fun row =>
      List.zipWith (fun x y => p*x - row.headD 0*y) row.tail top
    decide (0 < p) && products.all (fun row => row.all fun x => x % prev == 0) &&
      positivePivots n p (products.map fun row => row.map fun x => x / prev)
  | _, _, _ => false

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem D33_strict_certificate :
    (gridPoints.all fun x => gridPoints.all fun y =>
      bracket 1000 (1, (d33_sq x y).toNat)) = true ∧
    positivePivots 15 1 guarded = true := by decide +kernel

/-- Seven axial marks in the 20-site grid. -/
def axes : List (Nat × Nat) := [(1,0),(2,0),(3,0),(0,1),(0,2),(0,3),(0,4)]
def axisWeight (x : Nat × Nat) : Int := if x.1 = 0 then -3 else 4
def arm (i j : Nat) : Nat := if i = j then 0 else if i*j = 0 then 1 else 4
def axisSq (x y : Nat × Nat) := arm x.1 y.1 + arm x.2 y.2

theorem D34_violation :
    (axes.map axisWeight).sum = 0 ∧
    cert 70 (ordered axes axisWeight axisSq) 48 := by decide +kernel

/-- A refined grid in either continuous product. Entries are level, page, weight.
Page zero is the spine. The transverse radius of each other page is five. -/
abbrev Mark := Nat × Nat × Int
def place (page : Nat) (weights : List Int) : List Mark :=
  weights.zipIdx.map fun (w,i) => (if page = 0 then 4*i else 8*i+4, page, w)

def marks : List Mark :=
  place 0 [4,4,4,5,5,6,5,6,5,8,5,6,5,6,5,5,4,4,4] ++
    [1,2,3].flatMap fun j => place j [-3,-3,-4,-4,-4,-4,-4,-3,-3]

def weight (x : Mark) := x.2.2
def bookSq (x y : Mark) :=
  let h := x.1 - y.1 + (y.1 - x.1)
  h*h + 25 * arm x.2.1 y.2.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem refined_book_violation :
    marks.length = 46 ∧ (marks.map weight).sum = 0 ∧
    cert 10000 (ordered marks weight bookSq) 58572 := by decide +kernel

/-- Four times the midpoint residual for a right isosceles triangle with
legs 2 and hypotenuse 3, the second leg perpendicular to a diameter. -/
def midpointResidual (om2 ab2 ax2 bx2 : Int) := 4*om2 + ab2 - 2*ax2 - 2*bx2

theorem strict_midpoint :
    midpointResidual 4 16 9 9 = -4 ∧ midpointResidual 4 16 9 9 < 0 ∧
    midpointResidual 4 16 8 8 = 0 := by decide

/-- Sign change for the nontrivial factor of cosh(2t)² - cosh(3t). -/
theorem hyperbolic_scale :
    (∀ x : Rat, (2*x*x - 1)*(2*x*x - 1) - (4*x*x*x - 3*x) =
      (x-1)*(4*x*x*x-4*x-1)) ∧
    (let x : Rat := 11/10; 4*x*x*x-4*x-1 < 0) ∧
    (let x : Rat := 9/8; 0 < 4*x*x*x-4*x-1) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro x
  grind

end ATG.Geometry.ProductMetricFrontier
