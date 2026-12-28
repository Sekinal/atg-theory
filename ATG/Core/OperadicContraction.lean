import Std

/-! Chapter XXVI. Placed tensors are opaque. As in Core.Price, none is bottom.
The bond weight is supplied in the chosen log units. -/
namespace ATG.Core.OperadicContraction

variable {V X T : Type}

structure Edge (V : Type) where
  u : V
  v : V
  dim : Nat
  positive : 0 < dim

structure Network (V X : Type) where
  edges : List (Edge V)
  boundary : V → Prop
  x : V → X

def Network.Fixes (G : Network V X) (x : V → X) : Prop :=
  ∀ v, G.boundary v → x v = G.x v

abbrev Cost := Option Rat

def plus (p q : Cost) : Cost := p.bind fun a => q.map (a + ·)

/-- Only the price laws used below. No triangle inequality is assumed. -/
structure Calculus (X T : Type) where
  P : T → Cost
  unit : T
  prod : T → T → T
  restricts : T → T → Prop
  wire : X → X → Nat → T
  d : X → X → Rat
  logDim : Nat → Rat
  unit_price : P unit = some 0
  additive : ∀ A B, P (prod A B) = plus (P A) (P B)
  mono : ∀ {A B}, restricts A B → P B ≤ P A
  wire_price : ∀ a b D, 0 < D → P (wire a b D) = some (d a b * logDim D)

variable (C : Calculus X T)

def edgeEnergy (x : V → X) : List (Edge V) → Rat
  | [] => 0
  | e :: es => C.d (x e.u) (x e.v) * C.logDim e.dim + edgeEnergy x es

def wires (x : V → X) : List (Edge V) → T
  | [] => C.unit
  | e :: es => C.prod (C.wire (x e.u) (x e.v) e.dim) (wires x es)

theorem wires_price (x : V → X) (es : List (Edge V)) :
    C.P (wires C x es) = some (edgeEnergy C x es) := by
  induction es with
  | nil => exact C.unit_price
  | cons e es ih =>
    rw [wires, C.additive, ih, C.wire_price _ _ _ e.positive]
    rfl

/-- Each placement permits the same boundary output by local maps. -/
def Realizes (G : Network V X) (out : T) : Prop :=
  ∀ x, G.Fixes x → C.restricts (wires C x G.edges) out

theorem steiner_upper_bound {G : Network V X} {out : T} (h : Realizes C G out)
    (x : V → X) (hx : G.Fixes x) :
    C.P out ≤ some (edgeEnergy C x G.edges) := by
  rw [← wires_price]
  exact C.mono (h x hx)

def IsMinimum (G : Network V X) (m : Rat) : Prop :=
  (∃ x, G.Fixes x ∧ edgeEnergy C x G.edges = m) ∧
    ∀ x, G.Fixes x → m ≤ edgeEnergy C x G.edges

theorem steiner_minimum {G : Network V X} {out : T} (h : Realizes C G out)
    {m : Rat} (hm : IsMinimum C G m) : C.P out ≤ some m := by
  obtain ⟨x, hx, rfl⟩ := hm.1
  exact steiner_upper_bound C h x hx

theorem steiner_infimum {G : Network V X} {out : T} (h : Realizes C G out)
    {m : Cost} (greatest : ∀ p : Cost,
      (∀ x, G.Fixes x → p ≤ some (edgeEnergy C x G.edges)) → p ≤ m) :
    C.P out ≤ m :=
  greatest _ (steiner_upper_bound C h)

def Swaps (D : Nat) : Prop :=
  ∀ a m b, C.restricts (C.prod (C.wire a m D) (C.wire m b D)) (C.wire a b D)

theorem bell_chain_triangle {D : Nat} (hD : 0 < D) (hp : 0 < C.logDim D)
    (swap : Swaps C D) (a m b : X) : C.d a b ≤ C.d a m + C.d m b := by
  have h := C.mono (swap a m b)
  rw [C.additive, C.wire_price _ _ _ hD, C.wire_price _ _ _ hD,
    C.wire_price _ _ _ hD] at h
  have he := Option.some_le_some.mp h
  change C.d a b * C.logDim D ≤ C.d a m * C.logDim D + C.d m b * C.logDim D at he
  by_cases ht : C.d a b ≤ C.d a m + C.d m b
  · exact ht
  have := Rat.mul_lt_mul_of_pos_right (show C.d a m + C.d m b < C.d a b by grind) hp
  grind

def pathLength (a : X) : List X → X → Rat
  | [], b => C.d a b
  | m :: ms, b => C.d a m + pathLength m ms b

theorem wire_chain_bound {D : Nat} (hD : 0 < D) (hp : 0 < C.logDim D)
    (swap : Swaps C D) (a : X) (ms : List X) (b : X) :
    C.d a b ≤ pathLength C a ms b := by
  induction ms generalizing a with
  | nil => exact Rat.le_refl
  | cons m ms ih =>
    rw [pathLength]
    exact Rat.le_trans (bell_chain_triangle C hD hp swap a m b)
      (Rat.add_le_add_left.mpr (ih m))

/-- A finite transaction records both input values and the output value. -/
structure Gluing (C : Calculus X T) where
  left : T
  right : T
  out : T
  localMap : C.restricts (C.prod left right) out
  p : Rat
  q : Rat
  r : Rat
  leftPrice : C.P left = some p
  rightPrice : C.P right = some q
  outPrice : C.P out = some r

def surplus (g : Gluing C) := g.p + g.q - g.r

theorem surplus_nonneg (g : Gluing C) : 0 ≤ surplus C g := by
  have h := C.mono g.localMap
  rw [C.additive, g.leftPrice, g.rightPrice, g.outPrice] at h
  have he : g.r ≤ g.p + g.q := Option.some_le_some.mp h
  unfold surplus
  grind

theorem surplus_additive_on_disjoint (g h k : Gluing C)
    (hl : k.left = C.prod g.left h.left) (hr : k.right = C.prod g.right h.right)
    (ho : k.out = C.prod g.out h.out) :
    surplus C k = surplus C g + surplus C h := by
  have a := k.leftPrice
  have b := k.rightPrice
  have c := k.outPrice
  rw [hl, C.additive, g.leftPrice, h.leftPrice] at a
  rw [hr, C.additive, g.rightPrice, h.rightPrice] at b
  rw [ho, C.additive, g.outPrice, h.outPrice] at c
  have ha : g.p + h.p = k.p := Option.some.inj a
  have hb : g.q + h.q = k.q := Option.some.inj b
  have hc : g.r + h.r = k.r := Option.some.inj c
  unfold surplus
  grind

section Binary

def delta (i j : Bool) : Int := if i = j then 1 else 0

def contract (u v : Bool → Int) := u false * v false + u true * v true

theorem bell_contract_exact (i k : Bool) :
    contract (delta i) (fun j => delta j k) = delta i k := by
  cases i <;> cases k <;> decide

def W (i j k : Bool) : Int := if i.toNat + j.toNat + k.toNat = 1 then 1 else 0

def WW (i j k l : Bool) := contract (W i j) (W k l)

theorem W_contract_flattening_rank (i j k l : Bool) :
    WW i j k l = delta i false * delta j false * (delta k false * delta l false) +
      delta i (!j) * delta k (!l) := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- Both mixed flattenings have this right inverse (the indices are paired
as ik | jl). Together with the two outer products above and the 00,01
principal minor below this certifies ranks 2,4,4. -/
def mixedInv (j l a b : Bool) : Int :=
  delta j (!a) * delta l (!b) - delta j true * delta l true * delta a true * delta b true

theorem W_mixed_inverse (i k a b : Bool) :
    contract (fun j => WW i j k false) (fun j => mixedInv j false a b) +
    contract (fun j => WW i j k true) (fun j => mixedInv j true a b) =
    delta i a * delta k b := by
  cases i <;> cases k <;> cases a <;> cases b <;> decide

theorem W_pair_minor :
    WW false false false false * WW false true false true -
    WW false false false true * WW false true false false = 1 := by decide

end Binary

section Square

/-- Rational upper enclosures of Euclidean lengths include the exact case. -/
def Length (x y r : Rat) : Prop := 0 ≤ r ∧ x*x + y*y ≤ r*r

private theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind

private theorem cmp (a b : Rat) (h : a*a ≤ b*b) (hb : 0 ≤ b) : a ≤ b := by
  by_cases hn : a ≤ b
  · exact hn
  have := Rat.mul_pos (a := a-b) (b := a+b) (by grind) (by grind)
  grind

private theorem project {x y r : Rat} (h : Length x y r) (a b : Rat)
    (hu : a*a + b*b ≤ 4) : a*x + b*y ≤ 2*r := by
  obtain ⟨hr, hd⟩ := h
  apply cmp _ _ _ (by grind)
  have h1 := Rat.mul_nonneg (show 0 ≤ 4-(a*a+b*b) by grind)
    (show 0 ≤ x*x+y*y by have := sq x; have := sq y; grind)
  have h2 := sq (a*y-b*x)
  grind

/-- Up to square symmetry the two cherries group bottom/top or opposites.
A star is represented by coincident junctions and a zero bridge. -/
inductive SquareTree (a b c d e : Rat) : Prop where
  | adjacent (p q u v : Rat)
      (ha : Length (-p) (-q) a) (hb : Length (1-p) (-q) b)
      (hc : Length (-u) (1-v) c) (hd : Length (1-u) (1-v) d)
      (he : Length (u-p) (v-q) e)
  | opposite (p q u v : Rat)
      (ha : Length (-p) (-q) a) (hb : Length (1-u) (-v) b)
      (hc : Length (-u) (1-v) c) (hd : Length (1-p) (1-q) d)
      (he : Length (u-p) (v-q) e)

/-- The full family of dual lower bounds tends to 2 + 2 sqrt(3).
Charging just two on the diagonal bridge only weakens the bound. -/
theorem square_tree_bound {a b c d e : Rat} (h : SquareTree a b c d e)
    (t : Rat) (ht : t*t ≤ 3) : 2 + 2*t ≤ 2*(a+b+c+d+e) := by
  cases h with
  | adjacent p q u v ha hb hc hd he =>
    have A := project ha (-t) (-1) (by grind)
    have B := project hb t (-1) (by grind)
    have C' := project hc (-t) 1 (by grind)
    have D := project hd t 1 (by grind)
    have E := project he 0 2 (by grind)
    grind
  | opposite p q u v ha hb hc hd he =>
    have A := project ha (-t) (-1) (by grind)
    have B := project hb t (-1) (by grind)
    have C' := project hc (-t) 1 (by grind)
    have D := project hd t 1 (by grind)
    have E := he.1
    grind

theorem square_loop_tree_gap {a b c d e cost : Rat} (h : SquareTree a b c d e)
    (capacity : 2*(a+b+c+d+e) ≤ cost) : 4 < cost := by
  have := square_tree_bound h (5/3) (by grind)
  grind

/-- Pairs encode m + n sqrt(3). All coordinates are scaled by six. -/
abbrev Quad := Int × Int

def qadd (p q : Quad) : Quad := (p.1 + q.1, p.2 + q.2)
def qsub (p q : Quad) : Quad := (p.1 - q.1, p.2 - q.2)
def qmul (p q : Quad) : Quad :=
  (p.1*q.1 + 3*p.2*q.2, p.1*q.2 + p.2*q.1)

def distSq (p q : Quad × Quad) : Quad :=
  let x := qsub p.1 q.1
  let y := qsub p.2 q.2
  qadd (qmul x x) (qmul y y)

/-- The two junctions, all five squared distances, positivity of the
bridge by squaring, and the objective 6 (2 + 2 sqrt(3)). -/
theorem square_steiner_witness :
    let z : Quad := (0,0)
    let side : Quad := (6,0)
    let s : Quad × Quad := ((3,0),(0,1))
    let t : Quad × Quad := ((3,0),(6,-1))
    let leg : Quad := (0,2)
    let bridge : Quad := (6,-2)
    distSq (z,z) s = qmul leg leg ∧
    distSq (side,z) s = qmul leg leg ∧
    distSq (z,side) t = qmul leg leg ∧
    distSq (side,side) t = qmul leg leg ∧
    distSq s t = qmul bridge bridge ∧
    bridge.1 > 0 ∧ bridge.1^2 > 3*bridge.2^2 ∧
    qmul (2,0) (qadd (qmul (4,0) leg) bridge) = qmul side (2,2) := by decide

/-- Squared loop, optimal tree and star in units of log D.
The two comparisons reduce to 8 sqrt(3) > 0 and 16 > 8 sqrt(3). -/
theorem square_squared_gap :
    qmul (2,2) (2,2) = (16,8) ∧
    (4 : Int)^2 = 16 ∧ (4 : Int)^2 * 2 = 32 ∧
    (0 : Int) < 8^2 * 3 ∧ (8 : Int)^2 * 3 < (32-16)^2 := by decide

end Square
end ATG.Core.OperadicContraction
