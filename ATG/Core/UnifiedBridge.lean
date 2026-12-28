import ATG.Core.Layout
import ATG.Core.Price
import ATG.Core.ConstructivePrice
import ATG.Core.RealBridge
import ATG.Geometry.Curvature
import ATG.Core.OperadicContraction
import ATG.Arithmetic.GaloisDescent
import ATG.Geometry.SimplicialHolonomy

/-! Concrete adapters for rational prices. Pullback changes the width index.
The binary construction needs no assumption on the warm operation.

Scope of positive models (independent developments, no dependencies here).
ConstructivePrice uses rectangular output for monotone cut rank. A split
n-letter label then has rank n. Taking its logarithm with RealBridge gives
a positive real wire cost for n > 1. StrassenExistence works at the level
of preordered semirings and spectral characters. To use such a character
one must still install the tensor semiring, its comparison and label laws.
Neither a scalar extension nor a different character removes the sparse
output obstruction proved below in calibrated_width_zero. -/
namespace ATG.Core.UnifiedBridge

variable {S G : Type} {v : Valuation} {W : List S → Rat} {F : Warm}

/-- Bundle the varying index to state equality of *whole* prices. -/
abbrev Family (S : Type) (v : Valuation) (F : Warm) := Σ w, Price S v w F

def pull (p : Family S v F) (f : S → S) : Family S v F := ⟨_, p.2.pull f⟩

private theorem family_ext {p q : Family S v F} (w : p.1 = q.1)
    (h : p.2.toFlexPrice = q.2.toFlexPrice) : p = q := by
  obtain ⟨_,⟨_,_,_,_,_⟩⟩ := p
  obtain ⟨_,⟨_,_,_,_,_⟩⟩ := q
  cases w
  cases h
  rfl

theorem pull_id (p : Family S v F) : pull p id = p :=
  family_ext (by funext s; simp [pull]) p.2.pull_id

theorem pull_comp (p : Family S v F) (f g : S → S) :
    pull (pull p f) g = pull p (f ∘ g) :=
  family_ext (by funext s; simp [pull]) (p.2.pull_comp f g)

theorem pull_inverse (p : Family S v F) (f g : S → S) (h : ∀ x, f (g x) = x) :
    pull (pull p f) g = p := by
  rw [pull_comp, show f ∘ g = id from funext h, pull_id]

def Fixed (s : List S) (f : S → S) := ∀ x, x ∈ s.map f ↔ x ∈ s

theorem fixed_width (P : Price S v W F) {s : List S} {f : S → S} (h : Fixed s f) :
    W (s.map f) = W s := P.width_ext _ _ h

/-- Codes keep the heterogeneous carrier in Type, as required by both interfaces. -/
inductive Shape where
  | scalar
  | letters (n : Nat)
  | pair (a b : Shape)

def Shape.idx : Shape → Type
  | .scalar => Unit
  | .letters n => Fin n
  | .pair a b => a.idx × b.idx

instance Shape.indices : (q : Shape) → Indices q.idx
  | .scalar => inferInstanceAs (Indices Unit)
  | .letters n => inferInstanceAs (Indices (Fin n))
  | .pair a b => @instIndicesProd _ _ (indices a) (indices b)

structure ArrayAt (S : Type) where
  q : Shape
  layout : Layout S q.idx
  data : q.idx → Rat

namespace ArrayAt

def cost (P : FlexPrice S v) (x : ArrayAt S) := P.val x.layout x.data

def unit (S : Type) : ArrayAt S := ⟨.scalar, .unit S, FlexPrice.one⟩

def prod (x y : ArrayAt S) : ArrayAt S :=
  ⟨.pair x.q y.q, x.layout.prod y.layout, tmul x.data y.data⟩

def reduces (x y : ArrayAt S) := Res x.layout x.data y.layout y.data

def shared (s : List S) (hs : s ≠ []) (q : Shape) : ArrayAt S :=
  ⟨q, .shared s hs q.idx, label q.idx⟩

def wire (a b : S) := shared [a,b] (by simp)

theorem additive (P : FlexPrice S v) (x y : ArrayAt S) :
    cost P (prod x y) = plus (cost P x) (cost P y) :=
  P.val_tmul x.layout y.layout x.data y.data

/-- Match the two input letters at m and copy the first to the output at a.
Only (z,z) contributes. This still works with coinciding sites. -/
theorem swap (a m b : S) (q : Shape) :
    reduces (prod (wire a m q) (wire m b q)) (wire a b q) := by
  classical
  let L := (wire a m q).layout.prod (wire m b q).layout
  let M := (wire a b q).layout
  let eq (i j : q.idx) : Rat := if i = j then 1 else 0
  let k (p : (q.idx × q.idx) × q.idx) := eq p.1.1 p.1.2 * eq p.1.1 p.2
  have hk : (L.prod M).Pure k := by
    apply Layout.Pure.mul (L := L.prod M) (k := fun p => eq p.1.1 p.1.2) (l := fun p => eq p.1.1 p.2)
    · exact .localFactor m fun _ _ h => congr (congrArg eq (h.1.1 (by simp))) (h.1.2 (by simp))
    · exact .localFactor a fun _ _ h => congr (congrArg eq (h.1.1 (by simp))) (h.2 (by simp))
  have e : contract (tmul (label q.idx) (label q.idx)) k = label q.idx := by
    funext z
    unfold contract
    rw [total_single Indices.nodup (Indices.complete (z,z)) ?_]
    · simp [k, eq, label, tmul]
    rintro ⟨i,j⟩ _ ne
    simp only [k, eq]
    split <;> split <;> simp_all
  have h := Res.step (T := tmul (label q.idx) (label q.idx)) hk
  exact Eq.mp (congrArg (Res L (tmul (label q.idx) (label q.idx)) M) e) h

end ArrayAt

open ArrayAt

/-- Choose q D = letters D for ordinary dimensions with a given price law. -/
structure Bonds (P : FlexPrice S triv) where
  q : Nat → Shape
  d : S → S → Rat
  lg : Nat → Rat
  law : ∀ a b n, 0 < n → cost P (wire a b (q n)) = some (d a b * lg n)

variable {P : FlexPrice S triv}

def calculus (B : Bonds P) : OperadicContraction.Calculus S (ArrayAt S) where
  P := cost P
  unit := unit S
  prod := prod
  restricts := reduces
  wire a b n := wire a b (B.q n)
  d := B.d
  logDim := B.lg
  unit_price := P.val_unit
  additive := additive P
  mono h := P.mono_res h
  wire_price := B.law

/-- Ordinary dimension indexing, when the supplied pair cost factors by size. -/
def ordinary (P : FlexPrice S triv) (d : S → S → Rat) (lg : Nat → Rat)
    (h : ∀ a b n, 0 < n → P.val (Layout.shared [a,b] (by simp) (Fin n))
      (label (Fin n)) = some (d a b * lg n)) : Bonds P :=
  ⟨.letters, d, lg, h⟩

theorem swaps (B : Bonds P) (n : Nat) : OperadicContraction.Swaps (calculus B) n :=
  fun a m b => swap a m b (B.q n)

theorem steiner {V : Type} (B : Bonds P) (N : OperadicContraction.Network V S)
    (out : ArrayAt S)
    (h : ∀ x, N.Fixes x → reduces (OperadicContraction.wires (calculus B) x N.edges) out)
    (x : V → S) (hx : N.Fixes x) :
    cost P out ≤ some (OperadicContraction.edgeEnergy (calculus B) x N.edges) :=
  OperadicContraction.steiner_upper_bound (calculus B) (G := N) h x hx

theorem calibrated_chains (B : Bonds P) {n : Nat} (hn : 0 < n) (hp : 0 < B.lg n)
    (a m b : S) (ms : List S) :
    B.d a b ≤ B.d a m + B.d m b ∧
    B.d a b ≤ OperadicContraction.pathLength (calculus B) a ms b :=
  ⟨OperadicContraction.bell_chain_triangle (calculus B) hn hp (swaps B n) a m b,
   OperadicContraction.wire_chain_bound (calculus B) hn hp (swaps B n) a ms b⟩

def bits : Nat → Shape
  | 0 => .scalar
  | n+1 => .pair (.letters 2) (bits n)

def distance (P : FlexPrice S triv) (a b : S) :=
  (cost P (wire a b (.letters 2))).getD 0

theorem binary_price (P : FlexPrice S triv) (a b : S) :
    cost P (wire a b (.letters 2)) = some (distance P a b) := by
  have h := P.nonneg (wire a b (.letters 2)).layout
    (T := label (Fin 2)) ⟨(0 : Fin 2),by simp [label]⟩
  change some (0 : Rat) ≤ cost P (wire a b (.letters 2)) at h
  unfold distance
  cases e : cost P (wire a b (.letters 2)) <;> simp_all

/-- Index n counts independent bits, hence physical dimension 2^n. -/
def binary (P : FlexPrice S triv) : Bonds P where
  q := bits
  d := distance P
  lg n := n
  law a b n _ := by
    suffices ∀ k : Nat, cost P (wire a b (bits k)) =
        some (distance P a b * k) from this n
    intro k
    induction k with
    | zero =>
      have h : Layout.shared [a,b] (by simp) Unit = Layout.unit S := by
        apply Layout.ext
        simp [Layout.shared, Layout.unit]
      change P.val (Layout.shared [a,b] (by simp) Unit) FlexPrice.one = _
      rw [h, P.val_unit]
      simp
    | succ k ih =>
      have e : wire a b (bits (k+1)) =
          prod (wire a b (.letters 2)) (wire a b (bits k)) := by
        simp only [bits, prod, wire, shared, Layout.shared_prod, label_tmul]
        rfl
      rw [e, additive, binary_price, ih]
      simp only [plus, Option.bind_some, Option.map_some]
      congr 1
      grind

theorem triangle (P : FlexPrice S triv) (a m b : S) :
    distance P a b ≤ distance P a m + distance P m b :=
  OperadicContraction.bell_chain_triangle (calculus (binary P)) (D := 1) (by decide)
    (by change (0 : Rat) < 1; decide) (swaps _ _) a m b

theorem chain (P : FlexPrice S triv) (a : S) (ms : List S) (b : S) :
    distance P a b ≤ OperadicContraction.pathLength (calculus (binary P)) a ms b :=
  OperadicContraction.wire_chain_bound (calculus (binary P)) (D := 1) (by decide)
    (by change (0 : Rat) < 1; decide) (swaps _ _) a ms b

section Descent

abbrev LiveAt (S : Type) := {x : ArrayAt S // Live x.data}

def move (f : S → S) (x : LiveAt S) : LiveAt S :=
  ⟨⟨x.val.q, x.val.layout.map f, x.val.data⟩, x.property⟩

theorem move_res {X Y : Type} [Indices X] [Indices Y] {L : Layout S X}
    {M : Layout S Y} {T U} (f : S → S) (h : Res L T M U) :
    Res (L.map f) T (M.map f) U := by
  induction h with
  | step hk =>
    have h := hk.map f
    rw [Layout.map_prod] at h
    exact .step h
  | trans _ _ i j => exact .trans i j

def liveProd (x y : LiveAt S) : LiveAt S :=
  ⟨prod x.val y.val, live_tmul.mpr ⟨x.property,y.property⟩⟩

variable (s : List S) (hs : s ≠ [])

/-- The live interface only prices positive sizes. Use one letter at zero. -/
def copies (n : Nat) : LiveAt S :=
  ⟨shared s hs (.letters (max n 1)), ⟨(⟨0,by omega⟩ : Fin (max n 1)), by simp [shared,label]⟩⟩

def descentLayout : Arithmetic.GaloisDescent.Layout (LiveAt S) Unit where
  restricts x y := reduces x.val y.val
  tensor := liveProd
  label _ := copies s hs
  block n x := liveProd (copies s hs n) x

structure SiteAction (G S : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  unit : ∀ g, mul one g = g ∧ mul g one = g
  inverse : ∀ g, mul (inv g) g = one ∧ mul g (inv g) = one
  f : G → S → S
  identity : f one = id
  compose : ∀ g h, f h ∘ f g = f (mul g h)

/-- Pullbacks form a left action because the relabellings act on the right. -/
theorem action_laws (A : SiteAction G S) (p : Family S v F) (g h : G) :
    pull p (A.f A.one) = p ∧
    pull (pull p (A.f h)) (A.f g) = pull p (A.f (A.mul g h)) ∧
    pull (pull p (A.f g)) (A.f (A.inv g)) = p := by
  rw [pull_comp, pull_comp, A.compose, A.compose, (A.inverse g).1, A.identity, pull_id]
  exact ⟨rfl, rfl, rfl⟩

theorem move_prod (f : S → S) (x y : LiveAt S) :
    move f (liveProd x y) = liveProd (move f x) (move f y) := by
  apply Subtype.ext
  exact congrArg (fun L => ArrayAt.mk (.pair x.val.q y.val.q) L (tmul x.val.data y.val.data))
    (Layout.map_prod x.val.layout y.val.layout f)

theorem move_copies (f : S → S) (hf : Fixed s f) (n : Nat) :
    move f (copies s hs n) = copies s hs n := by
  have e (X : Type) : (Layout.shared s hs X).map f = Layout.shared s hs X := by
    rw [Layout.shared_map]
    apply Layout.ext
    simp [Layout.shared, show ∀ x, x ∈ s.map f ↔ x ∈ s from hf]
  simp only [move, copies, shared, e]

def descentAction (A : SiteAction G S) (fixes : ∀ g, Fixed s (A.f g)) :
    Arithmetic.GaloisDescent.Action G (descentLayout s hs) where
  one := A.one
  mul := A.mul
  inv := A.inv
  assoc := A.assoc
  unit := A.unit
  inverse := A.inverse
  act x g := move (A.f g) x
  identity x := by simp [move, A.identity]
  compose x g h := by simp only [move, Layout.map_comp, A.compose]
  res _ _ g h := move_res (A.f g) h
  prod x y g := move_prod (A.f g) x y
  fixed _ n g := move_copies s hs _ (fixes g) n
  copies n x g := by
    change move _ (liveProd _ _) = liveProd _ _
    rw [move_prod, move_copies s hs _ (fixes g)]

def liveCost (P : FlexPrice S triv) (x : LiveAt S) := (cost P x.val).getD 0

theorem live_spec (P : FlexPrice S triv) (x : LiveAt S) :
    cost P x.val = some (liveCost P x) := by
  have h : some (0 : Rat) ≤ cost P x.val := P.nonneg _ x.property
  unfold liveCost
  cases e : cost P x.val <;> simp_all

/-- Label calibration is extra data since Warm is arbitrary. -/
def descentPrice (p : Price S triv W F) (lg : Nat → Rat)
    (law : ∀ n, 0 < n → cost p.toFlexPrice (copies s hs n).val = some (W s * lg n)) :
    Arithmetic.GaloisDescent.Price (descentLayout s hs) (fun _ => W s) lg where
  val := liveCost p.toFlexPrice
  mono x y h := by
    have e : cost p.toFlexPrice y.val ≤ cost p.toFlexPrice x.val := p.mono_res h
    rw [live_spec, live_spec] at e
    exact Option.some_le_some.mp e
  add x y := by
    have e : cost p.toFlexPrice (liveProd x y).val =
        plus (cost p.toFlexPrice x.val) (cost p.toFlexPrice y.val) :=
      additive p.toFlexPrice _ _
    rw [live_spec, live_spec, live_spec] at e
    exact Option.some.inj e
  width _ n hn := Option.some.inj ((live_spec _ _).symm.trans (law n hn))

theorem descent_pull (A : SiteAction G S) (fixes : ∀ g, Fixed s (A.f g))
    (p : Price S triv W F) (lg : Nat → Rat) (law) (g : G) (x : LiveAt S) :
    (Arithmetic.GaloisDescent.pull (descentAction s hs A fixes) g (descentPrice s hs p lg law)).val x =
      liveCost (p.pull (A.f g)).toFlexPrice x := rfl

end Descent

section Cuts
open Geometry

theorem width_nonneg (cs : List (Cut S)) (A : Region S) : 0 ≤ Geometry.W cs A := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    change 0 ≤ c.cost A + Geometry.W cs A
    have := c.nonneg
    unfold Cut.cost
    split <;> grind

theorem diversity (cs : List (Cut S)) (A B C : Region S) (h : ∃ x, B x) :
    Geometry.W cs (union A C) ≤ Geometry.W cs (union A B) + Geometry.W cs (union B C) :=
  SimplicialHolonomy.diversity_triangle _ (width_nonneg cs) (fun _ _ => W_mono cs)
    (fun _ _ => W_submodular cs) A B C h

noncomputable def listWidth (cs : List (Cut S)) (xs : List S) :=
  Geometry.W cs (fun a => a ∈ xs)

theorem cost_indicator (c : Cut S) (xs : List S) :
    c.cost (fun a => a ∈ xs) = c.weight * SimplicialHolonomy.cut c.side xs := by
  have split_iff : c.Splits (fun a => a ∈ xs) ↔
      (xs.any c.side && xs.any (fun x => !(c.side x))) = true := by
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨x,y,hx,hy,ne⟩
      cases u : c.side x
      · exact ⟨⟨y,hy,by grind⟩,⟨x,hx,u⟩⟩
      · exact ⟨⟨x,hx,u⟩,⟨y,hy,by grind⟩⟩
    · rintro ⟨⟨x,hx,u⟩,⟨y,hy,v'⟩⟩
      exact ⟨x,y,hx,hy,by grind⟩
  simp [Cut.cost, split_iff, SimplicialHolonomy.cut_indicator]
  split <;> simp

theorem width_mixture (cs : List (Cut S)) :
    listWidth cs = SimplicialHolonomy.mixture (cs.map fun c => (c.weight,c.side)) := by
  funext xs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.cost (fun a => a ∈ xs) + listWidth cs xs = _
    rw [cost_indicator, ih]
    rfl

theorem flat (cs : List (Cut S)) (xs : List S) :
    SimplicialHolonomy.curvature xs (listWidth cs) = 0 := by
  rw [width_mixture, SimplicialHolonomy.cut_curvature_zero]

end Cuts

/-- In the current sparse layout, a constant kernel can prepare a diagonal
directly. This obstruction applies to every shared alphabet with a letter. -/
theorem label_free (P : FlexPrice S triv) {X : Type} [Indices X]
    (L : Layout S X) (x : X) : P.val L (label X) = some 0 := by
  apply Cost.antisymm _ (P.nonneg L ⟨x,by simp [label]⟩)
  have h := P.mono_kernel (L := .unit S) (M := L) FlexPrice.one
    (.scalar 1) (fun _ => triv_bound _)
  have e : contract FlexPrice.one (fun _ : Unit × X => (1 : Rat)) = label X := by
    funext y
    change total [()] _ = _
    simp [total, label, FlexPrice.one, Rat.add_zero]
  rwa [e, P.val_unit] at h

theorem calibrated_width_zero (P : FlexPrice S triv) {s : List S} (hs : s ≠ [])
    {w l : Rat} (hl : 0 < l)
    (h : P.val (Layout.shared s hs (Fin 2)) (label (Fin 2)) = some (w * l)) :
    w = 0 := by
  have e : w * l = 0 := Option.some.inj (h.symm.trans (label_free P _ (0 : Fin 2)))
  exact (Rat.mul_eq_zero.mp e).resolve_right (Rat.ne_of_gt hl)

theorem distance_zero (P : FlexPrice S triv) (a b : S) : distance P a b = 0 := by
  have h : cost P (wire a b (.letters 2)) = some 0 :=
    label_free P (Layout.shared [a,b] (by simp) (Fin 2)) 0
  exact Option.some.inj ((binary_price P a b).symm.trans h)

/-- The two-element action really interchanges the two readers. -/
def flip : SiteAction Bool Bool where
  one := false
  mul := Bool.xor
  inv := id
  assoc := by decide
  unit := by decide
  inverse := by decide
  f g x := g ^^ x
  identity := by funext x; cases x <;> rfl
  compose g h := by funext x; cases g <;> cases h <;> cases x <;> rfl

abbrev both := [false,true]

theorem flip_fixed (g : Bool) : Fixed both (flip.f g) := by
  intro x
  cases g <;> cases x <;> decide

theorem flip_moves : ∃ x : LiveAt Bool, move (flip.f true) x ≠ x := by
  let x := copies [false] (by simp) 2
  let blind (y : LiveAt Bool) := ∀ i j, y.val.layout.rel false i j
  have h : blind (move (flip.f true) x) := by
    intro i j a ha
    cases a <;> simp_all [flip, x, copies, shared, Layout.shared]
  refine ⟨x, fun e => ?_⟩
  rw [e] at h
  have ne : (0 : Fin 2) = 1 := h (0 : Fin 2) (1 : Fin 2) (by simp)
  contradiction

abbrev twoSiteLayout := descentLayout both (by decide)

/-- The network fold includes a final scalar factor. -/
theorem discard_unit (x : ArrayAt S) : reduces (prod x (unit S)) x := by
  classical
  let k (p : (x.q.idx × Unit) × x.q.idx) : Rat := if p.1.1 = p.2 then 1 else 0
  have hk : ((x.layout.prod (.unit S)).prod x.layout).Pure k :=
    x.layout.pure_id.comap (M := (x.layout.prod (.unit S)).prod x.layout)
      (fun p => (p.1.1,p.2)) fun _ _ _ h => ⟨h.1.1,h.2⟩
  have e : contract (tmul x.data FlexPrice.one) k = x.data := by
    funext z
    unfold contract
    rw [total_single Indices.nodup (Indices.complete (z,())) ?_]
    · simp [k,tmul,FlexPrice.one]
    rintro ⟨i,⟨⟩⟩ _ ne
    have hi : i ≠ z := fun h => ne (by rw [h])
    simp [k,hi]
  have h := Res.step (T := tmul x.data FlexPrice.one) hk
  rw [e] at h
  exact h

/-- Two fixed ports and one freely placed internal vertex. -/
def relay (a b : S) (n : Nat) (hn : 0 < n) : OperadicContraction.Network (Fin 3) S where
  edges := [⟨0,1,n,hn⟩,⟨1,2,n,hn⟩]
  boundary i := i ≠ 1
  x i := if i = 0 then a else b

theorem relay_realizes (B : Bonds P) (a b : S) (n : Nat) (hn : 0 < n) :
    OperadicContraction.Realizes (calculus B) (relay a b n hn) (wire a b (B.q n)) := by
  intro x hx
  have ha : x 0 = a := hx 0 (by change (0 : Fin 3) ≠ 1; decide)
  have hb : x 2 = b := hx 2 (by change (2 : Fin 3) ≠ 1; decide)
  change reduces (prod (wire (x 0) (x 1) (B.q n))
    (prod (wire (x 1) (x 2) (B.q n)) (unit S))) (wire a b (B.q n))
  rw [ha,hb]
  have h := Res.tensor (Res.refl (wire a (x 1) (B.q n)).layout (label (B.q n).idx))
    (discard_unit (wire (x 1) b (B.q n)))
  exact h.trans (swap a (x 1) b (B.q n))

/-- Zero is the empty cut sum. All three price coordinates below come from
the same core price and the same two sites. -/
theorem joint_nonvacuity :
    ∃ (cs : List (Geometry.Cut Bool))
      (p : Price Bool triv (listWidth cs) (fun _ => supCost))
      (A : Arithmetic.GaloisDescent.Action Bool twoSiteLayout)
      (Q : Arithmetic.GaloisDescent.Price twoSiteLayout (fun _ => listWidth cs both) (fun n => n))
      (C : OperadicContraction.Calculus Bool (ArrayAt Bool)),
      (∃ x, A.act x true ≠ x) ∧
      (∀ x, C.P x = cost p.toFlexPrice x) ∧
      (∀ g x, (Arithmetic.GaloisDescent.pull A g Q).val x = liveCost (p.pull (flip.f g)).toFlexPrice x) ∧
      (∀ n, OperadicContraction.Swaps C n) ∧
      (OperadicContraction.Realizes C (relay false true 1 (by decide)) (C.wire false true 1)) ∧
      (0 < C.logDim 1) ∧
      (∀ a b, C.d a b = listWidth cs [a,b]) ∧
      (∀ xs, SimplicialHolonomy.curvature xs (listWidth cs) = 0) ∧
      (∀ X Y Z : Geometry.Region Bool, (∃ y, Y y) →
        Geometry.W cs (Geometry.union X Z) ≤
          Geometry.W cs (Geometry.union X Y) + Geometry.W cs (Geometry.union Y Z)) := by
  let p : Price Bool triv (listWidth []) (fun _ => supCost) := Tropical Bool
  have law (n : Nat) (_ : 0 < n) :
      cost p.toFlexPrice (copies both (by decide) n).val =
        some (listWidth ([] : List (Geometry.Cut Bool)) both * n) := by
    change _ = some ((0 : Rat) * n)
    rw [Rat.zero_mul]
    exact label_free p.toFlexPrice (Layout.shared both (by decide) (Fin (max n 1))) ⟨0, by omega⟩
  exact ⟨[], p, descentAction both (by decide) flip flip_fixed,
    descentPrice both (by decide) p (fun n => n) law, calculus (binary p.toFlexPrice),
    flip_moves, fun _ => rfl, fun _ _ => rfl, swaps (binary p.toFlexPrice),
    relay_realizes (binary p.toFlexPrice) false true 1 (by decide),
    (by change (0 : Rat) < 1; decide), distance_zero p.toFlexPrice, flat [], diversity []⟩

section PositiveReal
open ATG.Core.ConstructivePrice ATG.Core.RealBridge

noncomputable section

/-- Packed tensor with its finite enumeration and layout. -/
structure Packed (S : Type) where
  X : Type
  [enum : Indices X]
  L : Layout S X
  T : X → Rat

attribute [instance] Packed.enum

inductive Blocks {S : Type} (s : List S) : List (Packed S) → Packed S → Prop where
  | full {X I : Type} [Indices X] [Indices I] (L : Layout S X) (T : I → X → Rat)
      (hs : s ≠ []) (hl : L.Supported s) (hb : IsBlock s L T) :
      Blocks s (elems.map fun i => ⟨X, L, T i⟩) ⟨X, L, blockSum T⟩

inductive RectStep {S : Type} (U : S → Bool) : Packed S → Packed S → Prop where
  | pure {X Y : Type} [Indices X] [Indices Y] (L : Layout S X) (M : Layout S Y)
      (T : X → Rat) (k : X × Y → Rat) (h : (L.prod M).Pure k)
      (r : Rectangular U M) : RectStep U ⟨X, L, T⟩ ⟨Y, M, contract T k⟩

/-- Lifting Worker 1's positive-width `cutRankPrice` directly into Worker 3's
real-valued `RealBridge.RealPrice` over Bishop Cauchy reals `CReal`. -/
def cutNatPrice {S : Type} (U : S → Bool) : NatPrice S (cutWidth U) where
  Obj := Packed S
  live t := Live t.T
  tmul t v := ⟨_, t.L.prod v.L, ATG.tmul t.T v.T⟩
  smul c t := ⟨_, t.L, ATG.smul c t.T⟩
  allowed := RectStep U
  readable := Blocks
  val t := (cutRankPrice U).val t.L t.T
  val_eq_zero t := (cutRankPrice U).val_eq_zero t.L t.T
  val_tmul t v := (cutRankPrice U).val_tmul t.L v.L t.T v.T
  val_smul c t := by
    split
    · next e =>
      subst c
      apply ((cutRankPrice U).val_eq_zero _ _).mpr
      simp [Live, ATG.smul, Rat.zero_mul]
    · next e => exact (cutRankPrice U).val_smul t.L c t.T e
  mono_kernel t v h := by
    cases h with
    | pure L M T k hk r => exact (cutRankPrice U).mono_kernel T hk r
  width_ext := (cutRankPrice U).width_ext
  width_singleton := (cutRankPrice U).width_singleton
  binary s _ _ h := by
    cases h with
    | full _ _ _ _ _ => unfold cutWidth; split <;> simp
  val_direct s _ _ h := by
    cases h with
    | full L T hs hl hb =>
      rw [List.map_map]
      exact (cutRankPrice U).direct hs hl hb

def cutRealPrice {S : Type} (U : S → Bool) := ofNatPrice (cutNatPrice U)

theorem positive_real_M2 :
    (cutRealPrice isolateZero).val
      (⟨_, ConstructivePrice.triangle 2, label _⟩ : (cutNatPrice isolateZero).Obj) =
      some (rlog (ofRat 4)) := by
  let t : (cutNatPrice isolateZero).Obj := ⟨_, ConstructivePrice.triangle 2, label _⟩
  have h : (cutNatPrice isolateZero).val t = 4 := M2
  have hv := ofNatPrice_val (cutNatPrice isolateZero) t (by rw [h]; decide)
  rw [h] at hv
  exact hv

theorem positive_real_M2_pos :
    (0 : CReal) < rlog (ofRat 4) := by
  have h := positive_label (m := 4) (w := 1) (by decide) zero_lt_one
  rw [one_mul] at h
  exact h

end
end PositiveReal

end ATG.Core.UnifiedBridge
