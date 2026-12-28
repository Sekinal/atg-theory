import ATG.Core.ConstructivePrice
import ATG.Core.StrassenExistence

/-! Rational tensors with arbitrary finite local dimensions. The Cartesian coordinate
space includes every basis word, including those whose coefficient vanishes. -/
namespace ATG.Core.TensorSemiring

open ConstructivePrice StrassenExistence
set_option maxHeartbeats 800000

variable {k m n : Nat} {X Y : Type}
abbrev Shape (k : Nat) := Fin k → Nat
abbrev Coord (d : Shape k) := (i : Fin k) → Fin (d i)
variable {d e b : Shape k}

structure Ten (k : Nat) where
  dim : Shape k
  entry : Coord dim → Rat

private def cons (d : Shape (k+1)) (p : Fin (d 0) × Coord (fun i : Fin k => d i.succ)) :
    Coord d := Fin.cases p.1 p.2

def words : {k : Nat} → (d : Shape k) → List (Coord d)
  | 0, _ => [fun i => i.elim0]
  | k+1, d => (grid elems (words (fun i : Fin k => d i.succ))).map (cons d)

private theorem complete (x : Coord d) : x ∈ words d := by
  induction k with
  | zero =>
    rw [words, List.mem_singleton]
    funext i
    exact i.elim0
  | succ k ih =>
    rw [words]
    exact List.mem_map.mpr ⟨(x 0,fun i => x i.succ),
      mem_grid.mpr ⟨Indices.complete _,ih _⟩,by funext i; cases i using Fin.cases <;> simp [cons]⟩

private theorem unique (d : Shape k) : (words d).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words]
    apply List.Pairwise.map _ _ (grid_nodup Indices.nodup (ih _))
    intro p q h eq
    apply h
    apply Prod.ext
    · simpa [cons] using congrFun eq 0
    · funext i
      simpa [cons] using congrFun eq i.succ

instance coordIndices (d : Shape k) : Indices (Coord d) := ⟨words d, complete, unique d⟩

instance coordEq (d : Shape k) : DecidableEq (Coord d) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext,congrFun⟩

def volume (d : Shape k) := ((List.finRange k).map d).prod

theorem volume_eq (d : Shape k) : (words d).length = volume d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [words, List.length_map]
    change (grid (List.finRange _) _).length = _
    simp [grid, List.length_flatMap, List.map_const', ih, volume, List.finRange_succ,
      Function.comp_def]

private theorem interchange (l : List X) (s : List Y) (f : X → Y → Rat) :
    (total l fun x => total s (f x)) = total s (fun y => total l fun x => f x y) := by
  induction l with
  | nil => exact (total_zero (by intros; rfl)).symm
  | cons a l ih => simp only [total_cons, ih, total_add]

private theorem total_right (l : List X) (f : X → Rat) (c : Rat) :
    total l f * c = total l (fun z => f z * c) := by
  rw [Rat.mul_comm, ← total_scale]
  congr 1; funext; apply Rat.mul_comm

def allProd (f : Fin k → Rat) := ((List.finRange k).map f).prod

private theorem prod_succ (f : Fin (k+1) → Rat) :
    allProd f = f 0 * allProd (fun i : Fin k => f i.succ) := by
  simp [allProd,List.finRange_succ,Function.comp_def]

private theorem prod_mul (f g : Fin k → Rat) :
    allProd (fun i => f i * g i) = allProd f * allProd g := by
  induction k with
  | zero => exact (Rat.one_mul _).symm
  | succ k ih =>
    rw [prod_succ,prod_succ f,prod_succ g,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

private theorem prod_one : allProd (fun _ : Fin k => 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod_succ,ih,Rat.one_mul]

private theorem prod_zero (f : Fin k → Rat) (i) (h : f i = 0) : allProd f = 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [prod_succ]
    cases i using Fin.cases with
    | zero => rw [h,Rat.zero_mul]
    | succ i => rw [ih (fun j => f j.succ) i h,Rat.mul_zero]

/-- Finite distributivity over a dependent Cartesian product. -/
private theorem prod_sum (d : Shape k) (f : (i : Fin k) → Fin (d i) → Rat) :
    allProd (fun i => total elems (f i)) =
      total (words d) (fun x => allProd fun i => f i (x i)) := by
  induction k with
  | zero => change 1 = (1 : Rat) + 0; exact (Rat.add_zero _).symm
  | succ k ih =>
    rw [prod_succ,ih (fun i => d i.succ) (fun i => f i.succ), ← total_grid,words]
    simp only [total,List.map_map,Function.comp_def,prod_succ,cons,Fin.cases_zero,
      Fin.cases_succ]
    rfl

def delta [DecidableEq X] (x y : X) : Rat := if x = y then 1 else 0

private theorem prod_delta (x y : Coord d) :
    allProd (fun i => delta (x i) (y i)) = delta x y := by
  by_cases h : x = y
  · subst y; simp [delta,prod_one]
  rw [show delta x y = 0 by simp [delta,h]]
  apply Classical.byContradiction
  intro ne
  exact h (funext fun i => Classical.byContradiction fun t =>
    ne (prod_zero _ i (by simp [delta,t])))

def mass (T : Ten k) (f : Coord T.dim → Rat) :=
  total elems fun x => T.entry x * f x

abbrev Maps (d e : Shape k) := (i : Fin k) → Fin (d i) → Fin (e i) → Rat

def action (A : Maps d e) (x : Coord d) (y : Coord e) :=
  allProd fun i => A i (x i) (y i)

/-- The target comes first. Each local matrix has target rows and source columns. -/
def Restr (T U : Ten k) :=
  ∃ A : Maps T.dim U.dim, ∀ x, T.entry x = mass U (action A x)

def Equiv (T U : Ten k) := Restr T U ∧ Restr U T
def TensorClass (k : Nat) := Quot (@Equiv k)
def cls (T : Ten k) : TensorClass k := Quot.mk _ T

variable {T U V W : Ten k}

private theorem mass_delta (T : Ten k) (x : Coord T.dim) :
    mass T (delta x) = T.entry x := by
  unfold mass
  rw [total_single Indices.nodup (Indices.complete x) (by intro y _ h; simp [delta,Ne.symm h])]
  simp [delta]

theorem Restr.refl (T : Ten k) : Restr T T := by
  refine ⟨fun _ => delta,fun x => ?_⟩
  rw [← mass_delta T x]
  congr 1
  funext y
  exact (prod_delta x y).symm

private def comp (A : Maps d e) (B : Maps e b) : Maps d b :=
  fun i x z => total elems fun y => B i y z * A i x y

private theorem compose (A : Maps d e) (B : Maps e V.dim) (x : Coord d) :
    (total (words e) fun y => mass V (action B y) * action A x y) =
      mass V (action (comp A B) x) := by
  unfold mass
  simp only [total_right]
  rw [interchange]
  congr 1
  funext z
  simp only [action, comp,prod_sum, Rat.mul_assoc, ← total_scale, ← prod_mul]

theorem Restr.trans (h : Restr T U) (g : Restr U V) : Restr T V := by
  obtain ⟨A,a⟩ := h
  obtain ⟨B,c⟩ := g
  refine ⟨comp A B, fun x => ?_⟩
  rw [a,← compose]
  unfold mass
  simp only [c]
  rfl

/-! Evaluating against test functions keeps changes of coordinates independent
of the enumeration order. -/

private theorem sum_delta [Indices X] [DecidableEq X] (a : X) (f : X → Rat) :
    (total elems fun x => delta x a * f x) = f a := by
  rw [total_single Indices.nodup (Indices.complete a) (by intro y _ h; simp [delta,h])]
  simp [delta]

private theorem mass_swap (T : Ten k) (l : List X) (f : X → Coord T.dim → Rat) :
    (total l fun x => mass T (f x)) = mass T (fun y => total l fun x => f x y) := by
  unfold mass
  rw [interchange]
  simp only [total_scale]

private theorem mass_right (T : Ten k) (f : Coord T.dim → Rat) (c : Rat) :
    mass T (fun x => f x * c) = mass T f * c := by
  unfold mass
  rw [Rat.mul_comm _ c, ← total_scale]
  congr 1; funext; grind

private theorem mass_left (T : Ten k) (f : Coord T.dim → Rat) (c : Rat) :
    mass T (fun x => c * f x) = c * mass T f := by
  rw [Rat.mul_comm c,← mass_right]
  congr 1; funext; apply Rat.mul_comm

private theorem mass_comm (T U : Ten k) (f : Coord T.dim → Coord U.dim → Rat) :
    mass T (fun x => mass U (f x)) = mass U (fun y => mass T (fun x => f x y)) := by
  unfold mass at *
  simp only [← total_scale]
  rw [interchange]
  congr 1; funext; congr 1; funext; grind

abbrev zeroTen : Ten k := ⟨fun _ => 0,fun _ => 0⟩
abbrev oneTen : Ten k := ⟨fun _ => 1,fun _ => 1⟩

abbrev natTen (m : Nat) : Ten k :=
  ⟨fun _ => m, fun x => total elems fun j : Fin m => delta x (fun _ => j)⟩

private theorem mass_nat (m : Nat) (f : Coord (natTen (k := k) m).dim → Rat) :
    mass (natTen m) f = total elems (fun j : Fin m => f (fun _ => j)) := by
  unfold mass natTen
  dsimp only
  simp only [total_right]
  rw [interchange]
  simp only [sum_delta]

private theorem mass_zero (f : Coord (zeroTen (k := k)).dim → Rat) :
    mass zeroTen f = 0 := total_zero (by simp [zeroTen])

private theorem mass_one (f : Coord (oneTen (k := k)).dim → Rat) :
    mass oneTen f = f (fun _ => (0 : Fin 1)) := by
  let a : Coord (oneTen (k := k)).dim := fun _ => (0 : Fin 1)
  unfold mass
  rw [total_single Indices.nodup (Indices.complete a)
    (fun y _ h => False.elim (h (funext fun i => Subsingleton.elim (α := Fin 1) _ _)))]
  exact Rat.one_mul _

abbrev Relabel (d e : Shape k) := (i : Fin k) → Fin (d i) → Fin (e i)
def move (p : Relabel d e) (x : Coord d) : Coord e := fun i => p i (x i)

abbrev push (T : Ten k) (p : Relabel T.dim e) : Ten k :=
  ⟨e, fun x => mass T fun y => delta x (move p y)⟩

private theorem mass_push (T : Ten k) (p : Relabel T.dim e) (f : Coord e → Rat) :
    mass (push T p) f = mass T (fun x => f (move p x)) := by
  change (total elems fun x => mass T (fun y => delta x (move p y)) * f x) = _
  simp only [← mass_right,mass_swap,sum_delta]

abbrev plus (d e : Shape k) : Shape k := fun i => d i + e i
abbrev times (d e : Shape k) : Shape k := fun i => d i * e i
abbrev injL (d e : Shape k) : Relabel d (plus d e) := fun i => Fin.castAdd (e i)
abbrev injR (d e : Shape k) : Relabel e (plus d e) := fun i => Fin.natAdd (d i)

/-- Push into the two uniform blocks. A mixed word receives zero from both. -/
abbrev addTen (T U : Ten k) : Ten k :=
  ⟨plus T.dim U.dim, fun x => (push T (injL _ U.dim)).entry x +
    (push U (injR T.dim _)).entry x⟩

private theorem mass_add (T U : Ten k) (f : Coord (plus T.dim U.dim) → Rat) :
    mass (addTen T U) f =
      mass T (fun x => f (move (injL _ U.dim) x)) +
      mass U (fun y => f (move (injR T.dim _) y)) := by
  rw [← mass_push,← mass_push]
  simp only [mass,addTen,Rat.add_mul,total_add]

def pack (a : Fin m) (b : Fin n) : Fin (m*n) :=
  ⟨b.val + n*a.val, by
    have h := Nat.mul_le_mul_left n a.isLt
    rw [Nat.mul_succ,Nat.mul_comm n m] at h
    omega⟩

private theorem posR (x : Fin (m*n)) : 0 < n :=
  Nat.pos_of_ne_zero fun h => by subst n; have := x.isLt; simp at this

def fst (x : Fin (m*n)) : Fin m := ⟨x.val / n, (Nat.div_lt_iff_lt_mul (posR x)).mpr x.isLt⟩
def snd (x : Fin (m*n)) : Fin n := ⟨x.val % n,Nat.mod_lt _ (posR x)⟩

@[simp] theorem fst_pack (a : Fin m) (b : Fin n) : fst (pack a b) = a := by
  apply Fin.ext
  simp [fst,pack,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt b.isLt), Nat.div_eq_of_lt b.isLt]

@[simp] theorem snd_pack (a : Fin m) (b : Fin n) : snd (pack a b) = b := by
  apply Fin.ext
  simp [snd,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]

@[simp] theorem pack_pair (x : Fin (m*n)) : pack (fst x) (snd x) = x :=
  Fin.ext (Nat.mod_add_div _ _)

def pair (x : Coord d) (y : Coord e) : Coord (times d e) := fun i => pack (x i) (y i)
def first (z : Coord (times d e)) : Coord d := fun i => fst (z i)
def second (z : Coord (times d e)) : Coord e := fun i => snd (z i)

abbrev mulTen (T U : Ten k) : Ten k :=
  ⟨times T.dim U.dim, fun z => T.entry (first z) * U.entry (second z)⟩

private theorem delta_pair (z : Coord (times d e)) (x : Coord d) (y : Coord e) :
    delta z (pair x y) = delta (first z) x * delta (second z) y := by
  have h : z = pair x y ↔ first z = x ∧ second z = y := by
    constructor
    · rintro rfl; constructor <;> funext i
      · exact fst_pack _ _
      · exact snd_pack _ _
    · rintro ⟨rfl,rfl⟩; funext i; exact (pack_pair _).symm
  unfold delta
  split <;> split <;> split <;> simp_all

private theorem mass_mul (T U : Ten k) (f : Coord (times T.dim U.dim) → Rat) :
    mass (mulTen T U) f = mass T (fun x => mass U (fun y => f (pair x y))) := by
  have h (z : Coord (times T.dim U.dim)) : T.entry (first z) * U.entry (second z) =
      mass T (fun x => mass U fun y => delta z (pair x y)) := by
    simp only [delta_pair,mass_left,mass_delta,mass_right]
  conv => lhs; unfold mass; simp only [h,← mass_right,mass_swap,sum_delta]

private theorem of_move (p : Relabel U.dim T.dim)
    (h : ∀ f, mass T f = mass U (fun x => f (move p x))) : Restr T U := by
  refine ⟨fun i x y => delta x (p i y), fun x => ?_⟩
  rw [← mass_delta T x,h]
  congr 1; funext y
  exact (prod_delta x (move p y)).symm

private def casesLR {α : Type} (l : Fin m → α) (r : Fin n → α) : Fin (m+n) → α :=
  Fin.addCases (motive := fun _ => α) l r

@[simp] private theorem casesL {α : Type} (l : Fin m → α) (r : Fin n → α) (x : Fin m) :
    casesLR l r (Fin.castAdd n x) = l x := Fin.addCases_left x

@[simp] private theorem casesR {α : Type} (l : Fin m → α) (r : Fin n → α) (x : Fin n) :
    casesLR l r (Fin.natAdd m x) = r x := Fin.addCases_right x

private theorem move_def (p : Relabel d e) (x : Coord d) :
    move p x = fun i => p i (x i) := rfl

private theorem pair_def (x : Coord d) (y : Coord e) :
    pair x y = fun i => pack (x i) (y i) := rfl

private theorem swap_sum (T U : Ten k) : Restr (addTen T U) (addTen U T) := by
  apply of_move (fun i => casesLR (Fin.natAdd (T.dim i)) (Fin.castAdd (U.dim i)))
  intro f
  simp only [mass_add,move_def,injL,injR,casesL,casesR]
  exact Rat.add_comm ..

theorem add_comm (T U : Ten k) : Equiv (addTen T U) (addTen U T) :=
  ⟨swap_sum T U,swap_sum U T⟩

theorem add_assoc (T U V : Ten k) :
    Equiv (addTen (addTen T U) V) (addTen T (addTen U V)) := by
  constructor
  · apply of_move (fun i => casesLR
      (fun x => Fin.castAdd (V.dim i) (Fin.castAdd (U.dim i) x))
      (casesLR (fun y => Fin.castAdd (V.dim i) (Fin.natAdd (T.dim i) y))
        (Fin.natAdd (T.dim i + U.dim i))))
    intro f
    simp only [mass_add,move_def,injL,injR,casesL,casesR,Rat.add_assoc]
  · apply of_move (fun i => casesLR
      (casesLR (Fin.castAdd (U.dim i + V.dim i))
        (fun y => Fin.natAdd (T.dim i) (Fin.castAdd (V.dim i) y)))
      (fun z => Fin.natAdd (T.dim i) (Fin.natAdd (U.dim i) z)))
    intro f
    simp only [mass_add,move_def,injL,injR,casesL,casesR,Rat.add_assoc]

theorem add_zero (T : Ten k) : Equiv (addTen T zeroTen) T := by
  constructor
  · refine of_move (injL T.dim zeroTen.dim) ?_
    intro f; rw [mass_add,mass_zero,Rat.add_zero]
  · refine of_move (fun _ => casesLR id Fin.elim0) ?_
    intro f
    simp only [mass_add,mass_zero,move_def,injL,casesL,Rat.add_zero,id]

private theorem swap_prod (T U : Ten k) : Restr (mulTen T U) (mulTen U T) := by
  apply of_move (fun _ z => pack (snd z) (fst z))
  intro f
  simp only [mass_mul,move_def,pair_def,fst_pack,snd_pack]
  exact mass_comm T U _

theorem mul_comm (T U : Ten k) : Equiv (mulTen T U) (mulTen U T) :=
  ⟨swap_prod T U,swap_prod U T⟩

theorem mul_assoc (T U V : Ten k) :
    Equiv (mulTen (mulTen T U) V) (mulTen T (mulTen U V)) := by
  constructor
  · apply of_move (fun _ z => pack (pack (fst z) (fst (snd z))) (snd (snd z)))
    intro f
    simp only [mass_mul,move_def,pair_def,fst_pack,snd_pack]
  · apply of_move (fun _ z => pack (fst (fst z)) (pack (snd (fst z)) (snd z)))
    intro f
    simp only [mass_mul,move_def,pair_def,fst_pack,snd_pack]

theorem mul_one (T : Ten k) : Equiv (mulTen T oneTen) T := by
  constructor
  · apply of_move (fun _ x => pack x (0 : Fin 1))
    intro f; rw [mass_mul]; simp only [mass_one]; rfl
  · apply of_move (fun _ => fst)
    intro f; simp only [mass_mul,mass_one,move_def,pair_def,fst_pack]

theorem zero_restr [NeZero k] (T : Ten k) : Restr zeroTen T := by
  refine ⟨fun _ _ _ => 0,fun x => ?_⟩
  exact Fin.elim0 (x 0)

theorem mul_zero [NeZero k] (T : Ten k) : Equiv (mulTen T zeroTen) zeroTen := by
  refine ⟨?_,zero_restr _⟩
  apply of_move (fun _ x => Fin.elim0 x)
  intro f
  rw [mass_mul,mass_zero]
  simp only [mass_zero]
  exact total_zero (by simp)

theorem distrib (T U V : Ten k) :
    Equiv (mulTen T (addTen U V)) (addTen (mulTen T U) (mulTen T V)) := by
  constructor
  · apply of_move (fun i => casesLR
      (fun z => pack (fst z) (Fin.castAdd (V.dim i) (snd z)))
      (fun z => pack (fst z) (Fin.natAdd (U.dim i) (snd z))))
    intro f
    simp only [mass_mul,mass_add,move_def,injL,injR,pair_def,casesL,casesR,fst_pack,snd_pack]
    simp only [mass,Rat.mul_add,total_add]
  · apply of_move (fun i z => casesLR
      (fun y => Fin.castAdd (T.dim i * V.dim i) (pack (fst z) y))
      (fun y => Fin.natAdd (T.dim i * U.dim i) (pack (fst z) y)) (snd z))
    intro f
    simp only [mass_mul,mass_add,move_def,injL,injR,pair_def,casesL,casesR,fst_pack,snd_pack]
    simp only [mass,Rat.mul_add,total_add]

private def embedMap (p : Relabel d e) : Maps e d := fun i x y => delta x (p i y)

private theorem pushed (h : Restr T U) (p : Relabel T.dim e) :
    ∃ A : Maps e U.dim, ∀ x, (push T p).entry x = mass U (action A x) := by
  obtain ⟨B,bh⟩ := h
  refine ⟨comp (embedMap p) B,fun x => ?_⟩
  rw [← compose]
  change (total (words T.dim) fun y => T.entry y * delta x (move p y)) = _
  congr 1
  funext y
  rw [bh,← prod_delta]
  rfl

theorem Restr.add (h : Restr T U) (g : Restr V W) :
    Restr (addTen T V) (addTen U W) := by
  obtain ⟨A,a⟩ := pushed h (injL _ V.dim)
  obtain ⟨B,bh⟩ := pushed g (injR T.dim _)
  refine ⟨fun i x => casesLR (A i x) (B i x), fun x => ?_⟩
  rw [mass_add]
  change (push T (injL _ V.dim)).entry x + (push V (injR T.dim _)).entry x = _
  rw [a,bh]
  simp only [action,move,injL,injR,casesL,casesR]
  rfl

theorem Restr.mul (h : Restr T U) (g : Restr V W) :
    Restr (mulTen T V) (mulTen U W) := by
  obtain ⟨A,a⟩ := h
  obtain ⟨B,bh⟩ := g
  refine ⟨fun i x y => A i (fst x) (fst y) * B i (snd x) (snd y), fun x => ?_⟩
  rw [mass_mul]
  change T.entry (first x) * V.entry (second x) = _
  rw [a,bh]
  simp only [action,pair,fst_pack,snd_pack,prod_mul,mass_left,mass_right]
  rfl

theorem equiv_equivalence : Equivalence (@Equiv k) where
  refl T := ⟨.refl T,.refl T⟩
  symm h := ⟨h.2,h.1⟩
  trans h g := ⟨h.1.trans g.1,g.2.trans h.2⟩

private def lift₂ {α : Sort _} (f : Ten k → Ten k → α)
    (h : ∀ {a b c d}, Equiv a b → Equiv c d → f a c = f b d) :
    TensorClass k → TensorClass k → α :=
  Quot.lift (fun a => Quot.lift (f a) (fun _ _ e => h ⟨.refl _,.refl _⟩ e))
    (fun _ _ e => funext fun q => Quot.inductionOn q fun _ => h e ⟨.refl _,.refl _⟩)

def tensorLe (k : Nat) : Rel (TensorClass k) :=
  lift₂ Restr fun h g => propext
    ⟨fun r => h.2.trans (r.trans g.1), fun r => h.1.trans (r.trans g.2)⟩

instance : Zero (TensorClass k) := ⟨cls zeroTen⟩
instance : One (TensorClass k) := ⟨cls oneTen⟩
instance : Add (TensorClass k) :=
  ⟨lift₂ (fun a b => cls (addTen a b)) fun h g => Quot.sound ⟨h.1.add g.1,h.2.add g.2⟩⟩
instance : Mul (TensorClass k) :=
  ⟨lift₂ (fun a b => cls (mulTen a b)) fun h g => Quot.sound ⟨h.1.mul g.1,h.2.mul g.2⟩⟩

theorem tensorLe_cls : tensorLe k (cls T) (cls U) ↔ Restr T U := Iff.rfl

theorem cls_eq_iff : cls T = cls U ↔ Equiv T U := by
  constructor
  · intro h
    apply And.intro
    · rw [← tensorLe_cls,h]; exact Restr.refl U
    · rw [← tensorLe_cls,h]; exact Restr.refl U
  · exact Quot.sound

instance tensorSemiring [NeZero k] : StrassenSemiring (TensorClass k) where
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact Quot.sound (add_assoc x y z)
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact Quot.sound (add_comm x y)
  add_zero := by rintro ⟨x⟩; exact Quot.sound (add_zero x)
  mul_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact Quot.sound (mul_assoc x y z)
  mul_comm := by rintro ⟨x⟩ ⟨y⟩; exact Quot.sound (mul_comm x y)
  mul_one := by rintro ⟨x⟩; exact Quot.sound (mul_one x)
  mul_zero := by rintro ⟨x⟩; exact Quot.sound (mul_zero x)
  distrib := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact Quot.sound (distrib x y z)

theorem natTen_succ (m : Nat) :
    natTen (k := k) (m+1) = addTen (natTen m) oneTen := by
  have h : ∀ f : Coord (fun _ : Fin k => m+1) → Rat,
      mass (natTen (m+1)) f = mass (addTen (natTen m) oneTen) f := by
    intro f
    rw [mass_add,mass_nat,mass_nat,mass_one]
    change total (List.finRange (m+1)) _ = _
    rw [List.finRange_succ_last]
    simp only [total,List.map_append,List.sum_append,List.map_map,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rfl
  have he := fun x => h (delta x)
  simp only [mass_delta] at he
  exact congrArg (Ten.mk _) (funext he)

theorem cast_cls [NeZero k] (m : Nat) :
    natCast m = cls (natTen (k := k) m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natCast,ih,natTen_succ]; rfl

/-! The rectangular layout duplicates rows and columns, so cut indices can be
full words even if one dimension vanishes. -/

def rectangle (d : Shape k) : Layout (Fin k) (Coord d) where
  rel i x y := x i = y i
  equiv _ := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  sep _ _ := funext
  finite := ⟨List.finRange k,fun i h => False.elim (h (List.mem_finRange i))⟩

def splice (u : Fin k → Bool) (x y : Coord d) : Coord d :=
  fun i => if u i then x i else y i

def flatten (u : Fin k → Bool) (T : Ten k) : Mat (Coord T.dim) (Coord T.dim) :=
  fun x y => T.entry (splice u x y)

noncomputable def flattenRank (u : Fin k → Bool) (T : Ten k) := matRank (flatten u T)

variable {u : Fin k → Bool}

def Proper (u : Fin k → Bool) := (∃ i, u i = true) ∧ (∃ i, u i = false)

private theorem rect_sides (u : Fin k → Bool) (x y : Coord d) :
    side u (rectangle d) true x (splice u x y) ∧ side u (rectangle d) false y (splice u x y) :=
  ⟨fun i h => by change x i = splice u x y i; simp [splice,h],
   fun i h => by change y i = splice u x y i; simp [splice,h]⟩

theorem flatten_price (u : Fin k → Bool) (T : Ten k) :
    flattenRank u T = (cutRankPrice u).val (rectangle T.dim) T.entry := by
  change matRank _ = matRank (flat u (rectangle T.dim) T.entry)
  congr 1; funext x y
  exact (flat_at _ (rect_sides u x y).1 (rect_sides u x y).2).symm

private theorem pure_matrices (A : Maps d e) :
    ((rectangle e).prod (rectangle d)).Pure (fun z => action A z.2 z.1) := by
  unfold action allProd
  generalize List.finRange k = l
  induction l with
  | nil => exact .scalar 1
  | cons i l ih =>
    refine .mul (.localFactor i ?_) ih
    intro x y h
    change A i (x.2 i) (x.1 i) = A i (y.2 i) (y.1 i)
    rw [h.1,h.2]

theorem flattenRank_mono (u : Fin k → Bool) (h : Restr T U) :
    flattenRank u T ≤ flattenRank u U := by
  obtain ⟨A,a⟩ := h
  rw [flatten_price,flatten_price]
  have eq : T.entry = contract U.entry (fun z => action A z.2 z.1) := funext a
  rw [eq]
  exact (cutRankPrice u).mono_kernel _ (pure_matrices A)
    fun x y => ⟨splice u x y,rect_sides u x y⟩

theorem flattenRank_equiv (u : Fin k → Bool) (h : Equiv T U) :
    flattenRank u T = flattenRank u U :=
  Nat.le_antisymm (flattenRank_mono u h.1) (flattenRank_mono u h.2)

private theorem pad (T : Ten k) (p : Relabel T.dim e)
    (hp : ∀ i x y, p i x = p i y → x = y) : Equiv (push T p) T := by
  refine ⟨of_move p (mass_push T p),?_⟩
  refine ⟨fun i x y => delta (p i x) y, fun x => ?_⟩
  rw [mass_push,← mass_delta T x]
  congr 1; funext y
  rw [← prod_delta]
  unfold action move
  congr 1; funext i
  simp only [delta,show p i (x i) = p i (y i) ↔ x i = y i from
    ⟨hp i _ _,congrArg (p i)⟩]

private theorem support (T : Ten k) (p : Relabel T.dim e) (x : Coord e)
    (h : (push T p).entry x ≠ 0) : ∃ y, x = move p y := by
  apply Classical.byContradiction
  intro g
  apply h
  apply total_zero
  intro y _
  simp [delta, show x ≠ move p y from fun e => g ⟨y,e⟩]

theorem flattenRank_add (hu : Proper u) (T V : Ten k) :
    flattenRank u (addTen T V) = flattenRank u T + flattenRank u V := by
  let A := push T (injL _ V.dim)
  let B := push V (injR T.dim _)
  have left : Equiv A T := pad _ _ fun i x y h => Fin.ext (congrArg (@Fin.val (T.dim i + V.dim i)) h)
  have right : Equiv B V := pad _ _ fun i x y h => Fin.ext
    (Nat.add_left_cancel (show T.dim i + x.val = T.dim i + y.val from congrArg Fin.val h))
  have disj (x y : Coord (plus T.dim V.dim)) (i : Fin k)
      (eq : x i = y i) (h : A.entry x ≠ 0) : B.entry y = 0 := by
    apply Classical.byContradiction
    intro g
    obtain ⟨a,rfl⟩ := support _ _ x h
    obtain ⟨b,rfl⟩ := support _ _ y g
    have e : (a i).val = T.dim i + (b i).val := congrArg Fin.val eq
    omega
  rw [← flattenRank_equiv u left,← flattenRank_equiv u right]
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hu
  exact ((pivots (flatten u A)).disjointAdd (pivots (flatten u B))
    (fun x y z => disj (splice u x y) (splice u x z) i (by simp [splice,hi]))
    (fun x y z => disj (splice u x y) (splice u z y) j (by simp [splice,hj]))).rank

private theorem pull_factor {I J : Type} {A : Mat X Y} (h : HasFactorization A n)
    (p : I → X) (q : J → Y) : HasFactorization (fun i j => A (p i) (q j)) n := by
  induction h with
  | zero h => exact .zero (fun i j => h _ _)
  | add a b e _ ih => exact .add (fun i => a (p i)) (fun j => b (q j)) (fun i j => e _ _) ih

private theorem pull_rank {I J : Type} [Indices X] [Indices I] (A : Mat X Y)
    (p : I → X) (q : J → Y) : matRank (fun i j => A (p i) (q j)) ≤ matRank A :=
  (pivots _).lower (pull_factor (pivots A).factor p q)

theorem flattenRank_mul (u : Fin k → Bool) (T V : Ten k) :
    flattenRank u (mulTen T V) = flattenRank u T * flattenRank u V := by
  let p (z : Coord (times T.dim V.dim)) := (first z,second z)
  let q (a : Coord T.dim × Coord V.dim) := pair a.1 a.2
  have h (a) : p (q a) = a := by
    apply Prod.ext
    · funext i; exact fst_pack _ _
    · funext i; exact snd_pack _ _
  let K := kron (flatten u T) (flatten u V)
  have eq : flatten u (mulTen T V) = fun x y => K (p x) (p y) := by
    funext x y
    have a : first (splice u x y) = splice u (first x) (first y) := by
      funext i; simp [splice,first]; split <;> rfl
    have b : second (splice u x y) = splice u (second x) (second y) := by
      funext i; simp [splice,second]; split <;> rfl
    change T.entry (first (splice u x y)) * V.entry (second (splice u x y)) = _
    rw [a,b]; rfl
  unfold flattenRank
  rw [eq,← rank_kron]
  refine Nat.le_antisymm (pull_rank K p p) ?_
  simpa only [h] using pull_rank (fun x y => K (p x) (p y)) q q

theorem flattenRank_one (u : Fin k → Bool) : flattenRank u oneTen = 1 := by
  let a : Coord (oneTen (k := k)).dim := fun _ => (0 : Fin 1)
  exact (Pivots.step (i := a) (j := a) (A := flatten u oneTen) (by change (1 : Rat) ≠ 0; decide)
    (.zero (by intro x y; change (1 : Rat) - 1 / 1 * 1 = 0; rw [Rat.div_mul_cancel (by decide), Rat.sub_self]))).rank

theorem flattenRank_nat (hu : Proper u) (n : Nat) : flattenRank u (natTen n) = n := by
  induction n with
  | zero => exact (Pivots.zero (A := flatten u (natTen 0)) (fun _ _ => rfl)).rank
  | succ n ih => rw [natTen_succ,flattenRank_add hu,ih,flattenRank_one]

def isolate0 (i : Fin k) : Bool := decide (i.val = 0)

theorem proper0 (hk : 2 ≤ k) : Proper (@isolate0 k) :=
  ⟨⟨⟨0,by omega⟩,rfl⟩,⟨⟨1,hk⟩,rfl⟩⟩

theorem diagonal_le (hk : 2 ≤ k) (h : Restr (natTen (k := k) m) (natTen n)) : m ≤ n := by
  have b := flattenRank_mono isolate0 h
  rwa [flattenRank_nat (proper0 hk),flattenRank_nat (proper0 hk)] at b

private theorem sum_get (l : List X) (f : X → Rat) :
    (total elems fun i : Fin l.length => f (l.get i)) = total l f := by
  have e : (List.finRange l.length).map l.get = l := by
    simp [List.finRange]
    exact List.ofFn_getElem
  change ((List.finRange l.length).map (f ∘ l.get)).sum = _
  rw [← List.map_map,e]
  rfl

private theorem weighted [NeZero k] (c : Rat) (f : Fin k → Rat) :
    allProd (fun i => (if i.val = 0 then c else 1) * f i) = c * allProd f := by
  rw [prod_mul]
  cases k with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ k => rw [prod_succ]; simp only [Fin.val_zero,Fin.val_succ, Nat.succ_ne_zero,
      ite_true,ite_false,prod_one,Rat.mul_one]

/-- One diagonal letter per basis word. Put its coefficient on the first leg. -/
theorem basis_upper [NeZero k] (T : Ten k) : Restr T (natTen (volume T.dim)) := by
  rw [← volume_eq]
  let y := (words T.dim).get
  refine ⟨fun i a j => (if i.val = 0 then T.entry (y j) else 1) * delta a (y j i),
    fun x => ?_⟩
  rw [mass_nat]
  simp only [action,weighted,prod_delta]
  rw [sum_get (words T.dim) (fun z => T.entry z * delta x z)]
  exact (mass_delta T x).symm

theorem live_lower [NeZero k] (h : Live T.entry) : Restr oneTen T := by
  obtain ⟨x,hx⟩ := h
  refine ⟨fun i _ a => (if i.val = 0 then (T.entry x)⁻¹ else 1) * delta (x i) a,
    fun _ => ?_⟩
  change 1 = mass T (fun y => allProd (fun i =>
    (if i.val = 0 then (T.entry x)⁻¹ else 1) * delta (x i) (y i)))
  simp only [weighted,prod_delta,mass_left,mass_delta,Rat.inv_mul_cancel _ hx]

theorem dead_zero (h : ¬ Live T.entry) : Restr T zeroTen := by
  refine ⟨fun _ _ _ => 0,fun x => ?_⟩
  rw [mass_zero]
  exact Classical.byContradiction fun ne => h ⟨x,ne⟩

section Positive
variable [NeZero k]

theorem diagonal_mono (h : m ≤ n) : Restr (natTen (k := k) m) (natTen n) := by
  induction h with
  | refl => exact .refl _
  | @step n _ ih =>
    rw [natTen_succ]
    exact (add_zero _).2.trans (ih.add (zero_restr _))

theorem diagonal_iff (hk : 2 ≤ k) :
    Restr (natTen (k := k) m) (natTen n) ↔ m ≤ n :=
  ⟨diagonal_le hk,diagonal_mono⟩

theorem cls_ne_zero_iff : cls T ≠ 0 ↔ Live T.entry := by
  constructor
  · exact fun hx => Classical.byContradiction fun h =>
      hx (Quot.sound ⟨dead_zero h,zero_restr T⟩)
  · rintro ⟨x,hx⟩ h
    obtain ⟨A,a⟩ := (cls_eq_iff.mp (show cls T = cls zeroTen from h)).1
    exact hx ((a x).trans (mass_zero _))

theorem tensor_arch (x : TensorClass k) (hx : x ≠ 0) :
    ∃ r, tensorLe k 1 (natCast r * x) ∧ tensorLe k x (natCast r) := by
  obtain ⟨T⟩ := x
  have live := cls_ne_zero_iff.mp (show cls T ≠ 0 from hx)
  let r := volume T.dim
  refine ⟨r,?_,?_⟩
  · have h : tensorLe k 1 (natCast r) := by
      rw [← cast1,cast_cls,cast_cls]
      apply diagonal_mono
      obtain ⟨x,_⟩ := live
      rw [show r = (words T.dim).length from (volume_eq _).symm]
      exact List.length_pos_of_mem (complete x)
    have g : tensorLe k 1 (cls T) := live_lower live
    have b : tensorLe k (1*1) (natCast r * cls T) := by
      rw [cast_cls] at h ⊢
      exact Restr.mul (T := oneTen) (U := natTen r) (V := oneTen) (W := T) h g
    rw [one_mul] at b
    exact b
  · rw [cast_cls]
    exact basis_upper T

/-- Two distinct legs give a proper cut and hence faithful natural scalars. -/
theorem tensorPreorder (hk : 2 ≤ k) : StrassenPreorder (tensorLe k) where
  refl := by rintro ⟨T⟩; exact Restr.refl T
  trans := by
    rintro ⟨T⟩ ⟨U⟩ ⟨V⟩ h g
    exact Restr.trans (T := T) (U := U) (V := V) h g
  add := by
    rintro ⟨T⟩ ⟨U⟩ h ⟨V⟩
    exact Restr.add (T := T) (U := U) h (.refl V)
  mul := by
    rintro ⟨T⟩ ⟨U⟩ h ⟨V⟩
    exact Restr.mul (T := T) (U := U) h (.refl V)
  nat := by
    intro a b
    rw [cast_cls,cast_cls]
    exact diagonal_iff hk
  bot := by rintro ⟨T⟩; exact zero_restr T
  arch := tensor_arch

theorem tensor_strassen_duality (hk : 2 ≤ k) (T U : Ten k) :
    subexpLe (tensorLe k) (cls T) (cls U) ↔
      ∀ φ : SpectralPoint (tensorLe k), Below (φ.val (cls T)) (φ.val (cls U)) :=
  subexp_duality (tensorPreorder hk)

theorem tensor_strassen_separation (hk : 2 ≤ k)
    (h : ¬ subexpLe (tensorLe k) (cls T) (cls U)) :
    ∃ φ : SpectralPoint (tensorLe k), φ.order (cls U) (cls T) ∧ ¬ φ.order (cls T) (cls U) :=
  subexp_separation (tensorPreorder hk) h

theorem tensor_spectrum_nonempty (hk : 2 ≤ k) : Nonempty (SpectralPoint (tensorLe k)) :=
  exists_spectral_point (tensorPreorder hk)

theorem tensor_rank_subrank_sandwich (hk : 2 ≤ k) (φ : SpectralPoint (tensorLe k))
    (h : subexpLe (tensorLe k) (cls (natTen m)) (cls T))
    (g : subexpLe (tensorLe k) (cls T) (cls (natTen n))) :
    Below (integerCut m) (φ.val (cls T)) ∧ Below (φ.val (cls T)) (integerCut n) := by
  rw [← cast_cls] at h g
  exact asymptotic_sandwich (tensorPreorder hk) φ h g

theorem tensor_rank_bounds (hk : 2 ≤ k) (T : Ten k) :
    ∃ q r, IsSubrank (tensorLe k) (cls T) q ∧ IsRank (tensorLe k) (cls T) r ∧
      ∀ φ : SpectralPoint (tensorLe k),
        Below (integerCut q) (φ.val (cls T)) ∧ Below (φ.val (cls T)) (integerCut r) :=
  rank_bounds (tensorPreorder hk) _

end Positive

/-! Executable elimination. The predecessor rank bounds the remaining number
of pivots for every choice of a nonzero entry. -/

private theorem rows_factor [DecidableEq X] (A : Mat X Y) (l : List X)
    (h : ∀ x, x ∉ l → ∀ y, A x y = 0) : HasFactorization A l.length := by
  induction l generalizing A with
  | nil => exact .zero (fun x => h x (by simp))
  | cons i l ih =>
    let B x y := if x = i then 0 else A x y
    refine .add (delta · i) (A i) ?_ (ih B ?_)
    · intro x y
      by_cases e : x = i <;> simp [B,delta,e,Rat.zero_add,Rat.add_zero]
    · intro x hx y
      by_cases e : x = i
      · simp [B,e]
      · simpa [B,e] using h x (by simp [hx,e]) y

theorem rank_rows [Indices X] [DecidableEq X] (A : Mat X Y) :
    matRank A ≤ (elems (X := X)).length :=
  (pivots A).lower (rows_factor A elems fun x h => False.elim (h (Indices.complete x)))

def eliminate [Indices X] [Indices Y] : Nat → Mat X Y → Nat
  | 0, _ => 0
  | n+1, A =>
    match (elems (X := X × Y)).find? (fun p => decide (A p.1 p.2 ≠ 0)) with
    | none => 0
    | some p => eliminate n (schur A p.1 p.2) + 1

theorem eliminate_eq [Indices X] [Indices Y] (A : Mat X Y) (h : matRank A ≤ n) :
    eliminate n A = matRank A := by
  induction n generalizing A with
  | zero => rw [eliminate]; omega
  | succ n ih =>
    rw [eliminate]
    split
    next e =>
      symm
      apply rank_zero.mpr
      intro x y
      simpa using List.find?_eq_none.mp e (x,y) (Indices.complete _)
    next p e =>
      have nz : A p.1 p.2 ≠ 0 := by simpa using List.find?_some e
      have f := (Pivots.step nz (pivots _)).rank
      rw [f,ih _ (by omega)]

def evalRank (u : Fin k → Bool) (T : Ten k) :=
  eliminate (volume T.dim) (flatten u T)

theorem evalRank_eq (u : Fin k → Bool) (T : Ten k) : evalRank u T = flattenRank u T := by
  apply eliminate_eq
  rw [← volume_eq]
  exact rank_rows _

def classRank (u : Fin k → Bool) : TensorClass k → Nat :=
  Quot.lift (evalRank u) fun _ _ h => by
    rw [evalRank_eq,evalRank_eq,flattenRank_equiv u h]

theorem classRank_cls (u : Fin k → Bool) (T : Ten k) :
    classRank u (cls T) = flattenRank u T := evalRank_eq _ _

private theorem cr_add (hu : Proper u) (x y : TensorClass k) :
    classRank u (x+y) = classRank u x + classRank u y := by
  obtain ⟨T⟩ := x
  obtain ⟨U⟩ := y
  change evalRank u (addTen T U) = evalRank u T + evalRank u U
  simp only [evalRank_eq,flattenRank_add hu]

private theorem cr_mul (u : Fin k → Bool) (x y : TensorClass k) :
    classRank u (x*y) = classRank u x * classRank u y := by
  obtain ⟨T⟩ := x
  obtain ⟨U⟩ := y
  change evalRank u (mulTen T U) = evalRank u T * evalRank u U
  simp only [evalRank_eq,flattenRank_mul]

private theorem cr_mono (u : Fin k → Bool) {x y : TensorClass k} (h : tensorLe k x y) :
    classRank u x ≤ classRank u y := by
  obtain ⟨T⟩ := x
  obtain ⟨U⟩ := y
  change evalRank u T ≤ evalRank u U
  rw [evalRank_eq,evalRank_eq]
  exact flattenRank_mono u h

theorem Proper.two (hu : Proper u) : 2 ≤ k := by
  obtain ⟨⟨i,h⟩,⟨j,g⟩⟩ := hu
  have : i ≠ j := fun e => by subst j; simp [h] at g
  omega

section Spectrum
variable [NeZero k]

theorem classRank_nat (hu : Proper u) (n : Nat) :
    classRank u (natCast n) = n := by
  rw [cast_cls,classRank_cls,flattenRank_nat hu]

private def cmpRank (u : Fin k → Bool) (x y : TensorClass k) := classRank u x ≤ classRank u y

/-- Compare only flattening ranks to obtain cut arithmetic without choosing
a maximal extension of the restriction order. -/
private theorem cmp_preorder (hu : Proper u) : StrassenPreorder (cmpRank u) where
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  add h z := by unfold cmpRank; rw [cr_add hu,cr_add hu]; exact Nat.add_le_add_right h _
  mul h z := by unfold cmpRank; rw [cr_mul,cr_mul]; exact Nat.mul_le_mul_right _ h
  nat := by intros; unfold cmpRank; rw [classRank_nat hu,classRank_nat hu]
  bot x := cr_mono u ((tensorPreorder hu.two).bot x)
  arch x hx := by
    obtain ⟨r,a,b⟩ := tensor_arch x hx
    exact ⟨r,cr_mono u a,cr_mono u b⟩

omit [NeZero k] in
private theorem cmp_total (u : Fin k → Bool) : Total (cmpRank u) := fun _ _ => Nat.le_total _ _

/-- Direct integer-valued spectral point. Only its proofs use the abstract cut
arithmetic. Its value is computed by finite rational elimination. -/
def flattening_is_spectral_point (u : Fin k → Bool) (hu : Proper u) :
    SpectralPoint (tensorLe k) where
  val x := integerCut (classRank u x)
  rounded x := by
    rw [← cut_nat (cmp_preorder hu)]
    exact cut_rounded (cmp_preorder hu) _
  mono h := by
    intro q g
    have l := Rat.natCast_le_natCast.mpr (cr_mono u h)
    unfold integerCut at *
    grind
  nat n := by rw [classRank_nat hu]
  add x y := by
    have p := cmp_preorder hu
    rw [cr_add hu,← cut_nat p,castAdd,StrassenExistence.cut_add p (cmp_total u),
      cut_nat p,cut_nat p]
  mul x y := by
    have p := cmp_preorder hu
    rw [cr_mul,← cut_nat p,castMul,StrassenExistence.cut_mul p (cmp_total u),
      cut_nat p,cut_nat p]

theorem flattening_value (hu : Proper u) (T : Ten k) :
    (flattening_is_spectral_point u hu).val (cls T) = integerCut (flattenRank u T) :=
  congrArg integerCut (classRank_cls u T)

end Spectrum

/-! An ordinary first-leg matrix and explicit identity minors. -/

abbrev tailShape (d : Shape (k+1)) : Shape k := fun i => d i.succ

def flatten0 (T : Ten (k+1)) : Mat (Fin (T.dim 0)) (Coord (tailShape T.dim)) :=
  fun a b => T.entry (cons T.dim (a,b))

theorem flatten0_eq (T : Ten (k+1)) :
    flattenRank isolate0 T = matRank (flatten0 T) := by
  let p (x : Coord T.dim) := x 0
  let q (x : Coord T.dim) : Coord (tailShape T.dim) := fun i => x i.succ
  have eq : flatten isolate0 T = fun x y => flatten0 T (p x) (q y) := by
    funext x y
    unfold flatten flatten0
    congr 1; funext i
    cases i using Fin.cases with
    | zero => simp [splice,isolate0,cons,p]
    | succ j => simp [splice,isolate0,cons,q]
  unfold flattenRank
  rw [eq]
  refine Nat.le_antisymm (pull_rank _ _ _) ?_
  by_cases h : Nonempty (Coord T.dim)
  · obtain ⟨z⟩ := h
    let r (a : Fin (T.dim 0)) := cons T.dim (a,q z)
    let s (b : Coord (tailShape T.dim)) := cons T.dim (p z,b)
    have pr (a) : p (r a) = a := by simp [p,r,cons]
    have qs (b) : q (s b) = b := by funext i; simp [q,s,cons]
    simpa only [pr,qs] using pull_rank (fun x y => flatten0 T (p x) (q y)) r s
  · have hz : matRank (flatten0 T) = 0 :=
      rank_zero.mpr fun a b => False.elim (h ⟨cons T.dim (a,b)⟩)
    rw [hz]
    exact Nat.zero_le _

private theorem identity_pivots (n : Nat) : Pivots (delta (X := Fin n)) n := by
  let D (l : List (Fin n)) (x y : Fin n) := if x ∈ l then delta x y else 0
  have aux (l : List (Fin n)) (hl : l.Nodup) : Pivots (D l) l.length := by
    induction l with
    | nil => exact .zero (by simp [D])
    | cons i l ih =>
      obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
      have e : schur (D (i::l)) i i = D l := by
        funext x y
        by_cases h : x = i
        · subst x
          have div : (1 : Rat) / 1 = 1 := by
            simpa using Rat.div_mul_cancel (a := (1 : Rat)) (b := 1) (by decide)
          simp [schur,D,delta,hi,div,Rat.sub_self]
        · simp [schur,D,delta,h,Rat.div_def]
          grind
      refine .step (i := i) (j := i) (by simp [D,delta]) ?_
      rw [e]
      exact ih ht
  have e : D (List.finRange n) = delta := by funext x y; simp [D]
  simpa only [e,List.length_finRange] using aux _ (List.nodup_finRange n)

theorem identity_minor [Indices Y] (A : Mat (Fin n) Y) (c : Fin n → Y)
    (h : ∀ a b, A a (c b) = delta a b) : matRank A = n := by
  apply Nat.le_antisymm
  · exact Nat.le_trans (rank_rows A) (Nat.le_of_eq List.length_finRange)
  · have f := pull_factor (pivots A).factor id c
    simp only [id,h] at f
    exact (identity_pivots n).lower f

/-- A constant word is the unique diagonal letter on which it is supported. -/
theorem natTen_entry [NeZero k] (x : Fin k → Fin n) :
    (natTen n).entry x = delta x (fun _ => x 0) := by
  change (total elems fun j : Fin n => delta x (fun _ => j)) = _
  apply total_single Indices.nodup (Indices.complete (x 0))
  intro j _ hj
  have h : x ≠ fun _ => j := fun e => hj (congrFun e 0).symm
  simp [delta,h]

theorem diagonal_minor (hk : 1 ≤ k) (a b : Fin n) :
    flatten0 (natTen (k := k+1) n) a (fun _ => b) = delta a b := by
  unfold flatten0
  rw [natTen_entry]
  have e : cons (fun _ : Fin (k+1) => n) (a,fun _ => b) = (fun _ => a) ↔ a = b := by
    constructor
    · intro h
      simpa [cons] using (congrFun h (Fin.succ ⟨0,hk⟩)).symm
    · rintro rfl; funext i; cases i using Fin.cases <;> simp [cons]
  have aux (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
      (if P then (1 : Rat) else 0) = (if Q then 1 else 0) := by simp [h]
  unfold delta
  apply aux
  exact e

theorem diagonal_rank0 (hk : 1 ≤ k) (n : Nat) :
    matRank (flatten0 (natTen (k := k+1) n)) = n :=
  identity_minor _ (fun b _ => b) (diagonal_minor hk)

abbrev GHZ (d : Nat) : Ten 3 := natTen d

theorem GHZ_rank {v : Fin 3 → Bool} (hu : Proper v) (d : Nat) :
    flattenRank v (GHZ d) = d := flattenRank_nat hu d

def wTensor : Ten 3 :=
  ⟨fun _ => 2, fun x => if (x 0).val + (x 1).val + (x 2).val = 1 then 1 else 0⟩

theorem W_rank : flattenRank isolate0 wTensor = 2 := by
  rw [flatten0_eq]
  let c (b : Fin 2) (i : Fin 2) : Fin 2 := if i = 0 ∧ b = 0 then 1 else 0
  apply identity_minor _ c
  change ∀ a b : Fin 2, (if a.val + (c b 0).val + (c b 1).val = 1 then (1 : Rat) else 0)
    = delta a b
  decide

/-- The trace convention, with letters (i,j), (j,l), (l,i). -/
def M2 : Ten 3 :=
  ⟨fun _ => 2*2, fun x =>
    if snd (m := 2) (n := 2) (x 0) = fst (m := 2) (n := 2) (x 1) ∧
       snd (m := 2) (n := 2) (x 1) = fst (m := 2) (n := 2) (x 2) ∧
       snd (m := 2) (n := 2) (x 2) = fst (m := 2) (n := 2) (x 0)
    then 1 else 0⟩

private def colM (b : Fin (2*2)) (i : Fin 2) : Fin (2*2) :=
  if i = 0 then pack (snd b) (0 : Fin 2) else pack (0 : Fin 2) (fst b)

theorem M2_minor (a b : Fin (2*2)) : flatten0 M2 a (colM b) = delta a b := by
  change (if snd a = fst (pack (snd b) (0 : Fin 2)) ∧
      snd (pack (snd b) (0 : Fin 2)) = fst (pack (0 : Fin 2) (fst b)) ∧
      snd (pack (0 : Fin 2) (fst b)) = fst a then (1 : Rat) else 0) = _
  have e : snd a = snd b ∧ fst b = fst a ↔ a = b := by
    constructor
    · rintro ⟨h,g⟩
      calc
        a = pack (fst a) (snd a) := (pack_pair _).symm
        _ = pack (fst b) (snd b) := by rw [g,h]
        _ = b := pack_pair _
    · rintro rfl; simp
  simp [delta,e]

theorem M2_rank : flattenRank isolate0 M2 = 4 := by
  rw [flatten0_eq]
  exact identity_minor _ colM M2_minor

def firstPoint : SpectralPoint (tensorLe 3) :=
  flattening_is_spectral_point isolate0 (proper0 (by decide))

theorem M2_value : firstPoint.val (cls M2) = integerCut 4 := by
  rw [firstPoint,flattening_value,M2_rank]

theorem M2_lower : Below (integerCut 4) (firstPoint.val (cls M2)) := by
  rw [M2_value]
  exact fun _ h => h

theorem M2_not_subexp_three :
    ¬ subexpLe (tensorLe 3) (cls M2) (cls (natTen 3)) := by
  intro h
  have b := (tensor_strassen_duality (by decide) M2 _).mp h firstPoint
  rw [M2_value,← cast_cls,firstPoint.nat] at b
  exact Rat.lt_irrefl (b (q := ((4 : Nat) : Rat)) (Rat.natCast_lt_natCast.mpr (by decide)))

end ATG.Core.TensorSemiring
