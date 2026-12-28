import ATG.Core.TensorSemiring
import ATG.Arithmetic.FrobeniusInvariance

/-! Chapter XXXVII. Column routing with replication on the two diagonal legs. -/
namespace ATG.Arithmetic.PencilModuliCollapse
open ATG.Core.TensorSemiring ATG.Core.StrassenExistence
set_option maxHeartbeats 1600000

abbrev Dim := Shape 3
abbrev shape (a b : Nat) : Dim := fun i => if i.val = 0 then a else b

variable {d e : Dim}

def triple (a : Fin (d 0)) (b : Fin (d 1)) (c : Fin (d 2)) : Coord d :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

def maps3 (A : Fin (d 0) → Fin (e 0) → Rat) (B : Fin (d 1) → Fin (e 1) → Rat)
    (C : Fin (d 2) → Fin (e 2) → Rat) : Maps d e :=
  Fin.cases A (Fin.cases B (Fin.cases C (fun i => i.elim0)))

private theorem prod3 (f : Fin 3 → Rat) : allProd f = f 0 * (f 1 * f 2) := by
  change f 0 * (f 1 * (f 2 * 1)) = _
  rw [Rat.mul_one]

private theorem swap {X Y : Type} (s : List X) (t : List Y) (f : X → Y → Rat) :
    (total s fun x => total t (f x)) = total t (fun y => total s fun x => f x y) := by
  induction s with
  | nil => exact (total_zero (by intros; rfl)).symm
  | cons a l ih => simp only [total_cons, ih, total_add]

private theorem right {X : Type} (s : List X) (f : X → Rat) (a : Rat) :
    total s f * a = total s (fun i => f i * a) := by
  rw [Rat.mul_comm, ← total_scale]
  congr 1; funext; apply Rat.mul_comm

private theorem pin (U : Ten 3) (a : Fin (U.dim 0)) (b : Fin (U.dim 1))
    (C : Fin (U.dim 2) → Rat) :
    (total elems fun y => U.entry y * (delta (y 0) a * (delta (y 1) b * C (y 2)))) =
    total elems (fun c => U.entry (triple a b c) * C c) := by
  have h (y : Coord U.dim) :
      delta (y 0) a * (delta (y 1) b * C (y 2)) =
      total elems (fun c => delta y (triple a b c) * C c) := by
    rw [total_single Indices.nodup (Indices.complete (y 2)) (by
      intro z _ hn
      have he : y ≠ triple a b z := fun g => hn (congrFun g 2).symm
      simp [delta,he])]
    have he : y = triple a b (y 2) ↔ y 0 = a ∧ y 1 = b := by
      constructor
      · intro g; exact ⟨congrFun g 0,congrFun g 1⟩
      · rintro ⟨g,k⟩
        funext i
        cases i using Fin.cases with
        | zero => exact g
        | succ i =>
          cases i using Fin.cases with
          | zero => exact k
          | succ i => have : i = 0 := Subsingleton.elim _ _; subst i; rfl
    by_cases g : y 0 = a <;> by_cases k : y 1 = b <;> simp [delta,he,g,k]
  simp only [h, ← total_scale]
  rw [swap]
  congr 1
  funext c
  rw [total_single Indices.nodup (Indices.complete (triple a b c))
    (by intro y _ hn; simp [delta,hn])]
  simp [delta]

abbrev Row (n : Nat) := List (Fin n × Rat)
def linear {n : Nat} (r : Row n) (i : Fin n) := total r fun z => delta i z.1 * z.2

theorem routed (T U : Ten 3) (A : Fin (T.dim 0) → Row (U.dim 0))
    (B : Fin (T.dim 1) → Row (U.dim 1)) (C : Fin (T.dim 2) → Fin (U.dim 2) → Rat)
    (h : ∀ x, T.entry x = total (B (x 1)) fun j => total (A (x 0)) fun i =>
      total elems fun c => U.entry (triple i.1 j.1 c) * C (x 2) c * i.2 * j.2) :
    Restr T U := by
  refine ⟨maps3 (fun i => linear (A i)) (fun j => linear (B j)) C,fun x => ?_⟩
  rw [h]
  simp only [mass,action,prod3]
  change _ = total elems fun y => U.entry y * (linear (A (x 0)) (y 0) *
    (linear (B (x 1)) (y 1) * C (x 2) (y 2)))
  simp only [linear,right,← total_scale]
  rw [swap elems]
  simp only [swap elems (A (x 0))]
  congr 1; funext j; congr 1; funext i
  rw [← right, ← right, ← pin]
  simp only [right]
  congr 1; funext y
  grind


private theorem totalCongr {X : Type} {l : List X} {f g : X → Rat}
    (h : ∀ x ∈ l, f x = g x) : total l f = total l g :=
  congrArg List.sum (List.map_inj_left.mpr h)

/-- A slot on the second leg has a unique destination on the last leg.
The first leg may use arbitrary linear combinations. -/
theorem columns (T U : Ten 3) (t : Fin (T.dim 1) → Fin (T.dim 2))
    (u : Fin (U.dim 1) → Fin (U.dim 2))
    (v : Fin (T.dim 0) → Fin (T.dim 1) → Rat)
    (w : Fin (U.dim 0) → Fin (U.dim 1) → Rat)
    (ht : ∀ x, T.entry x = v (x 0) (x 1) * delta (x 2) (t (x 1)))
    (hu : ∀ i j c, U.entry (triple i j c) = w i j * delta c (u j))
    (A : Fin (T.dim 0) → Row (U.dim 0)) (B : Fin (T.dim 1) → Row (U.dim 1))
    (owner : Fin (U.dim 2) → Fin (T.dim 2))
    (ho : ∀ b, ∀ z ∈ B b, owner (u z.1) = t b)
    (hv : ∀ a b, v a b = total (B b) fun j => total (A a) fun i =>
      w i.1 j.1 * i.2 * j.2) : Restr T U := by
  apply routed T U A B (fun c j => delta c (owner j))
  intro x
  rw [ht,hv,right]
  apply totalCongr
  intro j hj
  change total _ _ * _ = total _ _
  rw [right]
  congr 1; funext i
  rw [total_single Indices.nodup (Indices.complete (u j.1))
    (by intro y _ hn; simp [hu,delta,hn]),hu,ho _ j hj]
  simp only [delta,ite_true,Rat.mul_one]
  grind

def vec (l : Rat) (a : Fin 2) (j : Fin 4) : Rat :=
  if a = 0 then (if j = 1 then 0 else 1)
  else if j = 0 then 0 else if j = 3 then l else 1

abbrev diag {m n : Nat} (v : Fin m → Fin n → Rat) : Ten 3 :=
  ⟨shape m n,fun x => v (x 0) (x 1) * delta (x 2) (x 1)⟩

abbrev T (l : Rat) := diag (vec l)
abbrev P3 := diag (fun a (j : Fin 3) => vec 0 a j.castSucc)
abbrev wire (n : Nat) := diag (fun (_ : Fin 1) (_ : Fin n) => 1)

def unitRow {n : Nat} (i : Fin n) : Row n := [(i,1)]

theorem shared (m : Rat) : Restr P3 (T m) := by
  apply columns P3 (T m) id id (fun a j => vec 0 a j.castSucc) (vec m)
    (fun _ => rfl) (fun _ _ _ => rfl) unitRow (fun j => unitRow j.castSucc)
    (fun j => if h : j.val < 3 then ⟨j.val,h⟩ else 0)
  · simp [unitRow]; decide
  · intro a b
    have h : (b : Fin 3).castSucc ≠ (3 : Fin 4) := (by decide : ∀ j : Fin 3, j.castSucc ≠ 3) b
    simp [unitRow,total,vec,h,Rat.add_zero]

private theorem ghz_entry {n : Nat} (x : Coord (GHZ n).dim) :
    (GHZ n).entry x = delta (x 0) (x 1) * delta (x 2) (x 1) := by
  rw [natTen_entry]
  have e : (x = fun _ => x 0) ↔ x 0 = x 1 ∧ x 2 = x 1 := by
    constructor
    · intro h
      exact ⟨(congrFun h 1).symm,(congrFun h 2).trans (congrFun h 1).symm⟩
    · rintro ⟨h,k⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => exact h.symm
        | succ i => have : i = 0 := Subsingleton.elim _ _; subst i; exact k.trans h.symm
  unfold delta
  simp only [e]
  clear e
  split <;> split <;> split <;> grind

theorem binary : Restr (GHZ 2) P3 := by
  apply columns (GHZ 2) P3 id id delta (fun a j => vec 0 a j.castSucc)
    ghz_entry (fun _ _ _ => rfl) unitRow (fun j => unitRow j.castSucc)
    (fun j => if j.val = 0 then 0 else 1)
  · simp [unitRow]
  · simp [unitRow,total,Rat.add_zero]; decide

theorem rankUpper (l : Rat) : Restr (T l) (GHZ 4) := by
  apply columns (T l) (GHZ 4) id id (vec l) delta (fun _ => rfl)
    (fun i j c => ghz_entry (triple i j c))
    (fun a => [(0,vec l a 0),(1,vec l a 1),(2,vec l a 2),(3,vec l a 3)]) unitRow id
  · simp [unitRow]
  · intro a b
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) b with rfl|rfl|rfl|rfl <;>
      simp [unitRow,total,delta,Rat.add_zero,Rat.zero_add]

private theorem injected (U : Ten 3) (p : Relabel U.dim e)
    (inj : ∀ x y, move p x = move p y → x = y) (x : Coord U.dim) :
    (push U p).entry (move p x) = U.entry x := by
  change (total elems fun y => U.entry y * delta (move p x) (move p y)) = _
  rw [total_single Indices.nodup (Indices.complete x) (by
    intro y _ hn
    have ne : move p x ≠ move p y := fun h => hn (inj _ _ h).symm
    simp [delta,ne])]
  simp [delta]

private theorem missed (U : Ten 3) (p : Relabel U.dim e) (x : Coord e)
    (h : ∀ y, x ≠ move p y) : (push U p).entry x = 0 :=
  total_zero (fun y _ => by simp [delta,h y])

private theorem sumEq {a b c d : Rat} (h : a = b) (g : c = d) : a+c = b+d := by rw [h,g]

private theorem leftEntry (U V : Ten 3) (x : Coord U.dim) :
    (addTen U V).entry (move (injL _ V.dim) x) = U.entry x := by
  have f : ∀ a b : Coord U.dim, move (injL _ V.dim) a = move (injL _ V.dim) b → a = b :=
    fun _ _ h => funext fun i => Fin.ext (congrArg (@Fin.val (U.dim i + V.dim i)) (congrFun h i))
  have g (y : Coord V.dim) : move (injL _ V.dim) x ≠ move (injR U.dim _) y := by
    intro h
    have e : (x 0).val = U.dim 0 + (y 0).val := congrArg Fin.val (congrFun h 0)
    omega
  exact (sumEq (injected U _ f x) (missed V _ _ g)).trans (Rat.add_zero _)

private theorem rightEntry (U V : Ten 3) (x : Coord V.dim) :
    (addTen U V).entry (move (injR U.dim _) x) = V.entry x := by
  have f : ∀ a b : Coord V.dim, move (injR U.dim _) a = move (injR U.dim _) b → a = b :=
    fun _ _ h => funext fun i => Fin.ext (Nat.add_left_cancel
      (show U.dim i + _ = U.dim i + _ from congrArg Fin.val (congrFun h i)))
  have g (y : Coord U.dim) : move (injR U.dim _) x ≠ move (injL _ V.dim) y := by
    intro h
    have e : U.dim 0 + (x 0).val = (y 0).val := congrArg Fin.val (congrFun h 0)
    omega
  exact (sumEq (missed U _ _ g) (injected V _ f x)).trans (Rat.zero_add _)

abbrev splitSource : Ten 3 := addTen P3 oneTen

private theorem splitEntry (a : Fin 3) (b c : Fin 4) :
    splitSource.entry (triple a b c) =
      (if a = 2 then delta b 3 else if b = 3 then 0 else vec 0 ⟨a.val % 2,by omega⟩ b)
        * delta c b := by
  have mixed (h : ¬ (a.val < 2 ∧ b.val < 3 ∧ c.val < 3)) (g : ¬ (a = 2 ∧ b = 3 ∧ c = 3)) :
      splitSource.entry (triple a b c) = 0 := by
    have l : ∀ y : Coord P3.dim, triple (d := splitSource.dim) a b c ≠ move (injL _ oneTen.dim) y := by
      intro y e
      apply h
      exact ⟨(congrArg Fin.val (congrFun e 0)).symm ▸ (y 0).isLt,
        (congrArg Fin.val (congrFun e 1)).symm ▸ (y 1).isLt,
        (congrArg Fin.val (congrFun e 2)).symm ▸ (y 2).isLt⟩
    have r : ∀ y : Coord (oneTen (k := 3)).dim,
        triple (d := splitSource.dim) a b c ≠ move (injR P3.dim _) y := by
      intro y e
      have z : y = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
      subst y
      exact g ⟨congrFun e 0,congrFun e 1,congrFun e 2⟩
    exact (sumEq (missed P3 _ _ l) (missed oneTen _ _ r)).trans (Rat.add_zero _)
  by_cases h : a.val < 2 ∧ b.val < 3 ∧ c.val < 3
  · let y : Coord P3.dim := triple ⟨_,h.1⟩ ⟨_,h.2.1⟩ ⟨_,h.2.2⟩
    have eq : triple (d := splitSource.dim) a b c = move (injL P3.dim oneTen.dim) y := by
      funext i
      revert i
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
      exact ⟨rfl,rfl,rfl⟩
    rw [eq,leftEntry,ite_eq_right (show a ≠ 2 by omega),ite_eq_right (show b ≠ 3 by omega)]
    change vec 0 ⟨a.val,h.1⟩ b * delta (⟨c.val,h.2.2⟩ : Fin 3) ⟨b.val,h.2.1⟩ = _
    have ha : (⟨a.val % 2,by omega⟩ : Fin 2) = ⟨a.val,h.1⟩ := Fin.ext (Nat.mod_eq_of_lt h.1)
    rw [ha]; simp [delta,Fin.ext_iff]
  by_cases g : a = 2 ∧ b = 3 ∧ c = 3
  · obtain ⟨rfl,rfl,rfl⟩ := g
    have eq : triple (d := splitSource.dim) 2 3 3 = move (injR P3.dim oneTen.dim) (fun _ => 0) := by
      funext i
      revert i
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
      exact ⟨rfl,rfl,rfl⟩
    rw [eq,rightEntry]
    simp [delta]
  rw [mixed h g]
  unfold delta
  split <;> split <;> split <;> first | omega | simp | split <;> first | omega | simp


theorem splitUpper (l : Rat) : Restr (T l) (addTen P3 oneTen) := by
  apply columns (T l) splitSource id id (vec l)
    (fun a b => if a = 2 then delta b 3 else if b = 3 then 0 else vec 0 ⟨a.val % 2,by omega⟩ b)
    (fun _ => rfl) splitEntry
    (fun a => [(a.castSucc,1),(2,vec l a 3)]) unitRow id
  · simp [unitRow]
  · intro a b
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) a with rfl|rfl <;>
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) b with rfl|rfl|rfl|rfl <;>
      simp [unitRow,total,vec,delta,Rat.zero_add,Rat.add_zero] <;> rfl

theorem additive (l m : Rat) : Restr (T l) (addTen (T m) oneTen) :=
  (splitUpper l).trans ((shared m).add (.refl _))

private theorem dp {m n : Nat} (b c : Fin (m*n)) :
    delta (fst c) (fst b) * delta (snd c) (snd b) = delta c b := by
  have e : c = b ↔ fst c = fst b ∧ snd c = snd b := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨h,k⟩
      exact (pack_pair c).symm.trans (by rw [h,k,pack_pair])
  unfold delta; simp only [e]; clear e
  split <;> split <;> split <;> grind

private theorem diagProd {a b c d : Nat} (v : Fin a → Fin b → Rat) (w : Fin c → Fin d → Rat)
    (x : Coord (mulTen (diag v) (diag w)).dim) :
    (mulTen (diag v) (diag w)).entry x =
    (v (fst (x 0)) (fst (x 1)) * w (snd (x 0)) (snd (x 1))) * delta (x 2) (x 1) := by
  rw [← dp (m := b) (n := d)]
  simp only [diag,first,second]
  grind

def next (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 2 else 0
def coeff (l m : Rat) (i : Fin 4) : Rat :=
  if i = 0 then 1 else if i = 1 then (l-1)/(m-1) else l/m
def rest (l m : Rat) (i : Fin 4) : Rat :=
  if i = 0 then l-m else 1-coeff l m i

private theorem expand (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) (a : Fin 2) (i : Fin 4) :
    vec l a 3 = vec m a 3 * coeff l m i + vec m a (next i) * rest l m i := by
  have u : l/m*m = l := Rat.div_mul_cancel hm
  have v : (l-1)/(m-1)*(m-1) = l-1 := Rat.div_mul_cancel (by grind)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) a with rfl|rfl <;>
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl|rfl|rfl|rfl <;>
    simp [vec,next,rest,coeff] <;> grind

abbrev sq (l : Rat) := mulTen (T l) (T l)
abbrev PairIx := Fin (4*4)
abbrev Slot := Fin (2*(4*4))
def doubleRow (l m : Rat) (b : PairIx) : Row (2*(4*4)) :=
  let i := fst b
  let j := snd b
  let slot := fun x y : Fin 4 => pack (0 : Fin 2) (pack x y)
  let spare := fun x y : Fin 4 => pack (1 : Fin 2) (pack x y)
  let f := coeff l m
  let g := rest l m
  if i = 3 then
    if j = 3 then
      [(slot 3 3,f 3*f 3),(spare 3 0,f 3*g 3),(spare 0 3,g 3*f 3),(spare 0 0,g 3*g 3)]
    else [(slot 3 j,f j),(spare (next j) j,g j)]
  else if j = 3 then [(slot i 3,f i),(spare i (next i),g i)]
  else [(slot i j,1)]

def dest (z : Slot) : PairIx :=
  let i := fst (snd z)
  let j := snd (snd z)
  if fst z = 0 then snd z
  else if i = 3 ∨ j = 3 ∨ i = j then pack 3 3
  else if i = next j then pack 3 j else pack i 3

private theorem disjoint (l m : Rat) (b : PairIx) :
    ∀ z ∈ doubleRow l m b, dest z.1 = b := by
  have law : ∀ i j : Fin 4,
      (j ≠ 3 → dest (pack 1 (pack (next j) j)) = pack 3 j) ∧
      (i ≠ 3 → dest (pack 1 (pack i (next i))) = pack i 3) := by decide
  have base (i j : Fin 4) : dest (pack 0 (pack i j)) = pack i j := by simp [dest]
  have corner : dest (pack 1 (pack 3 0)) = pack 3 3 ∧ dest (pack 1 (pack 0 3)) = pack 3 3 ∧
      dest (pack 1 (pack 0 0)) = pack 3 3 := by decide
  obtain ⟨i,j,rfl⟩ : ∃ i j : Fin 4, b = pack i j := ⟨_,_,(pack_pair b).symm⟩
  by_cases h : i = 3 <;> by_cases k : j = 3 <;>
    simp [doubleRow,h,k,base,corner]

  · exact (law i j).1 k
  · exact (law i j).2 h

def pairVec (m : Rat) (a : Fin (2*2)) (b : PairIx) :=
  vec m (fst a) (fst b) * vec m (snd a) (snd b)

private theorem rebuild (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) (a : Fin (2*2)) (b : PairIx) :
    pairVec l a b = total (doubleRow l m b) (fun j => pairVec m a (snd j.1) * j.2) := by
  obtain ⟨i,j,rfl⟩ : ∃ i j : Fin 4, b = pack i j := ⟨_,_,(pack_pair b).symm⟩
  have eq (x : Fin 2) (y : Fin 4) (h : y ≠ 3) : vec l x y = vec m x y := by simp [vec,h]
  simp only [doubleRow,pairVec,fst_pack,snd_pack]
  by_cases h : i = 3
  · subst i
    by_cases k : j = 3
    · subst j
      simp only [ite_true,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        fst_pack,snd_pack,Rat.add_zero]
      rw [expand l m hm he (fst a) 3,expand l m hm he (snd a) 3]
      have n : next 3 = 0 := rfl
      rw [n]
      grind
    · simp [k,total,Rat.add_zero]
      rw [expand l m hm he (fst a) j,eq _ _ k]
      grind
  · by_cases k : j = 3
    · subst j
      simp [h,total,Rat.add_zero]
      rw [expand l m hm he (snd a) i,eq _ _ h]
      grind
    · simp [h,k,total,Rat.add_zero,eq]

theorem squareWire (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) :
    Restr (sq l) (mulTen (wire 2) (sq m)) := by
  apply columns (sq l) (mulTen (wire 2) (sq m)) id id (pairVec l)
    (fun a b => pairVec m (snd a) (snd b))
    (diagProd (vec l) (vec l)) _ (fun a => unitRow (pack 0 a)) (doubleRow l m) dest
    (disjoint l m)
  rotate_left
  · intro i j c
    change (1 * delta (fst c) (fst j)) * (sq m).entry (triple (snd i) (snd j) (snd c)) =
      pairVec m (snd i) (snd j) * delta c j
    rw [diagProd,← dp (m := 2) (n := 4*4)]
    change (1 * delta (fst c) (fst j)) * (pairVec m (snd i) (snd j) * delta (snd c) (snd j)) = _
    grind
  · intro a b
    simp only [unitRow,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      snd_pack,Rat.mul_one,Rat.add_zero]
    exact rebuild l m hm he a b


theorem singleWire (l m : Rat) : Restr (T l) (mulTen (wire 2) (T m)) := by
  let B : Fin 4 → Row (2*4) := fun j => if j = 3 then [(pack 1 0,1),(pack 1 1,l)]
    else unitRow (pack 0 j)
  apply columns (T l) (mulTen (wire 2) (T m)) id id (vec l)
    (fun a j => 1 * vec m (snd a) (snd j)) (fun _ => rfl)
    (fun i j c => diagProd _ _ (triple i j c)) (fun a => unitRow (pack 0 a)) B
    (fun j => if fst j = 0 then snd j else 3)
  · intro j
    by_cases h : j = 3 <;> simp [B,unitRow,h]
  · intro a j
    by_cases h : j = 3
    · subst j
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) a with rfl|rfl <;>
        simp [B,unitRow,total,Rat.add_zero,Rat.zero_add,vec]
    · simp [B,h,unitRow,total,Rat.add_zero,vec]

theorem supply (m : Rat) : Restr (mulTen (wire 2) (wire 2)) (T m) := by
  obtain ⟨s,hs⟩ : ∃ s : Rat, ∀ j : Fin 4, vec m 0 j + vec m 1 j * s ≠ 0 := by
    by_cases h : m = -1
    · refine ⟨2,fun j => ?_⟩
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl|rfl|rfl|rfl <;>
        simp [vec,h] <;> grind
    · refine ⟨1,fun j => ?_⟩
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl|rfl|rfl|rfl <;>
        simp [vec] <;> grind
  apply columns (mulTen (wire 2) (wire 2)) (T m) id id (fun _ _ => 1 * 1) (vec m)
    (diagProd _ _) (fun _ _ _ => rfl) (fun _ => [(0,1),(1,s)])
    (fun j => [(j,(vec m 0 j + vec m 1 j * s)⁻¹)]) id
  · simp
  · intro a j
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Rat.add_zero,Rat.mul_one,← Rat.add_mul]
    exact (Rat.mul_inv_cancel _ (hs j)).symm

private theorem shuffle {S : Type} [StrassenSemiring S] (w x : S) :
    w*x*(w*x) = w*w*(x*x) := by
  rw [StrassenSemiring.mul_assoc,← StrassenSemiring.mul_assoc x,
    StrassenSemiring.mul_comm x w, StrassenSemiring.mul_assoc w x,StrassenSemiring.mul_assoc]

theorem fourFromFive (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) :
    Restr (mulTen (sq l) (sq l)) (mulTen (T m) (mulTen (sq m) (sq m))) := by
  have h := squareWire l m hm he
  apply (h.mul h).trans
  apply Restr.trans _ ((supply m).mul (.refl _))
  apply (cls_eq_iff.mp (shuffle (cls (wire 2)) (cls (sq m)))).1

theorem threeFromFour (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) :
    Restr (mulTen (sq l) (T l)) (mulTen (T m) (mulTen (sq m) (T m))) := by
  apply ((squareWire l m hm he).mul (singleWire l m)).trans
  apply Restr.trans _ ((supply m).mul (.refl _))
  apply (cls_eq_iff.mp _).1
  change cls (wire 2)*cls (sq m)*(cls (wire 2)*cls (T m)) =
    cls (wire 2)*cls (wire 2)*(cls (sq m)*cls (T m))
  rw [StrassenSemiring.mul_assoc,← StrassenSemiring.mul_assoc (cls (sq m)),
    StrassenSemiring.mul_comm (cls (sq m)) (cls (wire 2)),
    StrassenSemiring.mul_assoc (cls (wire 2)) (cls (sq m)),StrassenSemiring.mul_assoc]


private theorem wire_diagonal : Restr (wire 2) (GHZ 2) := by
  apply columns (wire 2) (GHZ 2) id id (fun _ _ => 1) delta (fun _ => rfl)
    (fun i j c => ghz_entry (triple i j c)) (fun _ => [(0,1),(1,1)]) unitRow id
  · simp [unitRow]
  · intro _ j
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl|rfl <;>
      simp [unitRow,total,delta,Rat.add_zero,Rat.zero_add]

theorem wire_source (m : Rat) : Restr (wire 2) (T m) :=
  wire_diagonal.trans (binary.trans (shared m))

theorem oneFromTwo (l m : Rat) : Restr (T l) (sq m) :=
  (singleWire l m).trans ((wire_source m).mul (.refl _))

theorem twoFromThree (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) :
    Restr (sq l) (mulTen (T m) (sq m)) :=
  (squareWire l m hm he).trans ((wire_source m).mul (.refl _))

abbrev Point := SpectralPoint (tensorLe 3)
abbrev price (φ : Point) (X : Ten 3) := φ.val (cls X)

theorem price_add (φ : Point) (l m : Rat) :
    Below (price φ (T l)) (sumCut (price φ P3) (integerCut 1)) ∧
    Below (price φ P3) (price φ (T m)) ∧ Below (integerCut 2) (price φ P3) := by
  have a : Below (price φ (T l)) (φ.val (cls P3 + 1)) :=
    φ.mono (tensorLe_cls.mpr (splitUpper l))
  have b : Below (φ.val (cls (GHZ 2))) (price φ P3) := φ.mono (tensorLe_cls.mpr binary)
  have one : φ.val 1 = integerCut 1 := by rw [← cast1,φ.nat]
  rw [φ.add,one] at a
  rw [← cast_cls,φ.nat] at b
  exact ⟨a,φ.mono (tensorLe_cls.mpr (shared m)),b⟩

theorem price_square (φ : Point) (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) :
    Below (prodCut (price φ (T l)) (price φ (T l)))
      (prodCut (price φ (wire 2)) (prodCut (price φ (T m)) (price φ (T m)))) := by
  have h : Below (φ.val (cls (T l)*cls (T l)))
      (φ.val (cls (wire 2)*(cls (T m)*cls (T m)))) :=
    φ.mono (tensorLe_cls.mpr (squareWire l m hm he))
  simp only [φ.mul] at h
  exact h

theorem price_four (φ : Point) (l m : Rat) (hm : m ≠ 0) (he : m ≠ 1) :
    Below (φ.val (power (cls (T l)) 4)) (φ.val (power (cls (T m)) 5)) := by
  have h : tensorLe 3 (cls (T l)*cls (T l)*(cls (T l)*cls (T l)))
      (cls (T m)*(cls (T m)*cls (T m)*(cls (T m)*cls (T m)))) :=
    tensorLe_cls.mpr (fourFromFive l m hm he)
  apply φ.mono
  simp only [power,one_mul,StrassenSemiring.mul_assoc]
  simpa only [StrassenSemiring.mul_assoc] using h

/-- At either extremal wire value the parameter disappears, even before taking a twist. -/
theorem wire_endpoints (φ : Point) (l m : Rat)
    (h : price φ (wire 2) = integerCut 1 ∨ price φ (wire 2) = integerCut 2) :
    price φ (T l) = price φ (T m) := by
  have bound (x y : Rat) : Below (price φ (T x)) (price φ (T y)) := by
    rcases h with h|h
    · have u : Below (price φ (T x)) (φ.val (cls (wire 2)*cls (T y))) :=
        φ.mono (tensorLe_cls.mpr (singleWire x y))
      have eq : φ.val (cls (wire 2)) = φ.val 1 := by rw [← cast1,φ.nat]; exact h
      rw [φ.mul,eq,← φ.mul,one_mul] at u
      exact u
    · have a : Below (price φ (T x)) (φ.val (cls (GHZ 4))) :=
        φ.mono (tensorLe_cls.mpr (rankUpper x))
      have b : Below (φ.val (cls (wire 2)*cls (wire 2))) (price φ (T y)) :=
        φ.mono (tensorLe_cls.mpr (supply y))
      have he : φ.val (cls (wire 2)) = φ.val (natCast 2) := by rw [φ.nat]; exact h
      rw [φ.mul,he,← φ.mul,← castMul,cast_cls] at b
      exact fun _ g => a (b g)
  exact FrobeniusInvariance.cut_eq (bound l m) (bound m l)

/-- Transport an exact price identity to a twist acting on this pair of classes. -/
theorem twist_at_endpoints (φ : Point) (g : FrobeniusInvariance.Map (tensorLe 3))
    (l m : Rat) (hg : g.f (cls (T l)) = cls (T m))
    (h : price φ (wire 2) = integerCut 1 ∨ price φ (wire 2) = integerCut 2) :
    (FrobeniusInvariance.pullSpectral g φ).val (cls (T l)) = price φ (T l) := by
  change φ.val (g.f (cls (T l))) = _
  rw [hg]
  exact wire_endpoints φ m l h


/-- Each list records which source columns contribute to one diagonal output.
A colour is local to the source column. -/
structure Routing (n s : Nat) where
  rows : Fin n → Row n
  color : Fin n → Fin n → Fin s
  separate : ∀ b b' j a a', (j,a) ∈ rows b → (j,a') ∈ rows b' →
    color b j = color b' j → b = b'

variable {n s d₀ : Nat}

def folded (v : Fin d₀ → Fin n → Rat) (r : Routing n s) : Fin d₀ → Fin n → Rat :=
  fun a b => total (r.rows b) (fun j => v a j.1 * j.2)

/-- The wire bound for an arbitrary coefficient table, including Hasse jets.
Nothing requires the coordinate replacement sets for two outputs to agree. -/
theorem jetWire [NeZero n] (v : Fin d₀ → Fin n → Rat) (r : Routing n s) :
    Restr (diag (folded v r)) (mulTen (wire s) (diag v)) := by
  classical
  let uses := fun (z : Fin (s*n)) (b : Fin n) =>
    ∃ a, (snd z,a) ∈ r.rows b ∧ r.color b (snd z) = fst z
  let dest' := fun z => if h : ∃ b, uses z b then Classical.choose h else (0 : Fin n)
  let row := fun b => (r.rows b).map (fun j => (pack (r.color b j.1) j.1,j.2))
  apply columns (diag (folded v r)) (mulTen (wire s) (diag v)) id id (folded v r)
    (fun a j => 1 * v (snd a) (snd j)) (fun _ => rfl)
    (fun i j c => diagProd _ _ (triple i j c)) (fun a => unitRow (pack (0 : Fin 1) a)) row dest'
  · intro b z hz
    obtain ⟨⟨j,a⟩,ha,rfl⟩ := List.mem_map.mp hz
    have h : ∃ b', uses (pack (r.color b j) j) b' := ⟨b,a,by simp [ha],by simp⟩
    change dest' (pack (r.color b j) j) = b
    unfold dest'
    rw [dite_eq_left h]
    obtain ⟨c,hc,k⟩ := Classical.choose_spec h
    simp only [fst_pack,snd_pack] at hc k
    exact r.separate _ _ _ c a hc ha k
  · intro a b
    simp [row,folded,unitRow,total,Function.comp_def,Rat.add_zero]
    rfl

theorem jet_price [NeZero n] (φ : Point) (v : Fin d₀ → Fin n → Rat) (r : Routing n s) :
    Below (price φ (diag (folded v r))) (prodCut (price φ (wire s)) (price φ (diag v))) := by
  have h : Below (price φ (diag (folded v r))) (φ.val (cls (wire s)*cls (diag v))) :=
    φ.mono (tensorLe_cls.mpr (jetWire v r))
  rw [φ.mul] at h
  exact h

/- Integer parts of the two cases of the optimized real inequality. -/
set_option exponentiation.threshold 150000 in
theorem exponent_arithmetic :
    3^297 * (73^73 * 10^10)^12 < (83^83)^12 ∧
    1102935^21521 < 1000000^20000 * 4000000^1521 := by
  constructor <;> decide +kernel

set_option exponentiation.threshold 150000 in
theorem threshold_arithmetic :
    (4^297 * 60^60 * 73^73 * 82^164)^463 * (83^83)^407 * 1000000^137511 <
      (297^297)^463 * (73^73 * 10^10)^407 * 1102935^137511 ∧
    (4000000 - 1102935)^463 < 1102935^463 * 3^407 := by
  constructor <;> decide +kernel

/-- Two independent tag slots per word suffice for arbitrary lists of
length two as soon as the second-index map is injective. -/
theorem twoNeighbours (v w : Fin 2 → Fin n → Rat) (p : Fin n → Fin n)
    (inj : ∀ i j, p i = p j → i = j) (a b : Fin n → Rat)
    (h : ∀ i j, v i j = w i j * a j + w i (p j) * b j) :
    Restr (diag v) (mulTen (wire 2) (diag w)) := by
  classical
  let inverse := fun y => if u : ∃ j, p j = y then Classical.choose u else y
  have inv (j : Fin n) : inverse (p j) = j := by
    have u : ∃ i, p i = p j := ⟨_,rfl⟩
    unfold inverse
    rw [dite_eq_left u]
    exact inj _ _ (Classical.choose_spec u)
  apply columns (diag v) (mulTen (wire 2) (diag w)) id id v
    (fun i j => 1 * w (snd i) (snd j)) (fun _ => rfl)
    (fun i j c => diagProd _ _ (triple i j c)) (fun i => unitRow (pack (0 : Fin 1) i))
    (fun j => [(pack 0 j,a j),(pack 1 (p j),b j)])
    (fun j => if fst j = 0 then snd j else inverse (snd j))
  · simp [inv]
  · intro i j
    simp [unitRow,total,Rat.add_zero,h]

private theorem appendTotal {X : Type} (s t : List X) (f : X → Rat) :
    total (s ++ t) f = total s f + total t f := by simp [total]

/-- Physical slots are indexed by a tag in Fin 4 and a column of the source.
One common first map acts by identity on tag basis vector zero and by H on one. -/
def tagValue (m : Rat) (v : Fin d₀ → Fin n → Rat) (H : Fin d₀ → Row d₀)
    (i : Fin d₀) (z : Fin (4*n)) :=
  vec m 0 (fst z) * v i (snd z) +
    total (H i) (fun a => (vec m 1 (fst z) * v a.1 (snd z)) * a.2)

theorem tagged (m : Rat) (v w : Fin d₀ → Fin n → Rat) (H : Fin d₀ → Row d₀)
    (B : Fin n → Row (4*n)) (owner : Fin (4*n) → Fin n)
    (slots : ∀ j, ∀ z ∈ B j, owner z.1 = j)
    (reconstruct : ∀ i j, w i j = total (B j) (fun z => tagValue m v H i z.1 * z.2)) :
    Restr (diag w) (mulTen (T m) (diag v)) := by
  let A := fun i => unitRow (pack (0 : Fin 2) i) ++
    (H i).map (fun z => (pack (1 : Fin 2) z.1,z.2))
  apply columns (diag w) (mulTen (T m) (diag v)) id id w
    (fun i j => vec m (fst i) (fst j) * v (snd i) (snd j)) (fun _ => rfl)
    (fun i j c => diagProd _ _ (triple i j c)) A B owner slots
  intro i j
  rw [reconstruct]
  apply totalCongr
  intro z _
  rw [← right]
  unfold A
  rw [appendTotal]
  simp [tagValue,unitRow,total,Function.comp_def,Rat.add_zero]

/-- The second pair of tag columns can synthesize either basis direction. -/
theorem spareTags (m : Rat) (he : m ≠ 1) (t a : Fin 2) :
    let b := (delta t 1 - delta t 0)/(m-1)
    delta t a = vec m a 2 * (delta t 0 - b) + vec m a 3 * b := by
  have h : (delta t 1 - delta t 0)/(m-1)*(m-1) = delta t 1 - delta t 0 :=
    Rat.div_mul_cancel (by grind)
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) a with rfl|rfl <;> simp [vec] <;> grind

/- The packing is rechecked with base 4 word indices and a compact code per top.
A split uses one of the five digits, replaced by two distinct common letters.
In each piece a ternary digit chooses absent, direct or transformed for a
common node. The two parameter nodes are compulsory at positive degree. -/
namespace Packing
structure Tally where
  valid : Bool
  direct : Nat
  transformed : Nat

def join (u v : Tally) : Tally :=
  ⟨u.valid && v.valid, u.direct+v.direct, u.transformed+v.transformed⟩

def empty : Tally := ⟨true,0,0⟩

def digits (f : Nat → Nat) (x : Nat) : Nat :=
  f (x%4) + 4*f (x/4%4) + 16*f (x/16%4) + 64*f (x/64%4) + 256*f (x/256%4)

def degree (x : Nat) : Nat :=
  x%4/3 + x/4%4/3 + x/16%4/3 + x/64%4/3 + x/256%4/3

def transposed (x : Nat) := digits (fun i => if i == 0 || i == 3 then 3-i else i) x
def constantAtThrees (x a : Nat) := digits (fun i => if i == 3 then a else i) x

-- Every top uses at most ten requests, so 16-bit count fields cannot carry.
def request (x tag : Nat) : Tally :=
  if tag == 1 then ⟨true,1 <<< (16*x),0⟩
  else if tag == 2 then ⟨true,0,1 <<< (16*transposed x)⟩ else empty

def present (a : Nat) := if a == 0 then 0 else 1

def piece (x code : Nat) : Tally :=
  let s := degree x
  if s == 0 then
    {request x (code+1) with valid := code < 2}
  else
    let i := code%3
    let j := code/3%3
    let k := code/9%3
    let u := join (request x 1) (request x 2)
    let v := join (request (constantAtThrees x 0) i) (request (constantAtThrees x 1) j)
    let w := join (join u v) (request (constantAtThrees x 2) k)
    {w with valid := code < 27 && present i + present j + present k + 1 == s}

def top (x code : Nat) : Tally :=
  if code < 1024 then piece x code
  else
    let z := code/1024-1
    let p := 4^(z/9)
    let a := z/3%3
    let b := z%3
    let u := piece (x-(3-a)*p) (code%32)
    let v := piece (x-(3-b)*p) (code/32%32)
    let w := join u v
    {w with valid := w.valid && z < 45 && a < b && x/p%4 == 3}

def codes : List Nat :=
  [0,0,1,0,1,0,0,0,1,0,1,0,0,0,0,6,0,0,0,0,0,0,0,0,
    0,0,1,0,0,0,0,9,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,3,0,0,0,3,0,0,0,6,3,18,6,22098,0,1,1,0,1,1,1,0,
    1,0,1,0,0,0,0,3,0,0,1,0,1,0,0,0,1,1,1,0,0,0,0,9,
    0,1,1,0,0,1,1,0,1,1,0,0,0,0,0,3,0,0,0,9,0,0,0,9,
    0,0,0,1,2,18,9,3651,1,0,1,0,1,1,0,0,0,0,1,0,0,0,0,9,
    0,1,0,0,1,0,0,0,1,1,0,0,0,0,0,18,1,0,1,0,1,0,1,0,
    0,1,1,0,0,0,0,3,0,0,0,9,0,0,0,3,0,0,0,2,1,6,6,15442,
    0,0,0,3,0,0,0,6,0,0,0,1,3,18,2,34369,0,0,0,18,0,0,0,18,
    0,0,0,6,3,2,6,34002,0,0,0,3,0,0,0,2,0,0,0,3,3,2,1,33842,
    18,3,18,6258,1,18,1,24617,6,18,1,21569,21702,12,30770,21995,0,0,0,0,1,0,1,0,
    1,0,0,0,0,0,0,2,0,0,1,0,0,1,0,0,1,1,1,0,0,0,0,9,
    1,0,1,0,1,1,0,0,0,1,1,0,0,0,0,18,0,0,0,9,0,0,0,9,
    0,0,0,9,2,9,9,6211,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,
    0,1,0,0,0,0,0,9,0,0,0,18,0,0,0,9,0,0,0,2,6,2,1,7,
    0,1,1,0,1,0,1,0,1,1,0,0,0,0,0,18,0,1,0,0,0,1,0,0,
    0,1,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,2,
    0,0,0,2,0,0,0,9,0,0,0,2,18,2,2,5,0,0,0,9,0,0,0,9,
    0,0,0,9,6,1,2,30278,0,0,0,18,0,0,0,1,0,0,0,3,18,18,1,30002,
    0,0,0,9,0,0,0,2,0,0,0,1,1,6,2,8,9,18,6,10,18,1,1,3649,
    3,2,2,2626,21609,20,12867,21112,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,2,
    1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,3,1,0,0,0,0,0,1,0,
    1,1,1,0,0,0,0,1,0,0,0,3,0,0,0,1,0,0,0,6,9,6,6,12483,
    0,0,0,0,1,1,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,1,1,0,
    0,1,0,0,0,0,0,2,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,1,
    0,0,0,3,0,0,0,1,0,0,0,1,9,1,6,21059,0,0,0,0,1,0,0,0,
    1,0,0,0,0,0,0,6,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0,2,
    1,1,0,0,0,1,1,0,0,1,1,0,0,0,0,2,0,0,0,6,0,0,0,2,
    0,0,0,2,6,6,1,5,0,0,0,6,0,0,0,18,0,0,0,3,6,18,6,6246,
    0,0,0,9,0,0,0,18,0,0,0,2,1,2,2,11362,0,0,0,6,0,0,0,1,
    0,0,0,1,2,6,3,2118,9,1,1,6246,3,1,1,2354,3,6,2,2337,33826,30790,29769,21653,
    0,0,0,18,0,0,0,1,0,0,0,2,6,6,9,15938,0,0,0,1,0,0,0,18,
    0,0,0,2,9,9,2,40230,0,0,0,1,0,0,0,6,0,0,0,3,3,9,2,3267,
    6,1,6,20774,18,9,18,38953,18,3,3,38950,20786,12,12,16047,0,0,0,2,0,0,0,9,
    0,0,0,6,18,18,18,6738,0,0,0,18,0,0,0,2,0,0,0,1,18,2,1,20,
    0,0,0,9,0,0,0,2,0,0,0,3,18,1,2,12322,18,9,1,43602,9,1,1,19,
    6,18,1,39490,21542,5,10,21871,0,0,0,18,0,0,0,2,0,0,0,3,2,18,3,11459,
    0,0,0,6,0,0,0,1,0,0,0,2,3,18,1,10,0,0,0,3,0,0,0,6,
    0,0,0,1,3,1,1,11302,9,3,3,43201,9,1,6,3137,3,2,3,4,20678,19,4,11396,
    3,6,1,43593,3,1,2,43314,9,1,3,34081,11,15570,15554,6923,18,9,1,20,9,2,1,11,
    6,1,2,38953,43042,38994,20,12453,6,18,9,43122,6,2,2,19,3,1,1,5,15570,38977,40003,30853,
    40003,21699,34002,6767,30290,20,29894,40303,33993,29990,7,43690,43695,21125,39151,40377]

def tally : Nat → List Nat → Tally
  | x, [] => ⟨x == 1024,0,0⟩
  | x, c::cs => join (top x c) (tally (x+1) cs)

def capacity (t : Tally) : Bool :=
  let ones := ((1 <<< 16384)-1)/65535
  let u := t.direct
  let v := t.transformed
  t.valid && ((u+v) &&& (65532*ones)) == 0 &&
    (u &&& (u >>> 1) &&& ones) == 0 && (v &&& (v >>> 1) &&& ones) == 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem five_capacity : capacity (tally 0 codes) = true := by decide +kernel

end Packing

end ATG.Arithmetic.PencilModuliCollapse
