import ATG.Core.TensorSemiring
import ATG.Spectral.SupportFunctional

/-! Slice decompositions, support bounds and strict separation in the rational tensor semiring. -/
namespace ATG.Core.SliceRankSeparation

open TensorSemiring ConstructivePrice StrassenExistence
set_option maxHeartbeats 1000000

variable {X Y Z I J K : Type} {m n r : Nat} {T U : Ten 3}

def triple {d : Shape 3} (a : Fin (d 0)) (b : Fin (d 1)) (c : Fin (d 2)) : Coord d :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

@[simp] theorem eta3 {d : Shape 3} (x : Coord d) : triple (x 0) (x 1) (x 2) = x := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl

abbrev at3 (T : Ten 3) (a : Fin (T.dim 0)) (b : Fin (T.dim 1)) (c : Fin (T.dim 2)) :=
  T.entry (triple a b c)

abbrev Slice (X Y Z : Type) := (X → Rat) × (Y → Z → Rat)

def ev (l : List (Slice X Y Z)) (x : X) (y : Y) (z : Z) :=
  total l fun p => p.1 x * p.2 y z

/-- Lists retain multiplicities, with no independence requirement on the factors. -/
def HasSliceDecomp (T : Ten 3) (r : Nat) :=
  ∃ (l : List (Slice (Fin (T.dim 0)) (Fin (T.dim 1)) (Fin (T.dim 2))))
    (s : List (Slice (Fin (T.dim 1)) (Fin (T.dim 0)) (Fin (T.dim 2))))
    (t : List (Slice (Fin (T.dim 2)) (Fin (T.dim 0)) (Fin (T.dim 1)))),
    l.length + s.length + t.length = r ∧
    ∀ a b c, at3 T a b c = ev l a b c + ev s b a c + ev t c a b

private theorem swap (l : List X) (s : List Y) (f : X → Y → Rat) :
    (total l fun x => total s (f x)) = total s (fun y => total l fun x => f x y) := by
  induction l with
  | nil => exact (total_zero (by intros; rfl)).symm
  | cons a l ih => simp only [total_cons, ih, total_add]

private theorem right (l : List X) (f : X → Rat) (a : Rat) :
    total l (fun x => f x * a) = total l f * a := by
  rw [Rat.mul_comm _ a, ← total_scale]
  congr 1; funext; apply Rat.mul_comm

private theorem mapped (l : List X) (f : X → Y) (g : Y → Rat) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total,Function.comp_def]

private theorem onGrid (l : List X) (s : List Y) (f : X × Y → Rat) :
    total (ATG.grid l s) f = total l (fun x => total s (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change total (s.map (Prod.mk x) ++ ATG.grid l s) f = _
    rw [total_cons,← ih,← mapped s (Prod.mk x) f]
    simp [total]

private theorem onWords {k : Nat} (d : Shape (k+1)) (f : Coord d → Rat) :
    total (words d) f = total elems (fun a =>
      total (words (fun i : Fin k => d i.succ)) (fun x => f (Fin.cases a x))) := by
  rw [words,mapped,onGrid]
  rfl

private theorem action3 (A : Maps T.dim U.dim) (a b c) :
    mass U (action A (triple a b c)) =
    total elems (fun x => total elems (fun y => total elems (fun z =>
      at3 U x y z * (A 0 a x * A 1 b y * A 2 c z)))) := by
  change total (words U.dim) _ = _
  rw [onWords]
  congr 1; funext x; rw [onWords]
  congr 1; funext y; rw [onWords]
  congr 1; funext z
  change at3 U x y z * (A 0 a x * (A 1 b y * (A 2 c z * 1))) + 0 = _
  rw [Rat.add_zero,Rat.mul_one,Rat.mul_assoc]

private def transform [Indices X] [Indices Y] [Indices Z]
    (A : Mat I X) (B : Mat J Y) (C : Mat K Z) (l : List (Slice X Y Z)) :
    List (Slice I J K) :=
  l.map fun p => (fun i => total elems fun x => p.1 x * A i x,
    fun j k => total elems fun y => total elems fun z => p.2 y z * (B j y * C k z))

private theorem transformed [Indices X] [Indices Y] [Indices Z]
    (A : Mat I X) (B : Mat J Y) (C : Mat K Z) (l : List (Slice X Y Z)) (i j k) :
    (total elems fun x => total elems fun y => total elems fun z =>
      ev l x y z * (A i x * B j y * C k z)) = ev (transform A B C l) i j k := by
  unfold ev transform
  rw [mapped]
  simp only [← right]

  simp only [swap _ l]
  congr 1; funext p; congr 1; funext x
  simp only [← total_scale]
  congr 1; funext y; congr 1; funext z
  grind

private theorem transform_three (A : Maps T.dim U.dim) (l s t)
    (f : ∀ x y z, at3 U x y z = ev l x y z + ev s y x z + ev t z x y) (a b c) :
    mass U (action A (triple a b c)) =
      ev (transform (A 0) (A 1) (A 2) l) a b c +
      ev (transform (A 1) (A 0) (A 2) s) b a c +
      ev (transform (A 2) (A 0) (A 1) t) c a b := by
  rw [action3]
  simp only [f,Rat.add_mul,total_add]
  rw [transformed,← transformed (A 1),← transformed (A 2)]
  congr 1
  · congr 1
    rw [swap]
    congr 1; funext y; congr 1; funext x; congr 1; funext z
    grind
  · rw [swap (X := Fin (U.dim 2))]
    congr 1; funext x
    rw [swap]
    congr 1; funext z; congr 1; funext y
    grind

theorem sliceDecomp_mono (h : Restr T U) (d : HasSliceDecomp U r) : HasSliceDecomp T r := by
  obtain ⟨A,e⟩ := h
  obtain ⟨l,s,t,hr,f⟩ := d
  refine ⟨transform (A 0) (A 1) (A 2) l,transform (A 1) (A 0) (A 2) s,
    transform (A 2) (A 0) (A 1) t,by simp [transform,hr],fun a b c => ?_⟩
  unfold at3
  rw [e,transform_three (T := T) (U := U) A l s t f]

private def copies {a b c : Nat} (m : Nat) (l : List (Slice (Fin a) (Fin b) (Fin c))) :
    List (Slice (Fin (m*a)) (Fin (m*b)) (Fin (m*c))) :=
  (ATG.grid (List.finRange m) l).map fun p =>
    (fun x => delta (fst x) p.1 * p.2.1 (snd x),
     fun y z => delta (fst y) p.1 * delta (fst z) p.1 * p.2.2 (snd y) (snd z))

private theorem copies_len {a b c : Nat} (m : Nat) (l : List (Slice (Fin a) (Fin b) (Fin c))) :
    (copies m l).length = m*l.length := by
  simp [copies,ATG.grid,List.length_flatMap,List.map_const']

private theorem copies_ev {a b c : Nat} (m : Nat) (l : List (Slice (Fin a) (Fin b) (Fin c)))
    (x y z) : ev (copies m l) x y z =
    (total elems fun i : Fin m => delta (fst x) i * delta (fst y) i * delta (fst z) i) *
      ev l (snd x) (snd y) (snd z) := by
  unfold ev copies
  rw [mapped,onGrid,← right]
  congr 1; funext i; rw [← total_scale]
  congr 1; funext p
  grind

private theorem diag3 (x y z : Fin m) :
    at3 (natTen m) x y z =
    total elems (fun i : Fin m => delta x i * delta y i * delta z i) := by
  unfold at3 natTen
  dsimp only
  congr 1; funext i
  have h : triple (d := fun _ => m) x y z = (fun _ => i) ↔ x = i ∧ y = i ∧ z = i := by
    constructor
    · intro h; exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨a,b,c⟩; rw [a,b,c]; exact eta3 (d := fun _ => m) (fun _ => i)
  simp only [delta,h]
  split <;> split <;> split <;> split <;> grind

theorem sliceDecomp_mul_diag (m : Nat) (h : HasSliceDecomp T r) :
    HasSliceDecomp (mulTen (natTen m) T) (m*r) := by
  obtain ⟨l,s,t,hr,f⟩ := h
  refine ⟨copies m l,copies m s,copies m t,by simp [copies_len,← hr,Nat.mul_add],fun a b c => ?_⟩
  let x := triple (d := times (fun _ => m) T.dim) a b c
  change (natTen m).entry (first x) * T.entry (second x) = _
  rw [← eta3 (first x),← eta3 (second x)]
  change at3 (natTen m) (fst a) (fst b) (fst c) * at3 T (snd a) (snd b) (snd c) = _
  rw [diag3,f,copies_ev,copies_ev,copies_ev,Rat.mul_add,Rat.mul_add]
  congr 1
  · congr 1; congr 1; congr 1; funext i; grind
  · congr 1; congr 1; funext i; grind

private def rows [DecidableEq X] (l : List X) (f : X → Y → Z → Rat) : List (Slice X Y Z) :=
  l.map fun x => (fun a => delta a x, f x)

private theorem rows_ev [DecidableEq X] (l : List X) (hl : l.Nodup) (f : X → Y → Z → Rat)
    (x y z) : ev (rows l f) x y z = if x ∈ l then f x y z else 0 := by
  unfold ev rows
  rw [mapped]
  by_cases h : x ∈ l
  · rw [total_single hl h (by intro a _ ha; simp [delta,Ne.symm ha])]
    simp [delta,h]
  · rw [ite_eq_right h]
    exact total_zero (fun a ha => by simp [delta,show x ≠ a from by grind])

def count [Indices X] (p : X → Bool) := (elems.filter p).length

theorem sliceDecomp_cover (p : Fin (T.dim 0) → Bool) (q : Fin (T.dim 1) → Bool)
    (s : Fin (T.dim 2) → Bool)
    (h : ∀ x, T.entry x ≠ 0 → p (x 0) ∨ q (x 1) ∨ s (x 2)) :
    HasSliceDecomp T (count p + count q + count s) := by
  refine ⟨rows (elems.filter p) (at3 T),
    rows (elems.filter q) (fun b a c => if p a then 0 else at3 T a b c),
    rows (elems.filter s) (fun c a b => if p a ∨ q b then 0 else at3 T a b c),
    by simp [rows,count], fun a b c => ?_⟩
  have u : at3 T a b c ≠ 0 → p a ∨ q b ∨ s c := h (triple a b c)
  simp only [rows_ev _ (List.Pairwise.filter _ Indices.nodup),List.mem_filter,
    Indices.complete,true_and]
  grind


/-! Row elimination, with a largest pivot so that back substitution respects
the filtration by final intervals of coordinates. -/

private def dot (c u : Fin m → Rat) := total elems fun x => c x * u x

private theorem lastNZ (l : List (Fin m)) (u : Fin m → Rat) :
    (∀ i ∈ l, u i = 0) ∨ ∃ i ∈ l, u i ≠ 0 ∧ ∀ j ∈ l, i < j → u j = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : u x = 0
    · grind
    right
    rcases ih with z | ⟨i,hi,hn,hg⟩
    · exact ⟨x,by simp,h,by grind⟩
    · by_cases e : x < i
      · exact ⟨i,by simp [hi],hn,by grind⟩
      · exact ⟨x,by simp,h,by grind⟩

private theorem elimination (l : List (Fin m → Rat)) :
    ∃ p : List (Fin m), p.length ≤ l.length ∧ ∀ b : Fin m → Rat,
      ∃ c : Fin m → Rat, (∀ u ∈ l, dot c u = 0) ∧
        (∀ x, x ∉ p → c x = b x) ∧
        ∀ x, (∀ y, y ≤ x → b y = 0) → c x = 0 := by
  generalize hl : l.length = n
  induction n generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst l
    exact ⟨[],by simp,fun b => ⟨b,by simp,by simp,fun x h => h x (by omega)⟩⟩
  | succ n ih =>
    obtain _ | ⟨u,l⟩ := l
    · simp at hl
    simp only [List.length_cons,Nat.succ.injEq] at hl
    subst n
    rcases lastNZ elems u with h | ⟨i,_,hn,hg⟩
    · obtain ⟨p,hp,g⟩ := ih l rfl
      refine ⟨p,by omega,fun b => ?_⟩
      obtain ⟨c,hc,f,e⟩ := g b
      refine ⟨c,?_,f,e⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact total_zero (fun x hx => by rw [h x hx,Rat.mul_zero])
      exact hc _ hv
    let red (v : Fin m → Rat) (x : Fin m) := v x + (-(v i / u i)) * u x

    obtain ⟨p,hp,g⟩ := ih (l.map red) (by simp)
    refine ⟨i::p,by simp [hp],fun b => ?_⟩
    obtain ⟨c,hc,f,e⟩ := g b
    let k := -(dot c u / u i)
    let d (x : Fin m) := c x + k * delta x i
    have eq (v) : dot d v = dot c v + k * v i := by
      unfold dot d
      simp only [Rat.add_mul,total_add]
      rw [total_single (f := fun x => k * delta x i * v x) Indices.nodup
        (Indices.complete i) (by intro x _ hx; simp [delta,hx])]
      simp [delta]
    refine ⟨d,?_,?_,?_⟩
    · intro v hv
      rw [eq]
      rcases List.mem_cons.mp hv with rfl | hv
      · unfold k
        rw [Rat.neg_mul,Rat.div_mul_cancel hn,Rat.add_neg_cancel]
      have t := hc (red v) (List.mem_map_of_mem hv)
      unfold dot red at t
      simp only [Rat.mul_add,total_add] at t
      have a : (total elems fun x => c x * (-(v i / u i) * u x)) = k * v i := by
        unfold k dot
        rw [show -(total elems (fun x => c x * u x) / u i) * v i =
            total elems (fun x => c x * u x) * (-(v i / u i)) by simp only [Rat.div_def]; grind,
          ← right]
        congr 1; funext x; grind
      rw [a] at t
      exact t
    · intro x hx
      simp only [List.mem_cons,not_or] at hx
      simp [d,f x hx.2,delta,hx.1,Rat.add_zero]
    · intro x hx
      by_cases a : x = i
      · subst x
        have z : dot c u = 0 := total_zero fun y hy => by
          by_cases t : i < y
          · rw [hg y hy t,Rat.mul_zero]
          rw [e y (fun z hz => hx z (by omega)),Rat.zero_mul]
        simp [d,e i hx,k,z,Rat.div_def,Rat.add_zero]
      simp [d,e x hx,delta,a,Rat.add_zero]

private theorem orthogonal (l : List (Slice (Fin m) Y Z)) :
    ∃ p : List (Fin m), p.length ≤ l.length ∧ ∃ c : Fin m → Rat,
      (∀ u ∈ l, dot c u.1 = 0) ∧ ∀ x, x ∉ p → c x = 1 := by
  obtain ⟨p,hp,g⟩ := elimination (l.map Prod.fst)
  obtain ⟨c,hc,e,_⟩ := g (fun _ => 1)
  exact ⟨p,by simpa using hp,c,fun u h => hc _ (List.mem_map_of_mem h),e⟩


private theorem vanish (c : Fin m → Rat) (l : List (Slice (Fin m) Y Z))
    (h : ∀ p ∈ l, dot c p.1 = 0) (y z) :
    (total elems fun x => c x * ev l x y z) = 0 := by
  unfold ev
  simp only [← total_scale]
  rw [swap]
  apply total_zero
  intro p hp
  simp only [← Rat.mul_assoc,right]
  exact congrArg (· * p.2 y z) (h p hp) |>.trans (Rat.zero_mul _)

private theorem contracted (c : Fin m → Rat) (l : List (Slice Y (Fin m) Z)) :
    HasFactorization (fun y z => total elems fun x => c x * ev l y x z) l.length := by
  induction l with
  | nil => exact .zero (fun _ _ => total_zero (by simp [ev,total]))
  | cons p l ih =>
    refine .add p.1 (fun z => total elems fun x => c x * p.2 x z) ?_ ih
    intro y z
    simp only [ev,total_cons,Rat.mul_add,total_add,← total_scale]
    congr 1; congr 1; funext x; grind

private theorem joinFactors {A : Mat Y Z} {B : Mat Z Y}
    (h : HasFactorization A m) (g : HasFactorization B n) :
    HasFactorization (fun y z => A y z + B z y) (n+m) := by
  induction h with
  | zero h =>
    simp only [h,Rat.zero_add,Nat.add_zero]
    induction g with
    | zero g => exact .zero (fun _ _ => g _ _)
    | add u v e _ ih => exact .add v u (by intro x y; rw [e,Rat.mul_comm]) ih
  | add u v e _ ih => exact .add u v (by intro x y; rw [e,Rat.add_assoc]) ih

/-- Restore the exceptional rows, paying at most one outer product per pivot. -/
private theorem patch {A : Mat (Fin m) (Fin m)} (h : HasFactorization A n)
    (p : List (Fin m)) (g : ∀ x, x ∉ p → ∀ y, A x y = delta x y) : m ≤ n + p.length := by
  induction p generalizing A n with
  | nil =>
    have e := identity_minor A id (fun a b => g a (by simp) b)
    rw [← e]
    exact (pivots A).lower h
  | cons i p ih =>
    let B x y := if x = i then delta x y else A x y
    have f : HasFactorization B (n+1) := by
      refine .add (fun x => delta x i) (fun y => delta i y - A i y) ?_ h
      intro x y
      by_cases e : x = i
      · subst x; simp [B,delta]; grind
      · simp [B,delta,e,Rat.zero_add]
    have t := ih f (by
      intro x hx y
      unfold B
      split
      · rfl
      · exact g x (by simp_all) y)
    simp only [List.length_cons]
    omega

/-- Contract the first leg and restore only the exceptional diagonal rows. -/
theorem tao_slice_diag (h : HasSliceDecomp (natTen m) r) : m ≤ r := by
  obtain ⟨l,s,t,hr,e⟩ := h
  obtain ⟨p,hp,c,hc,f⟩ := orthogonal l
  have b := joinFactors (contracted c s) (contracted c t)
  have g (y z : Fin m) :
      (total elems fun x => c x * at3 (natTen m) x y z) = c y * delta y z := by
    simp only [diag3,← total_scale]
    rw [swap,total_single Indices.nodup (Indices.complete y)
      (by intro i _ hi; exact total_zero (by simp [delta,Ne.symm hi]))]
    rw [total_single Indices.nodup (Indices.complete y) (by intro i _ hi; simp [delta,hi])]
    simp [delta,eq_comm]
  have a := patch b p (by
    intro y hy z
    have w := g y z
    simp only [e,Rat.mul_add,total_add,vanish c l hc,Rat.zero_add,f y hy,Rat.one_mul] at w
    exact w)
  change m ≤ t.length + s.length + p.length at a
  omega


abbrev tenW := wTensor
abbrev tenGHZ2 := GHZ 2

def powTen (T : Ten 3) : Nat → Ten 3
  | 0 => oneTen
  | n+1 => mulTen (powTen T n) T

theorem powTen_cls (T : Ten 3) (n : Nat) : cls (powTen T n) = power (cls T) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,← ih,powTen]
    rfl

theorem powTen_dim (T : Ten 3) (n : Nat) (i : Fin 3) :
    (powTen T n).dim i = T.dim i ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powTen,Nat.pow_succ,← ih]

private theorem packed (m n : Nat) :
    ((ATG.grid (List.finRange m) (List.finRange n)).map (fun p => pack p.1 p.2)).Perm
      (List.finRange (m*n)) := by
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.map _ _
    (grid_nodup (List.nodup_finRange m) (List.nodup_finRange n))) (List.nodup_finRange _)).mpr
  · intro x
    exact iff_of_true (List.mem_map.mpr ⟨(fst x,snd x),by simp,pack_pair x⟩) (List.mem_finRange x)
  · intro a b h e
    exact h (Prod.ext (by simpa using congrArg fst e) (by simpa using congrArg snd e))

/-- Histogram of weights, used both for Pascal coefficients and the tilted sum. -/
def hist : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => hist n (fun i => f i + f (i+1))

/-- Count binary words of weight k. See `pascal` and `weight_hist`. -/
def choose (n k : Nat) := hist n fun i => if i = k then 1 else 0

private theorem hist_add (n : Nat) (f g : Nat → Nat) :
    hist n (fun i => f i + g i) = hist n f + hist n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [hist,← ih]
    congr 1; funext; omega

theorem pascal (n k : Nat) : choose (n+1) (k+1) = choose n (k+1) + choose n k := by
  simp only [choose,hist,Nat.succ.injEq,hist_add]

private theorem hist_scale (n a : Nat) (f : Nat → Nat) :
    hist n (fun i => f i * a) = hist n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [hist,← Nat.add_mul,ih]

private theorem hist_le {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i ≤ g i) :
    hist n f ≤ hist n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [hist,hist]
    exact ih fun i hi => Nat.add_le_add (h _ (by omega)) (h _ (by omega))

private theorem hist_eq {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i = g i) :
    hist n f = hist n g :=
  Nat.le_antisymm (hist_le fun i hi => Nat.le_of_eq (h i hi))
    (hist_le fun i hi => Nat.le_of_eq (h i hi).symm)

private theorem hist_expansion (n k : Nat) (f : Nat → Nat) :
    (hist n fun i => if i < k then f i else 0) =
      ((List.range k).map fun i => choose n i * f i).sum := by
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero,ite_false,List.range_zero,List.map_nil,List.sum_nil]
    simpa using hist_scale n 0 (fun _ => 1)
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,← ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,choose,
      ← hist_scale,← hist_add]
    apply hist_eq
    intro i _
    split <;> split <;> split <;> simp_all <;> omega

def lowWeightCount (n : Nat) := hist n fun i => if 3*i ≤ n then 1 else 0

theorem lowWeightCount_eq (n : Nat) :
    lowWeightCount n = ((List.range (n/3+1)).map (choose n)).sum := by
  have e := hist_expansion n (n/3+1) (fun _ => 1)
  simp only [Nat.mul_one] at e
  rw [← e]
  apply hist_eq
  intro i _
  split <;> split <;> omega

theorem binomial_three (n : Nat) : (hist n fun i => 2^(n-i)) = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist,Nat.pow_succ,← ih,← hist_scale]
    apply hist_eq
    intro i hi
    rw [show n+1-i = n-i+1 by omega,show n+1-(i+1) = n-i by omega,Nat.pow_succ]
    omega

private theorem exchange_pow (a m n : Nat) : (a^m)^n = (a^n)^m := by
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

theorem lowWeightCount_cube (n : Nat) : 4^n * lowWeightCount n ^ 3 ≤ 27^n := by
  have h : lowWeightCount n * 2^(n-n/3) ≤ 3^n := by
    rw [← binomial_three,lowWeightCount,← hist_scale]
    apply hist_le
    intro i _
    split
    · rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp
  have a := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow,Nat.mul_comm,exchange_pow 3,← Nat.pow_mul] at a
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 4^n ≤ 2^((n-n/3)*3) by
    change (2^2)^n ≤ _
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))) a

/-- Binary Hamming weight in the actual mixed-radix indexing of the power. -/
def wt : (n : Nat) → Fin (2^n) → Nat
  | 0, _ => 0
  | n+1, x => wt n (fst (m := 2^n) (n := 2) x) + (snd (m := 2^n) (n := 2) x).val

private theorem permNat {l s : List Nat} (h : l.Perm s) : l.sum = s.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem binarySum (l : List X) (f : X × Fin 2 → Nat) :
    ((ATG.grid l (List.finRange 2)).map f).sum = (l.map fun x => f (x,0) + f (x,1)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (([f (x,0),f (x,1)] ++ (ATG.grid l (List.finRange 2)).map f)).sum = _
    simp [ih,Nat.add_assoc]

theorem weight_hist (n : Nat) (f : Nat → Nat) :
    ((List.finRange (2^n)).map fun x => f (wt n x)).sum = hist n f := by
  induction n generalizing f with
  | zero => change f 0 + 0 = f 0; omega
  | succ n ih =>
    change ((List.finRange (2^n*2)).map fun x => f (wt n (fst x) + (snd x).val)).sum = _
    rw [← permNat ((packed (2^n) 2).map (fun x => f (wt n (fst x) + (snd x).val))),List.map_map,binarySum,hist,← ih]
    simp

def light (n : Nat) (i : Fin 3) (x : Fin ((powTen tenW n).dim i)) :=
  decide (3 * wt n (Fin.cast (powTen_dim tenW n i) x) ≤ n)

private theorem count_light (n : Nat) (i : Fin 3) : count (light n i) = lowWeightCount n := by
  have gen (d : Nat) (h : d = 2^n) :
      count (fun x : Fin d => decide (3 * wt n (Fin.cast h x) ≤ n)) = lowWeightCount n := by
    subst d
    unfold lowWeightCount
    rw [← weight_hist]
    change ((List.finRange (2^n)).filter _).length = _
    generalize List.finRange (2^n) = l
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.filter]; split <;> simp_all <;> omega
  exact gen _ (powTen_dim tenW n i)


def weight (n : Nat) (i : Fin 3) (x : Fin ((powTen tenW n).dim i)) :=
  wt n (Fin.cast (powTen_dim tenW n i) x)

private theorem weight_step (n : Nat) (i : Fin 3) (x : Fin ((powTen tenW (n+1)).dim i)) :
    weight (n+1) i x = weight n i (fst (n := 2) x) + x.val % 2 := by
  unfold weight
  rw [wt]
  rfl

theorem W_support (n : Nat) (x : Coord (powTen tenW n).dim)
    (h : (powTen tenW n).entry x ≠ 0) :
    weight n 0 (x 0) + weight n 1 (x 1) + weight n 2 (x 2) = n ∧
    (x 0).val + (x 1).val + (x 2).val + 1 = 2^n := by
  induction n with
  | zero =>
    have t (i) : (x i).val < 1 := (x i).isLt
    have := t 0
    have := t 1
    have := t 2
    exact ⟨rfl,by omega⟩
  | succ n ih =>
    let y := first (d := (powTen tenW n).dim) (e := tenW.dim) x
    let z := second (d := (powTen tenW n).dim) (e := tenW.dim) x
    change (powTen tenW n).entry y * tenW.entry z ≠ 0 at h
    obtain ⟨a,b⟩ := ih y (fun e => h (by rw [e,Rat.zero_mul]))
    have t : tenW.entry z ≠ 0 := fun e => h (by rw [e,Rat.mul_zero])
    have f : (x 0).val % 2 + (x 1).val % 2 + (x 2).val % 2 = 1 := by
      change (z 0).val + (z 1).val + (z 2).val = 1
      unfold tenW wTensor at t; dsimp only at t; split at t
      · assumption
      · contradiction
    change (x 0).val / 2 + (x 1).val / 2 + (x 2).val / 2 + 1 = 2^n at b
    rw [weight_step,weight_step,weight_step,Nat.pow_succ]
    constructor
    · change weight n 0 (y 0) + _ + (weight n 1 (y 1) + _) + (weight n 2 (y 2) + _) = _
      omega
    · omega

theorem W_power_slices (n : Nat) : HasSliceDecomp (powTen tenW n) (3 * lowWeightCount n) := by
  have h := sliceDecomp_cover (T := powTen tenW n) (light n 0) (light n 1) (light n 2) (by
    intro x hx
    have a := (W_support n x hx).1
    change decide (3 * weight n 0 (x 0) ≤ n) ∨ decide (3 * weight n 1 (x 1) ≤ n) ∨
      decide (3 * weight n 2 (x 2) ≤ n)
    simp only [decide_eq_true_eq]
    omega)
  simp only [count_light] at h
  rwa [show 3 * lowWeightCount n = lowWeightCount n + lowWeightCount n + lowWeightCount n by omega]

/-! A finite Bernoulli estimate rules out uniform exponential domination. -/
private theorem growth (b C : Nat) (hb : 0 < b) :
    ∃ n, C*b^n < (b+1)^n := by
  have est (n : Nat) : (b+n)*b^n ≤ b*(b+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := Nat.mul_le_mul_right (b+1) ih
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc b ((b+1)^n)]
      apply Nat.le_trans _ t
      rw [show (b+n.succ)*(b^n*b) = ((b+n+1)*b)*b^n by ac_rfl,
          show (b+n)*b^n*(b+1) = ((b+n)*(b+1))*b^n by ac_rfl]
      exact Nat.mul_le_mul_right _ (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]; omega)
  refine ⟨b*C,Nat.lt_of_mul_lt_mul_left (a := b) ?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hb)) (est _)

private theorem rate_bound (m n C : Nat) (h : 2^n ≤ m * (3 * lowWeightCount n))
    (g : m*20^n ≤ C*21^n) : 256000^n ≤ 27*C^3 * 250047^n := by
  calc
    256000^n = 4^n * (2^n)^3 * (20^n)^3 := by
      rw [exchange_pow 2,exchange_pow 20,← Nat.mul_pow,← Nat.mul_pow]
    _ ≤ 4^n * (m*(3*lowWeightCount n))^3 * (20^n)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    _ = 27 * (m*20^n)^3 * (4^n * lowWeightCount n^3) := by
      simp only [Nat.mul_pow,show 3^3 = 27 by decide]; ac_rfl
    _ ≤ 27 * (C*21^n)^3 * 27^n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)) (lowWeightCount_cube n)
    _ = 27*C^3 * 250047^n := by
      rw [Nat.mul_pow,exchange_pow 21,← Nat.mul_assoc,Nat.mul_assoc (27*C^3),← Nat.mul_pow]

theorem GHZ2_not_subexp_W :
    ¬ subexpLe (tensorLe 3) (cls (natTen 2)) (cls tenW) := by
  intro h
  obtain ⟨C,hC⟩ := h 20 (by decide)
  obtain ⟨n,hn⟩ := growth 250047 (27*C^3) (by decide)
  obtain ⟨m,f,g⟩ := hC n
  rw [← cast_cls,power_cast,cast_cls,cast_cls,← powTen_cls] at f
  have a : Restr (natTen (2^n)) (mulTen (natTen m) (powTen tenW n)) := f
  have b := tao_slice_diag (sliceDecomp_mono a (sliceDecomp_mul_diag m (W_power_slices n)))
  exact Nat.not_lt_of_ge (rate_bound m n C b g)
    (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_left (by decide) n))

theorem exists_nonflattening_spectral_point :
    ∃ φ : SpectralPoint (tensorLe 3), ¬ Below (φ.val (cls tenGHZ2)) (φ.val (cls tenW)) := by
  obtain ⟨φ,_,h⟩ := tensor_strassen_separation (by decide) GHZ2_not_subexp_W
  exact ⟨φ,h⟩


private theorem crossRank [Indices X] (f : X → Nat) (g : Y → Nat)
    (x a : X) (y b : Y) (hx : f x = 0) (ha : f a = 1) (hy : g y = 0) (hb : g b = 1) :
    matRank (fun i j => if f i + g j = 1 then (1 : Rat) else 0) = 2 := by
  apply Pivots.rank
  refine .step (i := x) (j := b) (by simp [hx,hb]) (.step (i := a) (j := y)
    (by simp [schur,hx,ha,hy,hb]; grind) (.zero ?_))
  intro i j
  by_cases u : f i = 0 <;> by_cases v : g j = 0 <;>
    by_cases s : f i = 1 <;> by_cases t : g j = 1 <;>
    simp [schur,hx,ha,hy,hb,show f i + g j = 1 ↔ f i = 0 ∧ g j = 1 ∨
      f i = 1 ∧ g j = 0 by omega,u,v,s,t] <;> first | decide | grind

theorem W_flattenRank (u : Fin 3 → Bool) (hu : Proper u) : flattenRank u tenW = 2 := by
  let w (b : Bool) (x : Fin 3 → Fin 2) (i : Fin 3) := if u i = b then (x i).val else 0
  let f (b : Bool) (x : Fin 3 → Fin 2) := w b x 0 + w b x 1 + w b x 2
  let e (i j : Fin 3) : Fin 2 := if i = j then 1 else 0
  have bit (i : Fin 3) : f (u i) (e i) = 1 := by
    match i with
    | 0 | 1 | 2 => simp [f,w,e]
  have eq : flatten u tenW = fun x y =>
      if f true x + f false y = 1 then (1 : Rat) else 0 := by
    funext x y
    change Fin 3 → Fin 2 at x y
    unfold flatten tenW wTensor
    dsimp only [splice,f,w]
    have cut (i : Fin 3) : (if u i then x i else y i).val =
        (if u i then (x i).val else 0) + (if u i = false then (y i).val else 0) := by
      cases u i <;> simp
    apply congrArg (fun n : Nat => if n = 1 then (1 : Rat) else 0)
    rw [cut,cut,cut]
    omega
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hu
  rw [flattenRank,eq]
  exact crossRank (f true) (f false) (fun _ => (0 : Fin 2)) (e i) (fun _ => (0 : Fin 2)) (e j)
    (by simp [f,w]) (hi ▸ bit i) (by simp [f,w]) (hj ▸ bit j)

theorem flattening_cannot_separate_W_GHZ2 (u : Fin 3 → Bool) (hu : Proper u) :
    (flattening_is_spectral_point u hu).val (cls tenW) = integerCut 2 ∧
    (flattening_is_spectral_point u hu).val (cls tenGHZ2) = integerCut 2 := by
  rw [flattening_value,flattening_value,W_flattenRank u hu,GHZ_rank hu]
  exact ⟨rfl,rfl⟩

theorem strict_nonflattening_witness :
    ∃ φ : SpectralPoint (tensorLe 3),
      Below (φ.val (cls tenW)) (φ.val (cls tenGHZ2)) ∧
      ¬ Below (φ.val (cls tenGHZ2)) (φ.val (cls tenW)) ∧
      ∀ u hu, φ ≠ flattening_is_spectral_point u hu := by
  obtain ⟨φ,h,g⟩ := tensor_strassen_separation (by decide) GHZ2_not_subexp_W
  refine ⟨φ,h,g,fun u hu e => ?_⟩
  apply g
  obtain ⟨a,b⟩ := flattening_cannot_separate_W_GHZ2 u hu
  change Below (φ.val (cls tenGHZ2)) (φ.val (cls tenW))
  rw [e,a,b]
  exact fun _ t => t


/-! Positive subprobabilities and the product threshold cover. -/
def Subprob [Indices X] (q : X → Rat) := (∀ x, 0 < q x) ∧ total elems q ≤ 1

private theorem permRat {l s : List Rat} (h : l.Perm s) : l.sum = s.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

private def prodQ (p : Fin m → Rat) (q : Fin n → Rat) (x : Fin (m*n)) := p (fst x) * q (snd x)

private theorem qprod {p : Fin m → Rat} {q : Fin n → Rat} (a : Subprob p) (b : Subprob q) :
    Subprob (prodQ p q) := by
  refine ⟨fun x => Rat.mul_pos (a.1 _) (b.1 _),?_⟩
  have e : total elems (prodQ p q) = total elems p * total elems q := by
    rw [← total_grid]
    apply Eq.trans (permRat ((packed m n).map (prodQ p q))).symm
    simp only [total,List.map_map,Function.comp_def,prodQ,fst_pack,snd_pack]
    rfl
  have pos (l : List (Fin n)) : 0 ≤ total l q := by
    induction l with
    | nil => exact Rat.le_refl
    | cons x l ih => rw [total_cons]; have := b.1 x; grind
  rw [e]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.2 (pos _)) (by rw [Rat.one_mul]; exact b.2)

private theorem mulLE {a b c d : Rat} (ha : 0 ≤ a) (hd : 0 ≤ d) (h : a ≤ b) (g : c ≤ d) :
    a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g ha) (Rat.mul_le_mul_of_nonneg_right h hd)

private theorem cubeLE {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a^3 ≤ b^3 := by
  have hb := Rat.le_trans ha h
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  exact mulLE (Rat.mul_nonneg ha ha) hb (mulLE ha hb h h) h

private def heavy (c : Rat) (q : X → Rat) (x : X) := decide (c ≤ q x ^ 3)

private theorem markov [Indices X] {q : X → Rat} (hq : Subprob q) {c : Rat} :
    c * (count (heavy c q) : Rat)^3 ≤ 1 := by
  let l := elems.filter (heavy c q)
  by_cases empty : l = []
  · change c * (l.length : Rat)^3 ≤ 1
    rw [empty]; simp [Rat.pow_succ]; decide
  have small : ∃ x ∈ l, ∀ y ∈ l, q x ≤ q y := by
    clear_value l
    induction l with
    | nil => contradiction
    | cons x l ih =>
      by_cases e : l = []
      · subst l; exact ⟨x,by simp,by simp⟩
      obtain ⟨y,hy,g⟩ := ih e
      by_cases t : q x ≤ q y
      · exact ⟨x,by simp,by grind⟩
      · exact ⟨y,by simp [hy],by grind⟩
  obtain ⟨x,hx,g⟩ := small
  have f (s : List X) (h : ∀ y ∈ s, q x ≤ q y) : (s.length : Rat)*q x ≤ total s q := by
    induction s with
    | nil => simp [total]
    | cons y s ih =>
      have := ih (by grind)
      have := h y (by simp)
      rw [List.length_cons,Rat.natCast_add,total_cons]
      grind
  have z (s : List X) : total (s.filter (heavy c q)) q ≤ total s q := by
    induction s with
    | nil => exact Rat.le_refl
    | cons y s ih =>
      have := hq.1 y
      rw [List.filter_cons,total_cons]
      split <;> (try rw [total_cons]) <;> grind
  have a := Rat.le_trans (f l g) (Rat.le_trans (z elems) hq.2)
  have b : c ≤ q x ^ 3 := of_decide_eq_true (List.mem_filter.mp hx).2
  have t := cubeLE (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (hq.1 x))) a
  have u := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt
    (Rat.pow_pos (n := 3) (show 0 < (l.length : Rat) from Rat.natCast_pos.mpr
      (List.length_pos_of_mem hx))))
  change c * (l.length : Rat)^3 ≤ 1
  apply Rat.le_trans u
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at t ⊢
  grind


def Certificate (U : Ten 3) (c : Rat) :=
  ∃ (p : Fin (U.dim 0) → Rat) (q : Fin (U.dim 1) → Rat) (s : Fin (U.dim 2) → Rat),
    Subprob p ∧ Subprob q ∧ Subprob s ∧
    ∀ x, U.entry x ≠ 0 → c ≤ p (x 0) * q (x 1) * s (x 2)

private theorem times_cert {a b : Rat} (ha : 0 < a) (f : Certificate T a) (g : Certificate U b) :
    Certificate (mulTen T U) (a*b) := by
  obtain ⟨p,q,s,hp,hq,hs,e⟩ := f
  obtain ⟨u,v,w,hu,hv,hw,d⟩ := g
  refine ⟨prodQ p u,prodQ q v,prodQ s w,qprod hp hu,qprod hq hv,qprod hs hw,fun x hx => ?_⟩
  change T.entry (first x) * U.entry (second x) ≠ 0 at hx
  have r := e (first x) (fun h => hx (by rw [h,Rat.zero_mul]))
  have t := d (second x) (fun h => hx (by rw [h,Rat.mul_zero]))
  apply Rat.le_trans (mulLE (Rat.le_of_lt ha)
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (hu.1 _) (hv.1 _)) (hw.1 _))) r t)
  simp only [prodQ,first,second]
  grind

private theorem power_cert {c : Rat} (hc : 0 < c) (h : Certificate U c) (n : Nat) :
    Certificate (powTen U n) (c^n) := by
  induction n with
  | zero =>
    have q : Subprob (fun _ : Fin 1 => 1) :=
      ⟨by intro; change (0 : Rat) < 1; decide,by change (1 : Rat) + 0 ≤ 1; rw [Rat.add_zero]; exact Rat.le_refl⟩
    exact ⟨_,_,_,q,q,q,by intros; simp [Rat.pow_zero]⟩
  | succ n ih =>
    rw [powTen,Rat.pow_succ]
    exact times_cert (Rat.pow_pos hc) ih h

private theorem maxCube {a b d c : Rat} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : c ≤ a*b*d) : c ≤ a^3 ∨ c ≤ b^3 ∨ c ≤ d^3 := by
  have e (x : Rat) (u : a ≤ x) (v : b ≤ x) (w : d ≤ x) : c ≤ x^3 := by
    have hx := Rat.le_trans (Rat.le_of_lt hd) w
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_trans h (mulLE (Rat.le_of_lt (Rat.mul_pos ha hb)) hx
      (mulLE (Rat.le_of_lt ha) hx u v) w)
  grind

theorem markov_cover {c : Rat} (hc : 0 < c) (h : Certificate U c) :
    ∃ k : Nat, HasSliceDecomp U k ∧ c * (k : Rat)^3 ≤ 27 := by
  obtain ⟨p,q,s,hp,hq,hs,e⟩ := h
  have d := sliceDecomp_cover (T := U) (heavy c p) (heavy c q) (heavy c s) (by
    intro x hx
    simp only [heavy,decide_eq_true_eq]
    exact maxCube (hp.1 _) (hq.1 _) (hs.1 _) (e x hx))
  refine ⟨_,d,?_⟩
  let a := count (heavy c p)
  let b := count (heavy c q)
  let t := count (heavy c s)
  have z (k : Nat) (hk : a+b+t ≤ 3*k) (u : c * (k : Rat)^3 ≤ 1) :
      c * ((a+b+t : Nat) : Rat)^3 ≤ 27 := by
    have v := Rat.mul_le_mul_of_nonneg_left
      (cubeLE Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr hk)) (Rat.le_of_lt hc)
    rw [Rat.natCast_mul] at v
    apply Rat.le_trans v
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at u ⊢
    grind
  have ha : c * (a : Rat)^3 ≤ 1 := markov hp
  have hb : c * (b : Rat)^3 ≤ 1 := markov hq
  have ht : c * (t : Rat)^3 ≤ 1 := markov hs
  by_cases f : a+b+t ≤ 3*a
  · exact z a f ha
  by_cases g : a+b+t ≤ 3*b
  · exact z b g hb
  exact z t (by omega) ht

private theorem diag_power (h : Restr (natTen m) U) (n : Nat) :
    Restr (natTen (m^n)) (powTen U n) := by
  rw [← tensorLe_cls,powTen_cls,← cast_cls,← power_cast,cast_cls]
  exact power_mono (tensorPreorder (by decide)) (tensorLe_cls.mpr h) n

private theorem bounded_rat {x : Rat} (h : ∀ n : Nat, x^n ≤ 27) : x ≤ 1 := by
  apply Classical.byContradiction
  intro e
  have hx : 0 < x-1 := by grind
  obtain ⟨n,t⟩ := RealBridge.archimedean (RealBridge.ofRat (27 / (x-1)))
  have u := Rat.mul_le_mul_of_nonneg_right (RealBridge.ofRat_le_iff.mp t) (Rat.le_of_lt hx)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hx)] at u
  have bern (j : Nat) : 1 + (j : Rat)*(x-1) ≤ x^j := by
    induction j with
    | zero => simp [Rat.add_zero]
    | succ j ih =>
      rw [Rat.natCast_add,Rat.pow_succ]
      have f := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ x by grind)
      have a := Rat.mul_nonneg (Rat.natCast_nonneg (a := j))
        (Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hx))
      grind
  have := Rat.le_trans (bern n) (h n)
  grind

/-- The three leg distributions may have different alphabets and need only
be subnormalized. The restriction maps need not be coordinate projections. -/
theorem basis_independent_zeta_diag_bound (h : Restr (natTen m) U)
    (p : Fin (U.dim 0) → Rat) (q : Fin (U.dim 1) → Rat) (s : Fin (U.dim 2) → Rat)
    (hp : Subprob p) (hq : Subprob q) (hs : Subprob s)
    {c : Rat} (hc : 0 < c)
    (e : ∀ x, U.entry x ≠ 0 → c ≤ p (x 0) * q (x 1) * s (x 2)) :
    c * (m : Rat)^3 ≤ 1 := by
  apply bounded_rat
  intro n
  obtain ⟨k,d,b⟩ := markov_cover (Rat.pow_pos (n := n) hc)
    (power_cert hc (U := U) ⟨p,q,s,hp,hq,hs,e⟩ n)
  have a := tao_slice_diag (sliceDecomp_mono (diag_power h n) d)
  have eq : (c * (m : Rat)^3)^n = c^n * ((m^n : Nat) : Rat)^3 := by
    clear d b a
    induction n with
    | zero => simp [Rat.pow_succ]
    | succ n ih =>
      rw [Rat.pow_succ,ih,Rat.pow_succ c,Nat.pow_succ,Rat.natCast_mul]
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      grind
  rw [eq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (cubeLE Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr a)) (Rat.le_of_lt (Rat.pow_pos hc))) b


/-! The entropy supremum itself, for arbitrary simplex weights.
A maximal matching gives a factor three before passing to powers. -/
section Entropy
open ATG.Spectral.SupportFunctional RealBridge Lean.Grind
noncomputable section

def supp (U : Ten 3) : Supp 3 :=
  ((words U.dim).filter fun x => decide (U.entry x ≠ 0)).map fun x i => (x i).val

theorem mem_supp {x : Tuple 3} : x ∈ supp U ↔
    ∃ y, U.entry y ≠ 0 ∧ (fun i => (y i).val) = x := by
  simp [supp,show ∀ y : Coord U.dim, y ∈ words U.dim from Indices.complete]

private theorem matching (S : Supp 3) :
    ∃ L : Supp 3, L ⊆ S ∧ (∀ j, (L.map (leg j)).Nodup) ∧
      ∀ x ∈ S, ∃ j, x j ∈ L.map (leg j) := by
  classical
  induction S with
  | nil => exact ⟨[],by simp⟩
  | cons x S ih =>
    obtain ⟨L,hL,hd,hc⟩ := ih
    by_cases t : ∃ j, x j ∈ L.map (leg j)
    · exact ⟨L,List.Subset.trans hL (List.subset_cons_of_subset _ (by exact List.Subset.refl S)),
        hd,by grind⟩
    refine ⟨x::L,by grind,fun j => ?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      exact ⟨fun h => t ⟨j,h⟩,hd j⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨0,List.mem_cons_self⟩
    obtain ⟨j,g⟩ := hc y hy
    exact ⟨j,List.mem_cons_of_mem _ g⟩

private theorem matching_bound (h : Restr (natTen m) U) (L : Supp 3)
    (cov : ∀ x ∈ supp U, ∃ j, x j ∈ L.map (leg j)) : m ≤ 3 * L.length := by
  let p (j : Fin 3) (x : Fin (U.dim j)) := decide (x.val ∈ L.map (leg j))
  have b (j) : count (p j) ≤ L.length := by
    let l := elems.filter (p j)
    have hd : (l.map Fin.val).Nodup :=
      List.Pairwise.map _ (fun _ _ e t => e (Fin.ext t)) (List.Pairwise.filter _ Indices.nodup)
    have a : l.map Fin.val ⊆ L.map (leg j) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    change l.length ≤ L.length
    simpa only [List.length_map] using hd.length_le_of_subset a
  have d := sliceDecomp_cover (T := U) (p 0) (p 1) (p 2) (by
    intro x hx
    obtain ⟨j,hj⟩ := cov _ (mem_supp.mpr ⟨x,hx,rfl⟩)
    simp only [p,decide_eq_true_eq]
    match j with
    | 0 => exact .inl hj
    | 1 => exact .inr (.inl hj)
    | 2 => exact .inr (.inr hj))
  have := tao_slice_diag (sliceDecomp_mono h d)
  have := b 0
  have := b 1
  have := b 2
  omega

variable {θ : Fin 3 → CReal}

private theorem entropy_matching (hθ : Simplex θ) (L : Supp 3)
    (hd : ∀ j, (L.map (leg j)).Nodup) : ofRat L.length = zeta θ L := by
  by_cases e : L = []
  · subst L; rfl
  have mp := nat_pos (n := L.length) (by simpa)
  let a := recip (ofRat L.length)
  have pa : 0 < a := recip_pos mp
  have n : ofRat L.length * a = 1 := cancel mp
  have l := rlog_mul mp pa
  rw [n,rlog_one] at l
  have f : IsLogZeta θ L (rlog (ofRat L.length)) := by
    apply certify hθ (uniform_on L pa n)
    · exact fun x hx => ⟨(x,a),List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
    intro x hx
    have g (j : Fin 3) : prob (uniform L a) (leg j) (x j) = a := by
      have v := total_point (hd j) (List.mem_map_of_mem (f := leg j) hx) (fun _ => a)
      rw [prob,E,uniform,total_map]
      rw [total_map] at v
      apply Eq.trans _ v
      apply total_congr
      intro y _
      change a * (if y j = x j then 1 else 0) = (if x j = y j then 1 else 0) * a
      grind
    simp only [score,g,avg_const hθ]
    grind
  exact (IsZeta.value hθ ⟨_,f,rexp_rlog mp⟩).symm

private theorem coarse (hθ : Simplex θ) (h : Restr (natTen m) U) :
    ofRat m ≤ 3 * zeta θ (supp U) := by
  obtain ⟨L,i,d,c⟩ := matching (supp U)
  have t := ofRat_le_iff.mpr (Rat.natCast_le_natCast.mpr (matching_bound h L c))
  rw [Rat.natCast_mul,ofRat_mul,entropy_matching hθ L d] at t
  exact le_trans t (scale (zeta_mono hθ i) (show (0:CReal) ≤ 3 by grind))

private theorem support_prod (hθ : Simplex θ) (T U : Ten 3) :
    zeta θ (supp (mulTen T U)) ≤ zeta θ (supp T) * zeta θ (supp U) := by
  let f (i : Fin 3) (x : Nat) := (x / U.dim i,x % U.dim i)
  have inj (i x y) (e : f i x = f i y) : x = y := by
    have a := congrArg (fun p : Nat × Nat => p.2 + U.dim i * p.1) e
    simpa [f,Nat.mod_add_div] using a
  rw [← zeta_relabel hθ _ inj,← zeta_mul hθ]
  apply zeta_mono hθ
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_supp.mp hy
  change T.entry (first z) * U.entry (second z) ≠ 0 at hz
  exact List.mem_flatMap.mpr ⟨_,mem_supp.mpr ⟨first z,fun e => hz (by rw [e,Rat.zero_mul]),rfl⟩,
    List.mem_map.mpr ⟨_,mem_supp.mpr ⟨second z,fun e => hz (by rw [e,Rat.mul_zero]),rfl⟩,rfl⟩⟩


private theorem remove_three (a b : CReal) (hb : 0 < b)
    (h : ∀ n : Nat, a^n ≤ 3*b^n) : a ≤ b := by
  apply Classical.byContradiction
  intro e
  have gap : 0 < a-b := by grind
  obtain ⟨n,t⟩ := archimedean ((3*b)/(a-b))
  have u := OrderedRing.mul_le_mul_of_nonneg_right t (show 0 ≤ a-b by grind)
  rw [div_cancel gap] at u
  have pos (j : Nat) : 0 < b^j := by
    induction j with
    | zero => rw [Semiring.pow_zero]; grind
    | succ j ih => rw [Semiring.pow_succ]; exact RealBridge.mul_pos ih hb
  have bern (j : Nat) : (b + ofRat j * (a-b))*b^j ≤ b*a^j := by
    induction j with
    | zero => change (b + 0 * (a-b))*b^0 ≤ _; grind
    | succ j ih =>
      have p := pos j
      have f := scale ih (show 0 ≤ a by grind)
      have nn : 0 ≤ ofRat j := ofRat_le_iff.mpr Rat.natCast_nonneg
      have g := RealBridge.mul_nonneg (RealBridge.mul_nonneg nn (show 0 ≤ b^j by grind))
        (RealBridge.mul_nonneg (show 0 ≤ a-b by grind) (show 0 ≤ a-b by grind))
      rw [Rat.natCast_add,ofRat_add,Semiring.pow_succ,Semiring.pow_succ]
      change (b + (ofRat j + 1) * (a-b)) * _ ≤ _
      grind
  have q := le_trans (bern n) (scale (h n) (show 0 ≤ b by grind))
  have w := mul_strict (show 3*b < b + ofRat n * (a-b) by grind) (pos n)
  grind

/-- Any diagonal restriction is bounded by the fixed-coordinate support
functional in every presentation, for every simplex weight. -/
theorem diagonal_le_zeta (hθ : Simplex θ) (h : Restr (natTen m) U) :
    ofRat m ≤ zeta θ (supp U) := by
  by_cases e : supp U = []
  · have a := coarse hθ h
    rw [e] at a ⊢
    change ofRat m ≤ 3 * (0:CReal) at a
    change ofRat m ≤ (0:CReal)
    grind
  have pos : 0 < zeta θ (supp U) := by rw [zeta_eq e]; exact rexp_pos _
  apply remove_three _ _ pos
  intro n
  have p (j : Nat) : zeta θ (supp (powTen U j)) ≤ zeta θ (supp U)^j := by
    induction j with
    | zero =>
      rw [powTen,Semiring.pow_zero]
      have f : supp oneTen ⊆ diag 3 1 := by
        intro x hx
        obtain ⟨y,_,rfl⟩ := mem_supp.mp hx
        exact List.mem_map.mpr ⟨0,by simp,by funext i; have : (y i).val < 1 := (y i).isLt; omega⟩
      have t := zeta_mono hθ f
      rw [zeta_normalized hθ] at t
      exact t
    | succ j ih =>
      rw [powTen,Semiring.pow_succ]
      exact le_trans (support_prod hθ _ _)
        (OrderedRing.mul_le_mul_of_nonneg_right ih (by grind))
  have a := le_trans (coarse hθ (diag_power h n)) (scale (p n) (by grind))
  have eq (j : Nat) : ofRat ↑(m^j) = ofRat m ^ j := by
    induction j with
    | zero => rw [Nat.pow_zero,Semiring.pow_zero]; rfl
    | succ j ih => rw [Nat.pow_succ,Rat.natCast_mul,ofRat_mul,ih,Semiring.pow_succ]
  rwa [eq] at a

theorem zeta_tenW : zeta uniform3 (supp tenW) ^ 3 = ofRat (27/4) := by
  have hw : supp tenW = [ATG.Spectral.SupportFunctional.triple 0 0 1,
      ATG.Spectral.SupportFunctional.triple 0 1 0,ATG.Spectral.SupportFunctional.triple 1 0 0] := by
    apply List.ext_getElem
    · rfl
    intro i h g
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at g; omega
    rcases this with rfl | rfl | rfl <;> funext j <;> match j with
      | 0 | 1 | 2 => rfl
  have eq : zeta uniform3 (supp tenW) = zeta uniform3 suppW := by
    rw [hw]
    apply le_antisymm <;> apply zeta_mono uniform3_simplex <;>
      intro x hx <;> simp [suppW,support,wTable] at * <;> grind
  rw [eq]
  exact non_cut.2.2.2.1

end
end Entropy


/-! A converse for tight supports. Outside the pivot letters three triangular
annihilators isolate a single support entry. -/
private theorem freeLetters (l : List (Slice (Fin m) Y Z)) :
    ∃ p : List Nat, p.length ≤ l.length ∧ ∀ i : Fin m, i.val ∉ p →
      ∃ c : Fin m → Rat, c i = 1 ∧ (∀ j, c j ≠ 0 → i.val ≤ j.val) ∧
      ∀ u ∈ l, dot c u.1 = 0 := by
  obtain ⟨p,hp,g⟩ := elimination (l.map Prod.fst)
  refine ⟨p.map Fin.val,by simpa using hp,fun i hi => ?_⟩
  obtain ⟨c,hc,e,t⟩ := g (fun j => delta j i)
  refine ⟨c,?_,?_,fun u hu => hc _ (List.mem_map_of_mem hu)⟩
  · rw [e i (fun h => hi (List.mem_map_of_mem h))]
    simp [delta]
  intro j hj
  by_cases a : i.val ≤ j.val
  · exact a
  exact False.elim (hj (t j fun k hk => by simp [delta,show k ≠ i by omega]))

private theorem kill (l : List (Slice (Fin m) Y Z)) [Indices Y] [Indices Z]
    (A : Mat I (Fin m)) (B : Mat J Y) (C : Mat K Z) (i j k)
    (h : ∀ u ∈ l, dot (A i) u.1 = 0) :
    ev (transform A B C l) i j k = 0 := by
  unfold ev transform
  rw [mapped]
  apply total_zero
  intro u hu
  have a := h u hu
  unfold dot at a
  simp only [Rat.mul_comm (A i _)] at a
  dsimp only
  rw [a,Rat.zero_mul]

private theorem kill3 (A : Maps oneTen.dim T.dim) (i : Coord (oneTen (k := 3)).dim)
    (l s t) (e : ∀ x y z, at3 T x y z = ev l x y z + ev s y x z + ev t z x y)
    (f : ∀ u ∈ l, dot (A 0 (i 0)) u.1 = 0)
    (g : ∀ u ∈ s, dot (A 1 (i 1)) u.1 = 0)
    (h : ∀ u ∈ t, dot (A 2 (i 2)) u.1 = 0) : mass T (action A i) = 0 := by
  let V : Ten 3 := ⟨oneTen.dim,fun x => mass T (action A x)⟩
  have k := transform_three (T := V) (U := T) A l s t e (i 0) (i 1) (i 2)
  rw [eta3] at k
  rw [k,kill _ _ _ _ _ _ _ f,kill _ _ _ _ _ _ _ g,kill _ _ _ _ _ _ _ h,
    Rat.zero_add,Rat.zero_add]

def Covers (T : Ten 3) (p q s : List Nat) :=
  ∀ x, T.entry x ≠ 0 → (x 0).val ∈ p ∨ (x 1).val ∈ q ∨ (x 2).val ∈ s

theorem tight_cover (d : HasSliceDecomp T r)
    (h : ∀ x, T.entry x ≠ 0 → (x 0).val + (x 1).val + (x 2).val + 1 = n) :
    ∃ p q s, Covers T p q s ∧ p.length + q.length + s.length ≤ r := by
  obtain ⟨l,u,v,hr,e⟩ := d
  obtain ⟨p,hp,f⟩ := freeLetters l
  obtain ⟨q,hq,g⟩ := freeLetters u
  obtain ⟨s,hs,j⟩ := freeLetters v
  refine ⟨p,q,s,?_,by omega⟩
  intro x hx
  apply Classical.byContradiction
  intro t
  simp only [not_or] at t
  obtain ⟨a,ha,fa,ga⟩ := f (x 0) t.1
  obtain ⟨b,hb,fb,gb⟩ := g (x 1) t.2.1
  obtain ⟨c,hc,fc,gc⟩ := j (x 2) t.2.2
  let A : Maps oneTen.dim T.dim :=
    Fin.cases (fun _ => a) (Fin.cases (fun _ => b) (Fin.cases (fun _ => c) (fun i => i.elim0)))
  have z := kill3 (T := T) A (fun _ => (0 : Fin 1)) l u v e ga gb gc
  change (total elems fun y => T.entry y * (a (y 0) * (b (y 1) * (c (y 2) * 1)))) = 0 at z
  rw [total_single Indices.nodup (Indices.complete x) (by
    intro y _ hy
    by_cases w : T.entry y = 0
    · rw [w,Rat.zero_mul]
    by_cases i : a (y 0) = 0
    · simp [i]
    by_cases k : b (y 1) = 0
    · simp [k]
    by_cases m : c (y 2) = 0
    · simp [m]
    have := h x hx
    have := h y w
    have := fa _ i
    have := fb _ k
    have := fc _ m
    apply False.elim
    apply hy
    funext r
    match r with
    | 0 | 1 | 2 => apply Fin.ext; omega),ha,hb,hc] at z
  exact hx (by simpa using z)


/-! Count ordered partitions with prescribed part sizes. The cost of fixing
one part of size a is a! (n-a)! in the permutation model. -/
private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

private def price (n a : Nat) := fac a * fac (n-a)
private def cost (n a : Nat) (p : List Nat) := price n a * p.length
private def halfList (p : List Nat) (b : Nat) :=
  (p.filter fun x => decide (x%2 = b)).map (· / 2)

private theorem halves (p : List Nat) :
    (halfList p 0).length + (halfList p 1).length = p.length := by
  unfold halfList
  simp only [List.length_map]
  induction p with
  | nil => rfl
  | cons x p ih =>
    have t : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases t with h | h <;> simp [List.filter,h] <;> omega

private theorem down {p q s : List Nat} (h : Covers (powTen tenW (n+1)) p q s)
    (a b c : Fin 2) (e : a.val + b.val + c.val = 1) :
    Covers (powTen tenW n) (halfList p a.val) (halfList q b.val) (halfList s c.val) := by
  intro x hx
  let z := triple (d := fun _ => 2) a b c
  let y := TensorSemiring.pair (d := (powTen tenW n).dim) (e := tenW.dim) x z
  have t : (powTen tenW (n+1)).entry y ≠ 0 := by
    change (powTen tenW n).entry (first y) * tenW.entry (second y) ≠ 0
    have f : first (d := (powTen tenW n).dim) (e := tenW.dim) y = x := by
      funext i; exact fst_pack _ _
    have g : second (d := (powTen tenW n).dim) (e := tenW.dim) y = z := by
      funext i; exact snd_pack _ _
    rw [f,g,show tenW.entry z = 1 by
      change (if a.val+b.val+c.val = 1 then (1:Rat) else 0) = 1
      exact ite_eq_left e,Rat.mul_one]
    exact hx
  have pull (i : Fin 3) (l : List Nat) (g : (y i).val ∈ l) :
      (x i).val ∈ halfList l (z i).val := by
    refine List.mem_map.mpr ⟨(y i).val,List.mem_filter.mpr ⟨g,decide_eq_true ?_⟩,?_⟩
    · exact congrArg Fin.val (snd_pack (x i) (z i))
    · exact congrArg Fin.val (fst_pack (x i) (z i))
  exact (h y t).imp (pull 0 p) (Or.imp (pull 1 q) (pull 2 s))

private theorem price_one (n a : Nat) :
    a * price n (a-1) ≤ price (n+1) a := by
  cases a with
  | zero => simp
  | succ a => simp [price,fac,Nat.mul_assoc]

private theorem price_zero (n a : Nat) :
    (n+1-a) * price n a ≤ price (n+1) a := by
  by_cases e : a ≤ n
  · unfold price
    rw [show n+1-a = n-a+1 by omega,fac]
    exact Nat.le_of_eq (by ac_rfl)
  · simp [show n+1-a = 0 by omega]

private theorem split_cost (p : List Nat) (a b c : Nat) (h : a+b+c = n+1) :
    a * cost n (a-1) (halfList p 1) + b * cost n a (halfList p 0) +
      c * cost n a (halfList p 0) ≤ cost (n+1) a p := by
  unfold cost
  rw [Nat.add_assoc,← Nat.add_mul,show b+c = n+1-a by omega,← Nat.mul_assoc,← Nat.mul_assoc,
    ← halves p,Nat.add_comm (halfList p 0).length,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (price_one n a))
    (Nat.mul_le_mul_right _ (price_zero n a))

private theorem part_bound {p q s : List Nat} (h : Covers (powTen tenW n) p q s)
    (a b c : Nat) (e : a+b+c = n) :
    fac n ≤ cost n a p + cost n b q + cost n c s := by
  induction n generalizing a b c p q s with
  | zero =>
    have f := h (fun _ => (0 : Fin 1)) (show (1:Rat) ≠ 0 by decide)
    have : p ≠ [] ∨ q ≠ [] ∨ s ≠ [] := by grind
    simp only [show a = 0 by omega,show b = 0 by omega,show c = 0 by omega,
      cost,price,fac,Nat.sub_zero,Nat.one_mul]
    grind
  | succ n ih =>
    have i : a * fac n ≤ a * (cost n (a-1) (halfList p 1) +
        cost n b (halfList q 0) + cost n c (halfList s 0)) := by
      by_cases t : a = 0
      · simp [t]
      exact Nat.mul_le_mul_left _ (ih (down h 1 0 0 rfl) _ _ _ (by omega))
    have j : b * fac n ≤ b * (cost n a (halfList p 0) +
        cost n (b-1) (halfList q 1) + cost n c (halfList s 0)) := by
      by_cases t : b = 0
      · simp [t]
      exact Nat.mul_le_mul_left _ (ih (down h 0 1 0 rfl) _ _ _ (by omega))
    have k : c * fac n ≤ c * (cost n a (halfList p 0) +
        cost n b (halfList q 0) + cost n (c-1) (halfList s 1)) := by
      by_cases t : c = 0
      · simp [t]
      exact Nat.mul_le_mul_left _ (ih (down h 0 0 1 rfl) _ _ _ (by omega))
    have x := split_cost p a b c e
    have y := split_cost (n := n) q b a c (by omega)
    have z := split_cost (n := n) s c a b (by omega)
    rw [fac,show (n+1)*fac n = (a+b+c)*fac n by rw [e]]
    simp only [Nat.mul_add,Nat.add_mul] at i j k ⊢
    omega


private theorem price_step {i : Nat} (hi : i < n) :
    price n i = (n-i) * price (n-1) i ∧ price n (i+1) = (i+1) * price (n-1) i := by
  unfold price
  rw [show n-i = n-1-i+1 by omega,show n-(i+1) = n-1-i by omega,fac,fac]
  constructor <;> ac_rfl

private theorem hist_price (n : Nat) : hist n (price n) = (n+1)*fac n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist]
    have e : (hist n fun i => price (n+1) i + price (n+1) (i+1)) =
        hist n (fun i => price n i * (n+2)) := by
      apply hist_eq
      intro i hi
      obtain ⟨a,b⟩ := price_step (n := n+1) (i := i) (by omega)
      rw [a,b,← Nat.add_mul,show n+1-i+(i+1) = n+2 by omega,Nat.mul_comm,Nat.add_sub_cancel]
    rw [e,hist_scale,ih,fac,Nat.mul_comm]

private def tilted (n i : Nat) := price n i * 2^i

private theorem tilted_min (n i : Nat) (hi : i ≤ n) : tilted n (n/3) ≤ tilted n i := by
  have step (j : Nat) (hj : j < n) :
      (j < n/3 → tilted n (j+1) ≤ tilted n j) ∧
      (n/3 ≤ j → tilted n j ≤ tilted n (j+1)) := by
    obtain ⟨a,b⟩ := price_step hj
    unfold tilted
    rw [a,b,Nat.pow_succ,show (j+1)*price (n-1) j * (2^j*2) =
      ((j+1)*2)*price (n-1) j * 2^j by ac_rfl]
    constructor <;> intro <;> apply Nat.mul_le_mul_right <;> apply Nat.mul_le_mul_right <;> omega
  by_cases e : n/3 ≤ i
  · induction e with
    | refl => exact Nat.le_refl _
    | @step j h ih => exact Nat.le_trans (ih (by omega)) ((step j (by omega)).2 h)
  · have f (d : Nat) (hd : d ≤ n/3) : tilted n (n/3) ≤ tilted n (n/3-d) := by
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        have t := (step (n/3-(d+1)) (by omega)).1 (by omega)
        rw [show n/3-(d+1)+1 = n/3-d by omega] at t
        exact Nat.le_trans (ih (by omega)) t
    simpa [show n/3-(n/3-i) = i by omega] using f (n/3-i) (by omega)

private theorem balance_price (i : Nat) (h : i = n/3 ∨ i = n/3+1 ∧ n%3 ≠ 0) :
    price n i ≤ price n (n/3) := by
  rcases h with rfl | ⟨rfl,t⟩
  · exact Nat.le_refl _
  obtain ⟨a,b⟩ := price_step (i := n/3) (n := n) (by omega)
  rw [a,b]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem balanced (d : HasSliceDecomp (powTen tenW n) r) :
    fac n ≤ price n (n/3) * r := by
  obtain ⟨p,q,s,h,g⟩ := tight_cover d (fun x hx => (W_support n x hx).2)
  have a := part_bound h (n/3) ((n+1)/3) ((n+2)/3) (by omega)
  apply Nat.le_trans a
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ g)
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_right _ (balance_price _ (by omega))))
    (Nat.mul_le_mul_right _ (balance_price _ (by omega)))

private theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem W_power_lower (d : HasSliceDecomp (powTen tenW n) r) :
    3^n ≤ (n+1) * r * 2^(n-n/3) := by
  have p := Nat.mul_pos (fac_pos (n/3)) (fac_pos (n-n/3))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < price n (n/3) from p)
  rw [← binomial_three,← hist_scale]
  calc
    _ ≤ hist n (fun i => price n i * 2^(n-n/3)) := by
      apply hist_le
      intro i hi
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 2) (n := i+n/3) (by decide))
      have e := Nat.mul_le_mul_right (2^n) (tilted_min n i hi)
      unfold tilted at e
      rw [Nat.mul_assoc,Nat.mul_assoc (price n i),← Nat.pow_add,← Nat.pow_add] at e
      rw [Nat.mul_comm _ (price n (n/3)),Nat.mul_assoc,Nat.mul_assoc (price n i),
        ← Nat.pow_add,← Nat.pow_add,show n-i+(i+n/3) = n/3+n by omega,
        show n-n/3+(i+n/3) = i+n by omega]
      exact e
    _ = (n+1)*fac n * 2^(n-n/3) := by rw [hist_scale,hist_price]
    _ ≤ (n+1)*(price n (n/3)*r) * 2^(n-n/3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (balanced d))
    _ = _ := by ac_rfl


/-- Polynomially sharp estimates on the *same* exponential scale as
`zeta_tenW`. The lower estimate applies to every decomposition. -/
theorem W_slice_rate (n : Nat) :
    (∀ r, HasSliceDecomp (powTen tenW n) r → 27^n ≤ 4^n * (2*(n+1)*r)^3) ∧
    ∃ r, HasSliceDecomp (powTen tenW n) r ∧ 4^n * r^3 ≤ 27 * 27^n := by
  constructor
  · intro r d
    have h := Nat.pow_le_pow_left (W_power_lower d) 3
    rw [exchange_pow 3,Nat.mul_pow,← Nat.pow_mul 2] at h
    have a : 2^((n-n/3)*3) ≤ 4^n * 2^3 := by
      change _ ≤ (2^2)^n * 2^3
      rw [← Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans h
    apply Nat.le_trans (Nat.mul_le_mul_left _ a)
    rw [show 2*(n+1)*r = 2*((n+1)*r) by ac_rfl,Nat.mul_pow 2]
    exact Nat.le_of_eq (by ac_rfl)
  · refine ⟨_,W_power_slices n,?_⟩
    rw [Nat.mul_pow,show 3^3 = 27 by decide,
      show 4^n * (27 * lowWeightCount n ^ 3) = 27 * (4^n * lowWeightCount n ^ 3) by ac_rfl]
    exact Nat.mul_le_mul_left _ (lowWeightCount_cube n)

/-- The minimum exists even for empty local alphabets. -/
private theorem minimum (T : Ten 3) :
    ∃ r, HasSliceDecomp T r ∧ ∀ s, HasSliceDecomp T s → r ≤ s := by
  have aux (k : Nat) (d : HasSliceDecomp T k) :
      ∃ r, HasSliceDecomp T r ∧ ∀ s, HasSliceDecomp T s → r ≤ s := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : ∃ j, j < k ∧ HasSliceDecomp T j
      · obtain ⟨j,hj,g⟩ := e
        exact ih j hj g
      exact ⟨k,d,fun j g => Nat.le_of_not_gt (fun t => e ⟨j,t,g⟩)⟩
  exact aux _ (sliceDecomp_cover (T := T) (fun _ => true) (fun _ => false)
    (fun _ => false) (by simp))

noncomputable def sliceRank (T : Ten 3) := (minimum T).choose

theorem sliceRank_spec (T : Ten 3) : HasSliceDecomp T (sliceRank T) :=
  (minimum T).choose_spec.1

theorem sliceRank_le (d : HasSliceDecomp T r) : sliceRank T ≤ r :=
  (minimum T).choose_spec.2 r d

theorem sliceRank_mono (h : Restr T U) : sliceRank T ≤ sliceRank U :=
  sliceRank_le (sliceDecomp_mono h (sliceRank_spec U))

theorem sliceRank_diag (m : Nat) : sliceRank (natTen m) = m := by
  refine Nat.le_antisymm (sliceRank_le ?_) (tao_slice_diag (sliceRank_spec _))
  have d := sliceDecomp_cover (T := natTen m) (fun _ => true) (fun _ => false)
    (fun _ => false) (by simp)
  change HasSliceDecomp (natTen m) (((List.finRange m).filter fun _ => true).length +
    ((List.finRange m).filter fun _ => false).length +
    ((List.finRange m).filter fun _ => false).length) at d
  have t (l : List (Fin m)) : (l.filter fun _ => true) = l ∧
      (l.filter fun _ => false) = [] := by
    induction l <;> simp_all [List.filter]
  simpa [(t _).1,(t _).2] using d

open RealBridge ATG.Spectral.SupportFunctional Lean.Grind in
/-- A finite, root-free comparison to the entropy value of the actual support. -/
theorem sliceRank_W_zeta (n : Nat) :
    let z := zeta uniform3 (supp tenW)
    let r := sliceRank (powTen tenW n)
    (z^3)^n ≤ ofRat ↑((2*(n+1)*r)^3 : Nat) ∧ ofRat ↑(r^3 : Nat) ≤ 27*(z^3)^n := by
  dsimp only
  obtain ⟨lo,k,d,hi⟩ := W_slice_rate n
  have a := lo _ (sliceRank_spec _)
  have b := Nat.le_trans (Nat.mul_le_mul_left (4^n)
    (Nat.pow_le_pow_left (sliceRank_le d) 3)) hi
  have pos : 0 < ofRat ↑(4^n : Nat) := nat_pos (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have eq (j : Nat) : ofRat ↑(4^j : Nat) * (zeta uniform3 (supp tenW)^3)^j = ofRat ↑(27^j : Nat) := by
    rw [zeta_tenW]
    induction j with
    | zero => simp only [Semiring.pow_zero]; grind
    | succ j ih =>
      have t : ofRat ↑(4:Nat) * ofRat (27/4) = ofRat ↑(27:Nat) := by
        rw [← ofRat_mul]; apply congrArg ofRat
        rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
      rw [Nat.pow_succ,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_mul,ofRat_mul,ofRat_mul,
        Semiring.pow_succ,← ih,← t]
      grind
  have f := ofRat_le_iff.mpr (Rat.natCast_le_natCast.mpr a)
  have g := ofRat_le_iff.mpr (Rat.natCast_le_natCast.mpr b)
  rw [Rat.natCast_mul,ofRat_mul,← eq] at f
  rw [Rat.natCast_mul,Rat.natCast_mul,ofRat_mul,ofRat_mul,← eq] at g
  constructor
  · apply Classical.byContradiction
    intro h
    have t := mul_strict (show ofRat ↑((2*(n+1)*sliceRank (powTen tenW n))^3 : Nat) <
      (zeta uniform3 (supp tenW)^3)^n by grind) pos
    grind
  · change _ ≤ 27 * _ at g
    apply Classical.byContradiction
    intro h
    have t := mul_strict (show 27*(zeta uniform3 (supp tenW)^3)^n <
      ofRat ↑(sliceRank (powTen tenW n)^3 : Nat) by grind) pos
    grind

end ATG.Core.SliceRankSeparation
