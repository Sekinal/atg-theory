import Std

/-! Finite coordinate presentations. The site type itself can be infinite.
A list of sites is used extensionally, so images need no decidable equality. -/
namespace ATG
variable {S B C X Y Z U V I : Type}

/-- An explicit enumeration, with no multiplicities. -/
class Indices (X : Type) where
  elems : List X
  complete : ∀ x, x ∈ elems
  nodup : elems.Nodup

export Indices (elems)

instance : Indices Unit := ⟨[()], by simp, by simp⟩

instance (n : Nat) : Indices (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, List.nodup_finRange n⟩

def grid (xs : List X) (ys : List Y) := xs.flatMap fun x => ys.map (Prod.mk x)

@[simp] theorem mem_grid {p : X × Y} {xs : List X} {ys : List Y} :
    p ∈ grid xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p
  simp [grid]

theorem grid_nodup {xs : List X} {ys : List Y} (hx : xs.Nodup) (hy : ys.Nodup) :
    (grid xs ys).Nodup := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    change (ys.map (Prod.mk x) ++ grid xs ys).Nodup
    refine List.nodup_append.mpr ⟨?_, ih ht, ?_⟩
    · clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        obtain ⟨h, h'⟩ := List.nodup_cons.mp hy
        simp [h, ihy h']
    · intro a ha b hb e
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      subst b
      exact hn (mem_grid.mp hb).1

instance [Indices X] [Indices Y] : Indices (X × Y) where
  elems := grid elems elems
  complete _ := mem_grid.mpr ⟨Indices.complete _, Indices.complete _⟩
  nodup := grid_nodup Indices.nodup Indices.nodup

/-- Local equality relations separate entries. Finitely many suffice. -/
structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equiv : ∀ s, Equivalence (rel s)
  sep : ∀ x y, (∀ a, rel a x y) → x = y
  finite : ∃ sites : List S, ∀ a, a ∉ sites → ∀ x y, rel a x y

def tmul (T : X → Rat) (U : Y → Rat) (p : X × Y) := T p.1 * U p.2
def smul (c : Rat) (T : X → Rat) (x : X) := c * T x
def Live (T : X → Rat) := ∃ x, T x ≠ 0

theorem live_tmul {T : X → Rat} {U : Y → Rat} :
    Live (tmul T U) ↔ Live T ∧ Live U := by
  simp only [Live, tmul, Prod.exists]
  grind

namespace Layout

def Supported (L : Layout S X) (s : List S) :=
  ∀ a, a ∉ s → ∀ x y, L.rel a x y

theorem ext {L M : Layout S X} (h : ∀ a x y, L.rel a x y ↔ M.rel a x y) : L = M := by
  cases L
  cases M
  congr
  exact funext fun a => funext fun x => funext fun y => propext (h a x y)

def unit (S : Type) : Layout S Unit where
  rel _ _ _ := True
  equiv _ := ⟨by simp, by simp, by simp⟩
  sep := by simp
  finite := ⟨[], by simp⟩

def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel a x y := L.rel a x.1 y.1 ∧ M.rel a x.2 y.2
  equiv a :=
    ⟨fun _ => ⟨(L.equiv a).refl _, (M.equiv a).refl _⟩,
     fun h => ⟨(L.equiv a).symm h.1, (M.equiv a).symm h.2⟩,
     fun h k => ⟨(L.equiv a).trans h.1 k.1, (M.equiv a).trans h.2 k.2⟩⟩
  sep x y h := Prod.ext (L.sep _ _ fun a => (h a).1) (M.sep _ _ fun a => (h a).2)
  finite := by
    obtain ⟨s, hs⟩ := L.finite
    obtain ⟨t, ht⟩ := M.finite
    exact ⟨s ++ t, fun a h _ _ =>
      ⟨hs a (fun ha => h (List.mem_append_left _ ha)) _ _,
       ht a (fun ha => h (List.mem_append_right _ ha)) _ _⟩⟩

def map (L : Layout S X) (f : S → B) : Layout B X where
  rel b x y := ∀ a, f a = b → L.rel a x y
  equiv _ := ⟨fun _ a _ => (L.equiv a).refl _, fun h a e => (L.equiv a).symm (h a e),
    fun h k a e => (L.equiv a).trans (h a e) (k a e)⟩
  sep _ _ h := L.sep _ _ fun a => h (f a) a rfl
  finite := by
    obtain ⟨s, hs⟩ := L.finite
    exact ⟨s.map f, fun _ h _ _ a e => hs a (fun ha => h (List.mem_map.mpr ⟨a,ha,e⟩)) _ _⟩

theorem Supported.map {L : Layout S X} {s : List S} (h : L.Supported s) (f : S → B) :
    (L.map f).Supported (s.map f) :=
  fun _ hn _ _ a e => h a (fun ha => hn (List.mem_map.mpr ⟨a,ha,e⟩)) _ _

@[simp] theorem map_id (L : Layout S X) : L.map id = L := by
  apply ext
  simp [map]

theorem map_comp (L : Layout S X) (f : S → B) (g : B → C) :
    (L.map f).map g = L.map (g ∘ f) := by
  apply ext
  simp only [map, Function.comp_apply]
  grind

theorem map_prod (L : Layout S X) (M : Layout S Y) (f : S → B) :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply ext
  simp only [map, prod]
  grind

/-- The occupied diagonal of a common alphabet. -/
def shared (s : List S) (hs : s ≠ []) (X : Type) : Layout S X where
  rel a x y := a ∈ s → x = y
  equiv _ := ⟨by simp, by grind, by grind⟩
  sep _ _ h := by cases s <;> simp_all
  finite := ⟨s, by simp_all⟩

theorem shared_prod (s : List S) (hs : s ≠ []) (X Y : Type) :
    (shared s hs X).prod (shared s hs Y) = shared s hs (X × Y) := by
  apply ext
  simp only [shared, prod, Prod.ext_iff]
  grind

theorem shared_map (s : List S) (hs : s ≠ []) (f : S → B) :
    (shared s hs X).map f = shared (s.map f) (by simp [hs]) X := by
  apply ext
  simp only [map, shared, List.mem_map]
  grind

/-- Finite products of scalar and single-site factors. -/
inductive Pure (L : Layout S X) : (X → Rat) → Prop
  | scalar (c : Rat) : Pure L (fun _ => c)
  | localFactor (a : S) {k} (h : ∀ x y, L.rel a x y → k x = k y) : Pure L k
  | mul {k l} : Pure L k → Pure L l → Pure L (fun x => k x * l x)

theorem Pure.map {L : Layout S X} {k} (h : L.Pure k) (f : S → B) :
    (L.map f).Pure k := by
  induction h with
  | scalar => exact .scalar _
  | localFactor a e => exact .localFactor (f a) fun x y h => e x y (h a rfl)
  | mul _ _ i j => exact .mul i j

theorem Pure.comap {L : Layout S X} {M : Layout S Y} {k} (h : L.Pure k)
    (p : Y → X) (hp : ∀ a x y, M.rel a x y → L.rel a (p x) (p y)) :
    M.Pure (fun y => k (p y)) := by
  induction h with
  | scalar => exact .scalar _
  | localFactor a e => exact .localFactor a fun x y r => e _ _ (hp a x y r)
  | mul _ _ i j => exact .mul i j

theorem Pure.tmul {L : Layout S X} {M : Layout S Y} {k l}
    (h : L.Pure k) (g : M.Pure l) : (L.prod M).Pure (ATG.tmul k l) :=
  .mul (h.comap Prod.fst fun _ _ _ r => r.1) (g.comap Prod.snd fun _ _ _ r => r.2)

theorem pure_id (L : Layout S X) [DecidableEq X] :
    (L.prod L).Pure (fun p => if p.1 = p.2 then 1 else 0) := by
  classical
  obtain ⟨s, hs⟩ := L.finite
  let test (t : List S) (p : X × X) : Rat := if ∀ a ∈ t, L.rel a p.1 p.2 then 1 else 0
  have all (t : List S) : (L.prod L).Pure (test t) := by
    induction t with
    | nil => simp [test, Pure.scalar]
    | cons a t ih =>
      let k (p : X × X) : Rat := if L.rel a p.1 p.2 then 1 else 0
      have hk : (L.prod L).Pure k := by
        apply Pure.localFactor a
        intro p q h
        have e := L.equiv a
        have iff : L.rel a p.1 p.2 ↔ L.rel a q.1 q.2 :=
          ⟨fun r => e.trans (e.symm h.1) (e.trans r h.2),
           fun r => e.trans h.1 (e.trans r (e.symm h.2))⟩
        simp [k, iff]
      have eq : test (a :: t) = fun p => k p * test t p := by
        funext p
        by_cases h : L.rel a p.1 p.2 <;> simp [test, k, h]
      rw [eq]
      exact hk.mul ih
  have e : (fun p : X × X => if p.1 = p.2 then (1 : Rat) else 0) = test s := by
    funext p
    have iff : (∀ a ∈ s, L.rel a p.1 p.2) ↔ p.1 = p.2 :=
      ⟨fun h => L.sep _ _ fun a => if ha : a ∈ s then h a ha else hs a ha _ _,
       fun h a _ => h ▸ (L.equiv a).refl _⟩
    simp [test, iff]
  rw [e]
  exact all s

end Layout

def IsBlock (s : List S) (L : Layout S X) (T : I → X → Rat) :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

theorem IsBlock.subset {s t : List S} {L : Layout S X} {T : I → X → Rat}
    (h : IsBlock s L T) (ht : ∀ a ∈ t, a ∈ s) : IsBlock t L T :=
  fun a ha => h a (ht a ha)

theorem IsBlock.map {s : List S} {L : Layout S X} {T : I → X → Rat}
    (h : IsBlock s L T) (f : S → B) : IsBlock (s.map f) (L.map f) T := by
  intro b hb i j x y r
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
  exact h a ha i j x y (r a e)

def total (xs : List X) (f : X → Rat) := (xs.map f).sum

@[simp] theorem total_cons (x : X) (xs : List X) (f : X → Rat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_zero {xs : List X} {f : X → Rat} (h : ∀ x ∈ xs, f x = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Rat.zero_add, h x (by simp), ih (by grind)]

theorem total_single {xs : List X} (hd : xs.Nodup) {f : X → Rat} {a : X} (ha : a ∈ xs)
    (h : ∀ x ∈ xs, x ≠ a → f x = 0) : total xs f = f a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    by_cases e : x = a
    · subst x
      rw [total_cons, total_zero (xs := xs) (by grind), Rat.add_zero]
    · rw [total_cons, h x (by simp) e, Rat.zero_add]
      exact ih ht (by grind) (by grind)

/-- The tensor of ones in the shared layout is the common label. -/
def label (X : Type) : X → Rat := fun _ => 1

theorem label_tmul (X Y : Type) : tmul (label X) (label Y) = label (X × Y) := by
  funext p
  simp [tmul,label]

theorem label_blocks [DecidableEq X] (s : List S) (hs : s ≠ []) :
    IsBlock s (Layout.shared s hs X) (fun i x : X => if x = i then 1 else 0) := by
  intro a ha i j x y r hi hj
  have e := r ha
  simp at hi hj
  grind

def contract [Indices X] (T : X → Rat) (k : X × Y → Rat) (y : Y) :=
  total elems fun x => T x * k (x,y)

theorem contract_id [Indices X] [DecidableEq X] (T : X → Rat) :
    contract T (fun p : X × X => if p.1 = p.2 then 1 else 0) = T := by
  funext y
  unfold contract
  rw [total_single Indices.nodup (Indices.complete y) (by intro x _ h; simp [h])]
  simp

/-- Closure under sequential changes of format. Intermediate layouts may be sparse. -/
inductive Res {S : Type} : {X Y : Type} → [Indices X] → [Indices Y] →
    Layout S X → (X → Rat) → Layout S Y → (Y → Rat) → Prop
  | step {X Y : Type} [Indices X] [Indices Y] {L : Layout S X} {M : Layout S Y}
      {T k : _} : (L.prod M).Pure k → Res L T M (contract T k)
  | trans {X Y Z : Type} [Indices X] [Indices Y] [Indices Z] {L : Layout S X} {M : Layout S Y}
      {N : Layout S Z} {T U V : _} : Res L T M U → Res M U N V → Res L T N V

theorem Res.refl [Indices X] (L : Layout S X) (T : X → Rat) : Res L T L T := by
  classical
  have h := Res.step (T := T) L.pure_id
  rwa [contract_id] at h

theorem total_add (xs : List X) (f g : X → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => exact (Rat.add_zero _).symm
  | cons x xs ih => rw [total_cons, total_cons, total_cons, ih]; grind

theorem total_scale (xs : List X) (f : X → Rat) (a : Rat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, total_cons, ih, Rat.mul_add]

theorem total_grid (xs : List X) (ys : List Y) (f : X → Rat) (g : Y → Rat) :
    total (grid xs ys) (tmul f g) = total xs f * total ys g := by
  induction xs with
  | nil => simp [grid, total]
  | cons x xs ih =>
    change total (ys.map (Prod.mk x) ++ grid xs ys) _ = _
    rw [total_cons, Rat.add_mul, ← ih, ← total_scale]
    simp only [total, List.map_append, List.sum_append, List.map_map]
    rfl

/-- Kronecker product with the middle coordinates exchanged. -/
def parallel (k : X × Y → Rat) (l : U × V → Rat) (p : (X × U) × Y × V) :=
  k (p.1.1, p.2.1) * l (p.1.2, p.2.2)

theorem contract_parallel [Indices X] [Indices U] (T : X → Rat) (A : U → Rat)
    (k : X × Y → Rat) (l : U × V → Rat) :
    contract (tmul T A) (parallel k l) = tmul (contract T k) (contract A l) := by
  funext p
  unfold contract
  change total (grid elems elems) _ = _ * _
  rw [← total_grid]
  congr 1
  funext q
  simp only [tmul, parallel]
  grind

theorem Res.parallel_step [Indices X] [Indices Y] [Indices U] [Indices V]
    {L : Layout S X} {M : Layout S Y} {N : Layout S U} {P : Layout S V}
    {k l} (h : (L.prod M).Pure k) (g : (N.prod P).Pure l) (T : X → Rat) (A : U → Rat) :
    Res (L.prod N) (tmul T A) (M.prod P) (tmul (contract T k) (contract A l)) := by
  rw [← contract_parallel]
  apply Res.step
  exact .mul (h.comap (M := (L.prod N).prod (M.prod P)) (fun p => (p.1.1,p.2.1)) fun _ _ _ r => ⟨r.1.1,r.2.1⟩)
    (g.comap (M := (L.prod N).prod (M.prod P)) (fun p => (p.1.2,p.2.2)) fun _ _ _ r => ⟨r.1.2,r.2.2⟩)

theorem Res.tensor [Indices X] [Indices Y] [Indices U] [Indices V]
    {L : Layout S X} {M : Layout S Y} {N : Layout S U} {P : Layout S V}
    {T B' A D} (h : Res L T M B') (g : Res N A P D) :
    Res (L.prod N) (tmul T A) (M.prod P) (tmul B' D) := by
  classical
  apply Res.trans (M := M.prod N) (U := tmul B' A)
  · induction h with
    | @step _ _ _ _ _ _ t _ hk =>
      have w := parallel_step hk N.pure_id t A
      rwa [contract_id] at w
    | trans _ _ i j => exact i.trans j
  · induction g with
    | @step _ _ _ _ _ _ t _ hk =>
      have w := parallel_step M.pure_id hk B' t
      rwa [contract_id] at w
    | trans _ _ i j => exact i.trans j

/-- Matrix multiplication on kernels. On sparse intermediate formats the
composite need not be pure, which is why restrictions allow several steps. -/
def compose [Indices Y] (k : X × Y → Rat) (l : Y × Z → Rat) (p : X × Z) :=
  total elems fun y => k (p.1,y) * l (y,p.2)

theorem contract_comp [Indices X] [Indices Y] (T : X → Rat)
    (k : X × Y → Rat) (l : Y × Z → Rat) :
    contract (contract T k) l = contract T (compose k l) := by
  funext z
  simp only [contract, compose]
  generalize (elems (X := X)) = xs
  induction xs with
  | nil =>
    change total _ (fun y => 0 * l (y,z)) = 0
    exact total_zero (by simp)
  | cons x xs ih =>
    simp only [total_cons, Rat.add_mul]
    rw [total_add, ih, ← total_scale]
    simp only [Rat.mul_assoc]

end ATG
