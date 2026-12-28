import ATG.Core.StrassenExistence

/-! Chapter XXXIV. Pullback, separation, invariant extensions and orbit certificates. -/
namespace ATG.Arithmetic.FrobeniusInvariance
open ATG.Core.StrassenExistence
set_option maxHeartbeats 1000000
universe u
variable {S : Type u} [StrassenSemiring S] {R : Rel S}

/-- Forward maps suffice for pullback. -/
structure Map (R : Rel S) where
  f : S → S
  zero : f 0 = 0
  one : f 1 = 1
  add : ∀ x y, f (x+y) = f x + f y
  mul : ∀ x y, f (x*y) = f x * f y
  mono : ∀ {x y}, R x y → R (f x) (f y)

def Map.ident (R : Rel S) : Map R :=
  ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => h⟩

def Map.comp (g f : Map R) : Map R where
  f x := g.f (f.f x)
  zero := by rw [f.zero,g.zero]
  one := by rw [f.one,g.one]
  add x y := by rw [f.add,g.add]
  mul x y := by rw [f.mul,g.mul]
  mono h := g.mono (f.mono h)

theorem Map.cast (g : Map R) (n : Nat) : g.f (natCast n) = natCast n := by
  induction n with
  | zero => exact g.zero
  | succ n ih => rw [natCast,g.add,ih,g.one]

def pullSpectral (g : Map R) (φ : SpectralPoint R) : SpectralPoint R where
  val x := φ.val (g.f x)
  rounded _ := φ.rounded _
  mono h := φ.mono (g.mono h)
  nat n := by rw [g.cast,φ.nat]
  add x y := by rw [g.add,φ.add]
  mul x y := by rw [g.mul,φ.mul]

theorem pull_id (φ : SpectralPoint R) : pullSpectral (Map.ident R) φ = φ := rfl

theorem pull_comp (g f : Map R) (φ : SpectralPoint R) :
    pullSpectral (g.comp f) φ = pullSpectral f (pullSpectral g φ) := rfl

theorem cut_eq {a b : UpperSet} (h : Below a b) (k : Below b a) : a = b :=
  funext fun _ => propext ⟨fun v => k v,fun v => h v⟩

theorem all_spectral_invariant (g : Map R) (h : ∀ x, R x (g.f x) ∧ R (g.f x) x)
    (φ : SpectralPoint R) : pullSpectral g φ = φ := by
  have e : (pullSpectral g φ).val = φ.val :=
    funext fun x => cut_eq (φ.mono (h x).2) (φ.mono (h x).1)
  cases φ
  cases k : pullSpectral g _ <;> rw [k] at e
  cases e
  rfl

theorem separated (p : StrassenPreorder R) {x y : S} (h : ¬ subexpLe R x y) :
    ∃ φ : SpectralPoint R, φ.val y ≠ φ.val x := by
  obtain ⟨φ,_,hn⟩ := subexp_separation p h
  exact ⟨φ,fun e => hn (by unfold SpectralPoint.order; rw [e]; exact fun _ a => a)⟩

theorem non_invariant_iff_incomparable (p : StrassenPreorder R) (g : Map R) :
    (∃ φ : SpectralPoint R, ∃ x, φ.val (g.f x) ≠ φ.val x) ↔
      ∃ x, ¬ subexpLe R x (g.f x) ∨ ¬ subexpLe R (g.f x) x := by
  constructor
  · rintro ⟨φ,x,h⟩
    refine ⟨x,Classical.or_iff_not_imp_left.mpr fun a b => ?_⟩
    exact h (cut_eq (subexp_sound p b φ) (subexp_sound p (Classical.byContradiction a) φ))
  · rintro ⟨x,h|h⟩
    · obtain ⟨φ,k⟩ := separated p h
      exact ⟨φ,x,k⟩
    · obtain ⟨φ,k⟩ := separated p h
      exact ⟨φ,x,Ne.symm k⟩

def iterate (f : S → S) (x : S) : Nat → S
  | 0 => x
  | n+1 => f (iterate f x n)

theorem periodic_criterion (p : StrassenPreorder R) (g : Map R)
    (fin : ∀ x, ∃ n, iterate g.f x (n+1) = x) :
    (∃ φ : SpectralPoint R, pullSpectral g φ ≠ φ) ↔
      ∃ x, ¬ subexpLe R x (g.f x) := by
  constructor
  · rintro ⟨φ,h⟩
    apply Classical.byContradiction
    intro no
    have step (x : S) : φ.order x (g.f x) :=
      (subexp_duality p).mp (Classical.byContradiction fun k => no ⟨x,k⟩) φ
    have eq (x : S) : φ.val (g.f x) = φ.val x := by
      obtain ⟨n,hn⟩ := fin x
      have path (i : Nat) : φ.order (g.f x) (iterate g.f x (i+1)) := by
        induction i with
        | zero => exact (φ.preorder p).refl _
        | succ i ih => exact (φ.preorder p).trans ih (step _)
      have last := path n
      rw [hn] at last
      exact cut_eq last (step x)
    apply h
    have e : (pullSpectral g φ).val = φ.val := funext eq
    generalize pullSpectral g φ = ψ at *
    cases φ
    cases ψ
    cases e
    rfl
  · rintro ⟨x,h⟩
    obtain ⟨φ,k⟩ := separated p h
    exact ⟨φ,fun e => k (congrArg (fun ψ : SpectralPoint R => ψ.val x) e)⟩


/-- Maximal among stable extensions. Totality is a separate issue. -/
theorem stable_extension (p : StrassenPreorder R) (g : Map R) :
    ∃ M, StrassenPreorder M ∧ Incl R M ∧ (∀ x y, M x y → M (g.f x) (g.f y)) ∧
      ∀ T, StrassenPreorder T → (∀ x y, T x y → T (g.f x) (g.f y)) → Incl M T → Incl T M := by
  let rel := fun (A : S × S → Prop) a b => A (a,b)
  let P := fun A => StrassenPreorder (rel A) ∧ ∀ x y, rel A x y → rel A (g.f x) (g.f y)
  have closed : ∀ C, (∃ B, C B) → Chain C → (∀ B, C B → P B) → P (join C) := by
    rintro C ⟨B,hb⟩ ch all
    have b := (all B hb).1
    refine ⟨⟨fun x => ⟨B,hb,b.refl x⟩,?_,?_,?_,?_,fun x => ⟨B,hb,b.bot x⟩,?_⟩,?_⟩
    · rintro x y z ⟨D,d,h⟩ ⟨E,e,k⟩
      rcases ch d e with s|s
      · exact ⟨E,e,(all E e).1.trans (y := y) (s h) k⟩
      · exact ⟨D,d,(all D d).1.trans (y := y) h (s k)⟩
    · rintro x y ⟨D,d,h⟩ z
      exact ⟨D,d,(all D d).1.add (x := x) (y := y) h z⟩
    · rintro x y ⟨D,d,h⟩ z
      exact ⟨D,d,(all D d).1.mul (x := x) (y := y) h z⟩
    · intro m n
      exact ⟨fun ⟨D,d,h⟩ => (all D d).1.nat.mp h,fun h => ⟨B,hb,b.nat.mpr h⟩⟩
    · intro x hx
      obtain ⟨r,h,k⟩ := b.arch x hx
      exact ⟨r,⟨B,hb,h⟩,⟨B,hb,k⟩⟩
    · rintro x y ⟨D,d,h⟩
      exact ⟨D,d,(all D d).2 x y h⟩
  obtain ⟨M,m,inc,mx⟩ := zorn_preorder P closed (fun t => R t.1 t.2) ⟨p,fun _ _ h => g.mono h⟩
  exact ⟨rel M,m.1,fun x y => @inc (x,y),m.2,fun T t k i x y h =>
    mx (fun v => T v.1 v.2) ⟨t,k⟩ (fun v => @i v.1 v.2) (x := (x,y)) h⟩

/-- Forcing all orbit identifications is feasible precisely at fixed points. -/
theorem fixed_iff_extension (p : StrassenPreorder R) (g : Map R) :
    (∃ φ : SpectralPoint R, ∀ x, φ.val (g.f x) = φ.val x) ↔
      ∃ T, StrassenPreorder T ∧ Incl R T ∧ ∀ x, T x (g.f x) ∧ T (g.f x) x := by
  constructor
  · rintro ⟨φ,h⟩
    refine ⟨φ.order,φ.preorder p,fun _ _ e => φ.mono e,fun x => ?_⟩
    unfold SpectralPoint.order
    rw [h x]
    exact ⟨fun _ t => t,fun _ t => t⟩
  · rintro ⟨T,t,i,h⟩
    obtain ⟨M,m,k⟩ := exists_maximal t
    let φ : SpectralPoint R := ofTotal m.1 (maximal_total m) (fun _ _ e => k (i e))
    refine ⟨φ,fun x => ?_⟩
    exact cut_eq (cut_mono m.1 (k (h x).2)) (cut_mono m.1 (k (h x).1))

namespace Exchange

structure Pair where
  a : Nat
  b : Nat
  live : a = 0 ↔ b = 0

theorem pairEq {x y : Pair} (h : x.a = y.a) (k : x.b = y.b) : x = y := by
  cases x; cases y; congr

instance : StrassenSemiring Pair where
  zero := ⟨0,0,Iff.rfl⟩
  one := ⟨1,1,Iff.rfl⟩
  add x y := ⟨x.a+y.a,x.b+y.b, by simp [Nat.add_eq_zero_iff,x.live,y.live]⟩
  mul x y := ⟨x.a*y.a,x.b*y.b, by simp [Nat.mul_eq_zero,x.live,y.live]⟩
  add_assoc _ _ _ := pairEq (Nat.add_assoc ..) (Nat.add_assoc ..)
  add_comm _ _ := pairEq (Nat.add_comm ..) (Nat.add_comm ..)
  add_zero _ := pairEq rfl rfl
  mul_assoc _ _ _ := pairEq (Nat.mul_assoc ..) (Nat.mul_assoc ..)
  mul_comm _ _ := pairEq (Nat.mul_comm ..) (Nat.mul_comm ..)
  mul_one _ := pairEq (Nat.mul_one _) (Nat.mul_one _)
  mul_zero _ := pairEq rfl rfl
  distrib _ _ _ := pairEq (Nat.mul_add ..) (Nat.mul_add ..)

def le (x y : Pair) := x.a ≤ y.a ∧ x.b ≤ y.b
def first (x y : Pair) := x.a ≤ y.a

theorem diag (n : Nat) : natCast n = (⟨n,n,Iff.rfl⟩ : Pair) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natCast,ih]; rfl

theorem ordered : StrassenPreorder le where
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans h k := ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2 k.2⟩
  add h _ := ⟨Nat.add_le_add_right h.1 _,Nat.add_le_add_right h.2 _⟩
  mul h _ := ⟨Nat.mul_le_mul_right _ h.1,Nat.mul_le_mul_right _ h.2⟩
  nat := by intro m n; simp [le,diag]
  bot _ := ⟨Nat.zero_le _,Nat.zero_le _⟩
  arch := by
    intro x h
    have ha : x.a ≠ 0 := fun e => h (pairEq e (x.live.mp e))
    have hb : x.b ≠ 0 := fun e => ha (x.live.mpr e)
    refine ⟨x.a+x.b+1,?_,?_⟩ <;> rw [diag]
    · change 1 ≤ (_+1)*x.a ∧ 1 ≤ (_+1)*x.b
      exact ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega)⟩
    · unfold le; dsimp; omega

theorem linear : StrassenPreorder first where
  refl _ := Nat.le_refl _
  trans h k := Nat.le_trans h k
  add h _ := Nat.add_le_add_right h _
  mul h _ := Nat.mul_le_mul_right _ h
  nat := by intro m n; simp [first,diag]
  bot _ := Nat.zero_le _
  arch := by
    intro x h
    obtain ⟨r,a,b⟩ := ordered.arch x h
    exact ⟨r,a.1,b.1⟩

def swap : Map le where
  f x := ⟨x.b,x.a,x.live.symm⟩
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := ⟨h.2,h.1⟩

theorem involution (x : Pair) : swap.f (swap.f x) = x := rfl
def X : Pair := ⟨2,1,by decide⟩

theorem gap : ¬ subexpLe le X (swap.f X) := by
  let φ : SpectralPoint le := ofTotal linear (fun _ _ => Nat.le_total ..) (fun _ _ h => h.1)
  intro h
  have bad : Below (Cut first (natCast 2)) (Cut first (natCast 1)) :=
    fun _ t => cut_mono linear (x := natCast 2) (y := X) (by rw [diag]; exact Nat.le_refl _)
      (subexp_sound ordered h φ
        (cut_mono linear (x := swap.f X) (y := natCast 1) (by rw [diag]; exact Nat.le_refl _) t))
  rw [cut_nat linear,cut_nat linear] at bad
  exact Rat.lt_irrefl (bad (q := 2) (by unfold integerCut; decide +kernel))

theorem moved : ∃ φ : SpectralPoint le, φ.order (swap.f X) X ∧ ¬ φ.order X (swap.f X) :=
  subexp_separation ordered gap

theorem no_fixed (φ : SpectralPoint le) : φ.val (swap.f X) ≠ φ.val X := by
  intro e
  let p := φ.preorder ordered
  have h : φ.order (swap.f X) X := by unfold SpectralPoint.order; rw [e]; exact fun _ t => t
  have k : φ.order X (swap.f X) := by unfold SpectralPoint.order; rw [e]; exact fun _ t => t
  have bad : φ.order (natCast 9) (natCast 8) :=
    p.times (p.plus h X) (p.add k (swap.f X))
  exact (by decide : ¬ (9 : Nat) ≤ 8) (p.nat.mp bad)
end Exchange

section Matrices
open Lean.Grind
variable {K I J : Type} [Field K]

/-- Each generator is a reversible batch of elementary row or column operations. -/
inductive RowCol : (I → J → K) → (I → J → K) → Prop where
  | refl (A) : RowCol A A
  | trans {A B C} : RowCol A B → RowCol B C → RowCol A C
  | row (A : I → J → K) (i : I) (a b : I → K)
      (ha : ∀ r, a r ≠ 0) (hb : b i = 0) :
      RowCol A (fun r s => a r * A r s + b r * A i s)
  | col (A : I → J → K) (j : J) (b : J → K) (hb : b j = 0) :
      RowCol A (fun r s => A r s + b s * A r j)

def Bits (A : I → J → K) := ∀ i j, A i j = 0 ∨ A i j = 1



def Clean (A : I → J → K) (rows : List I) :=
  ∀ i, i ∉ rows → ∀ j, (A i j = 0 ∨ A i j = 1) ∧
    (A i j ≠ 0 → ∀ k ∈ rows, A k j = 0)

theorem matrix_step (rows : List I) (A : I → J → K) (h : Clean A rows) :
    ∃ B, RowCol A B ∧ Bits B := by
  classical
  induction rows generalizing A with
  | nil => exact ⟨A,.refl _,fun i j => (h i (by simp) j).1⟩
  | cons i rows ih =>
    by_cases z : ∀ j, A i j = 0
    · apply ih A
      intro k hk j
      by_cases e : k = i
      · subst k; simp [z]
      have p := h k (by simp [e,hk]) j
      exact ⟨p.1,fun t l hl => p.2 t l (by simp [hl])⟩
    obtain ⟨j,hj⟩ := Classical.not_forall.mp z
    let a := fun k => if k = i then (A i j)⁻¹ else 1
    let b := fun k => if k = i then 0 else -(A k j * (A i j)⁻¹)
    let B := fun k l => a k * A k l + b k * A i l
    have ab : RowCol A B := by
      apply RowCol.row A i a b
      · intro k
        have := Field.mul_inv_cancel hj
        unfold a; split <;> grind
      · simp [b]
    have bij : B i j = 1 := by
      have := Field.mul_inv_cancel hj
      simp only [B,a,b,ite_true]; grind
    have other (k) (hk : k ≠ i) : B k j = 0 := by
      have := Field.mul_inv_cancel hj
      simp only [B,a,b,hk]; grind
    let c := fun l => if l = j then 0 else -B i l
    let C := fun k l => B k l + c l * B k j
    have bc : RowCol B C := RowCol.col B j c (by simp [c])
    have same (k) (hk : k ≠ i) (l) : C k l = B k l := by
      unfold C; rw [other k hk]; grind
    have pivot (l) : C i l = if l = j then 1 else 0 := by
      unfold C c; rw [bij]; split <;> grind
    suffices clean : Clean C rows by
      obtain ⟨D,d,t⟩ := ih C clean
      exact ⟨D,.trans (.trans ab bc) d,t⟩
    intro k hk l
    by_cases e : k = i
    · subst k
      rw [pivot]
      split
      · subst l
        refine ⟨.inr rfl,fun _ r hr => ?_⟩
        have ne : r ≠ i := by grind
        rw [same r ne,other r ne]
      · exact ⟨.inl rfl,fun ne => False.elim (ne rfl)⟩
    have old := h k (by simp [e,hk])
    have zero : A k j = 0 := Classical.byContradiction fun ne =>
      hj ((old j).2 ne i (by simp))
    rw [same k e]
    have keep : B k l = A k l := by simp only [B,a,b,e,zero]; grind
    rw [keep]
    refine ⟨(old l).1,fun ne r hr => ?_⟩
    have v := (old l).2 ne
    have u := v i (by simp)
    have w := v r (by simp [hr])
    by_cases er : r = i
    · subst r
      rw [pivot]; split <;> grind
    rw [same r er]
    unfold B; grind

theorem matrix_normal {m n : Nat} (A : Fin m → Fin n → K) :
    ∃ B, RowCol A B ∧ Bits B :=
  matrix_step (List.finRange m) A (by intro i hi; simp at hi)

structure Twist (K : Type) [Field K] where
  f : K → K
  zero : f 0 = 0
  one : f 1 = 1
  plus : ∀ x y, f (x+y) = f x + f y
  times : ∀ x y, f (x*y) = f x * f y
  inj : ∀ {x y}, f x = f y → x = y
  nz : ∀ {x}, x ≠ 0 → f x ≠ 0

def twistMat (σ : Twist K) (A : I → J → K) := fun i j => σ.f (A i j)

theorem matrix_twist (σ : Twist K) {A B : I → J → K} (h : RowCol A B) :
    RowCol (twistMat σ A) (twistMat σ B) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h k => exact .trans h k
  | row A i a b ha hb =>
    unfold twistMat
    simp only [σ.plus,σ.times]
    exact
      RowCol.row (twistMat σ A) i (fun r => σ.f (a r)) (fun r => σ.f (b r))
        (fun r => σ.nz (ha r)) (by rw [hb,σ.zero])
  | col A j b hb =>
    unfold twistMat
    simp only [σ.plus,σ.times]
    exact
      RowCol.col (twistMat σ A) j (fun s => σ.f (b s)) (by rw [hb,σ.zero])

theorem matrix_invariant {m n : Nat} (σ : Twist K) (encode : (Fin m → Fin n → K) → S)
    (localGL : ∀ A B, RowCol A B → R (encode A) (encode B) ∧ R (encode B) (encode A))
    (φ : SpectralPoint R) (A) : φ.val (encode (twistMat σ A)) = φ.val (encode A) := by
  obtain ⟨B,h,k⟩ := matrix_normal A
  have eq : twistMat σ B = B := by
    funext i j; unfold twistMat; rcases k i j with e|e <;> rw [e] <;> simp only [σ.zero,σ.one]
  have t := matrix_twist σ h
  rw [eq] at t
  have val (U) (p : RowCol U B) := cut_eq (φ.mono (localGL U B p).1) (φ.mono (localGL U B p).2)
  exact (val _ t).trans (val _ h).symm


/-- Row-major order. A binary tensor is a pair of such slices. -/
structure Q (K : Type) where
  a : K
  b : K
  c : K
  d : K
abbrev Cube (K : Type) := Q K × Q K

def det (A : Q K) := A.a*A.d - A.b*A.c
def mix (x y : K) (A B : Q K) : Q K :=
  ⟨x*A.a+y*B.a,x*A.b+y*B.b,x*A.c+y*B.c,x*A.d+y*B.d⟩
def left (M A : Q K) : Q K :=
  ⟨M.a*A.a+M.b*A.c,M.a*A.b+M.b*A.d,M.c*A.a+M.d*A.c,M.c*A.b+M.d*A.d⟩
def right (M A : Q K) : Q K :=
  ⟨M.a*A.a+M.b*A.b,M.c*A.a+M.d*A.b,M.a*A.c+M.b*A.d,M.c*A.c+M.d*A.d⟩

inductive Orbit : Cube K → Cube K → Prop where
  | refl (x) : Orbit x x
  | trans {x y z} : Orbit x y → Orbit y z → Orbit x z
  | l (A B M : Q K) (h : det M ≠ 0) : Orbit (A,B) (left M A,left M B)
  | r (A B M : Q K) (h : det M ≠ 0) : Orbit (A,B) (right M A,right M B)
  | s (A B M : Q K) (h : det M ≠ 0) :
      Orbit (A,B) (mix M.a M.b A B,mix M.c M.d A B)

def bit (x : K) := x = 0 ∨ x = 1
def binary (A : Q K) := bit A.a ∧ bit A.b ∧ bit A.c ∧ bit A.d
def Normal (x : Cube K) := ∃ y, Orbit x y ∧ binary y.1 ∧ binary y.2
def E (K : Type) [Field K] : Q K := ⟨1,0,0,0⟩
def Z (K : Type) [Field K] : Q K := ⟨0,0,0,0⟩

theorem Orbit.back {x y : Cube K} (h : Orbit x y) (k : Normal y) : Normal x := by
  obtain ⟨z,a,b⟩ := k
  exact ⟨z,.trans h a,b⟩

omit [Field K] in
theorem qeq {A B : Q K} (a : A.a = B.a) (b : A.b = B.b) (c : A.c = B.c)
    (d : A.d = B.d) : A = B := by cases A; cases B; congr

theorem scaleBit (x : K) : ∃ u : K, u ≠ 0 ∧ bit (u*x) := by
  by_cases h : x = 0
  · exact ⟨1,by grind,.inl (by grind)⟩
  have := Field.mul_inv_cancel h
  exact ⟨x⁻¹,by grind,.inr (by grind)⟩

theorem cross (a b c d : K) (hb : bit b) (hc : bit c) (hd : bit d) :
    Normal (E K,⟨a,b,c,d⟩) := by
  apply (Orbit.s _ _ ⟨1,0,-a,1⟩ (by unfold det; dsimp; grind)).back
  refine ⟨_,.refl _,?_⟩
  simp only [binary,mix,E,bit]
  unfold bit at *
  grind

theorem lastSlice (B : Q K) : Normal (E K,B) := by
  obtain ⟨a,b,c,d⟩ := B
  by_cases h : d = 0
  · obtain ⟨u,hu,bu⟩ := scaleBit b
    obtain ⟨v,hv,cv⟩ := scaleBit c
    apply (Orbit.l _ _ ⟨1,0,0,v⟩ (by unfold det; dsimp; grind)).back
    apply (Orbit.r _ _ ⟨1,0,0,u⟩ (by unfold det; dsimp; grind)).back
    have eq : ∀ A : Q K, right ⟨1,0,0,u⟩ (left ⟨1,0,0,v⟩ A) =
        ⟨A.a,u*A.b,v*A.c,u*v*A.d⟩ := by
      intro A; apply qeq <;> simp only [left,right] <;> grind
    rw [eq,eq]
    have e : (⟨1,u*0,v*0,u*v*0⟩ : Q K) = E K := by
      apply qeq <;> simp only [E] <;> grind
    rw [show (⟨(E K).a,u*(E K).b,v*(E K).c,u*v*(E K).d⟩ : Q K) = E K from e]
    exact cross _ _ _ _ bu cv (.inl (by grind))
  have inv := Field.mul_inv_cancel h
  let M : Q K := ⟨1,-b*d⁻¹,0,d⁻¹⟩
  let N : Q K := ⟨1,-c*d⁻¹,0,1⟩
  apply (Orbit.l _ _ M (by simp only [det,M]; grind)).back
  apply (Orbit.r _ _ N (by simp only [det,N]; grind)).back
  have eq : right N (left M (E K)) = E K := by
    apply qeq <;> simp only [right,left,M,N,E] <;> grind
  rw [eq]
  apply cross
  · left; simp only [left,M,N]; grind
  · left; simp only [left,M,N]; grind
  · right; simp only [left,M,N]; grind


theorem pivot (a b c d : K) (B : Q K) (ha : a ≠ 0)
    (h : a*d-b*c = 0 ∨ B = Z K) : Normal (⟨a,b,c,d⟩,B) := by
  have inv := Field.mul_inv_cancel ha
  let M : Q K := ⟨a⁻¹,0,-c,a⟩
  let N : Q K := ⟨1,0,-b,a⟩
  apply (Orbit.l _ _ M (by simp only [det,M]; grind)).back
  apply (Orbit.r _ _ N (by simp only [det,N]; grind)).back
  let t := a*(a*d-b*c)
  have eq : right N (left M ⟨a,b,c,d⟩) = ⟨1,0,0,t⟩ := by
    apply qeq <;> simp only [right,left,M,N,t] <;> grind
  rw [eq]
  rcases h with h|h
  · rw [show t = 0 by unfold t; grind]
    exact lastSlice _
  subst B
  obtain ⟨u,hu,bu⟩ := scaleBit t
  apply (Orbit.l _ _ ⟨1,0,0,u⟩ (by simp only [det]; grind)).back
  refine ⟨_,.refl _,?_⟩
  simp only [binary,bit,left,right,M,N,Z]
  unfold bit at bu
  grind

theorem reduce (A B : Q K) (ha : A ≠ Z K) (h : det A = 0 ∨ B = Z K) :
    Normal (A,B) := by
  obtain ⟨a,b,c,d⟩ := A
  simp only [det] at h
  let P : Q K := ⟨0,1,1,0⟩
  have hp : det P ≠ 0 := by simp only [det,P]; grind
  have l (x y z w : K) : left P ⟨x,y,z,w⟩ = ⟨z,w,x,y⟩ := by
    apply qeq <;> simp only [left,P] <;> grind
  have r (x y z w : K) : right P ⟨x,y,z,w⟩ = ⟨y,x,w,z⟩ := by
    apply qeq <;> simp only [right,P] <;> grind
  have lz : left P (Z K) = Z K := l ..
  have rz : right P (Z K) = Z K := r ..
  by_cases ea : a = 0
  · by_cases eb : b = 0
    · apply (Orbit.l _ _ P hp).back
      rw [l]
      by_cases ec : c = 0
      · have ed : d ≠ 0 := by intro e; apply ha; subst a b c d; rfl
        apply (Orbit.r _ _ P hp).back
        rw [r]
        exact pivot _ _ _ _ _ ed (by grind)
      exact pivot _ _ _ _ _ ec (by grind)
    apply (Orbit.r _ _ P hp).back
    rw [r]
    exact pivot _ _ _ _ _ eb (by grind)
  exact pivot _ _ _ _ _ ea h

theorem singular (A B : Q K) (h : det A = 0) : Normal (A,B) := by
  by_cases e : A = Z K
  · subst A
    by_cases f : B = Z K
    · subst B; exact ⟨_,.refl _,by simp [binary,Z,bit]⟩
    apply (Orbit.s _ _ ⟨0,1,1,0⟩ (by simp only [det]; grind)).back
    have a : mix 0 1 (Z K) B = B := by apply qeq <;> simp only [mix,Z] <;> grind
    have b : mix 1 0 (Z K) B = Z K := by apply qeq <;> simp only [mix,Z] <;> grind
    rw [a,b]
    exact reduce _ _ f (.inr rfl)
  exact reduce _ _ e (.inl h)

/-- Required only for a nonsingular leading slice. -/
def Quadratics (K : Type) [Field K] := ∀ a b c : K, a ≠ 0 → ∃ t, a*t*t+b*t+c = 0

theorem cube_normal (split : Quadratics K) (x : Cube K) : Normal x := by
  obtain ⟨A,B⟩ := x
  by_cases e : det A = 0
  · exact singular _ _ e
  obtain ⟨t,ht⟩ := split (det A) (A.a*B.d+B.a*A.d-A.b*B.c-B.b*A.c) (det B) e
  apply (Orbit.s _ _ ⟨t,1,1,0⟩ (by simp only [det]; grind)).back
  apply singular
  simp only [det,mix] at ht ⊢
  grind


def tq (σ : Twist K) (A : Q K) : Q K := ⟨σ.f A.a,σ.f A.b,σ.f A.c,σ.f A.d⟩
def tc (σ : Twist K) (x : Cube K) : Cube K := (tq σ x.1,tq σ x.2)

theorem orbit_twist (σ : Twist K) {x y : Cube K} (h : Orbit x y) :
    Orbit (tc σ x) (tc σ y) := by
  have unit (M : Q K) (hm : det M ≠ 0) : det (tq σ M) ≠ 0 := by
    simp only [det,tq] at *
    intro e
    have eq : σ.f (M.a*M.d) = σ.f (M.b*M.c) := by rw [σ.times,σ.times]; grind
    have := σ.inj eq
    grind
  induction h with
  | refl => exact .refl _
  | trans _ _ a b => exact .trans a b
  | l A B M hm =>
    simpa only [tc,tq,left,σ.plus,σ.times] using Orbit.l (tq σ A) (tq σ B) _ (unit M hm)
  | r A B M hm =>
    simpa only [tc,tq,right,σ.plus,σ.times] using Orbit.r (tq σ A) (tq σ B) _ (unit M hm)
  | s A B M hm =>
    simpa only [tc,tq,mix,σ.plus,σ.times] using Orbit.s (tq σ A) (tq σ B) _ (unit M hm)

theorem cube_common (split : Quadratics K) (σ : Twist K) (x : Cube K) :
    ∃ y, Orbit x y ∧ Orbit (tc σ x) y := by
  obtain ⟨y,h,a,b⟩ := cube_normal split x
  have fixed (A : Q K) (e : binary A) : tq σ A = A := by
    have f (v : K) (g : bit v) : σ.f v = v := by
      rcases g with g|g <;> rw [g] <;> simp only [σ.zero,σ.one]
    exact qeq (f _ e.1) (f _ e.2.1) (f _ e.2.2.1) (f _ e.2.2.2)
  have t := orbit_twist σ h
  have ey : tc σ y = y := by unfold tc; rw [fixed _ a,fixed _ b]
  rw [ey] at t
  exact ⟨y,h,t⟩

theorem cube_invariant (split : Quadratics K) (σ : Twist K) (encode : Cube K → S)
    (localGL : ∀ A B, Orbit A B → R (encode A) (encode B) ∧ R (encode B) (encode A))
    (φ : SpectralPoint R) (x) : φ.val (encode (tc σ x)) = φ.val (encode x) := by
  obtain ⟨y,a,b⟩ := cube_common split σ x
  have val (U) (p : Orbit U y) := cut_eq (φ.mono (localGL U y p).1) (φ.mono (localGL U y p).2)
  exact (val _ b).trans (val _ a).symm

end Matrices
end ATG.Arithmetic.FrobeniusInvariance
