import Std

/-! Strassen existence via cancellation, maximal extension and rounded rational cuts.
All orders are relations. In particular we never quotient by an order-equivalence. -/
namespace ATG.Core.StrassenExistence

set_option maxHeartbeats 1000000
universe u

section Choice
variable {α : Type u}

def Sub (A B : α → Prop) := ∀ ⦃x⦄, A x → B x
def Chain (C : (α → Prop) → Prop) :=
  ∀ ⦃A B⦄, C A → C B → Sub A B ∨ Sub B A
def join (C : (α → Prop) → Prop) (x : α) := ∃ A, C A ∧ A x

theorem Sub.trans {A B D : α → Prop} (h : Sub A B) (g : Sub B D) : Sub A D :=
  fun _ hx => g (h hx)

private inductive Tower (A : α → Prop) (f : (α → Prop) → α → Prop) :
    (α → Prop) → Prop where
  | start : Tower A f A
  | step {B} : Tower A f B → Tower A f (f B)
  | limit {C} : (∃ B, C B) → Chain C → (∀ B, C B → Tower A f B) → Tower A f (join C)

/-- An inflationary choice of successor generates a chain, even without monotonicity. -/
private theorem tower_chain (A : α → Prop) (f : (α → Prop) → α → Prop)
    (inc : ∀ B, Sub B (f B)) : Chain (Tower A f) := by
  let T := Tower A f
  let good := fun B => ∀ D, T D → Sub D B ∨ Sub (f B) D
  have base : ∀ B, T B → Sub A B := by
    intro B h
    induction h with
    | start => exact fun _ hx => hx
    | step _ ih => exact ih.trans (inc _)
    | limit ne _ _ ih =>
      obtain ⟨D,hD⟩ := ne
      exact fun _ hx => ⟨D,hD,ih D hD hx⟩
  have eqSub : ∀ {B D : α → Prop}, Sub B D → Sub D B → B = D :=
    fun h g => funext fun _ => propext ⟨@h _,@g _⟩
  have build (B) (hb : T B)
      (pre : ∀ D, T D → Sub D B → D = B ∨ Sub (f D) B) : good B := by
    intro D hd
    induction hd with
    | start => exact .inl (base B hb)
    | @step E he ih =>
      rcases ih with h|h
      · rcases pre E he h with rfl|g
        · exact .inr (fun _ hx => hx)
        · exact .inl g
      · exact .inr (h.trans (inc _))
    | @limit C _ _ _ ih =>
      by_cases h : Sub (join C) B
      · exact .inl h
      apply Or.inr
      intro x hx
      apply Classical.byContradiction
      intro no
      apply h
      rintro z ⟨E,he,hz⟩
      exact (ih E he).elim (fun s => s hz) (fun s => False.elim (no ⟨E,he,s hx⟩))
  have pre : ∀ B, T B → ∀ D, T D → Sub D B → D = B ∨ Sub (f D) B := by
    intro B hb
    induction hb with
    | start => exact fun D hd h => .inl (eqSub h (base D hd))
    | @step E he ih =>
      intro D hd h
      rcases build E he ih D hd with s|s
      · rcases ih D hd s with rfl|g
        · exact .inr (fun _ hx => hx)
        · exact .inr (g.trans (inc _))
      · exact .inl (eqSub h s)
    | @limit C _ _ ht ih =>
      intro D hd h
      by_cases g : Sub (join C) D
      · exact .inl (eqSub h g)
      apply Or.inr
      intro x hx
      apply Classical.byContradiction
      intro no
      apply g
      rintro z ⟨E,he,hz⟩
      rcases build E (ht E he) (ih E he) D hd with s|s
      · rcases ih E he D hd s with rfl|t
        · exact hz
        · exact False.elim (no ⟨E,he,t hx⟩)
      · exact s (inc E hz)
  intro B D hb hd
  exact (build B hb (pre B hb) D hd).symm.imp ((inc B).trans ·) id

theorem zorn_preorder (P : (α → Prop) → Prop)
    (closed : ∀ C, (∃ B, C B) → Chain C → (∀ B, C B → P B) → P (join C))
    (A) (ha : P A) :
    ∃ M, P M ∧ Sub A M ∧ ∀ D, P D → Sub M D → Sub D M := by
  classical
  have next (B : α → Prop) : ∃ D, Sub B D ∧ (P B → P D) ∧
      (Sub D B → ∀ E, P E → Sub B E → Sub E B) := by
    by_cases h : ∃ E, P E ∧ Sub B E ∧ ¬ Sub E B
    · obtain ⟨E,p,s,t⟩ := h
      exact ⟨E,s,fun _ => p,fun g => False.elim (t g)⟩
    · exact ⟨B,fun _ hx => hx,id,fun _ E p s => Classical.byContradiction
        fun t => h ⟨E,p,s,t⟩⟩
  let f B := Classical.choose (next B)
  have spec := fun B => Classical.choose_spec (next B)
  have ok : ∀ B, Tower A f B → P B := by
    intro B hb
    induction hb with
    | start => exact ha
    | step _ ih => exact (spec _).2.1 ih
    | limit ne ch _ ih => exact closed _ ne ch ih
  have top : Tower A f (join (Tower A f)) :=
    .limit ⟨A,.start⟩ (tower_chain A f fun B => (spec B).1) (fun _ h => h)
  exact ⟨_,ok _ top,fun _ hx => ⟨A,.start,hx⟩,
    (spec _).2.2 (fun _ hx => ⟨_,.step top,hx⟩)⟩

theorem zorn (P : (α → Prop) → Prop)
    (closed : ∀ C, (∃ B, C B) → Chain C → (∀ B, C B → P B) → P (join C))
    (A) (ha : P A) :
    ∃ M, P M ∧ Sub A M ∧ ∀ D, P D → Sub M D → Sub D M :=
  zorn_preorder P closed A ha

end Choice

class StrassenSemiring (S : Type u) extends Zero S, One S, Add S, Mul S where
  add_assoc : ∀ a b c : S, a + b + c = a + (b + c)
  add_comm : ∀ a b : S, a + b = b + a
  add_zero : ∀ a : S, a + 0 = a
  mul_assoc : ∀ a b c : S, a * b * c = a * (b * c)
  mul_comm : ∀ a b : S, a * b = b * a
  mul_one : ∀ a : S, a * 1 = a
  mul_zero : ∀ a : S, a * 0 = 0
  distrib : ∀ a b c : S, a * (b + c) = a * b + a * c

open StrassenSemiring
variable {S : Type u} [StrassenSemiring S]
local instance : Std.Associative (α := S) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := S) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := S) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := S) (· * ·) := ⟨mul_comm⟩

theorem one_mul (x : S) : 1 * x = x := by rw [mul_comm,mul_one]
theorem zero_mul (x : S) : 0 * x = 0 := by rw [mul_comm,mul_zero]
theorem zero_add (x : S) : 0 + x = x := by rw [add_comm,add_zero]
theorem distR (x y z : S) : (x+y)*z = x*z+y*z := by
  rw [mul_comm,distrib,mul_comm z x,mul_comm z y]

def natCast : Nat → S
  | 0 => 0
  | n+1 => natCast n + 1

local notation "ι" => natCast (S := S)
theorem cast0 : ι 0 = 0 := rfl
theorem cast1 : ι 1 = 1 := zero_add _
theorem castAdd (m n : Nat) : ι (m+n) = ι m + ι n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [Nat.add_succ,natCast,ih,natCast,add_assoc]
theorem castMul (m n : Nat) : ι (m*n) = ι m * ι n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [Nat.mul_succ,castAdd,ih,natCast,distrib,mul_one]

abbrev Rel (S : Type u) := S → S → Prop
def Incl (R T : Rel S) := ∀ ⦃x y⦄, R x y → T x y
def Total (R : Rel S) := ∀ x y, R x y ∨ R y x

structure StrassenPreorder (R : Rel S) : Prop where
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  add : ∀ {x y}, R x y → ∀ z, R (x+z) (y+z)
  mul : ∀ {x y}, R x y → ∀ z, R (x*z) (y*z)
  nat : ∀ {m n}, R (ι m) (ι n) ↔ m ≤ n
  bot : ∀ x, R 0 x
  arch : ∀ x, x ≠ 0 → ∃ r, R 1 (ι r * x) ∧ R x (ι r)

variable {R T : Rel S} {x y z : S}
namespace StrassenPreorder
variable (p : StrassenPreorder R)
include p

theorem left (h : R x y) (a : S) : R (a*x) (a*y) := by
  rw [mul_comm a,mul_comm a]; exact p.mul h _
theorem plus (h : R x y) (a : S) : R (a+x) (a+y) := by
  rw [add_comm a,add_comm a]; exact p.add h _
theorem both {a b : S} (h : R x y) (g : R a b) : R (x+a) (y+b) :=
  p.trans (p.add h _) (p.plus g _)
theorem times {a b : S} (h : R x y) (g : R a b) : R (x*a) (y*b) :=
  p.trans (p.mul h _) (p.left g _)
theorem upper (x : S) : ∃ n, R x (ι n) := by
  by_cases h : x = 0
  · exact ⟨0,h ▸ p.bot _⟩
  obtain ⟨r,_,g⟩ := p.arch x h
  exact ⟨r,g⟩
theorem absurd10 (h : R 1 0) : False := by
  rw [← cast1,← cast0] at h
  exact Nat.not_succ_le_zero _ (p.nat.mp h)
theorem unit_ne : (1 : S) ≠ 0 := fun e => p.absurd10 (e ▸ p.refl 1)
theorem live (hx : x ≠ 0) (h : R x 0) : False := by
  obtain ⟨r,g,_⟩ := p.arch x hx
  have k := p.trans g (p.left h _)
  rw [mul_zero] at k
  exact p.absurd10 k
theorem nz (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  obtain ⟨r,h,_⟩ := p.arch x hx
  intro e
  have g := p.mul h y
  rw [one_mul,mul_assoc,e,mul_zero] at g
  exact p.live hy g

end StrassenPreorder

def Maximal (R : Rel S) :=
  StrassenPreorder R ∧ ∀ T, StrassenPreorder T → Incl R T → Incl T R

theorem exists_maximal (p : StrassenPreorder R) : ∃ M, Maximal M ∧ Incl R M := by
  let rel := fun (A : S × S → Prop) a b => A (a,b)
  let P := fun A => StrassenPreorder (rel A)
  have closed : ∀ C, (∃ B, C B) → Chain C → (∀ B, C B → P B) → P (join C) := by
    rintro C ⟨B,hb⟩ ch all
    have b := all B hb
    refine ⟨fun x => ⟨B,hb,b.refl x⟩,?_,?_,?_,?_,fun x => ⟨B,hb,b.bot x⟩,?_⟩
    · rintro x y z ⟨D,d,h⟩ ⟨E,e,g⟩
      rcases ch d e with s|s
      · exact ⟨E,e,(all E e).trans (y := y) (s h) g⟩
      · exact ⟨D,d,(all D d).trans (y := y) h (s g)⟩
    · rintro x y ⟨D,d,h⟩ z
      exact ⟨D,d,(all D d).add (x := x) (y := y) h z⟩
    · rintro x y ⟨D,d,h⟩ z
      exact ⟨D,d,(all D d).mul (x := x) (y := y) h z⟩
    · intro m n
      exact ⟨fun ⟨D,d,h⟩ => (all D d).nat.mp h,fun h => ⟨B,hb,b.nat.mpr h⟩⟩
    · intro x hx
      obtain ⟨r,h,g⟩ := b.arch x hx
      exact ⟨r,⟨B,hb,h⟩,⟨B,hb,g⟩⟩
  obtain ⟨M,m,inc,mx⟩ := zorn_preorder P closed (fun t => R t.1 t.2) p
  exact ⟨rel M,⟨m,fun T t i x y h =>
    mx (fun v => T v.1 v.2) t (fun v => @i v.1 v.2) (x := (x,y)) h⟩,
    fun x y => @inc (x,y)⟩

/- Cancellation in two steps. Neither cancellation rule is assumed of R. -/
def shift (R : Rel S) : Rel S := fun a b => ∃ c, R (a+c) (b+c)
def scale (R : Rel S) : Rel S := fun a b => ∃ c, c ≠ 0 ∧ R (c*a) (c*b)
def AddCancel (R : Rel S) := ∀ ⦃a b c⦄, R (a+c) (b+c) → R a b
def MulCancel (R : Rel S) := ∀ ⦃a b c⦄, c ≠ 0 → R (c*a) (c*b) → R a b

theorem shift_inc : Incl R (shift R) := fun _ _ h => ⟨0,by rwa [add_zero,add_zero]⟩
theorem scale_inc (p : StrassenPreorder R) : Incl R (scale R) :=
  fun _ _ h => ⟨1,p.unit_ne,by rwa [one_mul,one_mul]⟩

theorem shift_cancel : AddCancel (shift R) := by
  rintro a b c ⟨d,h⟩
  exact ⟨c+d,by rwa [← add_assoc,← add_assoc]⟩

private theorem amplify (p : StrassenPreorder R) (h : R (x+z) (y+z)) (n : Nat) :
    R (ι n * x + z) (ι n * y + z) := by
  induction n with
  | zero => rw [cast0,zero_mul,zero_mul]; exact p.refl _
  | succ n ih =>
    rw [natCast,distR,distR,one_mul,one_mul,add_assoc,add_assoc]
    exact p.trans (p.plus h _) (by
      rw [add_comm y z,← add_assoc,← add_assoc]
      exact p.add ih _)

private theorem noLoss (p : StrassenPreorder R) {m : Nat} (h : R (ι (m+1)+z) (ι m+z)) :
    False := by
  obtain ⟨k,hk⟩ := p.upper z
  have g := p.trans (p.both (p.refl _) (p.bot z))
    (p.trans (amplify p h (k+1)) (p.plus hk _))
  rw [add_zero,← castMul,← castMul,← castAdd] at g
  have e := p.nat.mp g
  rw [Nat.mul_succ] at e
  omega

theorem shift_order (p : StrassenPreorder R) : StrassenPreorder (shift R) := by
  refine ⟨fun x => shift_inc (p.refl x),?_,?_,?_,?_,fun x => shift_inc (p.bot x),?_⟩
  · rintro a b c ⟨d,h⟩ ⟨e,g⟩
    refine ⟨d+e,?_⟩
    rw [← add_assoc,← add_assoc]
    exact p.trans (p.add h e) (by
      rw [show b+d+e = b+e+d by ac_rfl,show c+d+e = c+e+d by ac_rfl]
      exact p.add g d)
  · rintro a b ⟨d,h⟩ e
    exact ⟨d,by rw [add_assoc,add_assoc,add_comm e d,← add_assoc,← add_assoc]; exact p.add h e⟩
  · rintro a b ⟨d,h⟩ e
    exact ⟨d*e,by rw [← distR,← distR]; exact p.mul h _⟩
  · intro m n
    refine ⟨?_,fun h => shift_inc (p.nat.mpr h)⟩
    rintro ⟨d,h⟩
    exact Nat.le_of_not_lt fun g => noLoss p (m := n) (p.trans (p.add (p.nat.mpr g) d) h)
  · intro a ha
    obtain ⟨r,h,g⟩ := p.arch a ha
    exact ⟨r,shift_inc h,shift_inc g⟩

theorem scale_order (p : StrassenPreorder R) (ac : AddCancel R) :
    StrassenPreorder (scale R) := by
  refine ⟨fun x => scale_inc p (p.refl x),?_,?_,?_,?_,fun x => scale_inc p (p.bot x),?_⟩
  · rintro a b c ⟨d,hd,h⟩ ⟨e,he,g⟩
    refine ⟨d*e,p.nz hd he,?_⟩
    rw [mul_comm d e,mul_assoc,mul_assoc]
    exact p.trans (p.left h e) (by
      rw [← mul_assoc,← mul_assoc,mul_comm e d,mul_assoc,mul_assoc]
      exact p.left g d)
  · rintro a b ⟨d,hd,h⟩ e
    exact ⟨d,hd,by rw [distrib,distrib]; exact p.add h _⟩
  · rintro a b ⟨d,hd,h⟩ e
    exact ⟨d,hd,by rw [← mul_assoc,← mul_assoc]; exact p.mul h _⟩
  · intro m n
    refine ⟨?_,fun h => scale_inc p (p.nat.mpr h)⟩
    rintro ⟨d,hd,h⟩
    apply Nat.le_of_not_lt
    intro g
    have k := p.trans (p.left (p.nat.mpr (show n+1 ≤ m from g)) d) h
    rw [natCast,distrib,mul_one,add_comm,← zero_add (d * ι n)] at k
    exact p.live hd (ac (c := d * ι n) (by rw [zero_add]; simpa only [zero_add] using k))
  · intro a ha
    obtain ⟨r,h,g⟩ := p.arch a ha
    exact ⟨r,scale_inc p h,scale_inc p g⟩

theorem scale_add (ac : AddCancel R) : AddCancel (scale R) := by
  rintro a b c ⟨d,hd,h⟩
  rw [distrib,distrib] at h
  exact ⟨d,hd,ac h⟩
theorem scale_mul (p : StrassenPreorder R) : MulCancel (scale R) := by
  rintro a b c hc ⟨d,hd,h⟩
  exact ⟨d*c,p.nz hd hc,by rwa [mul_assoc,mul_assoc]⟩

/-- The least additively cancellative extension trading a for b. -/
def extend (R : Rel S) (a b : S) : Rel S := fun x y => ∃ c, R (x+c*b) (y+c*a)

theorem extend_inc (a b : S) : Incl R (extend R a b) :=
  fun _ _ h => ⟨0,by rwa [zero_mul,zero_mul,add_zero,add_zero]⟩

theorem trade (p : StrassenPreorder R) (a b : S) : extend R a b a b :=
  ⟨1,by rw [one_mul,one_mul,add_comm]; exact p.refl _⟩

theorem extend_cancel (ac : AddCancel R) (a b : S) : AddCancel (extend R a b) := by
  rintro x y z ⟨c,h⟩
  rw [show x+z+c*b = x+c*b+z by ac_rfl, show y+z+c*a = y+c*a+z by ac_rfl] at h
  exact ⟨c,ac h⟩

theorem extend_least (p : StrassenPreorder T) (ac : AddCancel T) (i : Incl R T)
    {a b : S} (t : T a b) : Incl (extend R a b) T := by
  rintro x y ⟨c,h⟩
  exact ac (p.trans (p.plus (p.left t c) x) (i h))

theorem extend_order (p : StrassenPreorder R) (ac : AddCancel R) (mc : MulCancel R)
    {a b : S} (gap : ¬ R b a) : StrassenPreorder (extend R a b) := by
  refine ⟨fun x => extend_inc _ _ (p.refl x),?_,?_,?_,?_,fun x => extend_inc _ _ (p.bot x),?_⟩
  · rintro i j k ⟨d,h⟩ ⟨e,g⟩
    refine ⟨d+e,?_⟩
    rw [distR,distR]
    apply ac (c := j)
    rw [show i+(d*b+e*b)+j = i+d*b+(j+e*b) by ac_rfl,
        show k+(d*a+e*a)+j = j+d*a+(k+e*a) by ac_rfl]
    exact p.both h g
  · rintro i j ⟨d,h⟩ e
    exact ⟨d,by
      rw [show i+e+d*b = i+d*b+e by ac_rfl,show j+e+d*a = j+d*a+e by ac_rfl]
      exact p.add h e⟩
  · rintro i j ⟨d,h⟩ e
    exact ⟨d*e,by
      rw [show d*e*b = d*b*e by ac_rfl,show d*e*a = d*a*e by ac_rfl,← distR,← distR]
      exact p.mul h e⟩
  · intro m n
    refine ⟨?_,fun h => extend_inc _ _ (p.nat.mpr h)⟩
    rintro ⟨d,h⟩
    apply Nat.le_of_not_lt
    intro g
    have k := p.trans (p.add (p.nat.mpr (show n+1 ≤ m from g)) (d*b)) h
    rw [natCast,add_assoc,add_comm (ι n),add_comm (ι n)] at k
    have t := ac k
    have hd : d ≠ 0 := by
      intro e
      rw [e,zero_mul,zero_mul,add_zero] at t
      exact p.absurd10 t
    apply gap
    apply mc hd
    exact p.trans (by rw [← zero_add (d*b)]; simpa only [zero_add] using p.add (p.bot 1) (d*b)) t
  · intro i hi
    obtain ⟨r,h,g⟩ := p.arch i hi
    exact ⟨r,extend_inc _ _ h,extend_inc _ _ g⟩

theorem maximal_total (h : Maximal R) : Total R := by
  have ac : AddCancel R := fun _ _ c g =>
    h.2 _ (shift_order h.1) shift_inc ⟨c,g⟩
  have mc : MulCancel R := fun _ _ c hc g =>
    h.2 _ (scale_order h.1 ac) (scale_inc h.1) ⟨c,hc,g⟩
  intro a b
  by_cases g : R a b
  · exact .inl g
  exact .inr (h.2 _ (extend_order h.1 ac mc g) (extend_inc _ _) (trade h.1 b a))

/- Rational bounds carry their denominators. Rounding is outside the witness. -/
abbrev UpperSet := Rat → Prop
def Below (A B : UpperSet) := ∀ ⦃q⦄, B q → A q
def sumCut (A B : UpperSet) : UpperSet := fun q => ∃ r s, A r ∧ B s ∧ r+s < q
def prodCut (A B : UpperSet) : UpperSet := fun q => ∃ r s, A r ∧ B s ∧ r*s < q
def integerCut (n : Nat) : UpperSet := fun q => (n : Rat) < q

def Rounded (A : UpperSet) :=
  (∃ q, A q) ∧ (∀ q, A q → 0 < q) ∧ (∀ q, A q ↔ ∃ r, A r ∧ r < q)

def Upper (R : Rel S) (x : S) (r : Rat) :=
  ∃ a b : Nat, 0 < b ∧ r*b = a ∧ R (ι b*x) (ι a)
def Lower (R : Rel S) (x : S) (r : Rat) :=
  ∃ a b : Nat, 0 < b ∧ r*b = a ∧ R (ι a) (ι b*x)
def Cut (R : Rel S) (x : S) : UpperSet := fun q => ∃ r, Upper R x r ∧ r < q

variable {r s q : Rat}
theorem cut_iff : Cut R x q ↔
    ∃ a b : Nat, 0 < b ∧ R (ι b*x) (ι a) ∧ (a : Rat)/b < q := by
  constructor
  · rintro ⟨v,⟨a,b,hb,e,h⟩,g⟩
    refine ⟨a,b,hb,h,?_⟩
    rw [← e,Rat.mul_div_cancel (by have := Rat.natCast_pos.mpr hb; grind)]
    exact g
  · rintro ⟨a,b,hb,h,g⟩
    exact ⟨_,⟨a,b,hb,Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr hb; grind),h⟩,g⟩

private theorem nonneg_frac {a b : Nat} (hb : 0 < b) (e : r*b = a) : 0 ≤ r := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hb)
  rw [Rat.zero_mul,e]
  exact Rat.natCast_nonneg

theorem Upper.nonneg (h : Upper R x r) : 0 ≤ r := by
  obtain ⟨_,_,hb,e,_⟩ := h
  exact nonneg_frac hb e

theorem Lower.nonneg (h : Lower R x r) : 0 ≤ r := by
  obtain ⟨_,_,hb,e,_⟩ := h
  exact nonneg_frac hb e

theorem cut_mono (p : StrassenPreorder R) (h : R x y) : Below (Cut R x) (Cut R y) := by
  rintro t ⟨v,⟨a,b,hb,e,g⟩,l⟩
  exact ⟨v,⟨a,b,hb,e,p.trans (p.left h _) g⟩,l⟩

theorem cut_rounded (p : StrassenPreorder R) (x : S) : Rounded (Cut R x) := by
  obtain ⟨n,h⟩ := p.upper x
  refine ⟨⟨n+1,n,⟨n,1,by decide,by simp,by rwa [cast1,one_mul]⟩,by grind⟩,?_,?_⟩
  · rintro t ⟨v,u,g⟩
    have := u.nonneg
    grind
  · intro t
    constructor
    · rintro ⟨v,u,g⟩
      exact ⟨(v+t)/2,⟨v,u,by grind⟩,by grind⟩
    · rintro ⟨w,⟨v,u,g⟩,d⟩
      exact ⟨v,u,by grind⟩

theorem bounds (p : StrassenPreorder R) (l : Lower R x r) (h : Upper R x s) : r ≤ s := by
  obtain ⟨a,b,hb,e,f⟩ := l
  obtain ⟨c,d,hd,g,i⟩ := h
  have k := p.left f (ι d)
  rw [← castMul,← mul_assoc,mul_comm (ι d) (ι b),mul_assoc] at k
  have m := p.trans k (p.left i (ι b))
  rw [← castMul] at m
  have t := Rat.natCast_le_natCast.mpr (p.nat.mp m)
  rw [Rat.natCast_mul,Rat.natCast_mul,← e,← g] at t
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (Rat.natCast_pos.mpr hb) (Rat.natCast_pos.mpr hd))
  grind

theorem cut_nat (p : StrassenPreorder R) (n : Nat) : Cut R (ι n) = integerCut n := by
  funext t
  apply propext
  constructor
  · rintro ⟨r,u,g⟩
    have h := bounds p (r := (n : Rat)) ⟨n,1,by decide,by simp,by rw [cast1,one_mul]; exact p.refl _⟩ u
    unfold integerCut
    grind
  · exact fun h => ⟨n,⟨n,1,by decide,by simp,by rw [cast1,one_mul]; exact p.refl _⟩,h⟩

private theorem plusEq {a b c d : Nat} (e : r*b = a) (f : s*d = c) :
    (r+s)*↑(b*d) = ↑(a*d+b*c) := by
  rw [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,← e,← f]
  grind

private theorem timesEq {a b c d : Nat} (e : r*b = a) (f : s*d = c) :
    (r*s)*↑(b*d) = ↑(a*c) := by
  rw [Rat.natCast_mul,Rat.natCast_mul,← e,← f]
  grind

private theorem scaledAdd (b d : S) : b*d*(x+y) = b*x*d+b*(d*y) := by
  rw [distrib]; ac_rfl
private theorem scaledMul (b d : S) : b*d*(x*y) = b*x*(d*y) := by ac_rfl

theorem Upper.plus (p : StrassenPreorder R) (h : Upper R x r) (g : Upper R y s) :
    Upper R (x+y) (r+s) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  refine ⟨_,_,Nat.mul_pos hb hd,plusEq e i,?_⟩
  rw [castMul,scaledAdd,castAdd,castMul,castMul]
  exact p.both (p.mul f _) (p.left j _)

theorem Lower.plus (p : StrassenPreorder R) (h : Lower R x r) (g : Lower R y s) :
    Lower R (x+y) (r+s) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  refine ⟨_,_,Nat.mul_pos hb hd,plusEq e i,?_⟩
  rw [castMul,scaledAdd,castAdd,castMul,castMul]
  exact p.both (p.mul f _) (p.left j _)

theorem Upper.times (p : StrassenPreorder R) (h : Upper R x r) (g : Upper R y s) :
    Upper R (x*y) (r*s) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  refine ⟨_,_,Nat.mul_pos hb hd,timesEq e i,?_⟩
  rw [castMul,scaledMul,castMul]
  exact p.times f j

theorem Lower.times (p : StrassenPreorder R) (h : Lower R x r) (g : Lower R y s) :
    Lower R (x*y) (r*s) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  refine ⟨_,_,Nat.mul_pos hb hd,timesEq e i,?_⟩
  rw [castMul,castMul,scaledMul]
  exact p.times f j

private theorem archRat (v : Rat) : ∃ n : Nat, v < n := by
  have h : v ≤ (v.ceil.toNat : Rat) := by
    apply Rat.le_trans Rat.le_ceil
    rw [← Rat.intCast_natCast,Rat.intCast_le_intCast]
    omega
  exact ⟨v.ceil.toNat+1,by rw [Rat.natCast_add]; grind⟩

private theorem fine (K : Rat) (h : r < q) :
    ∃ n : Nat, 0 < n ∧ r + K * (1/(n : Rat)) < q := by
  obtain ⟨m,hm⟩ := archRat (K/(q-r))
  have he : 0 < q-r := by grind
  have hn : (0 : Rat) < ↑(m+1) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have g := (Rat.div_lt_iff he).mp hm
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  have t : K / ↑(m+1) < q-r := by
    apply (Rat.div_lt_iff hn).mpr
    rw [Rat.natCast_add]
    grind
  rw [Rat.div_def,Rat.one_mul]
  rw [Rat.div_def] at t
  grind

theorem grid (p : StrassenPreorder R) (tot : Total R) (x : S) (n : Nat) :
    ∃ k, R (ι k) (ι n*x) ∧ R (ι n*x) (ι (k+1)) := by
  obtain ⟨m,h⟩ := p.upper (ι n*x)
  induction m with
  | zero =>
    exact ⟨0,p.bot _,p.trans h (p.nat.mpr (by decide))⟩
  | succ m ih =>
    rcases tot (ι m) (ι n*x) with g|g
    · exact ⟨m,g,h⟩
    · exact ih g

private theorem mesh (p : StrassenPreorder R) (tot : Total R) (x : S)
    {n : Nat} (hn : 0 < n) :
    ∃ r, Lower R x r ∧ Cut R x (r + 2 * (1/(n : Rat))) := by
  obtain ⟨k,h,g⟩ := grid p tot x n
  have t := Rat.natCast_pos.mpr hn
  have e := Rat.div_mul_cancel (a := (k : Rat)) (b := (n : Rat)) (by grind)
  have f := Rat.div_mul_cancel (a := (1 : Rat)) (b := (n : Rat)) (by grind)
  have v : 0 < 1/(n : Rat) := (Rat.lt_div_iff t).mpr (by grind)
  refine ⟨(k : Rat)/n,⟨k,n,hn,e,h⟩, (k : Rat)/n+1/n,⟨k+1,n,hn,?_,g⟩,by grind⟩
  rw [Rat.natCast_add]
  grind

theorem cut_add (p : StrassenPreorder R) (tot : Total R) (x y : S) :
    Cut R (x+y) = sumCut (Cut R x) (Cut R y) := by
  funext t
  apply propext
  constructor
  · rintro ⟨v,u,h⟩
    obtain ⟨n,hn,g⟩ := fine 4 h
    obtain ⟨a,la,ha⟩ := mesh p tot x hn
    obtain ⟨b,lb,hb⟩ := mesh p tot y hn
    have := bounds p (la.plus p lb) u
    exact ⟨_,_,ha,hb,by grind⟩
  · rintro ⟨a,b,⟨c,u,h⟩,⟨d,w,g⟩,l⟩
    exact ⟨_,u.plus p w,by grind⟩

private theorem prod_error {a b A B e v t : Rat} (ha : a ≤ A) (hb : b ≤ B)
    (he : 0 ≤ e) (he' : e ≤ 1) (k : a*b ≤ v) (g : v+(2*A+2*B+4)*e < t) :
    (a+2*e)*(b+2*e) < t := by
  have := Rat.mul_le_mul_of_nonneg_right ha he
  have := Rat.mul_le_mul_of_nonneg_right hb he
  have := Rat.mul_le_mul_of_nonneg_right he' he
  grind

theorem cut_mul (p : StrassenPreorder R) (tot : Total R) (x y : S) :
    Cut R (x*y) = prodCut (Cut R x) (Cut R y) := by
  funext t
  apply propext
  constructor
  · rintro ⟨v,u,h⟩
    obtain ⟨_,A,X,_⟩ := (cut_rounded p x).1
    obtain ⟨_,B,Y,_⟩ := (cut_rounded p y).1
    obtain ⟨n,hn,g⟩ := fine (2*A+2*B+4) h
    obtain ⟨a,la,ha⟩ := mesh p tot x hn
    obtain ⟨b,lb,hb⟩ := mesh p tot y hn
    have e := Rat.natCast_pos.mpr hn
    have d : 0 < 1/(n : Rat) := (Rat.lt_div_iff e).mpr (by grind)
    have m : (1 : Rat) ≤ n := by
      have := Rat.natCast_le_natCast.mpr (show 1 ≤ n from hn)
      simpa using this
    have f : 1/(n : Rat) ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ e
      rw [Rat.div_mul_cancel (by grind),Rat.one_mul]
      exact m
    exact ⟨_,_,ha,hb,prod_error (bounds p la X) (bounds p lb Y)
      (Rat.le_of_lt d) f (bounds p (la.times p lb) u) g⟩
  · rintro ⟨a,b,⟨c,u,h⟩,⟨d,w,g⟩,l⟩
    have k := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) w.nonneg
    have e := u.nonneg
    have j := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt g) (show 0 ≤ a by grind)
    exact ⟨_,u.times p w,by grind⟩

structure SpectralPoint (R : Rel S) where
  val : S → UpperSet
  rounded : ∀ x, Rounded (val x)
  mono : ∀ {x y}, R x y → Below (val x) (val y)
  nat : ∀ n, val (ι n) = integerCut n
  add : ∀ x y, val (x+y) = sumCut (val x) (val y)
  mul : ∀ x y, val (x*y) = prodCut (val x) (val y)

def ofTotal (p : StrassenPreorder T) (tot : Total T) (i : Incl R T) : SpectralPoint R where
  val := Cut T
  rounded := cut_rounded p
  mono h := cut_mono p (i h)
  nat := cut_nat p
  add := cut_add p tot
  mul := cut_mul p tot

theorem exists_spectral_point (p : StrassenPreorder R) : Nonempty (SpectralPoint R) := by
  obtain ⟨M,h,i⟩ := exists_maximal p
  exact ⟨ofTotal h.1 (maximal_total h) i⟩

namespace SpectralPoint
variable (φ : SpectralPoint R)

def order (x y : S) := Below (φ.val x) (φ.val y)

theorem total : Total φ.order := by
  intro a b
  by_cases h : φ.order a b
  · exact .inl h
  right
  intro t g
  apply Classical.byContradiction
  intro k
  apply h
  intro v f
  rcases (show t ≤ v ∨ v ≤ t from Rat.le_total) with u|u
  · obtain ⟨w,l,d⟩ := ((φ.rounded a).2.2 t).mp g
    exact ((φ.rounded a).2.2 v).mpr ⟨w,l,by grind⟩
  · obtain ⟨w,l,d⟩ := ((φ.rounded b).2.2 v).mp f
    exact False.elim (k (((φ.rounded b).2.2 t).mpr ⟨w,l,by grind⟩))

theorem preorder (p : StrassenPreorder R) : StrassenPreorder φ.order := by
  refine ⟨fun _ _ h => h,fun f g _ h => f (g h),?_,?_,?_,fun a => φ.mono (p.bot a),?_⟩
  · intro a b h c t g
    rw [φ.add] at g ⊢
    obtain ⟨r,s,u,v,w⟩ := g
    exact ⟨r,s,h u,v,w⟩
  · intro a b h c t g
    rw [φ.mul] at g ⊢
    obtain ⟨r,s,u,v,w⟩ := g
    exact ⟨r,s,h u,v,w⟩
  · intro m n
    refine ⟨fun h => Nat.le_of_not_lt fun g => ?_,fun h => φ.mono (p.nat.mpr h)⟩
    have k := h (q := (m : Rat)) (by rw [φ.nat]; exact Rat.natCast_lt_natCast.mpr g)
    rw [φ.nat] at k
    exact Rat.lt_irrefl k
  · intro a ha
    obtain ⟨r,h,g⟩ := p.arch a ha
    exact ⟨r,φ.mono h,φ.mono g⟩

theorem sandwich {a b : Nat} (h : R (ι a) x) (g : R x (ι b)) :
    Below (integerCut a) (φ.val x) ∧ Below (φ.val x) (integerCut b) := by
  rw [← φ.nat,← φ.nat]
  exact ⟨φ.mono h,φ.mono g⟩

end SpectralPoint

def power (a : S) : Nat → S
  | 0 => 1
  | n+1 => power a n * a

theorem power_mono (p : StrassenPreorder R) (h : R x y) (n : Nat) :
    R (power x n) (power y n) := by
  induction n with
  | zero => exact p.refl _
  | succ _ ih => exact p.times ih h

theorem power_cast (a n : Nat) : power (ι a) n = ι (a^n) := by
  induction n with
  | zero => exact cast1.symm
  | succ n ih => rw [power,ih,Nat.pow_succ,castMul]

theorem rank_subrank_sandwich (φ : SpectralPoint R) (n a b : Nat)
    (h : R (ι a) (power x n)) (g : R (power x n) (ι b)) :
    Below (integerCut a) (φ.val (power x n)) ∧ Below (φ.val (power x n)) (integerCut b) :=
  φ.sandwich h g

/-- All powers with arbitrary additive rational slack and bounded overhead. -/
def asympLe (R : Rel S) (x y : S) :=
  ∀ d : Nat, 0 < d → ∃ C : Nat, ∀ k,
    R (power (ι d*x) k) (ι C * power (ι d*y + 1) k)

private theorem catalyst (p : StrassenPreorder R) {c : S} (hc : c ≠ 0)
    (h : R (c*x) (c*y)) : ∃ C : Nat, ∀ k, R (power x k) (ι C * power y k) := by
  obtain ⟨r,f,g⟩ := p.arch c hc
  refine ⟨r*r,fun k => ?_⟩
  have s : R (c*power x k) (c*power y k) := by
    induction k with
    | zero => exact p.refl _
    | succ k ih =>
      rw [power,power,← mul_assoc,← mul_assoc]
      apply p.trans (p.mul ih x)
      rw [show c*power y k*x = c*x*power y k by ac_rfl,
          show c*power y k*y = c*y*power y k by ac_rfl]
      exact p.mul h _
  have t := p.mul f (power x k)
  rw [one_mul,mul_assoc] at t
  rw [castMul,mul_assoc]
  exact p.trans t (p.left (p.trans s (p.mul g _)) _)

private theorem from_slack (p : StrassenPreorder R)
    (h : ∀ n : Nat, 0 < n → scale (shift R) (ι n*x) (ι n*y+1)) :
    asympLe R x y := by
  intro d hd
  have t := h (d+d) (by omega)
  rw [castAdd,distR,distR] at t
  -- Cancel the common factor two by absorbing the offset before taking powers.
  obtain ⟨c,hc,z,hz⟩ := t
  obtain ⟨r,f,_⟩ := p.arch c hc
  obtain ⟨m,g⟩ := p.upper z
  let a := ι ((m+1)*r)*c
  have l := p.left f (ι (m+1))
  rw [mul_one,← mul_assoc,← castMul] at l
  have hn : a ≠ 0 := by
    intro e
    rw [show ι ((m+1)*r)*c = 0 from e] at l
    exact p.absurd10 (p.trans (by rw [← cast1]; exact p.nat.mpr (by omega)) l)
  have u := amplify p hz ((m+1)*r)
  rw [← mul_assoc,← mul_assoc] at u
  have v := p.plus (p.bot z) (a*(ι d*x+ι d*x))
  rw [add_zero] at v
  have w := p.trans v (p.trans u (p.plus (p.trans g (p.trans (p.nat.mpr (Nat.le_succ m)) l)) _))
  change R (a*(_+_)) (a*(_+_+1)+a) at w
  have live : a+a ≠ 0 := by
    intro e
    have b := p.plus (p.bot a) a
    rw [add_zero,e] at b
    exact p.live hn b
  apply catalyst p live
  rw [distR,distR,distrib,mul_one]
  rw [distrib,distrib,distrib,mul_one] at w
  rw [show a*(ι d*y)+a+(a*(ι d*y)+a) = a*(ι d*y)+a*(ι d*y)+a+a by ac_rfl]
  exact w

theorem strassen_positivstellensatz (p : StrassenPreorder R) (h : ¬ asympLe R x y) :
    ∃ φ : SpectralPoint R, φ.order y x ∧ ¬ φ.order x y := by
  let L := scale (shift R)
  have l : StrassenPreorder L := scale_order (shift_order p) shift_cancel
  have i : Incl R L := fun _ _ g => scale_inc (shift_order p) (shift_inc g)
  have gap : ∃ n : Nat, 0 < n ∧ ¬ L (ι n*x) (ι n*y+1) := by
    apply Classical.byContradiction
    intro no
    exact h (from_slack p fun n hn => Classical.byContradiction fun g => no ⟨n,hn,g⟩)
  obtain ⟨n,_,g⟩ := gap
  obtain ⟨M,m,j⟩ := exists_maximal (extend_order l (scale_add shift_cancel)
    (scale_mul (shift_order p)) g)
  have im : Incl R M := fun _ _ t => j (extend_inc _ _ (i t))
  let φ := ofTotal m.1 (maximal_total m) im
  have u : φ.order (ι n*y+1) (ι n*x) := cut_mono m.1 (j (trade l _ _))
  have v := φ.preorder p
  have ne : ¬ φ.order x y := by
    intro e
    have b := v.trans u (v.left e (ι n))
    rw [add_comm] at b
    exact noLoss v (m := 0) (z := ι n*y) (by rw [cast1,cast0,zero_add]; exact b)
  exact ⟨φ,(φ.total x y).resolve_left ne,ne⟩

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

private theorem scaled_mem (φ : SpectralPoint R) (h : φ.val x r)
    {n : Nat} (hn : 0 < n) : φ.val (ι n*x) (n*r) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => change φ.val (ι 1*x) (↑(1 : Nat)*r); rw [cast1,one_mul]; simpa using h
    | succ k =>
      obtain ⟨s,g,t⟩ := ((φ.rounded x).2.2 _).mp h
      rw [natCast,distR,one_mul,φ.add,Rat.natCast_add]
      exact ⟨_,_,ih (by omega),g,by grind⟩

private theorem strict_grid (φ : SpectralPoint R) (p : StrassenPreorder R)
    (h : ¬ φ.order x y) :
    ∃ n b : Nat, 0 < n ∧ 0 < b ∧ φ.order (ι n*y+1) (ι b) ∧ φ.order (ι (b+1)) (ι n*x) := by
  have w : ∃ t, φ.val y t ∧ ¬ φ.val x t := by
    apply Classical.byContradiction
    intro no
    exact h fun t g => Classical.byContradiction fun k => no ⟨t,g,k⟩
  obtain ⟨t,v,u⟩ := w
  obtain ⟨s,g,d⟩ := ((φ.rounded y).2.2 t).mp v
  obtain ⟨n,hn,f⟩ := fine 4 d
  have j := φ.preorder p
  obtain ⟨k,l,r⟩ := grid j φ.total y n
  have a := l (scaled_mem φ g hn)
  rw [φ.nat] at a
  change (k : Rat) < n*s at a
  refine ⟨n,k+2,hn,by omega,?_,?_⟩
  · rw [natCast]
    exact j.add r 1
  rcases φ.total (ι (k+2+1)) (ι n*x) with z|z
  · exact z
  exfalso
  have pos := Rat.natCast_pos.mpr hn
  have e := Rat.div_mul_cancel (a := 1) (b := (n : Rat)) (by grind)
  have m := Rat.mul_lt_mul_of_pos_right f pos
  have o : (↑(k+2+1) : Rat) < n*t := by
    rw [Rat.natCast_add,Rat.natCast_add]
    grind
  have b := z (q := n*t) (by rw [φ.nat]; exact o)
  rw [φ.mul,φ.nat] at b
  obtain ⟨c,w,hc,hw,i⟩ := b
  change (n : Rat) < c at hc
  have q := (φ.rounded x).2.1 w hw
  have l' := Rat.mul_lt_mul_of_pos_right hc q
  have z' := (Rat.mul_lt_mul_left pos).mp (show n*w < n*t by grind)
  exact u (((φ.rounded x).2.2 _).mpr ⟨w,hw,z'⟩)

theorem asymp_sound (p : StrassenPreorder R) (h : asympLe R x y) (φ : SpectralPoint R) :
    φ.order x y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,b,hn,hb,lo,hi⟩ := strict_grid φ p no
  obtain ⟨C,g⟩ := h n hn
  obtain ⟨k,d⟩ := growth b C hb
  have j := φ.preorder p
  have e := j.trans (power_mono j hi k)
    (j.trans (φ.mono (g k)) (j.left (power_mono j lo k) (ι C)))
  rw [power_cast,power_cast,← castMul] at e
  exact Nat.not_le_of_lt d (j.nat.mp e)

theorem strassen_duality (p : StrassenPreorder R) :
    asympLe R x y ↔ ∀ φ : SpectralPoint R, Below (φ.val x) (φ.val y) := by
  refine ⟨asymp_sound p,fun h => Classical.byContradiction fun g => ?_⟩
  obtain ⟨φ,_,k⟩ := strassen_positivstellensatz p g
  exact k (h φ)


/-- Ordinary subexponential overhead, expressed with rational exponential tests.
The least overhead at each power works simultaneously for every d. -/
def subexpLe (R : Rel S) (x y : S) :=
  ∀ d : Nat, 0 < d → ∃ C : Nat, ∀ n : Nat, ∃ m : Nat,
    R (power x n) (ι m * power y n) ∧ m*d^n ≤ C*(d+1)^n

private theorem powProd (a b : S) (n : Nat) :
    power (a*b) n = power a n * power b n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => rw [power,power,power,ih]; ac_rfl

private theorem powAdd (a : S) (n k : Nat) :
    power a (n+k) = power a n * power a k := by
  induction k with
  | zero => exact (mul_one _).symm
  | succ k ih => rw [Nat.add_succ,power,ih,power,mul_assoc]

private theorem block (p : StrassenPreorder R) {A M k d L : Nat}
    (ha : 0 < A) (hk : 0 < k) (hd : 0 < d)
    (cost : M*d^k ≤ (d+1)^k)
    (base : R x (ι L*y))
    (step : R (ι A * power x k) (ι (M*A) * power y k)) :
    ∃ C : Nat, ∀ n : Nat, ∃ m : Nat,
      R (power x n) (ι m * power y n) ∧ m*d^n ≤ C*(d+1)^n := by
  let C := A*((L+1)*d)^k
  have aux (n : Nat) : ∃ m : Nat,
      R (ι A * power x n) (ι m * power y n) ∧ m*d^n ≤ C*(d+1)^n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < k
      · refine ⟨A*L^n,?_,?_⟩
        · have t := p.left (power_mono p base n) (ι A)
          rwa [powProd,power_cast,← mul_assoc,← castMul] at t
        · rw [Nat.mul_assoc,← Nat.mul_pow]
          have a := Nat.pow_le_pow_left (Nat.mul_le_mul_right d (Nat.le_succ L)) n
          have b := Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos L) hd) (Nat.le_of_lt h)
          exact Nat.le_trans (Nat.mul_le_mul_left A (Nat.le_trans a b))
            (Nat.le_mul_of_pos_right C (Nat.pow_pos (Nat.succ_pos d)))
      · let j := n-k
        obtain ⟨m,u,v⟩ := ih j (by unfold j; omega)
        have e : n = j+k := by unfold j; omega
        refine ⟨m*M,?_,?_⟩
        · rw [e,powAdd,powAdd,castMul]
          have a := p.mul step (power x j)
          rw [castMul] at a
          apply p.trans (y := ι M*(ι A*power x j)*power y k)
          · rw [show ι A*(power x j*power x k) = ι A*power x k*power x j by ac_rfl,
                show ι M*(ι A*power x j)*power y k =
                  ι M*ι A*power y k*power x j by ac_rfl]
            exact a
          · rw [show ι m*ι M*(power y j*power y k) =
                  ι M*(ι m*power y j)*power y k by ac_rfl]
            exact p.mul (p.left u _) _
        · rw [e,Nat.pow_add,Nat.pow_add,
              show m*M*(d^j*d^k) = m*d^j*(M*d^k) by ac_rfl,← Nat.mul_assoc C]
          exact Nat.mul_le_mul v cost
  refine ⟨C,fun n => ?_⟩
  obtain ⟨m,u,v⟩ := aux n
  have t := p.mul (p.nat.mpr (show 1 ≤ A from ha)) (power x n)
  rw [cast1,one_mul] at t
  exact ⟨m,p.trans t u,v⟩

private theorem budget {D r d C : Nat} (hd : 0 < d) (hr : r*d < D) :
    ∃ k M : Nat, 0 < k ∧ M*d^k ≤ (d+1)^k ∧ C*(D+r)^k ≤ M*D^k := by
  have hD : 0 < D := by omega
  obtain ⟨k,g⟩ := growth ((D+r)*d) (C+1) (Nat.mul_pos (by omega) hd)
  have hk : 0 < k := by
    cases k with
    | zero => simp at g
    | succ => omega
  have u := Nat.pow_le_pow_left (show (D+r)*d+1 ≤ D*(d+1) by
    rw [Nat.add_mul,Nat.mul_succ]; omega) k
  have v := Nat.lt_of_lt_of_le g u
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc,Nat.succ_mul] at v
  let A := D^k
  let B := C*(D+r)^k
  have a : 0 < A := Nat.pow_pos hD
  have b := Nat.pow_le_pow_left (Nat.le_add_right D r) k
  have e := Nat.mod_add_div B A
  have f := Nat.mod_lt B a
  refine ⟨k,B/A+1,hk,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ a
    rw [← Nat.mul_assoc,Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show A*(B/A)+A ≤ C*(D+r)^k+(D+r)^k by
      change A*(B/A)+A ≤ B+(D+r)^k
      change A ≤ (D+r)^k at b
      omega)) (Nat.le_of_lt v)
  · change B ≤ (B/A+1)*A
    rw [Nat.mul_comm,Nat.mul_succ]
    omega

theorem to_subexp (p : StrassenPreorder R) (h : asympLe R x y) : subexpLe R x y := by
  by_cases z : y = 0
  · obtain ⟨φ⟩ := exists_spectral_point p
    have e : x = 0 := by
      apply Classical.byContradiction
      intro g
      exact (φ.preorder p).live g (z ▸ asymp_sound p h φ)
    rw [e,z]
    intro d _
    refine ⟨1,fun n => ⟨1,?_,?_⟩⟩
    · rw [cast1,one_mul]; exact p.refl _
    · exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left (Nat.le_succ _) _)
  obtain ⟨r,f,_⟩ := p.arch y z
  obtain ⟨l,g⟩ := p.upper x
  have base := p.trans g (show R (ι l) (ι (l*r)*y) by
    rw [castMul,mul_assoc]
    simpa only [mul_one] using p.left f (ι l))
  intro d hd
  let D := r*d+1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨C,c⟩ := h D hD
  obtain ⟨k,M,hk,m,b⟩ := budget (C := C) hd (show r*d < D from Nat.lt_succ_self _)
  apply block p (Nat.pow_pos (n := k) hD) hk hd m base
  have v : R (ι D*y+1) (ι (D+r)*y) := by
    rw [castAdd D r,distR]
    exact p.plus f _
  have a := p.trans (c k) (p.left (power_mono p v k) _)
  rw [powProd,power_cast,powProd,power_cast,← mul_assoc,← castMul] at a
  exact p.trans a (p.mul (p.nat.mpr b) _)

theorem subexp_sound (p : StrassenPreorder R) (h : subexpLe R x y)
    (φ : SpectralPoint R) : φ.order x y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,b,_,hb,lo,hi⟩ := strict_grid φ p no
  let d := b+b
  have hd : 0 < d := by unfold d; omega
  have a : b*(d+1)+1 ≤ (b+1)*d := by rw [Nat.mul_succ,Nat.succ_mul]; unfold d; omega
  obtain ⟨C,c⟩ := h d hd
  obtain ⟨k,t⟩ := growth (b*(d+1)) C (Nat.mul_pos hb (Nat.succ_pos _))
  obtain ⟨m,v,w⟩ := c k
  have j := φ.preorder p
  have l : φ.order (ι n*y) (ι b) := by
    have u := j.plus (j.bot 1) (ι n*y)
    rw [add_zero] at u
    exact j.trans u lo
  have e := j.left (φ.mono v) (power (ι n) k)
  rw [← powProd,show power (ι n) k*(ι m*power y k) = ι m*(power (ι n) k*power y k)
    by ac_rfl,← powProd] at e
  have g := j.trans (power_mono j hi k) (j.trans e (j.left (power_mono j l k) _))
  rw [power_cast,power_cast,← castMul] at g
  have r := Nat.mul_le_mul_right (d^k) (j.nat.mp g)
  have s := Nat.lt_of_lt_of_le t (Nat.pow_le_pow_left a k)
  rw [Nat.mul_pow,Nat.mul_pow] at s
  apply Nat.not_le_of_lt s
  apply Nat.le_trans r
  rw [show m*b^k*d^k = b^k*(m*d^k) by ac_rfl,
      show C*(b^k*(d+1)^k) = b^k*(C*(d+1)^k) by ac_rfl]
  exact Nat.mul_le_mul_left _ w

theorem subexp_duality (p : StrassenPreorder R) :
    subexpLe R x y ↔ ∀ φ : SpectralPoint R, Below (φ.val x) (φ.val y) :=
  ⟨subexp_sound p,fun h => to_subexp p ((strassen_duality p).mpr h)⟩

theorem subexp_separation (p : StrassenPreorder R) (h : ¬ subexpLe R x y) :
    ∃ φ : SpectralPoint R, φ.order y x ∧ ¬ φ.order x y :=
  strassen_positivstellensatz p fun g => h (to_subexp p g)

theorem asymptotic_sandwich (p : StrassenPreorder R) (φ : SpectralPoint R)
    {a b : Nat} (h : subexpLe R (ι a) x) (g : subexpLe R x (ι b)) :
    Below (integerCut a) (φ.val x) ∧ Below (φ.val x) (integerCut b) := by
  rw [← φ.nat,← φ.nat]
  exact ⟨subexp_sound p h φ,subexp_sound p g φ⟩

/-- A finite search suffices for both extrema once an integer ceiling is known. -/
private theorem leastNat (P : Nat → Prop) (m : Nat) (h : P m) :
    ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∃ j, j < m ∧ P j
    · obtain ⟨j,l,g⟩ := e
      exact ih j l g
    · exact ⟨m,h,fun j g => Nat.le_of_not_lt fun l => e ⟨j,l,g⟩⟩

def IsRank (R : Rel S) (x : S) (r : Nat) := R x (ι r) ∧ ∀ j, R x (ι j) → r ≤ j
def IsSubrank (R : Rel S) (x : S) (q : Nat) := R (ι q) x ∧ ∀ j, R (ι j) x → j ≤ q

theorem rank_bounds (p : StrassenPreorder R) (x : S) :
    ∃ q r, IsSubrank R x q ∧ IsRank R x r ∧
      ∀ φ : SpectralPoint R, Below (integerCut q) (φ.val x) ∧ Below (φ.val x) (integerCut r) := by
  obtain ⟨m,h⟩ := p.upper x
  obtain ⟨r,u,v⟩ := leastNat (fun j => R x (ι j)) m h
  obtain ⟨k,g,l⟩ := leastNat (fun j => R (ι (r-j)) x) r (by rw [Nat.sub_self]; exact p.bot _)
  refine ⟨r-k,r,⟨g,?_⟩,⟨u,v⟩,fun φ => φ.sandwich g u⟩
  intro j f
  have a := p.nat.mp (p.trans f u)
  have b := l (r-j) (by rw [show r-(r-j) = j by omega]; exact f)
  omega

end ATG.Core.StrassenExistence
