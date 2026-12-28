import Std

/-! Regular rational names, elementary functions and positive-width prices. -/
namespace ATG.Core.RealBridge

open Lean.Grind
def dy (n : Nat) : Rat := 1 / 2^n

theorem dy_pos (n) : 0 < dy n := by
  unfold dy
  exact (Rat.lt_div_iff (Rat.pow_pos (by decide))).2 (by grind)

theorem dy_half (n) : dy (n+1) = dy n / 2 := by
  unfold dy
  rw [Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev, Rat.div_def, Rat.div_def]
  grind

theorem dy_le {m n} (h : m ≤ n) : dy n ≤ dy m := by
  induction h with
  | refl => grind
  | step h ih => rw [dy_half]; have := dy_pos m; grind

theorem ratArch (x : Rat) : ∃ n : Nat, x ≤ n := by
  refine ⟨x.ceil.toNat, Rat.le_trans Rat.le_ceil ?_⟩
  rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
  omega

def shift (K : Rat) := K.ceil.toNat.log2 + 1

theorem shift_bound (K : Rat) : K * dy (shift K) < 1 := by
  have a : K ≤ (K.ceil.toNat : Rat) := by
    apply Rat.le_trans Rat.le_ceil
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  have t := Rat.natCast_lt_natCast.mpr (Nat.lt_log2_self (n := K.ceil.toNat))
  rw [Rat.natCast_pow] at t
  unfold dy
  rw [show K * (1 / 2^(shift K)) = K / 2^(shift K) by simp [Rat.div_def,Rat.one_mul]]
  apply (Rat.div_lt_iff (Rat.pow_pos (by decide))).2
  unfold shift
  grind

theorem small (K : Rat) {e : Rat} (he : 0 < e) : ∃ n, K * dy n < e := by
  obtain ⟨n, hn⟩ := ratArch (K/e)
  have h := Rat.natCast_lt_natCast.mpr (Nat.lt_two_pow_self (n := n))
  rw [Rat.natCast_pow] at h
  have t : K / e < 2^n := by grind
  refine ⟨n, ?_⟩
  have := (Rat.div_lt_iff he).mp t
  unfold dy
  rw [show K * (1 / 2^n) = K / 2^n by simp [Rat.div_def, Rat.one_mul]]
  exact (Rat.div_lt_iff (Rat.pow_pos (by decide))).2 (by grind)

theorem closedQ {a b K : Rat} (h : ∀ n, a ≤ b + K * dy n) : a ≤ b := by
  by_cases t : a ≤ b
  · exact t
  obtain ⟨n, hn⟩ := small K (show 0 < a-b by grind)
  have := h n
  grind

def Near (r a b : Rat) : Prop := a ≤ b+r ∧ b ≤ a+r

theorem near_abs {r a b} : Near r a b ↔ (a-b).abs ≤ r := by
  unfold Near
  by_cases h : 0 ≤ a-b
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos (by grind)]; grind

theorem Near.mulBound {r a b K c : Rat} (h : Near r a b) (g : Near K c 0) :
    Near (K*r) (a*c) (b*c) := by
  unfold Near at *
  have h1 := Rat.mul_nonneg (show 0 ≤ r-(a-b) by grind) (show 0 ≤ K+c by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ r+(a-b) by grind) (show 0 ≤ K-c by grind)
  have h3 := Rat.mul_nonneg (show 0 ≤ r-(a-b) by grind) (show 0 ≤ K-c by grind)
  have h4 := Rat.mul_nonneg (show 0 ≤ r+(a-b) by grind) (show 0 ≤ K+c by grind)
  grind

structure RegCauchy where
  seq : Nat → Rat
  reg : ∀ m n, Near (dy m + dy n) (seq m) (seq n)

def Equiv (x y : RegCauchy) : Prop :=
  ∀ n, Near (dy n + dy n) (x.seq n) (y.seq n)

def Below (x y : RegCauchy) := ∀ n, x.seq n ≤ y.seq n + (dy n + dy n)

theorem below_of {x y : RegCauchy} {K : Rat}
    (h : ∀ n, x.seq n ≤ y.seq n + K * dy n) : Below x y := by
  intro n
  apply closedQ (K := K+2)
  intro m
  have := h m
  have a := (x.reg n m).1
  have b := (y.reg n m).2
  grind

theorem Below.trans {x y z} (h : Below x y) (g : Below y z) : Below x z := by
  apply below_of (K := 4)
  intro n
  have := h n
  have := g n
  grind

theorem equiv_iff {x y} : Equiv x y ↔ Below x y ∧ Below y x :=
  ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun ⟨h,g⟩ n => ⟨h n, g n⟩⟩

theorem equiv_equivalence : Equivalence Equiv where
  refl x n := by have := dy_pos n; unfold Near; grind
  symm h := equiv_iff.mpr (equiv_iff.mp h).symm
  trans h g := by
    obtain ⟨a,b⟩ := equiv_iff.mp h
    obtain ⟨c,d⟩ := equiv_iff.mp g
    exact equiv_iff.mpr ⟨a.trans c, d.trans b⟩

instance : Setoid RegCauchy := ⟨Equiv, equiv_equivalence⟩
def CReal := Quotient (inferInstance : Setoid RegCauchy)
def mk (a : RegCauchy) : CReal := Quotient.mk _ a

instance : LE CReal := ⟨Quotient.lift₂ Below (by
  intro x y z w h g
  obtain ⟨a,b⟩ := equiv_iff.mp (show Equiv x z from h)
  obtain ⟨c,d⟩ := equiv_iff.mp (show Equiv y w from g)
  exact propext ⟨fun t => b.trans (t.trans c), fun t => a.trans (t.trans d)⟩)⟩

instance : LT CReal := ⟨fun x y => ¬ y ≤ x⟩

theorem le_refl (x : CReal) : x ≤ x := by
  induction x using Quotient.inductionOn with
  | _ a => exact (equiv_iff.mp (equiv_equivalence.refl a)).1

theorem le_trans {x y z : CReal} : x ≤ y → y ≤ z → x ≤ z := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction z using Quotient.inductionOn
  exact Below.trans

theorem le_antisymm {x y : CReal} : x ≤ y → y ≤ x → x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact fun h g => Quotient.sound (equiv_iff.mpr ⟨h,g⟩)

theorem le_total (x y : CReal) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.inductionOn with
  | _ a =>
  induction y using Quotient.inductionOn with
  | _ b =>
  change Below a b ∨ Below b a
  rcases Classical.em (Below a b) with h|h
  · exact .inl h
  obtain ⟨n, hn⟩ := Classical.not_forall.mp h
  right
  intro m
  have := (a.reg n m).1
  have := (b.reg m n).1
  grind

instance : Std.IsLinearOrder CReal where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  le_total := le_total

instance : Std.LawfulOrderLT CReal where
  lt_iff a b := ⟨fun h => ⟨(le_total a b).resolve_right h,h⟩, And.right⟩

def constQ (q : Rat) : RegCauchy :=
  ⟨fun _ => q, fun m n => by have := dy_pos m; have := dy_pos n; unfold Near; grind⟩
def ofRat (q : Rat) := mk (constQ q)

theorem ofRat_le_iff {p q} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  change (∀ n, p ≤ q + (dy n + dy n)) ↔ _
  constructor
  · intro h; apply closedQ (K := 2); intro n; have := h n; grind
  · intro h n; have := dy_pos n; grind

theorem ofRat_lt_iff {p q} : ofRat p < ofRat q ↔ p < q := by
  change (¬ ofRat q ≤ ofRat p) ↔ _
  rw [ofRat_le_iff]
  grind

theorem encl (a : RegCauchy) (n : Nat) :
    ofRat (a.seq n - dy n) ≤ mk a ∧ mk a ≤ ofRat (a.seq n + dy n) := by
  constructor
  · change ∀ m, a.seq n - dy n ≤ a.seq m + (dy m + dy m)
    intro m; have := (a.reg n m).1; have := dy_pos m; grind
  · change ∀ m, a.seq m ≤ a.seq n + dy n + (dy m + dy m)
    intro m; have := (a.reg n m).2; have := dy_pos m; grind

theorem archimedean (x : CReal) : ∃ n : Nat, x ≤ ofRat n := by
  induction x using Quotient.inductionOn with
  | _ a =>
  obtain ⟨n, hn⟩ := ratArch (a.seq 0 + dy 0)
  exact ⟨n, le_trans (encl a 0).2 (ofRat_le_iff.mpr hn)⟩

abbrev Seq := Nat → Rat
def Close (f g : Seq) := ∃ K : Rat, ∀ n, Near (K*dy n) (f n) (g n)
def Tracks (x : CReal) (f : Seq) := ∃ a, mk a = x ∧ Close a.seq f

variable {x y z : CReal} {f g u v : Seq}

theorem Close.symm (h : Close f g) : Close g f := by
  obtain ⟨K,h⟩ := h
  exact ⟨K, fun n => (h n).symm⟩

theorem Close.trans (h : Close f g) (t : Close g u) : Close f u := by
  obtain ⟨K,h⟩ := h
  obtain ⟨L,t⟩ := t
  refine ⟨K+L, fun n => ?_⟩
  have := h n
  have := t n
  unfold Near at *
  grind

theorem track (a) : Tracks (mk a) a.seq :=
  ⟨a,rfl,0,fun _ => by unfold Near; grind⟩

theorem Tracks.change (h : Tracks x f) (t : Close f g) : Tracks x g := by
  obtain ⟨a,r,s⟩ := h
  exact ⟨a,r,s.trans t⟩

theorem Tracks.le (h : Tracks x f) (t : Tracks y g) {K : Rat}
    (s : ∀ n, f n ≤ g n + K*dy n) : x ≤ y := by
  obtain ⟨a,rfl,A,ha⟩ := h
  obtain ⟨b,rfl,B,hb⟩ := t
  apply below_of (K := A+B+K)
  intro n
  have := (ha n).1
  have := (hb n).2
  have := s n
  grind

theorem Tracks.unique (h : Tracks x f) (t : Tracks y g) (s : ∀ n, f n = g n) : x = y :=
  le_antisymm (h.le t (K := 0) (by intro n; rw [s]; grind))
    (t.le h (K := 0) (by intro n; rw [s]; grind))

theorem Tracks.close (h : Tracks x f) (t : Tracks x g) : Close f g := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,e,hb⟩ := t
  have r : Equiv b a := Quotient.exact e
  have c : Close b.seq a.seq := ⟨2, fun n => by have := r n; unfold Near at *; grind⟩
  exact ha.symm.trans (c.symm.trans hb)

theorem Tracks.bound (h : Tracks x f) : ∃ K, 0 < K ∧ ∀ n, Near K (f n) 0 := by
  obtain ⟨a,_,K,h⟩ := h
  refine ⟨(a.seq 0).abs + K.abs + 3, ?_, fun n => ?_⟩
  · have := Rat.abs_nonneg (x := a.seq 0); have := Rat.abs_nonneg (x := K); grind
  have b : Near K.abs K 0 := near_abs.mpr (by rw [show ∀ x : Rat, x-0 = x by intro x; grind]; grind)
  have c : Near (a.seq 0).abs (a.seq 0) 0 := near_abs.mpr (by rw [show ∀ x : Rat, x-0 = x by intro x; grind]; grind)
  have d0 : dy 0 = 1 := by unfold dy; rw [Rat.pow_zero]; grind
  have d := dy_le (Nat.zero_le n)
  have := Rat.mul_le_mul_of_nonneg_right b.1 (show 0 ≤ dy n by have := dy_pos n; grind)
  have := Rat.mul_le_mul_of_nonneg_left d (Rat.abs_nonneg (x := K))
  have := h n
  have := a.reg n 0
  unfold Near at *
  grind

theorem Close.prod (h : Close f g) (t : Tracks x u) :
    Close (fun n => f n * u n) (fun n => g n * u n) := by
  obtain ⟨K,h⟩ := h
  obtain ⟨L,_,b⟩ := t.bound
  exact ⟨L*K, fun n => by rw [Rat.mul_assoc]; exact (h n).mulBound (b n)⟩

def regularName {K : Rat} (h : ∀ m n, Near (K*(dy m+dy n)) (f m) (f n)) :
    {a : RegCauchy // Tracks (mk a) f} := by
  let k := shift K
  have hk := shift_bound K
  have sh (n) : K * dy (n+k) ≤ dy n := by
    have e : dy (n+k) = dy k * dy n := by
      induction n with
      | zero => rw [Nat.zero_add, show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind]; grind
      | succ n ih => rw [Nat.succ_add, dy_half, ih, dy_half n]; grind
    rw [e]
    have := Rat.mul_lt_mul_of_pos_right hk (dy_pos n)
    grind
  let a : RegCauchy := ⟨fun n => f (n+k), fun m n => by
    have := h (m+k) (n+k)
    have := sh m
    have := sh n
    unfold Near at *
    grind⟩
  refine ⟨a, a, rfl, K+1, fun n => ?_⟩
  change Near _ (f (n+k)) (f n)
  have := h (n+k) n
  have := sh n
  unfold Near at *
  grind

theorem regularize {K : Rat} (h : ∀ m n, Near (K*(dy m+dy n)) (f m) (f n)) :
    ∃ x, Tracks x f := ⟨_,(regularName h).property⟩

def boundQ (a : RegCauchy) := (a.seq 0).abs + 2

theorem boundedQ (a : RegCauchy) (n) : Near (boundQ a) (a.seq n) 0 := by
  have c : Near (a.seq 0).abs (a.seq 0) 0 := near_abs.mpr (by
    rw [show a.seq 0-0 = a.seq 0 by grind]; grind)
  have d0 : dy 0 = 1 := by unfold dy; rw [Rat.pow_zero]; grind
  have := dy_le (Nat.zero_le n)
  have := a.reg n 0
  unfold boundQ
  unfold Near at *
  grind

def addName (a b : RegCauchy) :=
  regularName (f := fun n => a.seq n + b.seq n) (K := 2) (by
    intro m n
    have := a.reg m n
    have := b.reg m n
    unfold Near at *
    grind)

def negName (a : RegCauchy) :=
  regularName (f := fun n => -a.seq n) (K := 1) (by
    intro m n
    have := a.reg m n
    unfold Near at *
    grind)

def mulName (a b : RegCauchy) :=
  regularName (f := fun n => a.seq n * b.seq n) (K := boundQ a + boundQ b) (by
    intro m n
    have := (a.reg m n).mulBound (boundedQ b m)
    have := (b.reg m n).mulBound (boundedQ a n)
    unfold Near at *
    grind)

theorem trackAdd (a b : RegCauchy) (h : Tracks (mk a) f) (t : Tracks (mk b) g) :
    Tracks (mk (addName a b).val) (fun n => f n + g n) := by
  apply (addName a b).property.change
  obtain ⟨A,r⟩ := (track a).close h
  obtain ⟨B,s⟩ := (track b).close t
  refine ⟨A+B,fun n => ?_⟩
  have := r n
  have := s n
  unfold Near at *
  grind

theorem trackNeg (a : RegCauchy) (h : Tracks (mk a) f) :
    Tracks (mk (negName a).val) (fun n => -f n) := by
  apply (negName a).property.change
  obtain ⟨A,r⟩ := (track a).close h
  refine ⟨A,fun n => ?_⟩
  have := r n
  unfold Near at *
  grind

theorem trackMul (a b : RegCauchy) (h : Tracks (mk a) f) (t : Tracks (mk b) g) :
    Tracks (mk (mulName a b).val) (fun n => f n * g n) := by
  apply (mulName a b).property.change
  apply (((track a).close h).prod (track b)).trans
  simpa only [Rat.mul_comm] using (((track b).close t).prod h)

theorem related {a b : RegCauchy} (h : a ≈ b) : Tracks (mk a) b.seq := by
  rw [show mk a = mk b from Quotient.sound h]
  exact track b

instance : Add CReal := ⟨Quotient.lift₂ (fun a b => mk (addName a b).val) (by
  intro a b c d h t
  exact (trackAdd a b (related h) (related t)).unique (addName c d).property (fun _ => rfl))⟩
instance : Neg CReal := ⟨Quotient.lift (fun a => mk (negName a).val) (by
  intro a b h
  exact (trackNeg a (related h)).unique (negName b).property (fun _ => rfl))⟩
instance : Sub CReal := ⟨fun x y => x + -y⟩
instance : Mul CReal := ⟨Quotient.lift₂ (fun a b => mk (mulName a b).val) (by
  intro a b c d h t
  exact (trackMul a b (related h) (related t)).unique (mulName c d).property (fun _ => rfl))⟩

theorem Tracks.add : Tracks x f → Tracks y g → Tracks (x+y) (fun n => f n + g n) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact trackAdd _ _

theorem Tracks.neg : Tracks x f → Tracks (-x) (fun n => -f n) := by
  induction x using Quotient.inductionOn
  exact trackNeg _

theorem Tracks.mul : Tracks x f → Tracks y g → Tracks (x*y) (fun n => f n * g n) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact trackMul _ _

noncomputable section
open Classical

def name (x : CReal) := Classical.choose (show ∃ a, mk a = x by
  induction x using Quotient.inductionOn with | _ a => exact ⟨a,rfl⟩)

theorem name_eq (x) : mk (name x) = x := Classical.choose_spec
  (show ∃ a, mk a = x by induction x using Quotient.inductionOn with | _ a => exact ⟨a,rfl⟩)

theorem named (x) : Tracks x (name x).seq := ⟨_, name_eq x, 0, fun _ => by unfold Near; grind⟩

theorem rational (q) : Tracks (ofRat q) (fun _ => q) := track (constQ q)
instance : NatCast CReal := ⟨fun n => ofRat n⟩
instance : IntCast CReal := ⟨fun n => ofRat n⟩
instance (n : Nat) : OfNat CReal n := ⟨ofRat n⟩

theorem ofRat_zero : ofRat 0 = 0 := rfl
theorem ofRat_one : ofRat 1 = 1 := rfl

theorem ofRat_add (a b) : ofRat (a+b) = ofRat a + ofRat b :=
  (rational _).unique ((rational a).add (rational b)) (fun _ => rfl)
theorem ofRat_mul (a b) : ofRat (a*b) = ofRat a * ofRat b :=
  (rational _).unique ((rational a).mul (rational b)) (fun _ => rfl)
theorem ofRat_neg (a) : ofRat (-a) = -ofRat a :=
  (rational _).unique (rational a).neg (fun _ => rfl)
theorem ofRat_sub (a b) : ofRat (a-b) = ofRat a - ofRat b :=
  (rational _).unique ((rational a).add (rational b).neg) (by intro; grind)

theorem add_comm (x y : CReal) : x+y = y+x :=
  ((named x).add (named y)).unique ((named y).add (named x)) (by intro; grind)
theorem add_assoc (x y z : CReal) : x+y+z = x+(y+z) :=
  (((named x).add (named y)).add (named z)).unique
    ((named x).add ((named y).add (named z))) (by intro; grind)
theorem zero_add (x : CReal) : 0+x = x :=
  ((rational 0).add (named x)).unique (named x) (by intro; grind)
theorem add_neg_cancel (x : CReal) : x + -x = 0 :=
  ((named x).add (named x).neg).unique (rational 0) (by intro; grind)
theorem mul_comm (x y : CReal) : x*y = y*x :=
  ((named x).mul (named y)).unique ((named y).mul (named x)) (by intro; grind)
theorem mul_assoc (x y z : CReal) : x*y*z = x*(y*z) :=
  (((named x).mul (named y)).mul (named z)).unique
    ((named x).mul ((named y).mul (named z))) (by intro; grind)
theorem one_mul (x : CReal) : 1*x = x :=
  ((rational 1).mul (named x)).unique (named x) (by intro; grind)
theorem left_distrib (x y z : CReal) : x*(y+z) = x*y+x*z :=
  ((named x).mul ((named y).add (named z))).unique
    (((named x).mul (named y)).add ((named x).mul (named z))) (by intro; grind)

instance : Pow CReal Nat := ⟨fun a n => Nat.rec 1 (fun _ r => r*a) n⟩
instance : SMul Nat CReal := ⟨fun n a => (n : CReal)*a⟩
instance : SMul Int CReal := ⟨fun n a => (n : CReal)*a⟩

theorem neg_mul (x y : CReal) : -x*y = -(x*y) :=
  ((named x).neg.mul (named y)).unique ((named x).mul (named y)).neg (by intro; grind)

instance : CommRing CReal where
  add_zero x := by rw [add_comm, zero_add]
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one x := by rw [mul_comm, one_mul]
  one_mul := one_mul
  left_distrib := left_distrib
  zero_mul x := ((rational 0).mul (named x)).unique (rational 0) (by intro; grind)
  mul_zero x := ((named x).mul (rational 0)).unique (rational 0) (by intro; grind)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((↑(n+1 : Nat)) : Rat) = ofRat (n : Rat) + ofRat 1
    rw [Rat.natCast_add, ofRat_add]; rfl
  neg_add_cancel x := by rw [add_comm, add_neg_cancel]
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := by
    change ofRat (↑(-i) : Rat) * x = -(ofRat (i : Rat)*x)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  zsmul_natCast_eq_nsmul n x := by
    change ofRat ((↑(n : Int)) : Rat) * x = ofRat (n : Rat)*x
    rw [Rat.intCast_natCast]
  intCast_ofNat n := by
    change ofRat ((↑(n : Int)) : Rat) = ofRat (n : Rat)
    rw [Rat.intCast_natCast]
  intCast_neg i := by
    change ofRat (↑(-i) : Rat) = -ofRat (i : Rat)
    rw [Rat.intCast_neg, ofRat_neg]

theorem add_le_add_left (h : x ≤ y) (z : CReal) : z+x ≤ z+y := by
  have t : Below (name x) (name y) := show mk (name x) ≤ mk (name y) by rwa [name_eq,name_eq]
  apply ((named z).add (named x)).le ((named z).add (named y)) (K := 2)
  intro n
  have := t n
  grind

instance : OrderedAdd CReal where
  add_le_left_iff {a b} c := by
    rw [add_comm a, add_comm b]
    refine ⟨fun h => add_le_add_left h c, fun h => ?_⟩
    have g := add_le_add_left h (-c)
    rwa [← add_assoc, ← add_assoc, Ring.neg_add_cancel, zero_add, zero_add] at g

theorem zero_lt_one : (0:CReal) < 1 := ofRat_lt_iff.mpr (show (0:Rat) < 1 by decide)

theorem lowerRat (h : 0 < x) : ∃ q : Rat, 0 < q ∧ ofRat q ≤ x := by
  induction x using Quotient.inductionOn with
  | _ a =>
  change ¬ ∀ n, a.seq n ≤ 0 + (dy n + dy n) at h
  obtain ⟨n,hn⟩ := Classical.not_forall.mp h
  exact ⟨_,by have := dy_pos n; grind,(encl a n).1⟩

theorem approx (x : CReal) (n) :
    ofRat ((name x).seq n - dy n) ≤ x ∧ x ≤ ofRat ((name x).seq n + dy n) := by
  have := encl (name x) n
  rwa [name_eq] at this

theorem shifted (x : CReal) (k : Nat) : Tracks x (fun n => (name x).seq (n+k)) := by
  apply (named x).change
  refine ⟨2,fun n => ?_⟩
  have := (name x).reg n (n+k)
  have := dy_le (show n ≤ n+k by omega)
  unfold Near at *
  grind

theorem mul_pos (a : 0 < x) (b : 0 < y) : 0 < x*y := by
  obtain ⟨p,hp,px⟩ := lowerRat a
  obtain ⟨q,hq,qy⟩ := lowerRat b
  obtain ⟨k,hk⟩ := small 1 (show 0 < min p q by grind)
  have t : ofRat (p/2 * (q/2)) ≤ x*y := by
    apply (rational _).le ((shifted x (k+1)).mul (shifted y (k+1))) (K := 0)
    intro n
    have d := dy_le (show k+1 ≤ n+(k+1) by omega)
    rw [dy_half k] at d
    have u := ofRat_le_iff.mp (le_trans px (approx x (n+(k+1))).2)
    have v := ofRat_le_iff.mp (le_trans qy (approx y (n+(k+1))).2)
    have r := Rat.mul_le_mul_of_nonneg_left (show q/2 ≤ (name y).seq (n+(k+1)) by grind)
      (show 0 ≤ p/2 by grind)
    have s := Rat.mul_le_mul_of_nonneg_right (show p/2 ≤ (name x).seq (n+(k+1)) by grind)
      (show 0 ≤ (name y).seq (n+(k+1)) by grind)
    grind
  have r : 0 < ofRat (p/2 * (q/2)) := ofRat_lt_iff.mpr (Rat.mul_pos (by grind) (by grind))
  grind

theorem mul_strict (h : x < y) (t : 0 < z) : z*x < z*y := by
  have := mul_pos t (show 0 < y-x by grind)
  rw [show z*(y-x) = z*y-z*x by grind] at this
  grind

instance : OrderedRing CReal where
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left := mul_strict
  mul_lt_mul_of_pos_right {a b c} h t := by rw [mul_comm a, mul_comm b]; exact mul_strict h t

theorem mul_nonneg (h : 0 ≤ x) (t : 0 ≤ y) : 0 ≤ x*y := OrderedRing.mul_nonneg h t

theorem scale (h : x ≤ y) (t : 0 ≤ z) : z*x ≤ z*y :=
  OrderedRing.mul_le_mul_of_nonneg_left h t

theorem positive_gap (h : x < y) : ∃ q : Rat, 0 < q ∧ x + ofRat q ≤ y := by
  obtain ⟨q,r,s⟩ := lowerRat (show 0 < y-x by grind)
  exact ⟨q,r,by grind⟩

theorem closed {K : Rat} (h : ∀ n, x ≤ y + ofRat (K*dy n)) : x ≤ y := by
  by_cases t : x ≤ y
  · exact t
  obtain ⟨q,hq,e⟩ := positive_gap (show y < x from t)
  obtain ⟨n,hn⟩ := small K hq
  have := ofRat_lt_iff.mpr hn
  have := h n
  grind

theorem tiny {e : CReal} (he : 0 < e) (c : CReal) : ∃ n, c * ofRat (dy n) < e := by
  obtain ⟨q,hq,t⟩ := lowerRat he
  obtain ⟨m,hm⟩ := archimedean c
  obtain ⟨n,hn⟩ := small m hq
  have a := ofRat_lt_iff.mpr hn
  rw [ofRat_mul] at a
  have b := scale hm (show 0 ≤ ofRat (dy n) by
    exact ofRat_le_iff.mpr (by have := dy_pos n; grind))
  exact ⟨n,by grind⟩

theorem Tracks.enclose (h : Tracks x f) {p : Rat} (a : ∀ n, p ≤ f n) : ofRat p ≤ x :=
  (rational p).le h (K := 0) (fun n => by have := a n; grind)
theorem Tracks.cap (h : Tracks x f) {p : Rat} (a : ∀ n, f n ≤ p) : x ≤ ofRat p :=
  h.le (rational p) (K := 0) (fun n => by have := a n; grind)

/-- One rational bisection step. Only the branch test needs a decision. -/
def halves (P : Rat → Prop) [DecidablePred P] (a b : Rat) : Nat → Rat × Rat
  | 0 => (a,b)
  | n+1 =>
    let (l,r) := halves P a b n
    let m := (l+r)/2
    if P m then (m,r) else (l,m)

theorem bisect (P : Rat → Prop) {a b : Rat} (ab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ x : CReal, ∀ n, ∃ l r : Rat, P l ∧ ¬ P r ∧ ofRat l ≤ x ∧ x ≤ ofRat r ∧
      r-l = (b-a)*dy n := by
  let L n := (halves P a b n).1
  let R n := (halves P a b n).2
  have step (n) : (L (n+1) = (L n+R n)/2 ∧ R (n+1) = R n ∧ P ((L n+R n)/2)) ∨
      (L (n+1) = L n ∧ R (n+1) = (L n+R n)/2 ∧ ¬ P ((L n+R n)/2)) := by
    unfold L R
    rw [halves]
    simp only
    split <;> grind
  have inv (n) : P (L n) ∧ ¬ P (R n) ∧ L n ≤ R n ∧ R n-L n = (b-a)*dy n := by
    induction n with
    | zero =>
      change P a ∧ ¬ P b ∧ a ≤ b ∧ b-a = (b-a)*dy 0
      rw [show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind]
      grind
    | succ n ih =>
      rw [dy_half]
      have := step n
      grind
  have nest {m n} (h : m ≤ n) : L m ≤ L n ∧ R n ≤ R m := by
    induction h with
    | refl => grind
    | @step k h ih => have := step k; have := inv k; grind
  have cross (m n) : L m ≤ R n := by
    rcases Nat.le_total m n with t|t
    · have := nest t; have := inv n; grind
    · have := nest t; have := inv m; grind
  obtain ⟨x,hx⟩ := regularize (f := L) (K := b-a) (by
    intro m n
    have := cross m n
    have := cross n m
    have := inv n
    have := inv m
    unfold Near
    grind)
  have hr : Tracks x R := hx.change ⟨b-a,fun n => by have := inv n; unfold Near; grind⟩
  exact ⟨x, fun n => ⟨L n,R n,(inv n).1,(inv n).2.1,hr.enclose (cross n),
    hx.cap (fun m => cross m n),(inv n).2.2.2⟩⟩

theorem exists_recip (hx : 0 < x) : ∃ y, x*y = 1 := by
  obtain ⟨q,hq,t⟩ := lowerRat hx
  let b := 2/q
  have hb : 0 < b := (Rat.lt_div_iff hq).2 (by grind)
  have u := scale t (show 0 ≤ ofRat b from ofRat_le_iff.mpr (by grind))
  rw [← ofRat_mul, show b*q = 2 from Rat.div_mul_cancel (by grind)] at u
  have e : ofRat 1 < ofRat 2 := ofRat_lt_iff.mpr (by grind)
  rw [ofRat_one] at e
  obtain ⟨y,hy⟩ := bisect (fun r => x*ofRat r ≤ 1) (a := 0) (b := b)
    (by grind) (by rw [ofRat_zero]; grind) (by grind)
  refine ⟨y, ?_⟩
  have squeeze (n) : x*y ≤ 1+x*ofRat b*ofRat (dy n) ∧
      1 ≤ x*y+x*ofRat b*ofRat (dy n) := by
    obtain ⟨l,r,hl,hr,ly,yr,d⟩ := hy n
    have g := congrArg ofRat d
    rw [ofRat_sub,ofRat_mul,ofRat_sub,ofRat_zero] at g
    have t1 := scale ly (show 0 ≤ x by grind)
    have t2 := scale yr (show 0 ≤ x by grind)
    have t3 := congrArg (x * ·) g
    grind
  rcases le_total (x*y) 1 with a|a
  · apply le_antisymm a
    by_cases s : 1 ≤ x*y
    · exact s
    obtain ⟨n,hn⟩ := tiny (show 0 < 1-x*y by grind) (x*ofRat b)
    have := squeeze n
    grind
  · apply le_antisymm _ a
    by_cases s : x*y ≤ 1
    · exact s
    obtain ⟨n,hn⟩ := tiny (show 0 < x*y-1 by grind) (x*ofRat b)
    have := squeeze n
    grind

def recip (x : CReal) : CReal := if h : ∃ y, x*y = 1 then h.choose else 0
instance : Div CReal := ⟨fun x y => x*recip y⟩
theorem cancel (h : 0 < x) : x*recip x = 1 := by
  rw [recip, dite_eq_left (exists_recip h)]
  exact (exists_recip h).choose_spec
theorem recip_pos (h : 0 < x) : 0 < recip x := by
  have := cancel h
  by_cases t : 0 < recip x
  · exact t
  have := scale (show recip x ≤ 0 by grind) (show 0 ≤ x by grind)
  grind
theorem div_def (x y : CReal) : x/y = x*recip y := rfl
theorem div_cancel (h : 0 < y) (x) : x/y*y = x := by
  rw [div_def,mul_assoc,mul_comm (recip y),cancel h]
  grind
theorem div_pos (a : 0 < x) (b : 0 < y) : 0 < x/y := mul_pos a (recip_pos b)

theorem mul_cancel (h : 0 < z) (g : x*z = y*z) : x = y := by
  have := congrArg (· * recip z) g
  rw [mul_assoc,mul_assoc,cancel h] at this
  grind

/-! Rational Taylor series. The factorial is kept in the coefficient recurrence. -/
end
def fact : Nat → Rat
  | 0 => 1
  | n+1 => fact n * (↑n+1)

def term (x : Rat) (n : Nat) := x^n / fact n
def expSum (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => expSum x n + term x (n+1)

theorem fact_pos (n) : 0 < fact n := by
  induction n with
  | zero => rw [fact]; decide
  | succ n ih => rw [fact]; exact Rat.mul_pos ih (by have := Rat.natCast_nonneg (a := n); grind)

theorem term_zero (q) : term q 0 = 1 := by
  rw [term,fact,Rat.pow_zero]; grind

theorem term_step (q : Rat) (n : Nat) : (↑n+1 : Rat)*term q (n+1) = q * term q n := by
  have t := Rat.mul_inv_cancel (↑n+1 : Rat) (by have := Rat.natCast_nonneg (a := n); grind)
  unfold term
  rw [fact, Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem term_one (q) : term q 1 = q := by
  have := term_step q 0
  rw [term_zero] at this
  grind

def radius (n : Nat) := 2 / fact (n+1)
theorem rad_pos (n) : 0 < radius n := (Rat.lt_div_iff (fact_pos _)).2 (by grind)

theorem rad_half (n) : 2*radius (n+1) ≤ radius n := by
  apply Rat.le_of_mul_le_mul_right _ (fact_pos (n+2))
  have a : radius (n+1)*fact (n+2) = 2 := Rat.div_mul_cancel (by have := fact_pos (n+2); grind)
  have b : radius n*fact (n+1) = 2 := Rat.div_mul_cancel (by have := fact_pos (n+1); grind)
  rw [show fact (n+2) = fact (n+1)*((↑(n+1 : Nat) : Rat)+1) from rfl] at a ⊢
  have := Rat.natCast_nonneg (a := n)
  rw [Rat.mul_assoc 2, a, ← Rat.mul_assoc, b]
  grind

theorem rad_dy (n) : radius n ≤ 2*dy n := by
  induction n with
  | zero => simp only [radius,fact,dy,Rat.pow_zero]; grind
  | succ n ih => rw [dy_half]; have := rad_half n; grind

theorem unit_pow {q : Rat} (h : Near 1 q 0) (n : Nat) : Near 1 (q^n) 0 := by
  induction n with
  | zero => rw [Rat.pow_zero]; unfold Near; grind
  | succ n ih =>
    have := ih.mulBound h
    rw [Rat.pow_succ]
    unfold Near at *
    grind

theorem term_est {q} (h : Near 1 q 0) (n) : Near (radius n/2) (term q (n+1)) 0 := by
  have t := unit_pow h (n+1)
  have s : 0 < (fact (n+1))⁻¹ := Rat.inv_pos.mpr (fact_pos _)
  have g := t.mulBound (show Near (fact (n+1))⁻¹ (fact (n+1))⁻¹ 0 by unfold Near; grind)
  rw [term, radius, Rat.div_def, Rat.div_def]
  unfold Near at *
  grind

theorem taylor_diff {q} (h : Near 1 q 0) {N M : Nat} (le : N ≤ M) :
    Near (radius N - radius M) (expSum q M) (expSum q N) := by
  induction le with
  | refl => unfold Near; grind
  | @step m _ ih =>
    rw [expSum]
    have := term_est h m
    have := rad_half m
    unfold Near at *
    grind

theorem expSum_tail {q : Rat} (h : q.abs ≤ 1) {N M : Nat} (le : N ≤ M) :
    (expSum q M - expSum q N).abs ≤ 2 / fact (N+1) := by
  have a : Near 1 q 0 := near_abs.mpr (by rwa [show q-0 = q by grind])
  have := taylor_diff a le
  have := rad_pos M
  change _ ≤ radius N
  rw [← near_abs]
  unfold Near at *
  grind

theorem sum_diff {q} (h : Near 1 q 0) {N M : Nat} (le : N ≤ M) :
    Near (2*dy N) (expSum q M) (expSum q N) := by
  have := taylor_diff h le
  have := rad_pos M
  have := rad_dy N
  unfold Near at *
  grind

def unitName (q : Rat) (h : Near 1 q 0) : RegCauchy :=
  ⟨fun n => expSum q (n+1),fun m n => by
    have := dy_pos m
    have := dy_pos n
    rcases Nat.le_total m n with t|t
    · have s := sum_diff h (Nat.succ_le_succ t)
      rw [dy_half] at s
      unfold Near at *
      grind
    · have s := sum_diff h (Nat.succ_le_succ t)
      rw [dy_half] at s
      unfold Near at *
      grind⟩

instance (r a b : Rat) : Decidable (Near r a b) := by unfold Near; infer_instance
def rexpUnit (q : Rat) := if h : Near 1 q 0 then mk (unitName q h) else 0

theorem unit_tracks {q} (h : Near 1 q 0) :
    Tracks (rexpUnit q) (fun n => expSum q (2*n)) := by
  rw [rexpUnit,dite_eq_left h]
  apply (track _).change
  refine ⟨4,fun n => ?_⟩
  change Near _ (expSum q (n+1)) _
  have := sum_diff h (show n ≤ 2*n by omega)
  have := sum_diff h (show n ≤ n+1 by omega)
  unfold Near at *
  grind

/-! Finite convolution. Differentiating the coefficients algebraically proves
the binomial identity without a library of combinatorial sums. -/
def conv (f g : Seq) : Nat → Rat
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + conv (fun i => f (i+1)) g n

theorem conv_right (f g : Seq) (n) :
    conv f g (n+1) = f (n+1)*g 0 + conv f (fun i => g (i+1)) n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    rw [conv, ih (fun i => f (i+1)), conv.eq_2 f (fun i => g (i+1))]
    grind

theorem conv_weight (f g : Seq) (n : Nat) :
    (n:Rat)*conv f g n = conv (fun i => (i:Rat)*f i) g n +
      conv f (fun i => (i:Rat)*g i) n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    have lin (u v : Seq) (k : Nat) :
        conv (fun i => u i + v i) g k = conv u g k + conv v g k := by
      induction k generalizing u v with
      | zero => simp only [conv]; grind
      | succ k t =>
        have a := t (fun i => u (i+1)) (fun i => v (i+1))
        simp only [conv]
        grind
    have s := lin (fun i => (i:Rat)*f (i+1)) (fun i => f (i+1)) n
    have r := ih (fun i => f (i+1))
    simp only [conv, Rat.natCast_add, show ((↑(1 : Nat)) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul] at *
    grind

theorem conv_scale (c : Rat) (f g : Seq) (n) :
    conv (fun i => c*f i) g n = c*conv f g n ∧
    conv f (fun i => c*g i) n = c*conv f g n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    have := ih (fun i => f (i+1))
    simp only [conv]
    grind

theorem conv_term (p q n) : conv (term p) (term q) n = term (p+q) n := by
  induction n with
  | zero => simp only [conv,term_zero]; grind
  | succ n ih =>
    have t := conv_weight (term p) (term q) (n+1)
    rw [conv.eq_2 (fun i => (i:Rat)*term p i), conv_right (term p)
      (fun i => (i:Rat)*term q i)] at t
    have e (x : Rat) : (fun i : Nat => (↑(i+1 : Nat) : Rat)*term x (i+1)) =
        (fun i => x*term x i) := by
      funext i
      rw [Rat.natCast_add]
      exact term_step x i
    rw [e, e, (conv_scale ..).1, (conv_scale ..).2, ih, Rat.natCast_add] at t
    have r := term_step (p+q) n
    have s : 0 < (n:Rat)+1 := by have := Rat.natCast_nonneg (a := n); grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by grind) s)
      (Rat.le_of_mul_le_mul_left (by grind) s)

theorem conv_sum (f : Seq) (q n) :
    conv f (expSum q) (n+1) = conv f (expSum q) n + conv f (term q) (n+1) := by
  induction n generalizing f with
  | zero => simp only [conv,expSum,term_zero]; grind
  | succ n ih =>
    have := ih (fun i => f (i+1))
    rw [conv.eq_2 f (expSum q), conv.eq_2 f (expSum q), conv.eq_2 f (term q), this, expSum]
    grind

theorem addition_series (p q n) :
    expSum (p+q) n = conv (term p) (expSum q) n := by
  induction n with
  | zero => simp only [conv,expSum,term_zero]; grind
  | succ n ih => rw [expSum,conv_sum,conv_term,ih]

theorem conv_const (p c n) :
    conv (term p) (fun _ => c) n = expSum p n*c := by
  induction n with
  | zero => simp only [conv,expSum,term_zero]
  | succ n ih => rw [conv_right,ih,expSum]; grind

theorem conv_error (f g : Seq) (c K : Rat) (n : Nat)
    (h : ∀ i j, i+j=n → Near K (f i*g j) (f i*c)) :
    Near (((n:Rat)+1)*K) (conv f g n) (conv f (fun _ => c) n) := by
  induction n generalizing f with
  | zero => rw [conv,conv]; have := h 0 0 rfl; unfold Near at *; grind
  | succ n ih =>
    have := ih (fun i => f (i+1)) (by intro i j e; apply h; omega)
    have := h 0 (n+1) (by omega)
    rw [conv,conv.eq_2 f (fun _ => c)]
    unfold Near at *
    grind

theorem dy_mul (i j) : dy i*dy j = dy (i+j) := by
  induction j with
  | zero => rw [show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind]; grind
  | succ j ih => rw [dy_half, Nat.add_succ,dy_half (i+j)]; grind

theorem term_dy {p} (h : Near 1 p 0) (i) : Near (2*dy i) (term p i) 0 := by
  cases i with
  | zero => rw [term_zero,show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind]; unfold Near; grind
  | succ i =>
    have := term_est h i
    have := rad_dy i
    rw [dy_half]
    unfold Near at *
    grind

theorem n_dy (n : Nat) : ((n:Rat)+1)*dy n ≤ 1 := by
  induction n with
  | zero => rw [show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind]; grind
  | succ n ih =>
    have := dy_le (Nat.zero_le n)
    rw [show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind] at this
    rw [dy_half]
    grind

theorem unit_add {p q} (a : Near 1 p 0) (b : Near 1 q 0) (c : Near 1 (p+q) 0) :
    rexpUnit (p+q) = rexpUnit p * rexpUnit q := by
  apply Tracks.unique ((unit_tracks c).change (g := fun n => expSum p (2*n)*expSum q (2*n)) ?_)
    ((unit_tracks a).mul (unit_tracks b)) (fun _ => rfl)
  refine ⟨8,fun n => ?_⟩
  dsimp only
  rw [addition_series, ← conv_const]
  have t := conv_error (term p) (expSum q) (expSum q (2*n)) (4*dy (2*n)) (2*n) (by
    intro i j e
    have := (sum_diff b (show j ≤ 2*n by omega)).mulBound (term_dy a i)
    rw [← e, ← dy_mul]
    rw [← e] at this
    unfold Near at *
    grind)
  have h := Rat.mul_le_mul_of_nonneg_right (n_dy n) (show 0 ≤ dy n by have := dy_pos n; grind)
  have d : dy (2*n) = dy n * dy n := by rw [dy_mul]; congr 1; omega
  have := Rat.mul_nonneg (show 0 ≤ dy n by have := dy_pos n; grind)
    (show 0 ≤ dy n by have := dy_pos n; grind)
  rw [d] at t
  unfold Near at *
  grind

theorem unit_zero : rexpUnit 0 = 1 := by
  apply (unit_tracks (show Near 1 0 0 by unfold Near; grind)).unique (rational 1)
  have e (n) : expSum 0 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [expSum,ih,term,Rat.pow_succ,Rat.div_def]; grind
  exact fun n => e (2*n)

theorem even_pos (p : Rat) (n) : 0 ≤ term p (2*n) := by
  rw [term, Rat.div_def, show 2*n=n+n by omega, Semiring.pow_add]
  apply Rat.mul_nonneg _ (by have := Rat.inv_pos.mpr (fact_pos (n+n)); grind)
  rcases (show 0 ≤ p^n ∨ p^n ≤ 0 from Rat.le_total) with a|a
  · exact Rat.mul_nonneg a a
  · have := Rat.mul_nonneg (show 0 ≤ -(p^n) by grind) (show 0 ≤ -(p^n) by grind); grind

theorem unit_tangent {p} (h : Near 1 p 0) : ofRat (1+p) ≤ rexpUnit p := by
  have odd (n) : 1+p ≤ expSum p (2*n+1) := by
    induction n with
    | zero => change 1+p ≤ expSum p 1; rw [expSum,term_one,expSum]; grind
    | succ n ih =>
      let i := 2*(n+1)
      have a := even_pos p (n+1)
      have b := term_step p i
      have t := Rat.mul_nonneg (show 0 ≤ (i:Rat)+1+p by
        have := Rat.natCast_nonneg (a := i); unfold Near at h; grind) a
      have g : 0 ≤ term p i + term p (i+1) := by
        apply Rat.le_of_mul_le_mul_left _ (show 0 < (i:Rat)+1 by
          have := Rat.natCast_nonneg (a := i); grind)
        grind
      unfold i at g
      rw [show 2*(n+1) = 2*n+1+1 by omega] at g ⊢
      rw [expSum,expSum]
      grind
  apply (rational (1+p)).le (unit_tracks h) (K := 2)
  intro n
  have := odd n
  have := (sum_diff h (show 2*n ≤ 2*n+1 by omega)).1
  have := dy_le (show n ≤ 2*n by omega)
  grind

def fits (q : Rat) (k : Nat) := Near 1 (q * dy k) 0
theorem fits_shift (q : Rat) : fits q (shift q.abs) := by
  let k := shift q.abs
  have t := shift_bound q.abs
  have b : Near q.abs q 0 := near_abs.mpr (by rw [show q-0=q by grind]; grind)
  have g := b.mulBound (show Near (dy k) (dy k) 0 by have := dy_pos k; unfold Near; grind)
  unfold fits Near
  unfold Near at g
  grind

theorem fits_some (q) : ∃ k, fits q k := ⟨_,fits_shift q⟩

theorem fits_more {q k l} (h : fits q k) (t : k ≤ l) : fits q l := by
  induction t with
  | refl => exact h
  | step _ ih => unfold fits Near at *; rw [dy_half]; grind

def scaledExp (q : Rat) (k : Nat) := (rexpUnit (q*dy k))^(2^k : Nat)
def rexpRat (q : Rat) := scaledExp q (shift q.abs)

theorem stable {q k l} (h : fits q k) (t : k ≤ l) : scaledExp q l = scaledExp q k := by
  induction t with
  | refl => rfl
  | @step i e ih =>
    have a := fits_more h e
    have b := fits_more a (Nat.le_succ i)
    have d : q*dy (i+1)+q*dy (i+1) = q*dy i := by rw [dy_half]; grind
    have g := unit_add b b (by rw [d]; exact a)
    rw [d] at g
    rw [← ih,scaledExp,scaledExp,Nat.pow_succ,Nat.mul_two,Semiring.pow_add,g,
      CommSemiring.mul_pow]

theorem rat_scale {q k} (h : fits q k) : rexpRat q = scaledExp q k := by
  unfold rexpRat
  rcases Nat.le_total (shift q.abs) k with t|t
  · exact (stable (fits_shift q) t).symm
  · exact stable h t

theorem rat_add (p q) : rexpRat (p+q) = rexpRat p * rexpRat q := by
  obtain ⟨i,a⟩ := fits_some p
  obtain ⟨j,b⟩ := fits_some q
  obtain ⟨k,c⟩ := fits_some (p+q)
  let n := i+j+k
  have u := fits_more a (show i ≤ n by omega)
  have v := fits_more b (show j ≤ n by omega)
  have w := fits_more c (show k ≤ n by omega)
  rw [rat_scale w,rat_scale u,rat_scale v,scaledExp,scaledExp,scaledExp,Rat.add_mul,
    unit_add u v (by rw [← Rat.add_mul]; exact w),CommSemiring.mul_pow]

theorem rat_unit {p} (h : Near 1 p 0) : rexpRat p = rexpUnit p := by
  have e : p*dy 0 = p := by unfold dy; rw [Rat.pow_zero]; grind
  rw [rat_scale (k := 0) (by unfold fits; rw [e]; exact h),scaledExp,e,Nat.pow_zero]
  grind

theorem rat_zero : rexpRat 0 = 1 := by rw [rat_unit (by unfold Near; grind),unit_zero]

theorem square (x : CReal) : 0 ≤ x*x := by
  rcases le_total 0 x with h|h
  · exact mul_nonneg h h
  have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem rat_tangent (p) : 1 + ofRat p ≤ rexpRat p := by
  obtain ⟨k,h⟩ := fits_some p
  induction k generalizing p with
  | zero =>
    unfold fits at h
    rw [show p*dy 0 = p by unfold dy; rw [Rat.pow_zero]; grind] at h
    rw [rat_unit h,← ofRat_one,← ofRat_add]
    exact unit_tangent h
  | succ k ih =>
    have a := ih (p/2) (by
      unfold fits at *; rw [dy_half] at h
      rw [show p/2*dy k = p*(dy k/2) by grind]; exact h)
    have b := square (rexpRat (p/2)-1)
    have e : p/2+p/2 = p := by grind
    have d := rat_add (p/2) (p/2)
    have c := ofRat_add (p/2) (p/2)
    rw [e] at c d
    grind

theorem rat_pos (p) : 0 < rexpRat p := by
  have a := rat_add (p/2) (p/2)
  rw [show p/2+p/2=p by grind] at a
  have b := rat_add p (-p)
  rw [show p + -p = 0 by grind, rat_zero] at b
  have := square (rexpRat (p/2))
  by_cases h : rexpRat p = 0
  · rw [h,Semiring.zero_mul] at b; grind
  grind

theorem rat_slope (p q) : rexpRat p + rexpRat p*(ofRat q - ofRat p) ≤ rexpRat q := by
  have := scale (rat_tangent (q-p)) (show 0 ≤ rexpRat p by have := rat_pos p; grind)
  rw [ofRat_sub,← rat_add,show p+(q-p)=q by grind] at this
  grind

theorem rat_mono {p q} (h : p ≤ q) : rexpRat p ≤ rexpRat q := by
  have := rat_slope p q
  have := mul_nonneg (show 0 ≤ rexpRat p by have := rat_pos p; grind)
    (show 0 ≤ ofRat q-ofRat p by have := ofRat_le_iff.mpr h; grind)
  grind

/-- Uniform Lipschitz constant on every interval bounded above by B. -/
theorem rat_lipschitz {p q B} (h : p ≤ q) (t : q ≤ B) :
    rexpRat q - rexpRat p ≤ rexpRat B * (ofRat q-ofRat p) := by
  have := rat_slope q p
  have := scale (rat_mono t) (show 0 ≤ ofRat q-ofRat p by have := ofRat_le_iff.mpr h; grind)
  grind

theorem squeeze {a b c : CReal} (h : ∀ n, a ≤ b + c * ofRat (dy n)) : a ≤ b := by
  by_cases t : a ≤ b
  · exact t
  obtain ⟨n,hn⟩ := tiny (show 0 < a-b by grind) c
  have := h n
  grind

/-- The extension is bracketed by the values at *all* rational endpoints. -/
def Extension (x y : CReal) :=
  (∀ p, ofRat p ≤ x → rexpRat p ≤ y) ∧ (∀ q, x ≤ ofRat q → y ≤ rexpRat q)

theorem extend (x : CReal) : ∃ y, Extension x y := by
  obtain ⟨m,hm⟩ := archimedean x
  obtain ⟨b,hb⟩ := archimedean (rexpRat m)
  let P (r : Rat) := ∃ p, ofRat p ≤ x ∧ ofRat r < rexpRat p
  have h0 : P 0 := ⟨_,(approx x 0).1,rat_pos _⟩
  have h1 : ¬ P b := by
    rintro ⟨p,h,g⟩
    have := rat_mono (ofRat_le_iff.mp (le_trans h hm))
    grind
  obtain ⟨y,hy⟩ := bisect P (Rat.natCast_nonneg (a := b)) h0 h1
  refine ⟨y, ?_, ?_⟩
  · intro p hp
    apply closed (K := (b:Rat)-0)
    intro n
    obtain ⟨l,r,_,t,s,_,e⟩ := hy n
    have g : rexpRat p ≤ ofRat r := by
      by_cases k : rexpRat p ≤ ofRat r
      · exact k
      exact False.elim (t ⟨p,hp,k⟩)
    rw [← e,ofRat_sub]
    grind
  · intro q hq
    apply closed (K := (b:Rat)-0)
    intro n
    obtain ⟨l,r,⟨p,hp,t⟩,_,_,s,e⟩ := hy n
    have := rat_mono (ofRat_le_iff.mp (le_trans hp hq))
    rw [← e,ofRat_sub]
    grind

/-- Produce a regular name by k successive squarings, retaining the
computational content of the rational Taylor name. -/
def squares (a : RegCauchy) : Nat → RegCauchy
  | 0 => a
  | n+1 => let b := squares a n; (mulName b b).val

theorem squares_eq (a : RegCauchy) (k : Nat) : mk (squares a k) = mk a ^ (2^k : Nat) := by
  induction k with
  | zero => rw [squares,Nat.pow_zero]; grind
  | succ n ih =>
    change mk (squares a n) * mk (squares a n) = _
    rw [ih,Nat.pow_succ,Nat.mul_two,Semiring.pow_add]

def expRatName (p : Rat) :=
  squares (unitName (p * dy (shift p.abs)) (fits_shift p)) (shift p.abs)

theorem expRatName_eq (p : Rat) : mk (expRatName p) = rexpRat p := by
  rw [expRatName,squares_eq,rexpRat,scaledExp,rexpUnit,dite_eq_left (show Near 1 (p * dy (shift p.abs)) 0 from fits_shift p)]

def expDiagonal (a : RegCauchy) (n : Nat) := (expRatName (a.seq n)).seq n
def expBound (a : RegCauchy) := (expRatName (a.seq 0 + 3)).seq 0 + 2

theorem diagonal_est (a : RegCauchy) {y} (h : Extension (mk a) y) (n) :
    ofRat (expDiagonal a n - expBound a * dy n) ≤ y ∧
    y ≤ ofRat (expDiagonal a n + expBound a * dy n) := by
  let B := a.seq 0 + 3
  have d0 : dy 0 = 1 := by unfold dy; rw [Rat.pow_zero]; grind
  have dn := dy_pos n
  have lim : a.seq n + dy n ≤ B := by
    have := (a.reg n 0).1
    have := dy_le (Nat.zero_le n)
    unfold B
    grind
  have u := h.1 _ (encl a n).1
  have v := h.2 _ (encl a n).2
  have m := rat_lipschitz (show a.seq n - dy n ≤ a.seq n by grind)
    (show a.seq n ≤ B by grind)
  have t := rat_lipschitz (show a.seq n ≤ a.seq n + dy n by grind) lim
  rw [ofRat_sub] at m
  rw [ofRat_add] at t
  have e := encl (expRatName (a.seq n)) n
  rw [expRatName_eq,ofRat_sub,ofRat_add] at e
  have b := (encl (expRatName B) 0).2
  rw [expRatName_eq,ofRat_add,d0,ofRat_one] at b
  have := scale b (show 0 ≤ ofRat (dy n) from ofRat_le_iff.mpr (by grind))
  rw [ofRat_sub,ofRat_add,ofRat_mul]
  unfold expDiagonal expBound
  rw [ofRat_add,show ofRat 2 = (1:CReal)+1 by rw [← ofRat_one,← ofRat_add]; congr 1; grind]
  grind

theorem diagonal_reg (a : RegCauchy) (m n) :
    Near (expBound a * (dy m+dy n)) (expDiagonal a m) (expDiagonal a n) := by
  obtain ⟨y,h⟩ := extend (mk a)
  have p := diagonal_est a h m
  have q := diagonal_est a h n
  have := ofRat_le_iff.mp (le_trans p.1 q.2)
  have := ofRat_le_iff.mp (le_trans q.1 p.2)
  unfold Near
  grind

def expName (a : RegCauchy) := (regularName (diagonal_reg a)).val

theorem expName_eq (a : RegCauchy) {y} (h : Extension (mk a) y) : mk (expName a) = y := by
  have g : Tracks (mk (expName a)) (expDiagonal a) := (regularName (diagonal_reg a)).property
  have t : Tracks y (expDiagonal a) := by
    apply (named y).change
    refine ⟨expBound a + 1, fun n => ?_⟩
    have p := diagonal_est a h n
    have q := approx y n
    have := ofRat_le_iff.mp (le_trans p.1 q.2)
    have := ofRat_le_iff.mp (le_trans q.1 p.2)
    unfold Near
    grind
  exact g.unique t (fun _ => rfl)

def rexp : CReal → CReal := Quotient.lift (fun a => mk (expName a)) (by
  intro a b h
  obtain ⟨y,t⟩ := extend (mk a)
  rw [expName_eq a t]
  rw [show mk a = mk b from Quotient.sound h] at t
  exact (expName_eq b t).symm)

theorem exp_spec (x) : Extension x (rexp x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    obtain ⟨y,h⟩ := extend (mk a)
    change Extension (mk a) (mk (expName a))
    rw [expName_eq a h]
    exact h

noncomputable section
open Classical
theorem rexp_ofRat (q) : rexp (ofRat q) = rexpRat q :=
  le_antisymm ((exp_spec _).2 q (le_refl _)) ((exp_spec _).1 q (le_refl _))

theorem rexp_zero : rexp 0 = 1 := by rw [← ofRat_zero,rexp_ofRat,rat_zero]

theorem rexp_pos (x) : 0 < rexp x := by
  have a := (exp_spec x).1 _ (approx x 0).1
  have := rat_pos ((name x).seq 0 - dy 0)
  grind

theorem one_add_le_rexp (x) : 1 + x ≤ rexp x := by
  apply closed (K := 2)
  intro n
  have t := (exp_spec x).1 _ (approx x n).1
  have a := rat_tangent ((name x).seq n - dy n)
  have b := (approx x n).2
  rw [ofRat_sub] at a
  rw [ofRat_add] at b
  rw [show 2*dy n = dy n+dy n by grind, ofRat_add]
  grind

theorem prod_le {a b c d : CReal} (ab : a ≤ b) (cd : c ≤ d) (ac : 0 ≤ a) (dd : 0 ≤ d) :
    a*c ≤ b*d := by
  have := scale cd ac
  have := scale ab dd
  grind

theorem rexp_add (x y) : rexp (x+y) = rexp x * rexp y := by
  obtain ⟨B,hB⟩ := archimedean (x+y+1+1+1+1)
  have bounds (n) : ∃ p q, rexpRat p ≤ rexp (x+y) ∧ rexp (x+y) ≤ rexpRat q ∧
      rexpRat p ≤ rexp x * rexp y ∧ rexp x * rexp y ≤ rexpRat q ∧
      rexpRat q - rexpRat p ≤ (rexpRat B + rexpRat B + rexpRat B + rexpRat B)*ofRat (dy n) := by
    let l (z : CReal) := (name z).seq n - dy n
    let u (z : CReal) := (name z).seq n + dy n
    have lo (z) : ofRat (l z) ≤ z := (approx z n).1
    have hi (z) : z ≤ ofRat (u z) := (approx z n).2
    have gap (z) : ofRat (u z) - ofRat (l z) = ofRat (dy n)+ofRat (dy n) := by
      unfold u l; rw [ofRat_sub,ofRat_add]; grind
    have a : ofRat (l x + l y) ≤ x+y := by rw [ofRat_add]; have := lo x; have := lo y; grind
    have b : x+y ≤ ofRat (u x + u y) := by rw [ofRat_add]; have := hi x; have := hi y; grind
    refine ⟨l x + l y, u x + u y,(exp_spec _).1 _ a,(exp_spec _).2 _ b,?_,?_,?_⟩
    · rw [rat_add]
      exact prod_le ((exp_spec x).1 _ (lo x)) ((exp_spec y).1 _ (lo y))
        (by have := rat_pos (l x); grind) (by have := rexp_pos y; grind)
    · rw [rat_add]
      exact prod_le ((exp_spec x).2 _ (hi x)) ((exp_spec y).2 _ (hi y))
        (by have := rexp_pos x; grind) (by have := rat_pos (u y); grind)
    · have d : ofRat (dy n) ≤ 1 := ofRat_le_iff.mpr (by
        have := dy_le (Nat.zero_le n)
        rw [show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind] at this
        exact this)
      have t := rat_lipschitz (ofRat_le_iff.mp (le_trans a b))
        (show u x + u y ≤ (B:Rat) by
          apply ofRat_le_iff.mp
          rw [ofRat_add]
          have := gap x; have := gap y; have := lo x; have := lo y; grind)
      rw [ofRat_add (u x) (u y),ofRat_add (l x) (l y)] at t
      have := congrArg (rexpRat B * ·) (gap x)
      have := congrArg (rexpRat B * ·) (gap y)
      grind
  apply le_antisymm <;> apply squeeze (c := rexpRat B + rexpRat B + rexpRat B + rexpRat B) <;>
    intro n <;> obtain ⟨p,q,h⟩ := bounds n <;> grind

theorem rexp_slope (x y) : rexp x + rexp x*(y-x) ≤ rexp y := by
  have := scale (one_add_le_rexp (y-x)) (show 0 ≤ rexp x by have := rexp_pos x; grind)
  rw [← rexp_add, show x+(y-x)=y by grind] at this
  grind

theorem rexp_mono (h : x ≤ y) : rexp x ≤ rexp y := by
  have := rexp_slope x y
  have := mul_nonneg (show 0 ≤ rexp x by have := rexp_pos x; grind) (show 0 ≤ y-x by grind)
  grind

theorem rexp_strictMono (h : x < y) : rexp x < rexp y := by
  have := rexp_slope x y
  have := mul_pos (rexp_pos x) (show 0 < y-x by grind)
  grind

theorem rexp_inj (h : rexp x = rexp y) : x = y := by
  by_cases a : x < y
  · have := rexp_strictMono a; grind
  by_cases b : y < x
  · have := rexp_strictMono b; grind
  grind

theorem rexp_lipschitz {B} (h : x ≤ y) (t : y ≤ B) :
    rexp y - rexp x ≤ rexp B * (y-x) := by
  have := rexp_slope y x
  have := scale (rexp_mono t) (show 0 ≤ y-x by grind)
  grind

theorem rexp_neg (x) : rexp x * rexp (-x) = 1 := by
  rw [← rexp_add,add_neg_cancel,rexp_zero]

theorem exp_surj (hy : 0 < y) : ∃ x, rexp x = y := by
  obtain ⟨m,hm⟩ := archimedean (recip y)
  obtain ⟨n,hn⟩ := archimedean y
  have l : rexp (ofRat (-(m:Rat))) ≤ y := by
    rw [ofRat_neg]
    have := one_add_le_rexp (ofRat m)
    have a := scale (show recip y ≤ rexp (ofRat m) by grind) (show 0 ≤ y by grind)
    rw [cancel hy] at a
    have b := scale a (show 0 ≤ rexp (-ofRat m) by have := rexp_pos (-ofRat m); grind)
    have c := congrArg (y * ·) (rexp_neg (ofRat m))
    grind
  have u : ¬ rexp (ofRat n) ≤ y := by have := one_add_le_rexp (ofRat n); grind
  have le : -(m:Rat) ≤ (n:Rat) := by
    have := Rat.natCast_nonneg (a := m)
    have := Rat.natCast_nonneg (a := n)
    grind
  obtain ⟨x,hx⟩ := bisect (fun q => rexp (ofRat q) ≤ y) le l u
  refine ⟨x, ?_⟩
  let D := ofRat ((n:Rat) - -(m:Rat))
  have bound (i) : rexp x ≤ y + (rexp x*D)*ofRat (dy i) ∧
      y ≤ rexp x + (y*D)*ofRat (dy i) := by
    obtain ⟨a,b,ha,hb,ax,xb,e⟩ := hx i
    have d : ofRat b-ofRat a = D*ofRat (dy i) := by rw [← ofRat_sub,e,ofRat_mul]
    have t := rexp_slope x (ofRat a)
    have p := scale xb (show 0 ≤ rexp x by have := rexp_pos x; grind)
    have g := congrArg (rexp x * ·) d
    have s := rexp_slope (ofRat b) x
    have w := scale ax (show 0 ≤ y by grind)
    have k := congrArg (y * ·) d
    constructor
    · grind
    · by_cases h : y ≤ rexp x + y*D*ofRat (dy i)
      · exact h
      have f : 0 < 1-(ofRat b-x) := by
        by_cases r : 0 < 1-(ofRat b-x)
        · exact r
        have := scale (show 1 ≤ ofRat b-x by grind) (show 0 ≤ y by grind)
        have := rexp_pos x
        grind
      have := scale (show y ≤ rexp (ofRat b) by grind) (show 0 ≤ 1-(ofRat b-x) by grind)
      grind
  exact le_antisymm (squeeze (fun i => (bound i).1)) (squeeze (fun i => (bound i).2))

def rlog (y : CReal) := if h : 0 < y then (exp_surj h).choose else 0

theorem rexp_rlog (hy : 0 < y) : rexp (rlog y) = y := by
  rw [rlog,dite_eq_left hy]
  exact (exp_surj hy).choose_spec

theorem rlog_rexp (x) : rlog (rexp x) = x := rexp_inj (rexp_rlog (rexp_pos _))
theorem rlog_one : rlog 1 = 0 := by rw [← rexp_zero,rlog_rexp]
theorem rlog_mul {a b} (ha : 0 < a) (hb : 0 < b) : rlog (a*b) = rlog a + rlog b := by
  apply rexp_inj
  rw [rexp_rlog (mul_pos ha hb),rexp_add,rexp_rlog ha,rexp_rlog hb]
theorem rlog_le_sub_one (hy : 0 < y) : rlog y ≤ y-1 := by
  have := one_add_le_rexp (rlog y)
  rw [rexp_rlog hy] at this
  grind
theorem rlog_mono {a b} (ha : 0 < a) (h : a ≤ b) : rlog a ≤ rlog b := by
  by_cases t : rlog a ≤ rlog b
  · exact t
  have := rexp_strictMono (show rlog b < rlog a from t)
  rw [rexp_rlog ha,rexp_rlog (show 0 < b by grind)] at this
  grind
theorem rlog_div {a b} (ha : 0 < a) (hb : 0 < b) : rlog (a/b) = rlog a - rlog b := by
  have := rlog_mul (div_pos ha hb) hb
  rw [div_cancel hb] at this
  grind

/-! Executable log on names with a dyadic positivity witness. A comparison
at finite precision can choose either branch near equality. The extra
dyadic margin below absorbs that ambiguity at every step. -/
end

def logTest (a : RegCauchy) (k n : Nat) (q : Rat) : Prop :=
  (expRatName q).seq (n+k+1) ≤ a.seq (n+k+1)

instance (a : RegCauchy) (k n : Nat) : DecidablePred (logTest a k n) :=
  fun _ => inferInstanceAs (Decidable ((_ : Rat) ≤ _))

def logLeft (k : Nat) : Rat := -(2^k : Rat)
def logRight (a : RegCauchy) := a.seq 0 + dy 0
def logTrial (a : RegCauchy) (k n : Nat) :=
  (halves (logTest a k n) (logLeft k) (logRight a) n).1
def logBound (a : RegCauchy) (k : Nat) := logRight a - logLeft k + 1

theorem dy_witness (hy : 0 < y) : ∃ k, ofRat (dy k + dy k) ≤ y := by
  obtain ⟨q,hq,e⟩ := lowerRat hy
  obtain ⟨k,t⟩ := small 2 hq
  exact ⟨k,le_trans (ofRat_le_iff.mpr (by grind)) e⟩

variable {a : RegCauchy} {k : Nat}

theorem witness_pos (h : ofRat (dy k+dy k) ≤ mk a) : 0 < mk a := by
  have := ofRat_lt_iff.mpr (show 0 < dy k + dy k by have := dy_pos k; grind)
  rw [ofRat_zero] at this
  grind

theorem log_branch (h : ofRat (dy k+dy k) ≤ mk a) (n : Nat) (q : Rat) :
    (logTest a k n q → ofRat q ≤ rlog (mk a) + ofRat (dy n)) ∧
    (¬ logTest a k n q → rlog (mk a) ≤ ofRat q + ofRat (dy n)) := by
  have hy := witness_pos h
  have p := encl (expRatName q) (n+k+1)
  rw [expRatName_eq,← rexp_ofRat,ofRat_sub,ofRat_add] at p
  have b := encl a (n+k+1)
  rw [ofRat_sub,ofRat_add] at b
  have e : ofRat (dy (n+k+1)) + ofRat (dy (n+k+1)) = ofRat (dy n)*ofRat (dy k) := by
    rw [← ofRat_add,← ofRat_mul,dy_mul,dy_half]
    congr 1; grind
  have d : 0 < ofRat (dy k) := ofRat_lt_iff.mpr (dy_pos k)
  have t : ofRat (dy n) ≤ 1 := ofRat_le_iff.mpr (by
    have u := dy_le (Nat.zero_le n)
    rwa [show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind] at u)
  have := scale t (show 0 ≤ ofRat (dy k) by grind)
  rw [ofRat_add] at h
  constructor
  · intro s
    have := ofRat_le_iff.mpr s
    have r := rexp_slope (rlog (mk a)) (ofRat q)
    rw [rexp_rlog hy] at r
    by_cases g : ofRat q ≤ rlog (mk a) + ofRat (dy n)
    · exact g
    have := mul_pos hy (show 0 < ofRat q-rlog (mk a)-ofRat (dy n) by grind)
    have := scale (show ofRat (dy k) ≤ mk a by grind)
      (show 0 ≤ ofRat (dy n) by have t : 0 < ofRat (dy n) := ofRat_lt_iff.mpr (dy_pos n); grind)
    grind
  · intro s
    unfold logTest at s
    have := ofRat_le_iff.mpr (show a.seq (n+k+1) ≤ (expRatName q).seq (n+k+1) by grind)
    have r := rexp_slope (ofRat q) (rlog (mk a))
    rw [rexp_rlog hy] at r
    have u : ofRat (dy k) ≤ rexp (ofRat q) := by grind
    by_cases g : rlog (mk a) ≤ ofRat q + ofRat (dy n)
    · exact g
    have := mul_pos (show 0 < rexp (ofRat q) by grind)
      (show 0 < rlog (mk a)-ofRat q-ofRat (dy n) by grind)
    have := scale u (show 0 ≤ ofRat (dy n) by
      have t : 0 < ofRat (dy n) := ofRat_lt_iff.mpr (dy_pos n); grind)
    grind

theorem log_est (h : ofRat (dy k+dy k) ≤ mk a) (n : Nat) :
    ofRat (logTrial a k n - logBound a k * dy n) ≤ rlog (mk a) ∧
    rlog (mk a) ≤ ofRat (logTrial a k n + logBound a k * dy n) := by
  have hy := witness_pos h
  have upper : mk a ≤ ofRat (logRight a) := (encl a 0).2
  have lower : ofRat (logLeft k) ≤ rlog (mk a) := by
    have b := rexp_slope (rlog (mk a)) 0
    rw [rexp_zero,rexp_rlog hy] at b
    have p : 0 < ofRat ((2:Rat)^k) := ofRat_lt_iff.mpr (Rat.pow_pos (by decide))
    have m := scale h (show 0 ≤ ofRat ((2:Rat)^k) by grind)
    have z : ofRat (dy k) * ofRat ((2:Rat)^k) = 1 := by
      rw [← ofRat_mul,dy,Rat.div_mul_cancel (by have := Rat.pow_pos (a := 2) (n := k) (by decide); grind)]
      rfl
    rw [ofRat_add] at m
    unfold logLeft
    rw [ofRat_neg]
    by_cases g : -ofRat ((2:Rat)^k) ≤ rlog (mk a)
    · exact g
    have := mul_pos hy (show 0 < -ofRat ((2:Rat)^k) - rlog (mk a) by grind)
    grind
  let l i := (halves (logTest a k n) (logLeft k) (logRight a) i).1
  let r i := (halves (logTest a k n) (logLeft k) (logRight a) i).2
  have inv (i) : ofRat (l i) ≤ rlog (mk a)+ofRat (dy n) ∧
      rlog (mk a) ≤ ofRat (r i)+ofRat (dy n) ∧
      r i - l i = (logRight a-logLeft k)*dy i := by
    induction i with
    | zero =>
      have := rlog_le_sub_one hy
      have z : 0 < ofRat (dy n) := ofRat_lt_iff.mpr (dy_pos n)
      rw [show l 0 = logLeft k from rfl,show r 0 = logRight a from rfl,
        show dy 0 = 1 by unfold dy; rw [Rat.pow_zero]; grind]
      grind
    | succ i ih =>
      have s := log_branch h n ((l i+r i)/2)
      have step : (l (i+1) = (l i+r i)/2 ∧ r (i+1) = r i ∧ logTest a k n ((l i+r i)/2)) ∨
          (l (i+1) = l i ∧ r (i+1) = (l i+r i)/2 ∧ ¬ logTest a k n ((l i+r i)/2)) := by
        unfold l r
        rw [halves]
        simp only
        split <;> grind
      rw [dy_half]
      grind
  obtain ⟨s,t,e⟩ := inv n
  have pos : 0 ≤ logRight a - logLeft k := by
    have p := rlog_le_sub_one hy
    have := ofRat_le_iff.mp (show ofRat (logLeft k) ≤ ofRat (logRight a) by grind)
    grind
  have d : ofRat (l n) ≤ ofRat (r n) := ofRat_le_iff.mpr (by
    have := Rat.mul_nonneg pos (show 0 ≤ dy n by have := dy_pos n; grind); grind)
  have f : logBound a k * dy n = r n - l n + dy n := by unfold logBound; grind
  rw [f,ofRat_sub,ofRat_add,ofRat_sub,ofRat_add]
  change ofRat (l n) - _ ≤ _ ∧ _ ≤ ofRat (l n) + _
  rw [ofRat_add (r n - l n),ofRat_sub]; grind

theorem log_reg (h : ofRat (dy k+dy k) ≤ mk a) (m n) :
    Near (logBound a k * (dy m+dy n)) (logTrial a k m) (logTrial a k n) := by
  have p := log_est h m
  have q := log_est h n
  have := ofRat_le_iff.mp (le_trans p.1 q.2)
  have := ofRat_le_iff.mp (le_trans q.1 p.2)
  unfold Near
  grind

def logName (a : RegCauchy) (k : Nat) (h : ofRat (dy k+dy k) ≤ mk a) :=
  (regularName (log_reg h)).val

theorem logName_eq (h : ofRat (dy k+dy k) ≤ mk a) : mk (logName a k h) = rlog (mk a) := by
  have g : Tracks (mk (logName a k h)) (logTrial a k) := (regularName (log_reg h)).property
  apply g.unique (g := logTrial a k) _ (fun _ => rfl)
  apply (named _).change
  refine ⟨logBound a k + 1, fun n => ?_⟩
  have p := log_est h n
  have q := approx (rlog (mk a)) n
  have := ofRat_le_iff.mp (le_trans p.1 q.2)
  have := ofRat_le_iff.mp (le_trans q.1 p.2)
  unfold Near
  grind

/-- Division needs only a witness for the positive denominator. -/
def divName (b a : RegCauchy) (k : Nat) (h : ofRat (dy k+dy k) ≤ mk a) :=
  (mulName b (expName (negName (logName a k h)).val)).val

theorem divName_eq (b : RegCauchy) (h : ofRat (dy k+dy k) ≤ mk a) :
    mk (divName b a k h) = mk b / mk a := by
  change mk b * rexp (-mk (logName a k h)) = _
  rw [logName_eq]
  apply mul_cancel (witness_pos h)
  rw [div_cancel (witness_pos h),mul_assoc,mul_comm _ (mk a)]
  have g := rexp_neg (rlog (mk a))
  rw [rexp_rlog (witness_pos h)] at g
  rw [g]
  grind

noncomputable section
open Classical

/-! The finite Gibbs principle. Equal lengths are explicit throughout. -/
def Positive (ps : List CReal) := ∀ p ∈ ps, 0 < p
def Probability (ps : List CReal) := Positive ps ∧ ps.sum = 1
def shannonH (ps : List CReal) := -(ps.map fun p => p*rlog p).sum
def meanCost (ps cs : List CReal) := (List.zipWith (· * ·) ps cs).sum
def KL (ps qs : List CReal) := (List.zipWith (fun p q => p*(rlog p-rlog q)) ps qs).sum
def partition (w : CReal) (cs : List CReal) := (cs.map fun c => rexp (c/w)).sum
def gibbsF (w : CReal) (cs : List CReal) := w*rlog (partition w cs)
def weights (w Z : CReal) (cs : List CReal) := cs.map fun c => rexp (c/w)/Z
def gibbsWeights (w : CReal) (cs : List CReal) := weights w (partition w cs) cs

variable {ps qs cs ds : List CReal} {w Z : CReal}

theorem Positive.head {p} (h : Positive (p::ps)) : 0 < p := h _ (by simp)
theorem Positive.tail {p} (h : Positive (p::ps)) : Positive ps :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem Probability.ne (h : Probability ps) : ps ≠ [] := by
  intro e
  have := h.2
  rw [e,List.sum_nil] at this
  grind

theorem kl_point {p q} (hp : 0 < p) (hq : 0 < q) : p-q ≤ p*(rlog p-rlog q) := by
  have a := scale (rlog_le_sub_one (div_pos hq hp)) (show 0 ≤ p by grind)
  rw [rlog_div hq hp] at a
  have := div_cancel hp q
  grind

theorem kl_bound (hp : Positive ps) (hq : Positive qs) (len : ps.length = qs.length) :
    ps.sum - qs.sum ≤ KL ps qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp [KL] at * <;> grind
  | cons p ps ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      have a := ih hp.tail hq.tail (by simpa using len)
      have := kl_point hp.head hq.head
      simp only [KL,List.zipWith_cons_cons,List.sum_cons] at a ⊢
      grind

theorem kl_nonneg (hp : Probability ps) (hq : Probability qs) (len : ps.length = qs.length) :
    0 ≤ KL ps qs := by
  have := kl_bound hp.1 hq.1 len
  rw [hp.2,hq.2] at this
  grind

theorem partition_nonneg (w cs) : 0 ≤ partition w cs := by
  induction cs with
  | nil => simp [partition]
  | cons c cs ih =>
    simp only [partition,List.map_cons,List.sum_cons] at *
    have := rexp_pos (c/w)
    grind

theorem partition_pos (w) (h : cs ≠ []) : 0 < partition w cs := by
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have a := partition_nonneg w cs
    have := rexp_pos (c/w)
    simp only [partition,List.map_cons,List.sum_cons] at *
    grind

theorem gibbs_length (w cs) : (gibbsWeights w cs).length = cs.length := by
  simp [gibbsWeights,weights]

theorem weights_sum (w cs) (h : 0 < Z) : (weights w Z cs).sum * Z = partition w cs := by
  induction cs with
  | nil => simp [weights,partition]; grind
  | cons c cs ih =>
    have := div_cancel h (rexp (c/w))
    simp only [weights,partition,List.map_cons,List.sum_cons] at *
    grind

theorem gibbs_probability (w) (h : cs ≠ []) : Probability (gibbsWeights w cs) := by
  have t := partition_pos w h
  constructor
  · intro p hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    exact div_pos (rexp_pos _) t
  · apply mul_cancel t
    rw [gibbsWeights,weights_sum _ _ t,one_mul]

theorem deficit_aux (hw : 0 < w) (hz : 0 < Z) (len : ps.length = cs.length) :
    meanCost ps cs + w * shannonH ps + w * KL ps (weights w Z cs) =
      ps.sum * (w * rlog Z) := by
  induction ps generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [meanCost,shannonH,KL]; grind
    | cons => simp at len
  | cons p ps ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      have t := ih (cs := cs) (by simpa using len)
      have a := congrArg (p * ·) (div_cancel hw c)
      simp only [meanCost,shannonH,KL,weights,List.map_cons,List.zipWith_cons_cons,
        List.sum_cons] at t ⊢
      rw [rlog_div (rexp_pos _) hz,rlog_rexp]
      grind

theorem gibbs_deficit (hw : 0 < w) (hp : Probability ps) (len : ps.length = cs.length) :
    meanCost ps cs + w*shannonH ps + w*KL ps (gibbsWeights w cs) = gibbsF w cs := by
  have h : cs ≠ [] := by intro e; have := hp.ne; simp [e] at len; contradiction
  rw [gibbsWeights,deficit_aux hw (partition_pos w h) len,hp.2,one_mul,gibbsF]

theorem gibbs_variational_upper (hw : 0 < w) (hp : Probability ps)
    (len : ps.length = cs.length) :
    meanCost ps cs + w*shannonH ps ≤ gibbsF w cs := by
  have h : cs ≠ [] := by intro e; have := hp.ne; simp [e] at len; contradiction
  have := mul_nonneg (show 0 ≤ w by grind)
    (kl_nonneg hp (gibbs_probability w h) (by rw [gibbs_length,len]))
  have := gibbs_deficit hw hp len
  grind

theorem kl_self (ps) : KL ps ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [KL,List.zipWith_cons_cons,List.sum_cons] at *; grind

theorem gibbs_attained (hw : 0 < w) (h : cs ≠ []) :
    meanCost (gibbsWeights w cs) cs + w*shannonH (gibbsWeights w cs) = gibbsF w cs := by
  have := gibbs_deficit hw (gibbs_probability w h) (gibbs_length w cs)
  rw [kl_self] at this
  grind

theorem gibbs_variational_attained (hw : 0 < w) (h : cs ≠ []) :
    ∃ ps, Probability ps ∧ ps.length = cs.length ∧
      meanCost ps cs + w*shannonH ps = gibbsF w cs :=
  ⟨_,gibbs_probability w h,gibbs_length w cs,gibbs_attained hw h⟩

theorem gibbs_variational (hw : 0 < w) (hp : Probability ps) (len : ps.length = cs.length) :
    meanCost ps cs + w*shannonH ps ≤ gibbsF w cs := gibbs_variational_upper hw hp len

def midpoint (cs ds : List CReal) := List.zipWith (fun c d => (c+d)/2) cs ds

theorem mean_midpoint (a : ps.length = cs.length) (b : cs.length = ds.length) :
    meanCost ps (midpoint cs ds) = (meanCost ps cs + meanCost ps ds)/2 := by
  induction ps generalizing cs ds with
  | nil => simp [meanCost,div_def]; grind
  | cons p ps ih =>
    cases cs with
    | nil => simp at a
    | cons c cs =>
      cases ds with
      | nil => simp at b
      | cons d ds =>
        have := ih (cs := cs) (ds := ds) (by simpa using a) (by simpa using b)
        simp only [meanCost,midpoint,List.zipWith_cons_cons,List.sum_cons,div_def] at *
        grind

theorem jensen_gibbs_lse (hw : 0 < w) (len : cs.length = ds.length) :
    gibbsF w (midpoint cs ds) ≤ (gibbsF w cs + gibbsF w ds)/2 := by
  have two : (0:CReal) < 2 := by grind
  have h := div_cancel two (gibbsF w cs + gibbsF w ds)
  by_cases e : cs = []
  · have d : ds = [] := by simp [e] at len; exact List.length_eq_zero_iff.mp len.symm
    subst cs ds
    rw [show midpoint [] [] = [] by rfl]
    grind
  have l : (midpoint cs ds).length = cs.length := by simp [midpoint,len]
  have ne : midpoint cs ds ≠ [] := by intro t; simp [t] at l; exact e (List.length_eq_zero_iff.mp l.symm)
  obtain ⟨p,hp,a,t⟩ := gibbs_variational_attained hw ne
  rw [l] at a
  rw [mean_midpoint a len] at t
  have := div_cancel two (meanCost p cs + meanCost p ds)
  have := gibbs_variational_upper hw hp a
  have := gibbs_variational_upper hw hp (a.trans len)
  grind

/-! Prices on packaged tensors. The source specifies which sums are readable
and which transformations are allowed, including any target restrictions. -/
abbrev Cost := Option CReal
def plus (a b : Cost) : Cost := a.bind fun x => b.map (x + ·)
def larger : Cost → Cost → Cost
  | none,b => b
  | a,none => a
  | some a,some b => if a ≤ b then some b else some a

def warmSum (w : CReal) (xs : List Cost) : Cost :=
  match xs.filterMap id with
  | [] => none
  | c::cs => some (gibbsF w (c::cs))

def soft (w : CReal) (xs : List Cost) : Cost :=
  if w = 0 then xs.foldr larger none else warmSum w xs

theorem realPrice_shared_label (w : CReal) (m : Nat) :
    gibbsF w (List.replicate m 0) = w*rlog (ofRat m) := by
  have h : partition w (List.replicate m 0) = ofRat m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, Rat.natCast_add,ofRat_add]
      simp only [partition,List.map_cons,List.sum_cons] at *
      rw [show (0:CReal)/w = 0 by rw [div_def]; grind,rexp_zero,ih]
      exact add_comm _ _
  rw [gibbsF,h]

universe u
structure TensorData (S : Type) where
  Obj : Type u
  live : Obj → Prop
  tmul : Obj → Obj → Obj
  smul : Rat → Obj → Obj
  allowed : Obj → Obj → Prop
  readable : List S → List Obj → Obj → Prop

structure RealPrice (S : Type) (W : List S → CReal) extends TensorData.{u} S where
  val : Obj → Cost
  val_eq_bot : ∀ t, val t = none ↔ ¬live t
  val_tmul : ∀ t v, val (tmul t v) = plus (val t) (val v)
  val_smul : ∀ c t, val (smul c t) = if c = 0 then none else val t
  mono_kernel : ∀ t v, allowed t v → val v ≤ val t
  width_ext : ∀ s t, (∀ a, a ∈ s ↔ a ∈ t) → W s = W t
  width_nonneg : ∀ s, 0 ≤ W s
  width_singleton : ∀ a, W [a] = 0
  val_direct : ∀ s ts t, readable s ts t → val t = soft (W s) (ts.map val)

variable {S : Type} {W : List S → CReal}

theorem RealPrice.direct (P : RealPrice S W) {s ts t}
    (h : P.readable s ts t) (hw : 0 < W s)
    (hs : (ts.map P.val).filterMap id ≠ []) :
    P.val t = some (gibbsF (W s) ((ts.map P.val).filterMap id)) := by
  rw [P.val_direct _ _ _ h,soft,ite_eq_right (show W s ≠ 0 by grind),warmSum]
  cases e : (ts.map P.val).filterMap id with
  | nil => contradiction
  | cons => rfl

theorem RealPrice.shared (P : RealPrice S W) {s ts t}
    (h : P.readable s ts t) (hw : 0 < W s) (ne : ts ≠ [])
    (hu : ∀ v ∈ ts, P.val v = some 0) :
    P.val t = some (W s * rlog (ofRat ts.length)) := by
  have a (us : List P.Obj) (g : ∀ v ∈ us, P.val v = some 0) :
      (us.map P.val).filterMap id = List.replicate us.length 0 := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      have := ih (fun v hv => g v (List.mem_cons_of_mem _ hv))
      simp [g u (by simp),this,List.replicate_succ]
  rw [P.direct h hw (by rw [a ts hu]; simpa using ne),a ts hu,realPrice_shared_label]

/-- Natural ranks with the two readable laws used by a single cut. -/
structure NatPrice (S : Type) (V : List S → Nat) extends TensorData.{u} S where
  val : Obj → Nat
  val_eq_zero : ∀ t, val t = 0 ↔ ¬live t
  val_tmul : ∀ t v, val (tmul t v) = val t * val v
  val_smul : ∀ c t, val (smul c t) = if c = 0 then 0 else val t
  mono_kernel : ∀ t v, allowed t v → val v ≤ val t
  width_ext : ∀ s t, (∀ a, a ∈ s ↔ a ∈ t) → V s = V t
  width_singleton : ∀ a, V [a] = 0
  binary : ∀ s ts t, readable s ts t → V s = 0 ∨ V s = 1
  val_direct : ∀ s ts t, readable s ts t →
    (V s = 0 → val t = (ts.map val).foldr max 0) ∧
    (V s = 1 → val t = (ts.map val).sum)

def rankCost (w : CReal) (n : Nat) : Cost :=
  if n = 0 then none else some (w * rlog (ofRat n))

theorem rank_zero (w) : rankCost w 0 = none := rfl
theorem nat_pos {n : Nat} (h : n ≠ 0) : 0 < ofRat n :=
  ofRat_lt_iff.mpr (Rat.natCast_lt_natCast.mpr (show 0 < n by omega))

theorem rank_mul (w) (m n : Nat) : rankCost w (m*n) = plus (rankCost w m) (rankCost w n) := by
  by_cases a : m = 0
  · simp [a,rank_zero,plus]
  by_cases b : n = 0
  · simp [b,rank_zero,plus]
  rw [rankCost,ite_eq_right (Nat.mul_ne_zero a b),Rat.natCast_mul,ofRat_mul,
    rlog_mul (nat_pos a) (nat_pos b),left_distrib]
  simp [rankCost,a,b,plus]

theorem rank_order (hw : 0 < w) {m n : Nat} (h : m ≤ n) : rankCost w m ≤ rankCost w n := by
  by_cases a : m = 0
  · simp [a,rank_zero]
  have b : n ≠ 0 := by omega
  have s := scale (rlog_mono (nat_pos a) (ofRat_le_iff.mpr (Rat.natCast_le_natCast.mpr h)))
    (show 0 ≤ w by grind)
  simpa [rankCost,a,b] using s

theorem rank_max (hw : 0 < w) (m n : Nat) :
    rankCost w (max m n) = larger (rankCost w m) (rankCost w n) := by
  by_cases a : m = 0
  · simp [a,rank_zero,larger]
  by_cases b : n = 0
  · simp [b,rankCost,a,larger]
  rcases Nat.le_total m n with h|h
  · have := rank_order hw h
    simp [Nat.max_eq_right h,rankCost,a,b,larger] at *
    grind
  · have := rank_order hw h
    simp [Nat.max_eq_left h,rankCost,a,b,larger] at *
    grind

theorem rank_mass (hw : 0 < w) (ns : List Nat) :
    partition w (ns.filterMap (rankCost w)) = ofRat ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.filterMap_cons,List.sum_cons]
    by_cases e : n = 0
    · simp [e,rank_zero,ih]
    rw [rankCost,ite_eq_right e,Rat.natCast_add,ofRat_add]
    have a : (w*rlog (ofRat n))/w = rlog (ofRat n) := by
      apply mul_cancel hw
      rw [div_cancel hw,mul_comm]
    simp only [partition,List.map_cons,List.sum_cons,a,rexp_rlog (nat_pos e)] at *
    rw [ih]

theorem rank_sum (hw : 0 < w) (ns : List Nat) :
    rankCost w ns.sum = warmSum w (ns.map (rankCost w)) := by
  have t := rank_mass hw ns
  rw [warmSum,List.filterMap_map,Function.id_comp]
  cases e : ns.filterMap (rankCost w) with
  | nil =>
    rw [e,show partition w [] = 0 from rfl] at t
    have h : ns.sum = 0 := by
      by_cases a : ns.sum = 0
      · exact a
      have := nat_pos a; grind
    rw [h,rank_zero]
  | cons c cs =>
    rw [e] at t
    have h : ns.sum ≠ 0 := by
      have a := partition_pos w (show c::cs ≠ [] by simp)
      intro g
      rw [g] at t
      exact (show (0:CReal) < 0 by rwa [t] at a) (le_refl _)
    simp only [rankCost,ite_eq_right h,gibbsF,t]

theorem rank_sup (hw : 0 < w) (ns : List Nat) :
    rankCost w (ns.foldr max 0) = (ns.map (rankCost w)).foldr larger none := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.foldr_cons,rank_max hw,ih,List.map_cons,List.foldr_cons]

variable {V : List S → Nat}

/-- Rescaling the logarithmic unit rescales the width by the same amount. -/
def ofNatPriceAt (P : NatPrice S V) (hw : 0 < w) :
    RealPrice S (fun s => w*ofRat (V s)) where
  toTensorData := P.toTensorData
  val t := rankCost w (P.val t)
  val_eq_bot t := by simp [rankCost,← P.val_eq_zero]
  val_tmul t v := by rw [P.val_tmul,rank_mul]
  val_smul c t := by rw [P.val_smul]; split <;> rfl
  mono_kernel t v h := rank_order hw (P.mono_kernel t v h)
  width_ext s t h := by rw [P.width_ext s t h]
  width_nonneg s := mul_nonneg (by grind) (ofRat_le_iff.mpr Rat.natCast_nonneg)
  width_singleton a := by rw [P.width_singleton]; change w*0 = 0; grind
  val_direct s ts t h := by
    obtain ⟨a,b⟩ := P.val_direct _ _ _ h
    rcases P.binary s ts t h with e|e
    · rw [a e,e,show w*ofRat (↑(0:Nat)) = 0 by change w*0=0; grind,soft,
        ite_eq_left rfl,rank_sup hw,List.map_map]
      rfl
    · rw [b e,e,show w*ofRat (↑(1:Nat)) = w by change w*1=w; grind,soft,
        ite_eq_right (show w ≠ 0 by grind),rank_sum hw,List.map_map]
      rfl

def ofNatPrice (P : NatPrice S V) : RealPrice S (fun s => ofRat (V s)) where
  toTensorData := P.toTensorData
  val t := rankCost 1 (P.val t)
  val_eq_bot := (ofNatPriceAt P zero_lt_one).val_eq_bot
  val_tmul := (ofNatPriceAt P zero_lt_one).val_tmul
  val_smul := (ofNatPriceAt P zero_lt_one).val_smul
  mono_kernel := (ofNatPriceAt P zero_lt_one).mono_kernel
  width_ext s t h := by rw [P.width_ext s t h]
  width_nonneg _ := ofRat_le_iff.mpr Rat.natCast_nonneg
  width_singleton a := by rw [P.width_singleton]; rfl
  val_direct s ts t h := by
    have g := (ofNatPriceAt P zero_lt_one).val_direct _ _ _ h
    rw [one_mul] at g
    exact g

theorem ofNatPrice_val (P : NatPrice S V) (t : P.Obj) (h : P.val t ≠ 0) :
    (ofNatPrice P).val t = some (rlog (ofRat (P.val t))) := by
  change rankCost 1 _ = _
  rw [rankCost,ite_eq_right h,one_mul]

theorem positive_label {m : Nat} (hm : 1 < m) (hw : 0 < w) :
    0 < w*rlog (ofRat m) := by
  apply mul_pos hw
  have t : (1:CReal) < ofRat m := ofRat_lt_iff.mpr (Rat.natCast_lt_natCast.mpr hm)
  by_cases h : 0 < rlog (ofRat m)
  · exact h
  have := rexp_mono (show rlog (ofRat m) ≤ 0 by grind)
  rw [rexp_rlog (nat_pos (by omega)),rexp_zero] at this
  grind

end
end ATG.Core.RealBridge
