import ATG.Arithmetic.Height

/-! Chapter VI. Polynomial arithmetic in F₂[t], followed by the mass
and maximum of the jet coefficients in exact rational coordinates. -/
namespace ATG.Arithmetic.FunctionField

/-- Low coefficients first. In F₂ every nonzero polynomial is monic, so
the last true coefficient is implicit. Thus `monic []` is one. -/
inductive Poly where
  | zero
  | monic (lower : List Bool)
  deriving DecidableEq

namespace Poly

instance : Zero Poly := ⟨zero⟩
instance : OfNat Poly 1 := ⟨monic []⟩

/-- Prepend the constant term b to t times the polynomial p. -/
def cons (b : Bool) : Poly → Poly
  | zero => if b then 1 else 0
  | monic xs => monic (b :: xs)

/-- Coefficients add by XOR. When the leading terms cancel, cons
discards all resulting high zeros. -/
def addLists : List Bool → List Bool → Poly
  | [], [] => 0
  | [], b :: ys => monic ((!b) :: ys)
  | a :: xs, [] => monic ((!a) :: xs)
  | a :: xs, b :: ys => cons (a ^^ b) (addLists xs ys)

def add : Poly → Poly → Poly
  | zero, q => q
  | p, zero => p
  | monic xs, monic ys => addLists xs ys

instance : Add Poly := ⟨add⟩

/-- Horner multiplication, (a + tP)Q = aQ + t(PQ). -/
def times (ys : List Bool) : List Bool → Poly
  | [] => monic ys
  | a :: xs =>
    let high := cons false (times ys xs)
    if a then add high (monic ys) else high

def mul : Poly → Poly → Poly
  | monic xs, monic ys => times ys xs
  | _, _ => zero

instance : Mul Poly := ⟨mul⟩

def power (p : Poly) : Nat → Poly
  | 0 => 1
  | n+1 => power p n * p

instance : Pow Poly Nat := ⟨power⟩
instance : Dvd Poly := ⟨fun p q => ∃ u, q = p*u⟩

/-- The finite valuations below are used only off zero. -/
def deg : Poly → Nat
  | zero => 0
  | monic xs => xs.length

def trailing : List Bool → Nat
  | false :: xs => trailing xs + 1
  | _ => 0

def ord₀ : Poly → Nat
  | zero => 0
  | monic xs => trailing xs

def ordInf (p : Poly) : Int := -(p.deg : Int)

private theorem length_sum (xs ys : List Bool) :
    (addLists xs ys).deg ≤ max xs.length ys.length ∧
    (xs.length ≠ ys.length → ∃ zs, addLists xs ys = monic zs ∧
      zs.length = max xs.length ys.length) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [addLists, deg, show (0 : Poly) = zero from rfl]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addLists, deg]
    | cons b ys =>
      specialize ih ys
      rw [addLists]
      cases h : addLists xs ys with
      | zero =>
        have e : xs.length = ys.length := by
          apply Classical.byContradiction
          intro ne
          obtain ⟨zs,he,_⟩ := ih.2 ne
          rw [h] at he
          contradiction
        cases a <;> cases b <;> simp [cons,e] <;> exact Nat.zero_le _
      | monic zs =>
        rw [h] at ih
        simp only [deg, Poly.monic.injEq] at ih
        simp only [cons, deg, List.length_cons, Poly.monic.injEq]
        refine ⟨by omega, fun ne => ⟨_,rfl,?_⟩⟩
        obtain ⟨_,rfl,he⟩ := ih.2 (by omega)
        rw [List.length_cons]
        omega

private theorem low_sum (xs ys zs : List Bool) (h : addLists xs ys = monic zs) :
    min (trailing xs) (trailing ys) ≤ trailing zs ∧
    (trailing ys < trailing xs → trailing zs = trailing ys) := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [addLists, Poly.monic.injEq] at h
      subst zs
      simp [trailing]
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [addLists, Poly.monic.injEq] at h
      subst zs
      cases a <;> simp [trailing]
    | cons b ys =>
      rw [addLists] at h
      cases e : addLists xs ys with
      | zero =>
        rw [e] at h
        cases a <;> cases b <;> simp [cons, show (0 : Poly) = zero from rfl,
          show (1 : Poly) = monic [] from rfl] at h <;> subst zs <;> simp [trailing]
      | monic ws =>
        specialize ih ys ws e
        rw [e, cons, Poly.monic.injEq] at h
        subst zs
        cases a <;> cases b <;> simp [trailing] <;> omega

theorem degree_add (p q : Poly) : (p+q).deg ≤ max p.deg q.deg := by
  cases p <;> cases q
  · exact Nat.le_refl _
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _
  · exact (length_sum _ _).1

theorem infinity_ultra (p q : Poly) : min p.ordInf q.ordInf ≤ (p+q).ordInf := by
  have := degree_add p q
  unfold ordInf
  omega

theorem zero_ultra {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) (hs : p+q ≠ 0) :
    min p.ord₀ q.ord₀ ≤ (p+q).ord₀ := by
  cases p with
  | zero => contradiction
  | monic xs =>
    cases q with
    | zero => contradiction
    | monic ys =>
      change addLists xs ys ≠ 0 at hs
      change _ ≤ ord₀ (addLists xs ys)
      cases e : addLists xs ys with
      | zero => contradiction
      | monic zs => exact (low_sum xs ys zs e).1

private theorem product_lists (xs ys : List Bool) :
    ∃ zs, times ys xs = monic zs ∧ zs.length = xs.length + ys.length ∧
      trailing zs = trailing xs + trailing ys := by
  induction xs with
  | nil => exact ⟨ys,rfl,by simp,by simp [trailing]⟩
  | cons a xs ih =>
    obtain ⟨ws,hw,len,lo⟩ := ih
    rw [times,hw]
    cases a with
    | false =>
      exact ⟨false :: ws,rfl,by simp; omega,by simp [trailing]; omega⟩
    | true =>
      obtain ⟨zs,hz,h⟩ := (length_sum (false :: ws) ys).2 (by simp; omega)
      refine ⟨zs,hz,by simp at h ⊢; omega,?_⟩
      have order := low_sum (false :: ws) ys zs hz
      -- The shifted product has strictly higher order than Q.
      simp only [trailing] at order ⊢
      omega

theorem product {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) :
    p*q ≠ 0 ∧ (p*q).deg = p.deg + q.deg ∧ (p*q).ord₀ = p.ord₀ + q.ord₀ := by
  cases p with
  | zero => contradiction
  | monic xs =>
    cases q with
    | zero => contradiction
    | monic ys =>
      obtain ⟨zs,hz,hd,ho⟩ := product_lists xs ys
      have h : monic xs * monic ys = monic zs := hz
      rw [h]
      exact ⟨by intro h; contradiction,hd,ho⟩

theorem infinity_mul {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).ordInf = p.ordInf + q.ordInf := by
  have := (product hp hq).2.1
  unfold ordInf
  omega

theorem ord_le_degree (p : Poly) : p.ord₀ ≤ p.deg := by
  cases p with
  | zero => exact Nat.le_refl _
  | monic xs =>
    change trailing xs ≤ xs.length
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih => cases a <;> simp [trailing, ih]

theorem valuations_pow {p : Poly} (hp : p ≠ 0) (n : Nat) :
    p^n ≠ 0 ∧ (p^n).deg = n*p.deg ∧ (p^n).ord₀ = n*p.ord₀ := by
  induction n with
  | zero =>
    change monic [] ≠ zero ∧ 0 = 0*p.deg ∧ 0 = 0*p.ord₀
    simp
  | succ n ih =>
    change p^n * p ≠ 0 ∧ (p^n * p).deg = _ ∧ (p^n * p).ord₀ = _
    have h := product ih.1 hp
    rw [h.2.1,h.2.2,ih.2.1,ih.2.2,Nat.succ_mul,Nat.succ_mul]
    exact ⟨h.1,rfl,rfl⟩

def t := monic [false]

theorem product_formula (n : Nat) : ((t^n).ord₀ : Int) + (t^n).ordInf = 0 := by
  have h := valuations_pow (p := t) (by intro h; contradiction) n
  unfold ordInf
  rw [h.2.1,h.2.2, show t.deg = t.ord₀ from rfl]
  omega

/-- Strict separation of the finite and infinite error budgets. -/
theorem two_error_threshold {E π : Poly} {k : Nat} (small : E.deg < k*π.deg)
    (divisible : π^k ∣ E) : E = 0 := by
  obtain ⟨q,rfl⟩ := divisible
  have nz : π ≠ 0 := by
    intro h
    rw [h,show (0 : Poly).deg = 0 from rfl,Nat.mul_zero] at small
    omega
  by_cases hq : q = 0
  · rw [hq]
    cases π^k <;> rfl
  have h := valuations_pow nz k
  rw [(product h.1 hq).2.1,h.2.1] at small
  omega

end Poly

namespace Jet
open Primitive

/-- The jth jet consists of the words choosing V at exactly j positions. -/
def mass (B : Rat) (n j : Nat) : Rat := (choose n j : Rat) * B^j

def sum : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | n+1, f => sum n f + f (n+1)

def peak : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | n+1, f => max (peak n f) (f (n+1))

private theorem shift (n : Nat) (f : Nat → Rat) :
    sum (n+1) f = f 0 + sum n (fun i => f (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, sum, Rat.add_assoc]

private theorem linear (n : Nat) (B : Rat) (f g : Nat → Rat) :
    sum n (fun i => B * f i + g i) = B * sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; grind

private theorem pascal (B : Rat) (n k : Nat) :
    mass B (n+1) (k+1) = B * mass B n k + mass B n (k+1) := by
  unfold mass
  rw [choose, Rat.natCast_add, Rat.pow_succ]
  grind

theorem conservation (B : Rat) (n : Nat) : sum n (mass B n) = (1+B)^n := by
  induction n with
  | zero => simp [sum,mass,choose]
  | succ n ih =>
    have top : mass B n (n+1) = 0 := by simp [mass, choose_past]
    have base : mass B (n+1) 0 = mass B n 0 := by cases n <;> rfl
    have tail : mass B n 0 + sum n (fun i => mass B n (i+1)) = sum n (mass B n) := by
      rw [← shift, sum, top, Rat.add_zero]
    rw [shift,base]
    simp only [pascal, linear]
    rw [Rat.pow_succ, ← ih]
    grind

theorem peak_spec (f : Nat → Rat) (n : Nat) :
    (∃ j, j ≤ n ∧ f j = peak n f) ∧ ∀ j, j ≤ n → f j ≤ peak n f := by
  induction n with
  | zero =>
    refine ⟨⟨0,Nat.le_refl _,rfl⟩,?_⟩
    intro j hj
    rw [show j = 0 by omega]
    exact Rat.le_refl
  | succ n ih =>
    obtain ⟨⟨k,hk,eq⟩,bound⟩ := ih
    rw [peak,Rat.max_def]
    split
    · refine ⟨⟨n+1,by omega,rfl⟩,?_⟩
      intro j hj
      by_cases h : j ≤ n
      · exact Rat.le_trans (bound j h) (by assumption)
      rw [show j = n+1 by omega]
      exact Rat.le_refl
    · refine ⟨⟨k,by omega,eq⟩,?_⟩
      intro j hj
      by_cases h : j ≤ n
      · exact bound j h
      rw [show j = n+1 by omega]
      grind

private theorem sum_bounds (n : Nat) (f : Nat → Rat) (pos : ∀ j, 0 ≤ f j) :
    peak n f ≤ sum n f ∧ sum n f ≤ ((n : Rat)+1)*peak n f := by
  induction n with
  | zero => simp [peak,sum] <;> grind
  | succ n ih =>
    have hp := pos (n+1)
    obtain ⟨j,_,hj⟩ := (peak_spec f n).1
    have hn : 0 ≤ peak n f := hj ▸ pos j
    have prev : peak n f ≤ peak (n+1) f := by
      rw [peak,Rat.max_def]
      split <;> grind
    have last := (peak_spec f (n+1)).2 (n+1) (by omega)
    have nn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have inc := Rat.mul_le_mul_of_nonneg_left prev (show 0 ≤ (n : Rat)+1 by grind)
    rw [sum, Rat.natCast_add]
    constructor
    · rw [peak,Rat.max_def]
      split <;> grind
    · grind

theorem envelope (n : Nat) {B : Rat} (hB : 0 ≤ B) :
    peak n (mass B n) ≤ (1+B)^n ∧ (1+B)^n ≤ ((n : Rat)+1) * peak n (mass B n) := by
  rw [← conservation]
  exact sum_bounds n _ fun _ => Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hB)

end Jet
end ATG.Arithmetic.FunctionField
