import Std

/-!
Finite certificates for Chapter XLV. All scalar inequalities are over Rat.
The disk identity also works in a noncommutative operator ring.
-/
namespace ATG.Analysis.CrouzeixCertificates

private theorem square (x : Rat) : 0 ≤ x^2 := by
  rcases (Rat.le_total (a := 0) (b := x)) with h|h
  · exact Rat.pow_nonneg h
  · have := Rat.pow_nonneg (n := 2) (a := -x) (by grind)
    grind

section Disk
variable {C R : Type} [Lean.Grind.Ring R]

/-- Entry of (a T^i)* H (b T^j), allowing arbitrary coefficient labels. -/
abbrev Kernel (C R : Type) := C → C → Nat → Nat → R

def defect (H : Kernel C R) : Kernel C R :=
  fun a b i j => H a b i j - H a b (i+1) (j+1)

def cross (H : Kernel C R) (a : C) (i : Nat) : List C → Nat → R
  | [], _ => 0
  | b::bs, j => H a b i j + H b a j i + cross H a i bs (j+1)

def edge (H : Kernel C R) (a : C) (bs : List C) (i : Nat) :=
  H a a i i + cross H a i bs (i+1)

/-- Full quadratic expansion, with both exponents offset by i. -/
def gram (H : Kernel C R) : List C → Nat → R
  | [], _ => 0
  | a::bs, i => edge H a bs i + gram H bs (i+1)

/-- Strip the common power from each pair, leaving just Fourier lags. -/
def lags (H : Kernel C R) : List C → R
  | [] => 0
  | a::bs => edge H a bs 0 + lags H bs

def tails (D : Kernel C R) : List C → R
  | [] => 0
  | _::bs => gram D bs 0 + tails D bs

private theorem cross_diff (H : Kernel C R) (a : C) (i j : Nat) (p : List C) :
    cross (defect H) a i p j = cross H a i p j - cross H a (i+1) p (j+1) := by
  induction p generalizing j with
  | nil => rw [cross, cross, cross]; grind
  | cons b bs ih => simp only [cross, ih, defect]; grind

private theorem gram_diff (H : Kernel C R) (p : List C) (i : Nat) :
    gram (defect H) p i = gram H p i - gram H p (i+1) := by
  induction p generalizing i with
  | nil => rw [gram, gram, gram]; grind
  | cons a bs ih => simp only [gram, edge, ih, cross_diff, defect]; grind

private theorem telescope (H : Kernel C R) (p : List C) :
    lags H p = gram H p 0 + tails (defect H) p := by
  induction p with
  | nil => rw [lags, gram, tails]; grind
  | cons a bs ih => rw [lags, gram, tails, gram_diff, ih]; grind

def total {α : Type} (f : α → R) : List α → R
  | [] => 0
  | x::xs => f x + total f xs

/-- The Fourier certificate is the sum of stripped pairs, evaluated on H.
The defect sum includes the distinguished row even for an empty complement. -/
theorem disk_sos_transfer (H : Kernel C R) (p : List C) (qs : List (List C))
    (M h : R) (circle : total (lags H) (p::qs) = M^2*h) :
    M^2*h - gram H p 0 =
      total (fun q => gram H q 0) qs + total (tails (defect H)) (p::qs) := by
  have aux : total (lags H) qs =
      total (fun q => gram H q 0) qs + total (tails (defect H)) qs := by
    clear circle
    induction qs with
    | nil => rw [total, total, total]; grind
    | cons q rs ih => simp only [total, telescope, ih]; grind
  rw [← circle, total, telescope, aux, total]
  grind
end Disk

private theorem common (a b p q : Rat) (hp : 0 < p) (hq : 0 < q) :
    1 - a/p - b/q = (p*q - a*q - b*p)/(p*q) := by
  have := Rat.mul_pos hp hq
  have e : (1 - a/p - b/q)*(p*q) = p*q - a*q - b*p := by
    have e1 := congrArg (fun z => z*q) (Rat.div_mul_cancel (a := a) (b := p) (by grind))
    have e2 := congrArg (fun z => z*p) (Rat.div_mul_cancel (a := b) (b := q) (by grind))
    grind
  rw [← e, Rat.mul_div_cancel (by grind : p*q ≠ 0)]

theorem crouzeix_2x2_cubic_slack (u x : Rat) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hx : 0 ≤ x) (_hx' : x ≤ 1) :
    let s := 1 - x*(1-4*u^2+u*(4*x-3))^2/(1+u)^2 -
      (1-x)*(1-4*u^2+u*(4*x-1))^2/(1-u)^2
    s = 8*u^2*(2*x-1-u)^2*(1-u-2*u^2+2*u*x)/(1-u^2)^2 ∧ 0 ≤ s := by
  intro s
  have h2 := Rat.mul_le_mul_of_nonneg_left hu' hu
  have hp := Rat.pow_pos (n := 2) (a := 1+u) (by grind)
  have hm := Rat.pow_pos (n := 2) (a := 1-u) (by grind)
  have hd := Rat.pow_pos (n := 2) (a := 1-u^2) (by grind)
  have e : s = 8*u^2*(2*x-1-u)^2*(1-u-2*u^2+2*u*x)/(1-u^2)^2 := by
    unfold s
    rw [common _ _ _ _ hp hm]
    congr 1 <;> grind
  refine ⟨e, ?_⟩
  rw [e, Rat.div_def]
  apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  have := Rat.mul_nonneg hu hx
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (square u))
    (square _)) (by grind)

def ando (x : Rat) := 4*x + (1-2*x)^2*(1-x^2)

theorem okubo_ando_poly_identities (x : Rat) (h : 0 ≤ x) (h' : x ≤ 1) :
    ando x - 1 = x^2*(3+4*x*(1-x)) ∧
    4 - ando x = (1-x)*(4-(1-2*x)^2*(1+x)) ∧
    1-(1-x)*ando x = (1-2*x)^2*x*(1+x-x^2) ∧
    1 ≤ ando x ∧ ando x ≤ 4 ∧ 4*x ≤ ando x ∧ 0 ≤ 1-(1-x)*ando x := by
  have hxx := Rat.mul_le_mul_of_nonneg_left h' h
  have hs := square (1-2*x)
  have h1 := Rat.mul_nonneg (square x) (show 0 ≤ 3+4*x*(1-x) by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right (show (1-2*x)^2 ≤ 1 by grind)
    (show 0 ≤ 1+x by grind)
  have h3 := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 4-(1-2*x)^2*(1+x) by grind)
  have h4 := Rat.mul_nonneg hs (show 0 ≤ 1-x^2 by grind)
  have h5 := Rat.mul_nonneg (Rat.mul_nonneg hs h) (show 0 ≤ 1+x-x^2 by grind)
  unfold ando
  grind

/-- Edge squares from the two consecutive Schur fractions. -/
def segment (x : Rat) : List Rat → Rat
  | [] => 1
  | y::ys => 4*(1-x)*y * segment y ys

/-- The two fractions on a link of weight w come from the positive
eigenvector entries a,b and the eigenvalue 2r of the path matrix. -/
theorem schur_link (w r a b x y : Rat) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (left : 2*r*a*(1-x) = w*b) (right : 2*r*b*y = w*a) :
    (w/r)^2 = 4*(1-x)*y := by
  have e := Rat.div_mul_cancel (a := w) (b := r) (by grind)
  have eq := congrArg (fun z => z*(2*r*b*y)) left
  rw [show w*b*(2*r*b*y) = w*b*(w*a) by rw [right]] at eq
  have ne := Rat.mul_pos (Rat.pow_pos (n := 2) hr) (Rat.mul_pos ha hb)
  have h : (w/r)^2*(r^2*(a*b)) = 4*(1-x)*y*(r^2*(a*b)) := by
    have := congrArg (fun z => z^2*(a*b)) e
    grind
  have nz := (Rat.lt_iff_le_and_ne.mp ne).2.symm
  exact (Rat.mul_div_cancel nz).symm.trans
    ((congrArg (fun z => z/(r^2*(a*b))) h).trans (Rat.mul_div_cancel nz))

/-- Any subpath can supply its own first fraction and list of successors.
The middle inequality is the induction invariant, including the empty path. -/
theorem weighted_shift_product_bound (x : Rat) (xs : List Rat)
    (hx : 0 ≤ x ∧ x ≤ 1) (hs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1) :
    0 ≤ segment x xs ∧ x * segment x xs ≤ 1 ∧ segment x xs ≤ 4 := by
  induction xs generalizing x with
  | nil => rw [segment]; grind
  | cons y ys ih =>
    have hy := hs y (by simp)
    obtain ⟨hn, he, _⟩ := ih y hy (by grind)
    have ha : 0 ≤ 4*(1-x) := by grind
    have hb := Rat.mul_le_mul_of_nonneg_left he ha
    have := Rat.mul_nonneg (Rat.mul_nonneg ha hy.1) hn
    have := Rat.mul_le_mul_of_nonneg_left hb hx.1
    have := square (1-2*x)
    rw [segment]
    grind

/-- Continuant P_n of the unit path, argument 2r. -/
def continuant (z : Rat) : Nat → Rat
  | 0 => 1
  | 1 => z
  | n+2 => z*continuant z (n+1) - continuant z n

theorem jordan_J3_exact_2 (a b c : Rat) :
    (1/2 : Rat)*(a^2 + 2*b^2 + 4*c^2) - (b^2 + 2*c^2) = a^2/2 ∧
    1 = (2 : Rat)^2*(1/2)^2 ∧
    continuant a 3 = a*(a^2-2) := by
  simp only [continuant]
  grind

/-- Put z = √5. Polynomial remainder identities avoid adjoining the root. -/
theorem jordan_J4_relation (z : Rat) :
    let r := (1+z)/4
    continuant (2*r) 4 = (z^2-5)*(z^2+4*z-1)/16 ∧
    (8*z-16)*r^3 - 1 = (z^2-5)*(z^2+z+2)/8 := by
  simp only [continuant]
  grind

def radiusSq (c : Rat) := 1+c^2/4
def shift (c t : Rat) := t*c^2/(8*radiusSq c)
def gain (R d : Rat) := R-5*d^2/2

private theorem schur (R g c t d a G x y z : Rat)
    (ea : a = R-d^2) (eG : G = R-c^2-(t-d)^2) (eg : g = gain R d)
    (ha : 0 < a) (hg : 0 < g) (hl : g ≤ a) (hG : 0 < G) (hc : 2*c^2 ≤ G) :
    0 ≤ R*(g*x^2+4*y^2+4*z^2) -
      (g*(2*y-d*x)^2+4*(c*z-d*y)^2+4*((t-d)*z)^2) := by
  let q := g*a*x^2 + 4*g*d*x*y + 6*d^2*y^2 + 8*c*d*y*z + 4*G*z^2
  have eq : R*(g*x^2+4*y^2+4*z^2) -
      (g*(2*y-d*x)^2+4*(c*z-d*y)^2+4*((t-d)*z)^2) = q := by
    unfold q
    rw [ea, eG, eg]
    unfold gain
    grind
  rw [eq]
  have pivot : q*(a*G) =
      g*G*(a*x+2*d*y)^2 + 4*a*(G*z+c*d*y)^2 +
      (d*y)^2*(2*a*(G-2*c^2)+4*G*(a-g)) := by
    unfold q
    grind
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ha hG)
  rw [pivot, Rat.zero_mul]
  have pa : 0 ≤ a := Rat.le_of_lt ha
  have pg : 0 ≤ G := Rat.le_of_lt hG
  exact Rat.add_nonneg (Rat.add_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hg) pg) (square _))
    (Rat.mul_nonneg (by grind) (square _)))
    (Rat.mul_nonneg (square _) (Rat.add_nonneg
      (Rat.mul_nonneg (by grind) (by grind)) (Rat.mul_nonneg (by grind) (by grind))))

/-- Clear the common positive denominator g in H = diag(1,4/g,4/g). -/
theorem nonelliptic_rank2_lmi (c t : Rat) (hc : 0 < c) (hc' : c ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    let R := radiusSq c
    let d := shift c t
    let g := gain R d
    1 < g ∧ g ≤ 4 ∧ ∀ x y z : Rat,
      0 ≤ R*(g*x^2+4*y^2+4*z^2) -
        (g*(2*y-d*x)^2+4*(c*z-d*y)^2+4*((t-d)*z)^2) := by
  intro R d g
  have c2 := Rat.pow_pos (n := 2) hc
  have cc := Rat.mul_le_mul_of_nonneg_left hc' (Rat.le_of_lt hc)
  have ct := Rat.mul_le_mul_of_nonneg_right ht' (Rat.le_of_lt c2)
  have hr : 1 ≤ R := by unfold R radiusSq; grind
  have hd : 0 < d := (Rat.lt_div_iff (show 0 < 8*R by grind)).mpr
    (by rw [Rat.zero_mul]; exact Rat.mul_pos ht c2)
  have he : d*(8*R) = t*c^2 := Rat.div_mul_cancel (by grind)
  have dr := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hd)
  have dl : d ≤ c^2/16 := by grind
  have dt : d ≤ t := by
    have := Rat.mul_le_mul_of_nonneg_left (show c^2 ≤ 1/4 by grind) (Rat.le_of_lt ht)
    grind
  have dd := Rat.mul_le_mul_of_nonneg_left (show d ≤ 1/16 by grind) (Rat.le_of_lt hd)
  have td := Rat.mul_le_mul_of_nonneg_left (show t-d ≤ 1/2 by grind)
    (show 0 ≤ t-d by grind)
  have gg : 1 < g ∧ g ≤ R-d^2 ∧ g ≤ 4 := by
    have := square d
    unfold g gain R radiusSq
    grind
  refine ⟨gg.1, gg.2.2, fun x y z =>
    schur R g c t d (R-d^2) (R-c^2-(t-d)^2) x y z rfl rfl rfl
      (by grind) (by grind) gg.2.1 (by grind) (by grind)⟩

/-- Lower comparison after moving the radius to the right and squaring.
The upper comparison is for the squared metric condition number. -/
theorem nonelliptic_1_64_sandwich :
    let c : Rat := 1/64
    let R := radiusSq c
    let d := shift c c
    let lo : Rat := 1999938952/1000000000
    let hi : Rat := 1999938968/1000000000
    let gap := 2/lo - c*d/(1-d-c)
    0 < 1-d-c ∧ 0 < gap ∧ R < gap^2 ∧
    4/gain R d = 7037733437440/1759540746649 ∧ 4/gain R d < hi^2 ∧ hi < 2 := by
  decide +kernel

/-- The real part of a PSD two-by-two principal block passes this test. -/
def minor (a b c : Rat) := b^2 ≤ a*c

/-- K2's zero-pivot test applied to H-I, 4I-H and the contraction defect. -/
theorem flat_family_centered_lmi_obstruction (s : Rat) (hs : 0 < s) :
    ¬ ∃ a b c u v w : Rat,
      1 ≤ a ∧ b ≤ 4 ∧ 0 ≤ b-4*a ∧
      minor (a-1) u (b-1) ∧ minor (a-1) v (c-1) ∧ minor (4-b) (-w) (4-c) ∧
      minor (b-4*a) (w-2*(2*s*a+2*s*u+(s^2-1)*v))
        (c-4*s^2*(a+b+2*u)-4*s*(s^2-1)*(v+w)-(s^2-1)^2*c) := by
  rintro ⟨a,b,c,u,v,w,ha,hb,hd,hu,hv,hw,hq⟩
  have ea : a = 1 := by grind
  have eb : b = 4 := by grind
  subst a b
  unfold minor at *
  have zero (x : Rat) (h : x^2 ≤ 0) : x = 0 := by
    have := square x
    grind
  rw [zero u (by grind), zero v (by grind), zero w (by grind)] at hq
  have := Rat.pow_pos (n := 2) hs
  grind

/-- Scalar part of Lorist–Schwenninger, Lemma 1. The index starts at 1.
Only the lower side of the uniform bound is needed for the exit. -/
theorem finite_exit_induction (m : Nat → Rat) (k U : Rat) (hk : 2 < k) (hu : 0 ≤ U)
    (base : k*m 1 ≤ k^2*(2-k)-U)
    (step : ∀ i : Nat, 1 ≤ i → m (i+1) ≤ k*m i + U/(k*(k-1)))
    (j : Nat) (hj : 1 ≤ j) :
    m j ≤ -(j : Rat)*k*(k-2)-U/k ∧
    ∀ M : Rat, M/(k*(k-2)) < (j : Rat) → m j < -M := by
  have pk : 0 < k := by grind
  have pk1 := Rat.mul_pos pk (show 0 < k-1 by grind)
  have pk2 := Rat.mul_pos pk (show 0 < k-2 by grind)
  have e := Rat.div_mul_cancel (a := U) (b := k) (by grind)
  have hU : 0 ≤ U/k := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hu (Rat.le_of_lt (Rat.inv_pos.mpr pk))
  have bound : m j ≤ -(j : Rat)*k*(k-2)-U/k := by
    induction j with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero =>
        apply Rat.le_of_mul_le_mul_left _ pk
        change k*m 1 ≤ k*(-(1 : Rat)*k*(k-2)-U/k)
        grind
      | succ i =>
        have b := Rat.mul_le_mul_of_nonneg_left (ih (by omega)) (Rat.le_of_lt pk)
        have st := step (i+1) (by omega)
        have h₁ : (1 : Rat) ≤ ((i+1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (by omega : 1 ≤ i+1)
        have h₂ := Rat.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ k-1 by grind)
        have h₃ := Rat.mul_nonneg (Rat.le_of_lt pk2)
          (show 0 ≤ (k-1)*((i+1 : Nat) : Rat)-1 by grind)
        have h₄ : U/(k*(k-1)) ≤ U/k := by
          apply Rat.le_of_mul_le_mul_right _ pk1
          rw [Rat.div_mul_cancel (by grind : k*(k-1) ≠ 0), ← Rat.mul_assoc, e]
          have := Rat.mul_nonneg hu (show 0 ≤ k-2 by grind)
          grind
        have h₅ := Rat.mul_nonneg hU (show 0 ≤ k-2 by grind)
        rw [Rat.natCast_add]
        grind
  refine ⟨bound, fun M hM => ?_⟩
  have := (Rat.div_lt_iff pk2).mp hM
  grind

/-- Explicit finite contradiction. Truncating the floor also covers M < 0. -/
theorem finite_exit_no_bound (m : Nat → Rat) (k U M : Rat) (hk : 2 < k) (hu : 0 ≤ U)
    (base : k*m 1 ≤ k^2*(2-k)-U)
    (step : ∀ i : Nat, 1 ≤ i → m (i+1) ≤ k*m i + U/(k*(k-1)))
    (bounded : ∀ i : Nat, 1 ≤ i → -M ≤ m i) : False := by
  let q := M/(k*(k-2))
  let j := q.floor.toNat+1
  have hj : 1 ≤ j := by unfold j; omega
  have hi : ((q.floor + 1 : Int) : Rat) ≤ (j : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold j
    omega
  have ht : q < (j : Rat) := by
    have := Rat.lt_floor_add_one q
    grind
  have := (finite_exit_induction m k U hk hu base step j hj).2 M ht
  have := bounded j hj
  grind

namespace Nilpotent

/- Integer coefficient arithmetic. We check the decoded digits against the
   polynomial itself, so the kernel does not need an external height estimate. -/
abbrev Poly := List Int

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def scale (a : Int) : Poly → Poly
  | [] => []
  | b::q => (a*b)::scale a q

def axpy (a : Int) : Poly → Poly → Poly
  | [], q => q
  | p, [] => scale a p
  | b::p, c::q => (a*b+c)::axpy a p q

def times : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => axpy a q (0::times p q)

def atRat (x : Rat) : Poly → Rat
  | [] => 0
  | a::p => (a : Rat) + x * atRat x p

theorem at_plus (x : Rat) (p q : Poly) :
    atRat x (plus p q) = atRat x p + atRat x q := by
  induction p generalizing q with
  | nil => simp [atRat, plus, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, atRat, Rat.add_zero]
    | cons b q => simp only [plus, atRat, Rat.intCast_add, ih]; grind

theorem at_scale (x : Rat) (a : Int) (p : Poly) :
    atRat x (scale a p) = (a : Rat)*atRat x p := by
  induction p with
  | nil => simp [scale, atRat]
  | cons b q ih => simp only [scale, atRat, Rat.intCast_mul, ih]; grind

private theorem axpy_eq (a : Int) (p q : Poly) : axpy a p q = plus (scale a p) q := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    cases q with
    | nil => rfl
    | cons c q => rw [axpy, scale, plus, ih]

theorem at_times (x : Rat) (p q : Poly) :
    atRat x (times p q) = atRat x p * atRat x q := by
  induction p with
  | nil => simp [times, atRat]
  | cons a p ih =>
    rw [times, axpy_eq, at_plus, at_scale, atRat, ih, atRat]
    grind

/-- A straight-line program for 2^125 w^40 F(y/w). Zeros of the support
cubic are substituted before the real-power recurrence. -/
def slack {α : Type} (add mul : α → α → α) (sm : Int → α → α) (y w : α) : α :=
  let sq := fun p => mul p p
  let sub := fun p q => add p (sm (-1) q)
  let w2 := sq w
  let w4 := sq w2
  let w6 := mul w2 w4
  let y2 := sq y
  let D := sub (sm 12288 y2) (sm 2049 w2)
  let X := mul y (sub (sm 4096 y2) (sm 2049 w2))
  let V := sub (sm 1024 w6) (sq X)
  let U := add (mul (mul y X) D) V
  let L := add (mul y2 (sq D)) V
  let J := sm 1024 (mul w6 L)
  let twice := sm 2 U
  let C2 := sub (mul twice U) J
  let C3 := sub (mul twice C2) (mul J U)
  let C4 := sub (mul twice C3) (mul J C2)
  let C5 := sub (mul twice C4) (mul J C3)
  let A := mul w2 (sq D)
  let A2 := sq A
  let A3 := mul A A2
  let A4 := sq A2
  let A5 := mul A4 A
  let L2 := sq L
  let L3 := mul L2 L
  let L4 := sq L2
  let L5 := mul L4 L
  let a : Int := 3456424
  let b : Int := 156062960
  let c : Int := 19993901869
  let d : Int := -937084504
  let e : Int := 27656831
  let f : Int := -515108
  let B : Int := 10000000010
  let row0 := sub (sm (B*B-a*a) A5)
    (add (sm (b*b) (mul A4 L)) (add (sm (c*c) (mul A3 L2))
    (add (sm (d*d) (mul A2 L3)) (add (sm (e*e) (mul A L4)) (sm (f*f) L5)))))
  let row1 := add (sm (a*b) A4) (add (sm (b*c) (mul A3 L))
    (add (sm (c*d) (mul A2 L2)) (add (sm (d*e) (mul A L3)) (sm (e*f) L4))))
  let row2 := add (sm (a*c) A3) (add (sm (b*d) (mul A2 L))
    (add (sm (c*e) (mul A L2)) (sm (d*f) L3)))
  let row3 := add (sm (a*d) A2) (add (sm (b*e) (mul A L)) (sm (c*f) L2))
  let row4 := add (sm (a*e) A) (sm (b*f) L)
  let W := sm 32 w2
  let W2 := sq W
  let D2 := sq D
  let D3 := mul D D2
  let D4 := sq D2
  sub (mul (mul (sq W2) W) row0) (sm 2
    (add (mul (mul (sq W2) D) (mul U row1))
    (add (mul (mul (mul W2 W) D2) (mul C2 row2))
    (add (mul (mul W2 D3) (mul C3 row3))
    (add (mul (mul W D4) (mul C4 row4))
         (sm (a*f) (mul (mul D4 D) C5)))))))

def row (l r : Int) := slack plus times scale [l,r] [1000000,1000000]

def radix : Nat := 2^1140

def digits : Nat → Nat → Poly
  | 0, _ => []
  | n+1, z => Int.ofNat (z % radix) :: digits n (z / radix)

/-- K1's single substitution per half, followed by exact carry checks. -/
def pack (l r : Int) : Int :=
  slack (· + ·) (· * ·) (· * ·) (l+radix*r) (1000000*(1+(radix : Int)))

def packedOK (l r : Int) : Bool :=
  let z := (pack l r).toNat
  let ds := digits 41 z
  z < radix^41 && ds == row l r && ds.all fun a => 0 < a && a < (radix : Int)/2

set_option maxRecDepth 4096 in
theorem first : packedOK 699337 707150 = true := by decide +kernel

def boundary (y w : Rat) := slack (· + ·) (· * ·) (fun n z => (n : Rat)*z) y w

private theorem joinMul (w a b : Rat) (m n : Nat) :
    (w^m*a)*(w^n*b) = w^(m+n)*(a*b) := by
  rw [Lean.Grind.Semiring.pow_add]
  grind

private theorem joinAdd (w a b : Rat) (n : Nat) :
    w^n*a + w^n*b = w^n*(a+b) := by grind

private theorem joinInt (k : Int) (w a : Rat) (n : Nat) :
    (k : Rat)*(w^n*a) = w^n*((k : Rat)*a) := by grind

theorem homogeneous (w h : Rat) : boundary (w*h) w = w^40 * boundary h 1 := by
  have e : boundary (w^1*h) (w^1*1) = w^40 * boundary h 1 := by
    unfold boundary slack
    simp only [joinMul, joinInt, joinAdd, Nat.reduceAdd]
  rw [Rat.pow_one, Rat.mul_one] at e
  exact e

theorem interpret (l r : Int) (t : Rat) :
    atRat t (row l r) = boundary ((l : Rat)+t*r) (1000000+t*1000000) := by
  unfold row boundary slack
  simp only [at_plus, at_times, at_scale, atRat, Rat.mul_zero, Rat.add_zero,
    Rat.intCast_ofNat]

set_option maxRecDepth 4096 in
theorem second : packedOK 707150 714963 = true := by decide +kernel

theorem nonneg {l r : Int} (h : packedOK l r = true) (t : Rat) (ht : 0 ≤ t) :
    0 ≤ atRat t (row l r) := by
  simp only [packedOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  generalize row l r = p at *
  have hp : ∀ a ∈ p, 0 < a := by
    intro a ha
    exact (h.2 a (h.1.2.symm ▸ ha)).1
  clear h
  induction p with
  | nil => exact Rat.le_refl
  | cons a p ih =>
    rw [atRat]
    exact Rat.add_nonneg (Rat.intCast_nonneg.mpr (Int.le_of_lt (hp a (by simp))))
      (Rat.mul_nonneg ht (ih (by grind)))

private theorem half {l r : Int} (ok : packedOK l r = true)
    (h : Rat) (hl : (l : Rat) ≤ 1000000*h) (hr : 1000000*h < (r : Rat)) :
    ∃ w : Rat, 0 < w ∧ 0 ≤ boundary (w*h) w := by
  let t := (1000000*h-l)/(r-1000000*h)
  have pos : 0 < (r : Rat)-1000000*h := by grind
  have ht : 0 ≤ t := by
    unfold t
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have eq : t*(r-1000000*h) = 1000000*h-l := Rat.div_mul_cancel (by grind)
  have e : (1000000+t*1000000)*h = l+t*r := by grind
  refine ⟨1000000+t*1000000, by grind, ?_⟩
  rw [e, ← interpret]
  exact nonneg ok t ht

private theorem rightEndpoint : 0 ≤ boundary 714963 1000000 := by decide +kernel

def normSq (x y z : Int) := x*x+y*y+z*z

/-- The right column in the comparison is 32 P(N)v, since N³ = 0. -/
def numerator : Prop :=
  let a : Int := 3456424
  let b : Int := 156062960
  let c : Int := 19993901869
  let x : Int := 17282
  let y : Int := 780426
  let z : Int := 99996953
  let B : Int := 10000000010
  (19999997*B*32)^2*normSq x y z <
    10000000^2*normSq (32*a*x+b*(32*y+z)+32*c*z) (32*(a*y+b*z)) (32*a*z)

/-- The leading two-by-two compression gives h ≥ 1/2. The support cubic
then places h on its increasing branch with nonzero derivative. -/
theorem support_window (h x : Rat) (hh : 1/2 ≤ h) (hx : -1 ≤ x) (hx' : x ≤ 1)
    (hc : 4096*h^3-2049*h = 32*x) :
    699337 ≤ 1000000*h ∧ 1000000*h ≤ 714963 ∧ 0 < 12288*h^2-2049 := by
  have := Rat.mul_le_mul_of_nonneg_left hh (show 0 ≤ h by grind)
  have mono (a : Rat) (ha : 1/2 ≤ a) :
      0 < 4096*(h^2+h*a+a^2)-2049 := by
    have := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ h by grind)
    have := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ a by grind)
    grind
  refine ⟨?_, ?_, by grind⟩
  · apply Classical.byContradiction
    intro e
    have := Rat.mul_pos (show 0 < 699337/1000000-h by grind)
      (mono (699337/1000000) (by decide +kernel))
    grind
  · apply Classical.byContradiction
    intro e
    have := Rat.mul_pos (show 0 < h-714963/1000000 by grind)
      (mono (714963/1000000) (by decide +kernel))
    grind

end Nilpotent
open Nilpotent

/-- Strict squared numerator test and nonnegative homogenized boundary
slack on the entire support interval, with the projective scale removed. -/
theorem nilpotent_deg5_lower_cert :
    numerator ∧ ∀ h : Rat, 699337 ≤ 1000000*h → 1000000*h ≤ 714963 →
      0 ≤ boundary h 1 := by
  constructor
  · unfold numerator
    decide +kernel
  intro h hl hr
  suffices ∃ w : Rat, 0 < w ∧ 0 ≤ boundary (w*h) w by
    obtain ⟨w, hw, proof⟩ := this
    rw [homogeneous] at proof
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n := 40) hw)
    rw [Rat.mul_zero]
    exact proof
  by_cases mid : 1000000*h < 707150
  · exact half first h hl mid
  by_cases last : 1000000*h < 714963
  · exact half second h (by grind) last
  refine ⟨1000000, by decide, ?_⟩
  rw [show 1000000*h = 714963 by grind]
  exact rightEndpoint

end ATG.Analysis.CrouzeixCertificates
