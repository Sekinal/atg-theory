import ATG.Core.Price

/-! The global scalar formula and the thermal comparison are separate inputs.
Lists record the places in the finite sum. The scalar interface can also be
used with a field other than the rational coefficient field of the tensors. -/
namespace ATG.Arithmetic
variable {K S X Y : Type}

structure Place (K : Type) [Zero K] [Mul K] where
  weight : Rat
  positive : 0 < weight
  log : K → Rat
  log_mul : ∀ a b, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b

variable [Zero K] [Mul K]
def weighted (vs : List (Place K)) (f : Place K → Rat) :=
  total vs fun v => v.weight * f v

structure Global (K : Type) [Zero K] [Mul K] where
  finite : List (Place K)
  infinite : List (Place K)
  formula : ∀ c : K, c ≠ 0 →
    weighted finite (fun v => v.log c) + weighted infinite (fun v => v.log c) = 0

theorem weighted_add (vs : List (Place K)) (f g : Place K → Rat) :
    weighted vs (fun v => f v + g v) = weighted vs f + weighted vs g := by
  unfold weighted
  simp only [Rat.mul_add]
  exact total_add _ _ _

theorem weighted_mono (vs : List (Place K)) {f g : Place K → Rat}
    (h : ∀ v ∈ vs, f v ≤ g v) : weighted vs f ≤ weighted vs g := by
  induction vs with
  | nil => exact Rat.le_refl
  | cons v vs ih =>
    have ht := ih (fun w hw => h w (by simp [hw]))
    have hv := Rat.mul_le_mul_of_nonneg_left (h v (by simp)) (Rat.le_of_lt v.positive)
    simp only [weighted,total_cons] at ht ⊢
    grind

namespace Global

def sum (G : Global K) (f : Place K → Rat) := weighted G.finite f + weighted G.infinite f

theorem product_formula (G : Global K) {c : K} (hc : c ≠ 0) :
    G.sum (fun v => v.log c) = 0 := G.formula c hc

theorem sum_add (G : Global K) (f g : Place K → Rat) :
    G.sum (fun v => f v + g v) = G.sum f + G.sum g := by
  unfold sum
  rw [weighted_add, weighted_add]
  grind

end Global

/-- Select the maximum only among nonzero coordinates. -/
private theorem maximum (xs : List X) (p : X → Prop) (f : X → Rat)
    (hp : ∃ x ∈ xs, p x) : ∃ x ∈ xs, p x ∧ ∀ y ∈ xs, p y → f y ≤ f x := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    by_cases ht : ∃ x ∈ xs, p x
    · obtain ⟨x,hx,px,h⟩ := ih ht
      by_cases ha : p a ∧ f x ≤ f a
      · exact ⟨a,by simp,ha.1,by grind⟩
      exact ⟨x,by simp [hx],px,by grind⟩
    exact ⟨a,by simp,by grind,by grind⟩

namespace Place
variable [Indices X] [Indices Y]

def Peak (v : Place Rat) (T : X → Rat) (a : Rat) :=
  (∃ x, T x ≠ 0 ∧ v.log (T x) = a) ∧ ∀ x, T x ≠ 0 → v.log (T x) ≤ a

theorem peak_exists (v : Place Rat) {T : X → Rat} (h : Live T) : ∃ a, v.Peak T a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨x,_,hx,hm⟩ := maximum elems (fun i => T i ≠ 0) (fun i => v.log (T i))
    ⟨u,Indices.complete _,hu⟩
  exact ⟨_,⟨x,hx,rfl⟩,fun i => hm i (Indices.complete _)⟩

open scoped Classical in
noncomputable def localMax (v : Place Rat) (T : X → Rat) : Rat :=
  if h : Live T then Classical.choose (v.peak_exists h) else 0

theorem peak (v : Place Rat) {T : X → Rat} (h : Live T) : v.Peak T (v.localMax T) := by
  simp only [localMax, dite_eq_left h]
  exact Classical.choose_spec (v.peak_exists h)

omit [Indices X] in
theorem Peak.unique {v : Place Rat} {T : X → Rat} {a b} (h : v.Peak T a) (k : v.Peak T b) :
    a = b := by
  obtain ⟨⟨x,hx,rfl⟩,p⟩ := h
  obtain ⟨⟨y,hy,rfl⟩,q⟩ := k
  exact Rat.le_antisymm (q x hx) (p y hy)

theorem local_smul (v : Place Rat) {T : X → Rat} (h : Live T) {c : Rat} (hc : c ≠ 0) :
    v.localMax (smul c T) = v.log c + v.localMax T := by
  obtain ⟨⟨x,hx,e⟩,p⟩ := v.peak h
  have hx' : smul c T x ≠ 0 := by simp [smul,Rat.mul_eq_zero,hc,hx]
  apply (v.peak ⟨x,hx'⟩).unique
  refine ⟨⟨x,hx',by rw [smul,v.log_mul _ _ hc hx,e]⟩,?_⟩
  intro y hy
  have hn : T y ≠ 0 := fun he => hy (by simp [smul,he])
  rw [smul,v.log_mul _ _ hc hn]
  exact Rat.add_le_add_left.mpr (p y hn)

theorem local_tmul (v : Place Rat) {T : X → Rat} {U : Y → Rat} (h : Live T) (g : Live U) :
    v.localMax (tmul T U) = v.localMax T + v.localMax U := by
  obtain ⟨⟨x,hx,e⟩,p⟩ := v.peak h
  obtain ⟨⟨y,hy,d⟩,q⟩ := v.peak g
  apply (v.peak (live_tmul.mpr ⟨h,g⟩)).unique
  refine ⟨⟨(x,y),by simp [tmul,Rat.mul_eq_zero,hx,hy],?_⟩,?_⟩
  · simp only [tmul,v.log_mul _ _ hx hy,e,d]
  · rintro ⟨a,b⟩ hab
    simp only [tmul] at hab ⊢
    have ha : T a ≠ 0 := fun he => hab (by simp [he])
    have hb : U b ≠ 0 := fun he => hab (by simp [he])
    rw [v.log_mul _ _ ha hb]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (p a ha)) (Rat.add_le_add_left.mpr (q b hb))

end Place

variable [Indices X] [Indices Y] (G : Global Rat) (H : FlexPrice S triv)

noncomputable def weil (T : X → Rat) := G.sum (fun v => v.localMax T)
def cold (L : Layout S X) (T : X → Rat) := (H.val L T).getD 0
noncomputable def height (L : Layout S X) (T : X → Rat) := weil G T + cold H L T

theorem weil_nonneg {T : X → Rat} (h : Live T) : 0 ≤ weil G T := by
  obtain ⟨x,hx⟩ := h
  have bound (vs : List (Place Rat)) :=
    weighted_mono vs (f := fun v => v.log (T x)) (g := fun v => v.localMax T)
      fun v _ => (v.peak ⟨x,hx⟩).2 x hx
  rw [← G.product_formula hx]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (bound G.finite))
    (Rat.add_le_add_left.mpr (bound G.infinite))

theorem projective (L : Layout S X) {T : X → Rat} (h : Live T) {c : Rat} (hc : c ≠ 0) :
    height G H L (smul c T) = height G H L T := by
  unfold height weil cold
  simp only [Place.local_smul _ h hc, G.sum_add, G.product_formula hc, Rat.zero_add, H.invariant L T hc]

theorem height_nonneg (L : Layout S X) {T : X → Rat} (h : Live T) :
    0 ≤ height G H L T := by
  have p := H.nonneg L h
  have q := weil_nonneg G h
  unfold height cold
  cases e : H.val L T with
  | none => simp [Rat.add_zero,q]
  | some a =>
    rw [e] at p
    have := Option.some_le_some.mp p
    change 0 ≤ weil G T + a
    grind

theorem height_tmul (L : Layout S X) (M : Layout S Y) {T : X → Rat} {U : Y → Rat}
    (h : Live T) (g : Live U) :
    height G H (L.prod M) (tmul T U) = height G H L T + height G H M U := by
  unfold height weil cold
  simp only [Place.local_tmul _ h g, G.sum_add, H.val_tmul]
  cases e : H.val L T with
  | none => exact False.elim ((H.val_eq_bot _ _ |>.mp e) h)
  | some a =>
    cases d : H.val M U with
    | none => exact False.elim ((H.val_eq_bot _ _ |>.mp d) g)
    | some b =>
      simp only [plus,Option.bind_some,Option.map_some,Option.getD_some]
      grind

/-- Archimedean log norms, such as log Euclidean norms, are supplied as local data. -/
def arch (G : Global Rat) (logNorm : Place Rat → (X → Rat) → Rat) (T : X → Rat) :=
  weighted G.infinite fun v => logNorm v T

/-- A witness for the finite thermal comparison at this tensor. -/
structure Sample (G : Global Rat) (H : FlexPrice S triv) (L : Layout S X) (T : X → Rat)
    (logNorm : Place Rat → (X → Rat) → Rat) (t : Rat) where
  price : Place Rat → Rat
  comparison : 0 ≤ weighted G.finite (fun v => price v - cold H L T) + t * arch G logNorm T

noncomputable def deficit (L : Layout S X) (T : X → Rat) (t : Rat)
    (envelope : Place Rat → Rat) (v : Place Rat) :=
  cold H L T - (envelope v - t * v.localMax T)

theorem boundary_tradeoff {L : Layout S X} {T : X → Rat} {t : Rat} (ht : 0 < t)
    {logNorm : Place Rat → (X → Rat) → Rat} (sample : Sample G H L T logNorm t)
    (envelope : Place Rat → Rat) (dominates : ∀ v ∈ G.finite, sample.price v ≤ envelope v)
    (integral : ∀ v ∈ G.finite, v.localMax T ≤ 0) :
    weighted G.finite (deficit H L T t envelope) ≤ t * arch G logNorm T := by
  let gain (v : Place Rat) := sample.price v - cold H L T
  have e : weighted G.finite (fun v => deficit H L T t envelope v + gain v) ≤
      weighted G.finite (fun _ => 0) := by
    apply weighted_mono
    intro v hv
    have h := dominates v hv
    have g := Rat.mul_le_mul_of_nonneg_left (integral v hv) (Rat.le_of_lt ht)
    unfold deficit gain
    grind
  have z : weighted G.finite (fun _ => 0) = 0 := total_zero (by simp)
  rw [weighted_add, z] at e
  have h : 0 ≤ weighted G.finite gain + t * arch G logNorm T := sample.comparison
  grind

namespace Primitive

theorem content_one (n : Nat) : Nat.gcd (2^n) (3^n) = 1 := by
  rw [Nat.pow_gcd_pow, show Nat.gcd 2 3 = 1 by decide, Nat.one_pow]

/-- Pascal recursion with zero extension beyond the row. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_past {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih (by omega), ih (by omega)]

/-- Inclusive sum from zero to n. -/
def sigma : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => sigma n f + f (n+1)

theorem sigma_shift (n : Nat) (f : Nat → Nat) :
    sigma (n+1) f = f 0 + sigma n (fun i => f (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma, ih, sigma, Nat.add_assoc]

theorem sigma_linear (n a b : Nat) (f g : Nat → Nat) :
    sigma n (fun i => a * f i + b * g i) = a * sigma n f + b * sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sigma, ih]; grind

def term (a b n k : Nat) := choose n k * a^(n-k) * b^k

theorem pascal_term (a b n k : Nat) :
    term a b (n+1) (k+1) = b * term a b n k + a * term a b n (k+1) := by
  unfold term
  rw [choose, Nat.succ_sub_succ, Nat.pow_succ b]
  by_cases h : n < k+1
  · rw [choose_past h]
    grind
  have e : a^(n-k) = a^(n-(k+1)) * a := by
    rw [← Nat.pow_succ, show (n-(k+1)).succ = n-k by omega]
  rw [e]
  grind

theorem binomial (a b n : Nat) : sigma n (term a b n) = (a+b)^n := by
  induction n with
  | zero => simp [sigma,term,choose]
  | succ n ih =>
    have top : term a b n (n+1) = 0 := by simp [term, choose_past]
    have base : term a b (n+1) 0 = a * term a b n 0 := by
      have e : choose n 0 = 1 := by cases n <;> rfl
      simp [term,choose,e,Nat.pow_succ,Nat.mul_comm]
    have shift : term a b n 0 + sigma n (fun i => term a b n (i+1)) = sigma n (term a b n) := by
      rw [← sigma_shift, sigma, top, Nat.add_zero]
    rw [sigma_shift, base]
    simp only [pascal_term, sigma_linear]
    rw [Nat.pow_succ, ← ih]
    grind

theorem squared_norm (n : Nat) :
    sigma n (fun k => choose n k * 4^(n-k) * 9^k) = 13^n := binomial 4 9 n

theorem growth {n : Nat} (h : 1 ≤ n) : 6^n < 13^n :=
  Nat.pow_lt_pow_left (by decide) (by omega)

end Primitive
end ATG.Arithmetic
