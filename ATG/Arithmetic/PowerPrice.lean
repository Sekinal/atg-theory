import ATG.Arithmetic.Height

namespace ATG.Arithmetic.PowerPrice
structure Band where
  lo : Rat
  hi : Rat
  pos : 0 < lo
  lt : lo < hi

def Band.width (I : Band) := 1 / I.lo - 1 / I.hi
def Band.inside (D I : Band) (p : Rat) :=
  p * I.lo ≤ D.lo ∧ D.hi < p * I.hi

structure Sector where
  lo : Rat
  hi : Rat
  lt : lo < hi

structure Cut where
  input : Sector
  output : Sector
  left : input.lo ≤ output.lo
  right : output.hi ≤ input.hi

def temp (s x y : Rat) := x*s + y

theorem cone_mix (s x y z t a : Rat) :
    temp s (x+a*z) (y+a*t) = temp s x y + a * temp s z t := by
  unfold temp
  grind

theorem restrict_cut (c : Cut) (s : Rat)
    (h : c.output.lo ≤ s ∧ s ≤ c.output.hi) :
    c.input.lo ≤ s ∧ s ≤ c.input.hi :=
  ⟨Rat.le_trans c.left h.1, Rat.le_trans h.2 c.right⟩

def signal {I : Type} (is : List I) (z a : I → Rat) :=
  total is (fun i => z i * a i)

theorem signal_add {I : Type} (is : List I) (z a b : I → Rat) :
    signal is z (fun i => a i + b i) = signal is z a + signal is z b := by
  unfold signal
  simp only [Rat.mul_add]
  exact total_add _ _ _

def leg (x m : Rat) (k : Nat) := (if k = 0 then 1 else m) * x^k

theorem copy (x : Rat) (i j : Nat) :
    leg x 1 (i+j) = leg x 1 i * leg x 1 j := by
  simp only [leg, ite_self, Rat.one_mul]
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem signs (x y : Rat) :
    (x+y)^2 + (x-y)^2 = 2*(x^2+y^2) := by grind

theorem flag_balance (t w : Rat) : (t+w/2)+(t-w/2) = 2*t := by grind

theorem probe (p q join meet : Rat) (h : join + meet = p + q) :
    join - q = p - meet := by grind

theorem denom_bound (D I : Band) (p u : Rat) (h : D.inside I p)
    (hu : D.lo ≤ u ∧ u < D.hi) : p*I.lo ≤ u ∧ u < p*I.hi :=
  ⟨Rat.le_trans h.1 hu.1, by have := h.2; grind⟩

theorem layer_split (w a b : Rat) (hab : a ≤ b) :
    min w (min (a+b-w) a) = min w a + min w b - w := by
  change (if w ≤ (if a+b-w ≤ a then a+b-w else a) then w else
    (if a+b-w ≤ a then a+b-w else a)) =
      (if w ≤ a then w else a) + (if w ≤ b then w else b) - w
  grind

theorem empirical (debit penalized cold marked shifted W q norm dim cap : Rat)
    (transfer : debit ≤ penalized + W*(cold-marked))
    (pf : penalized ≤ norm + dim + shifted-marked + q*(cold-marked))
    (rms : norm ≤ cap) :
    debit ≤ shifted-cold + dim + cap + (1+q+W)*(cold-marked) := by grind

structure Row where
  target : Rat
  raw : Rat
  mass : Rat
  cooling : Rat

def sum (rs : List Row) (f : Row → Rat) := total rs f

theorem collect (rs : List Row) (e d : Rat)
    (h : ∀ r ∈ rs, r.target ≤ r.raw + r.mass*e + r.cooling*d) :
    sum rs Row.target ≤ sum rs Row.raw + sum rs Row.mass*e + sum rs Row.cooling*d := by
  induction rs with
  | nil => simp [sum, total, Rat.add_zero] <;> grind
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [sum, total_cons] at ht ⊢
    grind

theorem balance (rs : List Row) (c c0 cd fee C L e : Rat)
    (he : 0 < e) (hl : 1 ≤ L) (gap : (c0-c)*L ≤ e)
    (hc : 0 ≤ C) (cool : sum rs Row.cooling ≤ C*L)
    (hn : 0 ≤ sum rs Row.cooling)
    (pf : sum rs Row.raw ≤ cd-c+fee+e)
    (h : ∀ r ∈ rs, r.target ≤ r.raw + r.mass*e + r.cooling*(c0-c)) :
    sum rs Row.target ≤ cd-c0+fee+e*(2 + sum rs Row.mass + C) := by
  have ht := collect rs e (c0-c) h
  have hg := Rat.mul_le_mul_of_nonneg_left gap hc
  by_cases hd : 0 ≤ c0-c
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hd
    have h2 := Rat.mul_le_mul_of_nonneg_right cool hd
    grind
  · have h2 := Rat.mul_le_mul_of_nonneg_left (show c0-c ≤ 0 by grind) hn
    have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt he) hc
    grind
end ATG.Arithmetic.PowerPrice
