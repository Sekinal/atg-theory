import ATG.Calculus.Canonical

/-! Chapter VIII. A cut decomposition proves negative type including
coincident labels. The two price witnesses use exponentiated coordinates. -/
namespace ATG.Spectral

abbrev Label := Fin 4

def sum4 (f : Label → Rat) := f 0 + f 1 + f 2 + f 3

def quadratic (d : Label → Label → Rat) (c : Label → Rat) :=
  sum4 fun i => sum4 fun j => c i * c j * d i j

/-- M is the largest opposite-edge sum. The seven coefficients are
twice the four singleton and three pair-split weights, respectively. -/
private theorem cut_identity (a b c d e f M x y z w : Rat) (h : x+y+z+w = 0) :
    2*(x*y*a+x*z*b+x*w*c+y*z*d+y*w*e+z*w*f) +
    ((a+b+c-M)*x^2 + (a+d+e-M)*y^2 + (b+d+f-M)*z^2 + (c+e+f-M)*w^2 +
     (M-(a+f))*(x+y)^2 + (M-(b+e))*(x+z)^2 + (M-(c+d))*(x+w)^2) = 0 := by
  have hw : w = -(x+y+z) := by grind
  rw [hw]
  grind

private theorem cut_bound (a b c d e f x y z w : Rat) (h : x+y+z+w = 0)
    (ha : a ≤ b+d) (ha' : a ≤ c+e) (hb : b ≤ a+d) (hb' : b ≤ c+f)
    (hc : c ≤ a+e) (hc' : c ≤ b+f) (hd : d ≤ a+b) (hd' : d ≤ e+f)
    (he : e ≤ a+c) (he' : e ≤ d+f) (hf : f ≤ b+c) (hf' : f ≤ d+e) :
    2*(x*y*a+x*z*b+x*w*c+y*z*d+y*w*e+z*w*f) ≤ 0 := by
  let M := max (a+f) (max (b+e) (c+d))
  have hm : a+f ≤ M ∧ b+e ≤ M ∧ c+d ≤ M ∧ M ≤ a+b+c ∧ M ≤ a+d+e ∧
      M ≤ b+d+f ∧ M ≤ c+e+f := by
    unfold M
    simp only [Rat.max_def]
    split <;> split <;> grind
  have pos (p q t : Rat) (hp : q ≤ p) : 0 ≤ (p-q)*t^2 :=
    Rat.mul_nonneg (by grind) (Calculus.square_nonneg t)
  have p₀ := pos (a+b+c) M x hm.2.2.2.1
  have p₁ := pos (a+d+e) M y hm.2.2.2.2.1
  have p₂ := pos (b+d+f) M z hm.2.2.2.2.2.1
  have p₃ := pos (c+e+f) M w hm.2.2.2.2.2.2
  have p₄ := pos M (a+f) (x+y) hm.1
  have p₅ := pos M (b+e) (x+z) hm.2.1
  have p₆ := pos M (c+d) (x+w) hm.2.2.1
  have eq := cut_identity a b c d e f M x y z w h
  grind

/-- Universal 1-negative type. No separation or sign hypotheses on the
individual weights are needed. -/
theorem four_point_negative_type (d : Label → Label → Rat)
    (diag : ∀ i, d i i = 0) (symm : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i k ≤ d i j + d j k)
    (c : Label → Rat) (zero : c 0 + c 1 + c 2 + c 3 = 0) : quadratic d c ≤ 0 := by
  have t := cut_bound (d 0 1) (d 0 2) (d 0 3) (d 1 2) (d 1 3) (d 2 3)
    (c 0) (c 1) (c 2) (c 3) zero
    (by rw [symm 1 2]; exact tri 0 2 1) (by rw [symm 1 3]; exact tri 0 3 1)
    (tri 0 1 2) (by rw [symm 2 3]; exact tri 0 3 2)
    (tri 0 1 3) (tri 0 2 3)
    (by rw [symm 0 1]; exact tri 1 0 2) (by rw [symm 2 3]; exact tri 1 3 2)
    (by rw [symm 0 1]; exact tri 1 0 3) (tri 1 2 3)
    (by rw [symm 0 2]; exact tri 2 0 3) (by rw [symm 1 2]; exact tri 2 1 3)
  simp only [quadratic, sum4, diag]
  rw [symm 1 0, symm 2 0, symm 3 0,
      symm 2 1, symm 3 1, symm 3 2]
  grind

/-- Ratio of exponentiated endpoints for the binary characteristic-two witness. -/
theorem binary_fiber_ratio :
    (32/27 : Rat) = 2^5 / 3^3 ∧ (1 : Rat) < 32/27 := by decide +kernel

/-- Width one, with a unit block. The argument and result are exponentials. -/
def softUnit (a : Rat) := 1 + a

/-- For input exponentials x² and y² the exponential of the log midpoint
is xy when x,y are positive. Squaring both outputs avoids a radical. -/
theorem midpoint_defect (x y : Rat) :
    softUnit (x^2) * softUnit (y^2) - softUnit (x*y)^2 = (x-y)^2 := by
  unfold softUnit
  grind

theorem strict_midpoint {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < x*y ∧ softUnit (x*y)^2 < softUnit (x^2) * softUnit (y^2) := by
  refine ⟨Rat.mul_pos hx hy, ?_⟩
  have h := midpoint_defect x y
  have p : 0 < (x-y)^2 := by
    rcases (Rat.le_total : x ≤ y ∨ y ≤ x) with le | le
    · have := Rat.pow_pos (n := 2) (show 0 < y-x by grind)
      grind
    exact Rat.pow_pos (by grind)
  rw [← h] at p
  grind

theorem soft_nonconvex :
    (2 : Rat)^2 = 1*4 ∧ softUnit 1 = 2 ∧ softUnit 4 = 5 ∧
    softUnit 1 * softUnit 4 - softUnit 2 ^ 2 = 1 ∧
    softUnit 2 ^ 2 < softUnit 1 * softUnit 4 := by decide +kernel

end ATG.Spectral
