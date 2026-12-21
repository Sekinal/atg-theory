import ATG.Calculus.Canonical

/-! Chapter V. Finite width inequalities and Gram certificates in rational
coordinates. The chord and incidence hypotheses replace analytic geometry. -/
namespace ATG.Geometry.Hyperbolic

def detour (u v side : Rat) := (u+v-side)/2

/-- The insertion inequality (1) makes the half-tour slack monotone. -/
theorem tour_mono {u v side width enlarged tour : Rat}
    (insert : enlarged - width ≤ detour u v side) :
    tour/2 - width ≤ (tour + u + v - side)/2 - enlarged := by
  unfold detour at insert
  grind

theorem tour_bound {u v side width enlarged tour : Rat}
    (bound : width ≤ tour/2) (insert : enlarged - width ≤ detour u v side) :
    enlarged ≤ (tour + u + v - side)/2 ∧
    (enlarged = (tour + u + v - side)/2 → width = tour/2) := by
  have := tour_mono (tour := tour) insert
  grind

/-- Half the outer perimeter and half a tour inserting the center.
All three choices of edge give this same length. -/
def crofton (s : Rat) := (s+s+s)/2
def halfTour (r s : Rat) := (s+s+r+r)/2

/-- Inserting z into ab, bc, or ca exhausts the four-site tours up to
rotation and reversal. Subtract the outer half-perimeter in each case. -/
theorem three_tours (ab bc ca az bz cz e : Rat) :
    let outer := (ab+bc+ca)/2
    (outer ≤ outer+e ∧ outer+e ≤ (az+bz+bc+ca)/2 ∧
      outer+e ≤ (ab+bz+cz+ca)/2 ∧ outer+e ≤ (ab+bc+cz+az)/2) ↔
    0 ≤ e ∧ e ≤ min (detour az bz ab) (min (detour bz cz bc) (detour cz az ca)) := by
  simp only [detour, Rat.min_def]
  split <;> split <;> grind

theorem excess_range {r s : Rat} (lo : r ≤ s) (hi : s ≤ 2*r) :
    halfTour r s - crofton s = r-s/2 ∧ 0 ≤ r-s/2 ∧ r-s/2 ≤ r/2 := by
  unfold halfTour crofton
  grind

/-- Exact interval allowed by monotonicity and the three tour bounds. -/
theorem admissible_excess (r s e : Rat) :
    (crofton s ≤ crofton s + e ∧ crofton s + e ≤ halfTour r s) ↔
    0 ≤ e ∧ e ≤ r-s/2 := by
  unfold crofton halfTour
  grind

/-- A star realizes the upper endpoint in the symmetric distance table.
Each tip has arm length s/2 and the center has arm length r-s/2. -/
theorem star_endpoint {r s : Rat} (lo : r ≤ s) (hi : s ≤ 2*r) :
    ∃ u v : Rat, 0 ≤ u ∧ 0 ≤ v ∧ u+u = s ∧ u+v = r ∧
      3*u = crofton s ∧ 3*u+v = halfTour r s := by
  refine ⟨s/2,r-s/2,?_⟩
  unfold crofton halfTour
  grind

/-- Symmetric squared-distance form at the center and three tips. -/
def tipForm (r s o a b c : Rat) :=
  2*((o*a+o*b+o*c)*r^2 + (a*b+a*c+b*c)*s^2)

theorem squared_failure {r s : Rat} (h : s^2 > 3*r^2) :
    tipForm r s (-3) 1 1 1 = 6*s^2 - 18*r^2 ∧ 6*s^2 - 18*r^2 > 0 := by
  unfold tipForm
  grind

/-- Insert y on bc for free, then z on ay. Erasing y would leave
the proposed positive excess on abcz, contradicting monotonicity. -/
theorem fifth_site {bc by' yc ay az zy outer four withY full : Rat}
    (onBC : by' + yc = bc) (onAY : az + zy = ay)
    (insertY : withY - outer ≤ detour by' yc bc)
    (insertZ : full - withY ≤ detour az zy ay) (eraseY : four ≤ full) :
    four ≤ outer := by
  unfold detour at *
  grind

/-- A five-site metric in the order a,b,c,z,y. Distances are scaled
by two to make the chord midpoint integral. -/
def five (i j : Fin 5) : Rat :=
  if i = j then 0 else
  if i = 4 ∨ j = 4 then
    if i = 0 ∨ j = 0 then 10 else if i = 3 ∨ j = 3 then 2 else 7
  else if i = 3 ∨ j = 3 then 8 else 14

theorem five_metric :
    (∀ i j, five i j = 0 ↔ i = j) ∧ (∀ i j, five i j = five j i) ∧
    (∀ i j k, five i k ≤ five i j + five j k) := by decide +kernel

theorem no_extension (withY full : Rat)
    (insertY : withY - crofton 14 ≤ detour (five 1 4) (five 4 2) (five 1 2))
    (insertZ : full - withY ≤ detour (five 0 3) (five 3 4) (five 0 4)) :
    ¬ halfTour 8 14 ≤ full := by
  intro h
  have le := fifth_site (by decide +kernel) (by decide +kernel) insertY insertZ h
  exact (by decide +kernel : ¬ halfTour 8 14 ≤ crofton 14) le

namespace Hexagon

/-- For core radii qᵢ, qⱼ put x = g/qᵢ, y = g/qⱼ with g the
adjacent chord gap. The cosine law gives cos θ = 1 - 2(1-x)(1-y). -/
def cosine (x y : Rat) := 1 - 2*(1-x)*(1-y)

theorem chord_identity (p q g x y : Rat) (hx : p*x = g) (hy : q*y = g) :
    p^2 + q^2 - (p+q-2*g)^2 = 2*p*q*cosine x y := by
  unfold cosine
  grind

/-- The ratio z = h/g is below 2 - √3 exactly when the last
inequality holds in the unit interval. -/
structure Gap (z : Rat) : Prop where
  pos : 0 < z
  small : z < 1
  secant : 4*z < 1+z^2

/-- The adjacent and opposite chord equations for two neighboring
antipodal pairs. The primed radii may differ from the unprimed ones.
The second chord in each pair of equations sees the supplementary angle. -/
structure Pair (z a : Rat) where
  x : Rat
  y : Rat
  x' : Rat
  y' : Rat
  bx : x ≤ 1
  by₁ : y ≤ 1
  bx' : x' ≤ 1
  by₂ : y' ≤ 1
  near : cosine x y = a
  near' : cosine x' y' = a
  far : cosine (z*x) (z*y') = -a
  far' : cosine (z*x') (z*y) = -a

theorem gap_identity (z x y : Rat) :
    4*(1-z*x)*(1-z*y)-3 = (1+z^2-4*z) + 4*z*(1-z)*(1-x-y) +
      z^2*(4*(1-x)*(1-y)-1) := by grind

private theorem mixed {z x y : Rat} (gap : Gap z) (hx : x ≤ 1) (hy : y ≤ 1)
    (prod : 1 ≤ 4*(1-x)*(1-y)) : cosine (z*x) (z*y) < -1/2 := by
  have am : 0 ≤ 1-x-y := by
    have sq := Calculus.square_nonneg (x-y)
    have big : 1 ≤ (2-x-y)^2 := by grind
    apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ 2-x-y by grind) (show 0 ≤ x+y-1 by grind)
    grind
  have hz := gap.pos
  have hs := gap.small
  have p := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 4*z by grind)
    (show 0 ≤ 1-z by grind)) am
  have q := Rat.mul_nonneg (Calculus.square_nonneg z) (show 0 ≤ 4*(1-x)*(1-y)-1 by grind)
  have e := gap_identity z x y
  have t := gap.secant
  unfold cosine
  grind

theorem adjacent {z a : Rat} (gap : Gap z) (p : Pair z a) : 1/2 < a := by
  apply Classical.byContradiction
  intro h
  rcases (Rat.le_total : p.y' ≤ p.y ∨ p.y ≤ p.y') with le | le
  · have b := Rat.mul_le_mul_of_nonneg_left
      (show 1-p.y ≤ 1-p.y' by grind) (show 0 ≤ 1-p.x by have := p.bx; grind)
    have e := p.near
    unfold cosine at e
    have c := mixed gap p.bx p.by₂ (by grind)
    rw [p.far] at c
    grind
  · have b := Rat.mul_le_mul_of_nonneg_left
      (show 1-p.y' ≤ 1-p.y by grind) (show 0 ≤ 1-p.x' by have := p.bx'; grind)
    have e := p.near'
    unfold cosine at e
    have c := mixed gap p.bx' p.by₁ (by grind)
    rw [p.far'] at c
    grind

/-- Three successive unit directions have inner products a,b,-c
since the fourth is the negative of the first. -/
def gram (a b c x y w : Rat) :=
  x^2 + y^2 + w^2 + 2*(a*x*y + b*y*w - c*x*w)

theorem gram_identity (a b c : Rat) :
    gram a b c 1 (-1) 1 = 3 - 2*(a+b+c) := by unfold gram; grind

/-- A rational instance of the local chord equations with g = 8, h = 1,
and core radii 13. Each adjacent pair is possible in isolation. -/
theorem rational_certificate :
    Gap (1/8) ∧ Nonempty (Pair (1/8) (119/169)) ∧
    gram (119/169) (119/169) (119/169) 1 (-1) 1 = -207/169 ∧
    (-207/169 : Rat) < 0 := by
  refine ⟨⟨?_,?_,?_⟩, ⟨⟨8/13,8/13,8/13,8/13,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,?_,?_⟩ <;>
    decide +kernel

theorem no_hilbert_core {z a b c : Rat} (gap : Gap z)
    (ab : Pair z a) (bc : Pair z b) (cd : Pair z c) :
    ¬ ∀ x y w, 0 ≤ gram a b c x y w := by
  intro psd
  have q := psd 1 (-1) 1
  rw [gram_identity] at q
  have := adjacent gap ab
  have := adjacent gap bc
  have := adjacent gap cd
  grind

end Hexagon
end ATG.Geometry.Hyperbolic
