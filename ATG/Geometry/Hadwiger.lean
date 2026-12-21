import ATG.Geometry.Curvature

/-! Chapter IX. Pair collapse, scaling and the two signs of planar area. -/
namespace ATG.Geometry.Hadwiger

variable {X : Type}

/-- Lists enumerate finite regions. Repetitions have no effect. -/
def sites (s : List X) : Region X := fun x => x ∈ s

variable (W : Region X → Rat)

theorem behrend_zero (a b c : X)
    (pos : 0 ≤ W (sites [a,b,c]))
    (triangle : 2*W (sites [a,b,c]) ≤ W (sites [a,b])+W (sites [b,c])+W (sites [c,a]))
    (pairs : ∀ x y, W (sites [x,y]) = 0) : W (sites [a,b,c]) = 0 := by
  rw [pairs, pairs, pairs] at triangle
  grind

/-- Use a star at a fixed anchor. The intersection need only have
nonnegative width, even when sites are repeated. -/
theorem finite_zero (empty : W (sites []) = 0)
    (pos : ∀ s, 0 ≤ W (sites s))
    (submod : ∀ s t, Overlap (sites s) (sites t) →
      W (union (sites s) (sites t)) + W (inter (sites s) (sites t)) ≤ W (sites s)+W (sites t))
    (pairs : ∀ x y, W (sites [x,y]) = 0) (s : List X) : W (sites s) = 0 := by
  cases s with
  | nil => exact empty
  | cons a s =>
    induction s with
    | nil =>
      have h : sites [a,a] = sites [a] := by funext x; simp [sites]
      exact h ▸ pairs a a
    | cons b s ih =>
      have step := submod [a,b] (a::s) ⟨a, by simp [sites], by simp [sites]⟩
      have u : union (sites [a,b]) (sites (a::s)) = sites (a::b::s) := by
        funext x
        simp only [union, sites, List.mem_cons, List.not_mem_nil, or_false]
        grind
      have meet : 0 ≤ W (inter (sites [a,b]) (sites (a::s))) := by
        classical
        have e : inter (sites [a,b]) (sites (a::s)) =
            sites ([a,b].filter fun x => decide (x ∈ a::s)) := by
          funext x
          simp [inter, sites] <;> grind
        rw [e]
        exact pos _
      rw [u, ih, pairs] at step
      have := pos (a::b::s)
      grind

/-- Every rational scale beyond this explicit threshold works. -/
theorem higher_degree (c M t : Rat) (k : Nat) (hc : 0 < c) (hk : 2 ≤ k)
    (large : max 1 (M/c) < t) : M*t < c*t^k := by
  rw [Rat.max_def] at large
  have ht : 1 < t ∧ M/c < t := by split at large <;> grind
  have h := Rat.mul_lt_mul_of_pos_right ((Rat.div_lt_iff hc).mp ht.2) (show 0 < t by grind)
  have mono : ∀ n : Nat, 2 ≤ n → t^2 ≤ t^n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn' : n = 1
      · subst n; exact Rat.le_refl
      have ih' := ih (by omega)
      have step := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ t by grind)
        (show 0 ≤ t^n from Rat.le_of_lt (Rat.pow_pos (by grind)))
      rw [Rat.pow_succ t n]
      rw [Rat.mul_one] at step
      exact Rat.le_trans ih' step
  have := Rat.mul_le_mul_of_nonneg_left (mono k hk) (Rat.le_of_lt hc)
  grind

theorem no_linear_bound (c M : Rat) (k : Nat) (hc : 0 < c) (hk : 2 ≤ k) :
    ¬ ∀ t : Rat, 0 < t → c*t^k ≤ M*t := by
  intro bound
  let t := max 1 (M/c) + 1
  have large : max 1 (M/c) < t := by unfold t; grind
  have := higher_degree c M t k hc hk large
  have one : 1 ≤ max 1 (M/c) := by rw [Rat.max_def]; split <;> grind
  have := bound t (by grind)
  grind

namespace Planar

/-- Subsets of the positive coordinate axes, always including the origin.
The convex hull is the triangle on the two extreme intercepts. -/
abbrev Axes := List (Rat × Rat)

def extent (f : Rat × Rat → Rat) (s : Axes) := s.foldr (fun p r => max (f p) r) 0

def area (s : Axes) := extent Prod.fst s * extent Prod.snd s / 2

def join (a b : Axes) := a ++ b
def meet (a b : Axes) := a.filter (· ∈ b)

theorem violates_submodularity :
    let a : Axes := [(0,0),(1,0)]
    let b : Axes := [(0,0),(0,1)]
    (0,0) ∈ meet a b ∧ area (join a b) + area (meet a b) > area a + area b ∧
    area (join a b) + area (meet a b) - area a - area b = 1/2 := by decide +kernel

theorem violates_supermodularity :
    let a : Axes := [(0,0),(1,0),(0,1)]
    let b : Axes := [(0,0),(1,0),(0,2)]
    (0,0) ∈ meet a b ∧ area (join a b) + area (meet a b) < area a + area b ∧
    area (join a b) + area (meet a b) - area a - area b = -1/2 := by decide +kernel

end Planar
end ATG.Geometry.Hadwiger
