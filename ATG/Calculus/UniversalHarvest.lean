import Init

namespace ATG.Calculus.UniversalHarvest

section ParallelLines

def sq (x : Int) : Int := x * x

theorem sq_pair (u h : Int) : sq (u - h) + sq (u + h) = 2 * sq u + 2 * sq h := by
  unfold sq
  grind

-- D already records squared distances.
def defect (D : Int → Int) (c u : Int) : Int := D u - sq (u + c)

theorem defect_mid (D : Int → Int) (c : Int)
    (bound : ∀ u h, D (u - h) + D (u + h) ≤ 2 * D u + 2 * sq h) (u h : Int) :
    defect D c (u - h) + defect D c (u + h) ≤ 2 * defect D c u := by
  unfold defect
  rw [show u - h + c = u + c - h by omega, show u + h + c = u + c + h by omega]
  have := bound u h
  have := sq_pair (u + c) h
  omega

private theorem attained_min (f : Int → Nat) : ∃ v, ∀ u, f v ≤ f u := by
  suffices ∀ n : Nat, (∃ v, f v = n) → ∃ v, ∀ u, f v ≤ f u from this (f 0) ⟨0, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨v, hv⟩
    by_cases lower : ∃ w, f w < n
    · obtain ⟨w, hw⟩ := lower
      exact ih (f w) hw ⟨w, rfl⟩
    · refine ⟨v, ?_⟩
      intro u
      rw [hv]
      exact Nat.le_of_not_lt (fun h => lower ⟨u, h⟩)

theorem defect_const (D : Int → Int) (c : Int)
    (bound : ∀ u h, D (u - h) + D (u + h) ≤ 2 * D u + 2 * sq h)
    (nonneg : ∀ u, 0 ≤ defect D c u) : ∀ u v, defect D c u = defect D c v := by
  obtain ⟨v, hv⟩ := attained_min (fun u => (defect D c u).toNat)
  have least (u : Int) : defect D c v ≤ defect D c u := by
    have := hv u
    have := nonneg u
    omega
  -- Reflect u across v. Both endpoints must attain the minimum.
  have eq_min (u : Int) : defect D c u = defect D c v := by
    have mid := defect_mid D c bound v (v - u)
    rw [show v - (v - u) = u by omega] at mid
    have := least u
    have := least (v + (v - u))
    omega
  exact fun u w => (eq_min u).trans (eq_min w).symm

end ParallelLines

section ThreeFlat

def twoT (L da db : Int) : Int := L + da - db

def twoH (L da db : Int) : Int := da + db - L

theorem tree_route_max_iff (L daz dbz daw dbw dzw : Int) :
    2 * dzw ≤ twoH L daz dbz + twoH L daw dbw +
      max (twoT L daz dbz - twoT L daw dbw) (twoT L daw dbw - twoT L daz dbz) ↔
    L + dzw ≤ max (daz + dbw) (daw + dbz) := by
  rcases Int.le_total (twoT L daz dbz) (twoT L daw dbw) with h | h <;>
    unfold twoT twoH at * <;> omega

theorem tree_route (L daz dbz daw dbw dzw : Int)
    (route : 2 * dzw ≤ twoH L daz dbz + twoH L daw dbw +
      (twoT L daz dbz - twoT L daw dbw).natAbs) :
    L + dzw ≤ max (daz + dbw) (daw + dbz) := by
  apply (tree_route_max_iff L daz dbz daw dbw dzw).mp
  omega

-- A.3, with positive denominators cleared in the Taylor polynomial,
-- the squared cosine bound, the squared radical bound and the angle sum.
theorem profile_certificate :
    (529 : Int) * (6 * 250^3) ≤ 2000 * (6 * 67 * 250^2 - 67^3) ∧
    (43 : Int) * (2000^2 - 529^2) ≤ 40 * 2000^2 ∧
    (40 : Int) * 3 * 200^2 ≤ 51^2 * 43^2 ∧
    (6 : Int) * (67 * 200 + 51 * 250) * 100000 < 314159 * 250 * 200 := by
  decide

end ThreeFlat

section FormulaHitting

def pairs : Nat → Nat
  | 0 => 0
  | m + 1 => pairs m + m

theorem pairs_mono {m n : Nat} (h : m ≤ n) : pairs m ≤ pairs n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih => exact Nat.le_trans ih (Nat.le_add_right (pairs n) n)

theorem two_pairs_add (m : Nat) : 2 * pairs m + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pairs, Nat.succ_mul, Nat.mul_succ]
    omega

theorem choose_twice_add (s : Nat) : pairs (2 * s) + s = 2 * s * s := by
  have h := two_pairs_add (2 * s)
  rw [Nat.mul_left_comm (2 * s) 2 s] at h
  omega

theorem multiplicity_dimension_bound (n s m : Nat) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hm : m ≤ 2 * s) : (n - 1) * pairs m + m ≤ 2 * n * s * s := by
  by_cases one : n = 1
  · subst n
    simpa using Nat.le_trans hm (Nat.le_mul_of_pos_right (2 * s) hs)
  have hn₂ : 2 ≤ n := by omega
  calc
    (n - 1) * pairs m + m ≤ n * pairs (2 * s) + n * s :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le n 1) (pairs_mono hm))
        (Nat.le_trans hm (Nat.mul_le_mul_right s hn₂))
    _ = n * (2 * s * s) := by rw [← Nat.mul_add, choose_twice_add]
    _ = 2 * n * s * s := by grind

-- The state is the unconsumed suffix. A failed transition ends the run.
def step (a : Nat) : List Nat → Option (List Nat)
  | [] => none
  | b :: bs => if a = b then some bs else none

def run (target input : List Nat) : Option (List Nat) :=
  input.foldlM (fun suffix a => step a suffix) target

theorem run_some_iff (target input rest : List Nat) :
    run target input = some rest ↔ target = input ++ rest := by
  induction input generalizing target with
  | nil => simp [run]
  | cons a input ih =>
    cases target with
    | nil => simp [run, step]
    | cons b target =>
      by_cases h : a = b
      · subst b
        simpa [run, step] using ih target
      · simp [run, step, h, Ne.symm h]

theorem run_nil_iff (target input : List Nat) :
    run target input = some [] ↔ target = input := by
  simpa using run_some_iff target input []

def evalWords (f : List (List Nat × Int)) (value : List Nat → Int) : Int :=
  (f.map (fun term => term.2 * value term.1)).sum

-- Repeated words contribute with their signs, including cancellations.
def coeff (target : List Nat) (f : List (List Nat × Int)) : Int :=
  ((f.filter (fun term => term.1 == target)).map Prod.snd).sum

theorem probe_coeff (target : List Nat) (f : List (List Nat × Int)) :
    evalWords f (fun w => if run target w = some [] then 1 else 0) = coeff target f := by
  induction f with
  | nil => rfl
  | cons term f ih =>
    unfold evalWords coeff at *
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : target = term.1
    · simp [run_nil_iff, h]
    · simp [run_nil_iff, h, Ne.symm h]

theorem probe_singleton (target : List Nat) (a : Int) :
    evalWords [(target, a)] (fun w => if run target w = some [] then 1 else 0) = a := by
  rw [probe_coeff]
  simp [coeff]

end FormulaHitting

section CrossChecks

theorem label_square (g h u v : Int) (hphase : u - v + 2 * (g - h) = 0) :
    g * g + h * u - h * h - h * v = (g - h) * (g - h) := by
  rw [show u = v - 2 * (g - h) by omega]
  grind

theorem cube_growth (m : Nat) : 27 * m * m * (m + 1) ≤ (3 * m + 1) ^ 3 := by
  have expansion : (3 * m + 1) ^ 3 = 27 * m * m * (m + 1) + (9 * m + 1) := by
    grind
  rw [expansion]
  exact Nat.le_add_right _ _

theorem empty_word : run [] [] = some [] := rfl

-- For constant D only the midpoint bound is global, since the defect is k - u².
theorem constant_distance_mid (k u h : Int) :
    defect (fun _ => k) 0 (u - h) + defect (fun _ => k) 0 (u + h) ≤
      2 * defect (fun _ => k) 0 u := by
  apply defect_mid
  intro x t
  have ht : 0 ≤ sq t := by
    unfold sq
    rw [← Int.natAbs_mul_self]
    exact Int.natCast_nonneg _
  omega

theorem equal_phases (k : Int) (hk : 0 ≤ k) :
    ∀ u v, defect (fun x => sq x + k) 0 u = defect (fun x => sq x + k) 0 v := by
  apply defect_const
  · intro u h
    have := sq_pair u h
    omega
  · intro u
    simp [defect]
    omega

theorem zero_loads : pairs 0 = 0 := rfl

theorem cube_growth_zero : 27 * 0 * 0 * (0 + 1) ≤ (3 * 0 + 1) ^ 3 :=
  cube_growth 0

theorem zero_wire (daz dbz daw dbw dzw : Int)
    (route : 2 * dzw ≤ twoH 0 daz dbz + twoH 0 daw dbw +
      (twoT 0 daz dbz - twoT 0 daw dbw).natAbs) :
    dzw ≤ max (daz + dbw) (daw + dbz) := by
  simpa using tree_route 0 daz dbz daw dbw dzw route

end CrossChecks

end ATG.Calculus.UniversalHarvest
