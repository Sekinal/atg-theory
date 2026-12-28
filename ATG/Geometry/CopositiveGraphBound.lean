import Std

/-!
Strike 4. Rational distance prices. All quadratic forms use ordered pairs.
See strikes/strike_04_cat0_copositive_graphs.md for the real versions.
-/
namespace ATG.Geometry.CopositiveGraphBound
open Lean.Grind Std

abbrev Matrix (n : Nat) := Fin n → Fin n → Rat

def total : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, x => x 0 + total (fun i => x i.succ)

variable {n : Nat}

def energy (P : Matrix n) (x : Fin n → Rat) :=
  total fun i => x i * total (fun j => P i j * x j)

def PSDMass (P : Matrix n) := ∀ x, 2 * energy P x ≤ (total x)^2

structure CoposMetric (n : Nat) where
  d : Matrix n
  symm : ∀ i j, d i j = d j i
  hollow : ∀ i, d i i = 0
  nonneg : ∀ i j, 0 ≤ d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k
  mass : ∀ x, (∀ i, 0 ≤ x i) → 2 * energy d x ≤ (total x)^2

def Four (P : Matrix n) := ∀ a b c d,
  P a c ^ 2 + P b d ^ 2 - P a b ^ 2 - P c d ^ 2 ≤ 2 * P a d * P b c

structure CAT0CoposMetric (n : Nat) extends CoposMetric n where
  four : Four d

def clique (P : Matrix n) := energy P (fun _ => 1) / 2

private theorem const_sum (c : Rat) : total (n := n) (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Rat.natCast_add]; grind

private theorem scale (x : Fin n → Rat) (c : Rat) :
    total (fun i => c * x i) = c * total x := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih]; grind

private theorem subSum (x y : Fin n → Rat) :
    total (fun i => x i - y i) = total x - total y := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih => rw [total, total, total, ih]; grind

private theorem sum_nn {x : Fin n → Rat} (h : ∀ i, 0 ≤ x i) : 0 ≤ total x := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg (h 0) (ih fun i => h i.succ)

private theorem drop (i : Fin n) (x : Fin n → Rat) :
    total (fun j => if i = j then 0 else x j) = total x - x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [total]; grind
    | succ i => simp [total, ih]; grind

def simplex (n : Nat) (c : Rat) : Matrix n := fun i j => if i = j then 0 else c

private theorem uniform_energy (x : Fin n → Rat) (c : Rat) :
    energy (simplex n c) x = c * ((total x)^2 - total (fun i => x i ^ 2)) := by
  have row (i : Fin n) :
      total (fun j => simplex n c i j * x j) = c * (total x - x i) := by
    rw [← drop i x, ← scale]
    apply congrArg total
    funext j
    by_cases h : i = j <;> simp [simplex, h]
  unfold energy
  simp only [row]
  have aux (i : Fin n) : x i * (c * (total x - x i)) =
      c * (total x * x i - x i ^ 2) := by grind
  simp only [aux]
  rw [scale, subSum, scale]
  grind

private theorem variance (x : Fin n → Rat) :
    (total x)^2 ≤ n * total (fun i => x i ^ 2) := by
  have f (y : Rat) : total (fun j => (y - x j)^2) =
      (n : Rat)*y^2 - 2*y*total x + total (fun j => x j ^ 2) := by
    have e (j : Fin n) : (y - x j)^2 = (y^2 - (2*y) * x j) - (-1)*x j^2 := by grind
    simp only [e]
    rw [subSum, subSum, const_sum, scale, scale]
    grind
  have h : 0 ≤ total (fun i => total (fun j => (x i - x j)^2)) :=
    sum_nn fun _ => sum_nn fun _ => OrderedRing.sq_nonneg
  have e (i : Fin n) : (n : Rat)*x i^2 - 2*x i*total x + total (fun j => x j^2) =
      ((n : Rat)*x i^2 - (2*total x)*x i) - (-total (fun j => x j^2)) := by grind
  simp only [f, e] at h
  rw [subSum, subSum, scale, scale, const_sum] at h
  grind

private theorem simplex_four (c : Rat) : Four (simplex n c) := by
  have h : 0 ≤ c^2 := OrderedRing.sq_nonneg
  intro a b u v
  unfold simplex
  have hc : 0 ≤ c*c := by grind
  by_cases ha : a = v
  · subst v; grind
  by_cases hb : b = u
  · subst u; grind
  simp only [ite_eq_right ha, ite_eq_right hb]
  split <;> split <;> split <;> split <;> grind

theorem clique_upper (P : CoposMetric n) : clique P.d ≤ (n : Rat)^2 / 4 := by
  have h := P.mass (fun _ => 1) (fun _ => by decide)
  rw [const_sum] at h
  unfold clique
  grind

/-- A rational realization in two copies of the coordinate space.
Subtracting the centroid leaves the distances unchanged. -/
def Euclidean (P : Matrix n) := ∃ v : Matrix n, ∀ i j,
  P i j ^ 2 = 2 * total (fun k => (v i k - v j k)^2)

private theorem unit_sum (i : Fin n) (t : Rat) :
    total (fun j => if i = j then t else 0) = t := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [total, const_sum, Ne.symm (Fin.succ_ne_zero _)]; grind
    | succ i => simp [total, ih, Fin.succ_ne_zero]; grind

private theorem simplex_realized (c : Rat) : Euclidean (simplex n c) := by
  refine ⟨fun i j => if i = j then c/2 else 0, ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    have hz (a : Rat) : (a-a)^2 = 0 := by grind
    simp only [simplex, ite_true, hz, const_sum]
    grind
  have e (k : Fin n) :
      ((if i = k then c/2 else 0) - (if j = k then c/2 else 0))^2 =
      (if i = k then (c/2)^2 else 0) - (if j = k then -((c/2)^2) else 0) := by
    grind
  simp only [simplex, ite_eq_right h, e]
  rw [subSum, unit_sum, unit_sum]
  grind

def price (n : Nat) : Rat := n / (2*((n : Rat)-1))

theorem odd_clique_exact (hn : 2 ≤ n) :
    (∃ P : CAT0CoposMetric n, P.d = simplex n (price n) ∧
      Euclidean P.d ∧ PSDMass P.d ∧ clique P.d = (n : Rat)^2 / 4) ∧
    (∀ P : CoposMetric n, clique P.d ≤ (n : Rat)^2 / 4) := by
  have hn' : (2 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  have hd : 0 < 2*((n : Rat)-1) := by grind
  have eq : price n * (2*((n : Rat)-1)) = n := Rat.div_mul_cancel (by grind)
  have hp : 0 ≤ price n := by
    apply Rat.le_of_mul_le_mul_left _ hd
    grind
  have ps : PSDMass (simplex n (price n)) := by
    intro x
    rw [uniform_energy]
    apply Rat.le_of_mul_le_mul_left _ hd
    have h := variance x
    have a := congrArg (fun t => t * ((total x)^2 - total (fun i => x i^2))) eq
    grind
  have opt : clique (simplex n (price n)) = (n : Rat)^2 / 4 := by
    unfold clique
    rw [uniform_energy, const_sum, const_sum]
    have a := congrArg (fun t => t * (n : Rat)) eq
    grind
  refine ⟨⟨⟨⟨simplex n (price n), ?_, ?_, ?_, ?_, fun x _ => ps x⟩,
    simplex_four _⟩, rfl, simplex_realized _, ps, opt⟩, clique_upper⟩
  · intro i j; unfold simplex; grind
  · intro i; simp [simplex]
  · intro i j; unfold simplex; grind
  · intro i j k; unfold simplex; grind

/-- k is the size of one shore. -/
theorem odd_clique_gap (m : Nat) :
    (∀ k : Nat, k ≤ 2*m+1 → k*(2*m+1-k) ≤ m*(m+1)) ∧
    m*(2*m+1-m) = m*(m+1) ∧
    ((2*(m : Rat)+1)^2 / 4 = m*((m : Rat)+1) + 1/4) := by
  refine ⟨?_, by rw [show 2*m+1-m = m+1 by omega], by grind⟩
  intro k hk
  have h : (k : Int) * (2*(m : Int)+1-k) ≤ (m : Int)*(m+1) := by
    by_cases e : k ≤ m
    · have := Int.mul_nonneg (show 0 ≤ (m : Int)-k by omega)
        (show 0 ≤ (m : Int)+1-k by omega)
      grind
    · have := Int.mul_nonneg (show 0 ≤ (k : Int)-m by omega)
        (show 0 ≤ (k : Int)-m-1 by omega)
      grind
  apply Int.ofNat_le.mp
  simpa [Int.natCast_mul, Int.ofNat_sub hk] using h

def pentagon (d : Matrix 5) := d 0 1 + d 1 2 + d 2 3 + d 3 4 + d 4 0

def pentPrice : Matrix 5 := fun i j =>
  if i = j then 0 else if i+1 = j ∨ j+1 = i then 5/6 else 5/12

set_option maxHeartbeats 2000000 in
theorem pent_psd : PSDMass pentPrice := by
  intro x
  have h0 : 0 ≤ (6*x 0 - 4*x 1 + x 2 + x 3 - 4*x 4)^2 := OrderedRing.sq_nonneg
  have h1 : 0 ≤ (2*x 1 - 2*x 2 + x 3 - x 4)^2 := OrderedRing.sq_nonneg
  have h2 : 0 ≤ (x 2 - x 3)^2 := OrderedRing.sq_nonneg
  have h3 : 0 ≤ (x 3 - x 4)^2 := OrderedRing.sq_nonneg
  have eq : 36 * ((total x)^2 - 2*energy pentPrice x) =
      (6*x 0 - 4*x 1 + x 2 + x 3 - 4*x 4)^2 + 5*(2*x 1 - 2*x 2 + x 3 - x 4)^2 +
      15*(x 2 - x 3)^2 + 15*(x 3 - x 4)^2 := by
    simp only [energy, total, pentPrice]
    simp +decide
    grobner
  grind_linarith

def pentMetric : CoposMetric 5 where
  d := pentPrice
  symm := by decide +kernel
  hollow := by decide +kernel
  nonneg := by decide +kernel
  tri := by decide +kernel
  mass := fun x _ => pent_psd x

theorem C5_copos_exceeds_maxcut :
    ∃ P : CoposMetric 5, PSDMass P.d ∧ pentagon P.d = 25/6 ∧
      4 < pentagon P.d ∧ ¬ Four P.d := by
  refine ⟨pentMetric, pent_psd, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : ¬ (pentPrice 0 1 ^ 2 + pentPrice 2 3 ^ 2 -
    pentPrice 0 2 ^ 2 - pentPrice 1 3 ^ 2 ≤ 2 * pentPrice 0 3 * pentPrice 2 1)) (h 0 2 1 3)

def color (i : Fin 5) : Fin 3 := if i = 4 then 2 else ⟨i.val%2, by omega⟩

def triPrice : Matrix 3 := fun i j =>
  if i = j then 0 else if i = 2 ∨ j = 2 then 7/12 else 35/36

def folded : Matrix 5 := fun i j => triPrice (color i) (color j)

set_option maxHeartbeats 2000000 in
theorem folded_psd : PSDMass folded := by
  intro x
  have h : 0 ≤ (x 0 + x 2 - x 1 - x 3)^2 := OrderedRing.sq_nonneg
  have g : 0 ≤ (x 0 + x 1 + x 2 + x 3 - 6*x 4)^2 := OrderedRing.sq_nonneg
  have eq : 36 * ((total x)^2 - 2*energy folded x) =
      35*(x 0 + x 2 - x 1 - x 3)^2 + (x 0 + x 1 + x 2 + x 3 - 6*x 4)^2 := by
    simp only [energy, total, folded, triPrice]
    simp +decide
    grobner
  grind_linarith

def foldedMetric : CAT0CoposMetric 5 where
  d := folded
  symm := by decide +kernel
  hollow := by decide +kernel
  nonneg := by decide +kernel
  tri := by decide +kernel
  mass := fun x _ => folded_psd x
  four := by
    have h : ∀ a b c d, triPrice a c ^ 2 + triPrice b d ^ 2 -
        triPrice a b ^ 2 - triPrice c d ^ 2 ≤ 2 * triPrice a d * triPrice b c := by
      decide +kernel
    exact fun a b c d => h (color a) (color b) (color c) (color d)

theorem C5_cat0_exceeds_maxcut :
    ∃ P : CAT0CoposMetric 5, PSDMass P.d ∧ pentagon P.d = 49/12 ∧ 4 < pentagon P.d :=
  ⟨foldedMetric, folded_psd, by decide +kernel, by decide +kernel⟩

private theorem expand5 (x : Fin 5 → Rat) :
    total x = x 0 + x 1 + x 2 + x 3 + x 4 := by
  simp only [total]
  grind


private theorem expand7 (x : Fin 7 → Rat) :
    total x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 := by
  simp only [total]
  grind


private theorem expand8 (x : Fin 8 → Rat) :
    total x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 := by
  simp only [total]
  grind

set_option maxHeartbeats 3000000 in
theorem C5_copos_upper (P : CoposMetric 5) : pentagon P.d ≤ 25/6 := by
  unfold pentagon
  rw [P.symm 4 0]
  have h : P.d 0 1 + P.d 0 2 + P.d 0 3 + P.d 0 4 + P.d 1 2 + P.d 1 3 + P.d 1 4 +
      P.d 2 3 + P.d 2 4 + P.d 3 4 ≤ 25/4 := by
    have t := P.mass (fun _ => 1) (by decide +kernel)
    simp only [energy, expand5, P.hollow] at t
    rw [P.symm 1 0, P.symm 2 0, P.symm 3 0, P.symm 4 0, P.symm 2 1,
        P.symm 3 1, P.symm 4 1, P.symm 3 2, P.symm 4 2, P.symm 4 3] at t
    grind
  have chords : P.d 0 1 + P.d 1 2 + P.d 2 3 + P.d 3 4 + P.d 0 4 ≤
      P.d 0 3 + P.d 1 3 + P.d 1 4 + P.d 2 4 + P.d 0 2 + P.d 0 3 + P.d 1 3 +
      P.d 1 4 + P.d 2 4 + P.d 0 2 := by
    have t0 := P.tri 0 3 1
    rw [P.symm 3 1] at t0
    have t1 := P.tri 1 4 2
    rw [P.symm 4 2] at t1
    have t2 := P.tri 2 0 3
    rw [P.symm 2 0] at t2
    have t3 := P.tri 3 1 4
    rw [P.symm 3 1] at t3
    have t4 := P.tri 0 2 4
    grind_linarith
  grind_linarith

def moser (d : Matrix 7) :=
  d 0 1 + d 0 2 + d 1 2 + d 1 3 + d 2 3 + d 0 4 + d 0 5 + d 4 5 +
      d 4 6 + d 5 6 + d 3 6

set_option maxHeartbeats 3000000 in
theorem moser_copos_sharp (P : CoposMetric 7) : moser P.d ≤ 8 := by
  unfold moser
  have h : P.d 0 1 + P.d 0 2 + P.d 0 3 + P.d 1 2 + P.d 1 3 + P.d 2 3 ≤ 16/4 := by
    have t := P.mass (fun i => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 then 1 else 0) (by decide +kernel)
    simp only [energy, expand7, P.hollow] at t
    simp +decide only [Rat.zero_mul, Rat.add_zero, Rat.zero_add] at t
    rw [P.symm 1 0, P.symm 2 0, P.symm 3 0, P.symm 2 1, P.symm 3 1,
        P.symm 3 2] at t
    grind
  have g : P.d 0 4 + P.d 0 5 + P.d 0 6 + P.d 4 5 + P.d 4 6 + P.d 5 6 ≤ 16/4 := by
    have t := P.mass (fun i => if i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) (by decide +kernel)
    simp only [energy, expand7, P.hollow] at t
    simp +decide only [Rat.zero_mul, Rat.add_zero, Rat.zero_add] at t
    rw [P.symm 4 0, P.symm 5 0, P.symm 6 0, P.symm 5 4, P.symm 6 4,
        P.symm 6 5] at t
    grind
  have bridge : P.d 3 6 ≤
      P.d 0 3 + P.d 0 6 := by
    have t0 := P.tri 3 0 6
    rw [P.symm 3 0] at t0
    grind_linarith
  grind_linarith

theorem moser_cat0_sharp (P : CAT0CoposMetric 7) : moser P.d ≤ 8 :=
  moser_copos_sharp P.toCoposMetric

def wagner (d : Matrix 8) :=
  d 0 1 + d 1 2 + d 2 3 + d 3 4 + d 4 5 + d 5 6 + d 6 7 + d 0 7 +
      d 0 4 + d 1 5 + d 2 6 + d 3 7

set_option maxHeartbeats 3000000 in
theorem wagner_copos_sharp (P : CoposMetric 8) : wagner P.d ≤ 10 := by
  unfold wagner
  have h : P.d 0 1 + P.d 0 2 + P.d 0 3 + P.d 0 4 + P.d 0 5 + P.d 0 6 + P.d 0 7 +
      P.d 1 2 + P.d 1 3 + P.d 1 4 + P.d 1 5 + P.d 1 6 + P.d 1 7 +
      P.d 2 3 + P.d 2 4 + P.d 2 5 + P.d 2 6 + P.d 2 7 + P.d 3 4 +
      P.d 3 5 + P.d 3 6 + P.d 3 7 + P.d 4 5 + P.d 4 6 + P.d 4 7 +
      P.d 5 6 + P.d 5 7 + P.d 6 7 ≤ 64/4 := by
    have t := P.mass (fun _ => 1) (by decide +kernel)
    simp only [energy, expand8, P.hollow] at t
    rw [P.symm 1 0, P.symm 2 0, P.symm 3 0, P.symm 4 0, P.symm 5 0,
        P.symm 6 0, P.symm 7 0, P.symm 2 1, P.symm 3 1, P.symm 4 1,
        P.symm 5 1, P.symm 6 1, P.symm 7 1, P.symm 3 2, P.symm 4 2,
        P.symm 5 2, P.symm 6 2, P.symm 7 2, P.symm 4 3, P.symm 5 3,
        P.symm 6 3, P.symm 7 3, P.symm 5 4, P.symm 6 4, P.symm 7 4,
        P.symm 6 5, P.symm 7 5, P.symm 7 6] at t
    grind
  have a0 : P.d 0 1 + P.d 1 2 + P.d 2 3 + P.d 3 4 + P.d 4 5 + P.d 5 6 + P.d 6 7 +
      P.d 0 7 ≤
      P.d 0 6 + P.d 1 6 + P.d 1 7 + P.d 2 7 + P.d 0 2 + P.d 0 3 + P.d 1 3 +
      P.d 1 4 + P.d 2 4 + P.d 2 5 + P.d 3 5 + P.d 3 6 + P.d 4 6 +
      P.d 4 7 + P.d 5 7 + P.d 0 5 := by
    have t0 := P.tri 0 6 1
    rw [P.symm 6 1] at t0
    have t1 := P.tri 1 7 2
    rw [P.symm 7 2] at t1
    have t2 := P.tri 2 0 3
    rw [P.symm 2 0] at t2
    have t3 := P.tri 3 1 4
    rw [P.symm 3 1] at t3
    have t4 := P.tri 4 2 5
    rw [P.symm 4 2] at t4
    have t5 := P.tri 5 3 6
    rw [P.symm 5 3] at t5
    have t6 := P.tri 6 4 7
    rw [P.symm 6 4] at t6
    have t7 := P.tri 0 5 7
    grind_linarith
  have a1 : P.d 0 4 + P.d 1 5 + P.d 2 6 + P.d 3 7 + P.d 0 4 + P.d 1 5 + P.d 2 6 +
      P.d 3 7 ≤
      P.d 0 2 + P.d 2 4 + P.d 1 3 + P.d 3 5 + P.d 2 4 + P.d 4 6 + P.d 3 5 +
      P.d 5 7 + P.d 4 6 + P.d 0 6 + P.d 5 7 + P.d 1 7 + P.d 0 6 +
      P.d 0 2 + P.d 1 7 + P.d 1 3 := by
    have t0 := P.tri 0 2 4
    have t1 := P.tri 1 3 5
    have t2 := P.tri 2 4 6
    have t3 := P.tri 3 5 7
    have t4 := P.tri 0 6 4
    rw [P.symm 6 4] at t4
    have t5 := P.tri 1 7 5
    rw [P.symm 7 5] at t5
    have t6 := P.tri 2 0 6
    rw [P.symm 2 0] at t6
    have t7 := P.tri 3 1 7
    rw [P.symm 3 1] at t7
    grind_linarith
  have a2 : P.d 0 4 + P.d 1 5 + P.d 2 6 + P.d 3 7 + P.d 0 4 + P.d 1 5 + P.d 2 6 +
      P.d 3 7 ≤
      P.d 0 1 + P.d 1 4 + P.d 1 2 + P.d 2 5 + P.d 2 3 + P.d 3 6 + P.d 3 4 +
      P.d 4 7 + P.d 4 5 + P.d 0 5 + P.d 5 6 + P.d 1 6 + P.d 6 7 +
      P.d 2 7 + P.d 0 7 + P.d 0 3 := by
    have t0 := P.tri 0 1 4
    have t1 := P.tri 1 2 5
    have t2 := P.tri 2 3 6
    have t3 := P.tri 3 4 7
    have t4 := P.tri 0 5 4
    rw [P.symm 5 4] at t4
    have t5 := P.tri 1 6 5
    rw [P.symm 6 5] at t5
    have t6 := P.tri 2 7 6
    rw [P.symm 7 6] at t6
    have t7 := P.tri 3 0 7
    rw [P.symm 3 0] at t7
    grind_linarith
  grind_linarith

theorem wagner_cat0_sharp (P : CAT0CoposMetric 8) : wagner P.d ≤ 10 :=
  wagner_copos_sharp P.toCoposMetric

/- Cuts attain the two sharp bounds. -/
def cut (z : Fin n → Fin 2) : Matrix n := fun i j => simplex 2 1 (z i) (z j)

def sign (i : Fin 2) : Rat := if i = 0 then 1 else -1

theorem cut_psd (z : Fin n → Fin 2) : PSDMass (cut z) := by
  intro x
  let y := fun i => sign (z i) * x i
  have iden : ∀ a b : Fin 2, 2 * simplex 2 1 a b = 1 - sign a * sign b := by
    decide +kernel
  have row (i : Fin n) :
      2 * total (fun j => cut z i j * x j) = total x - sign (z i) * total y := by
    rw [← scale, ← scale, ← subSum]
    apply congrArg total
    funext j
    have e := congrArg (fun u => u * x j) (iden (z i) (z j))
    unfold cut y
    grind
  have form : 2 * energy (cut z) x = (total x)^2 - (total y)^2 := by
    have eq (i : Fin n) : 2 * (x i * total (fun j => cut z i j * x j)) =
        total x * x i - total y * y i := by
      have e := congrArg (fun u => u * x i) (row i)
      unfold y at *
      grind
    unfold energy
    rw [← scale]
    simp only [eq]
    rw [subSum, scale, scale]
    grind
  have h : 0 ≤ (total y)^2 := OrderedRing.sq_nonneg
  grind

def cutMetric (z : Fin n → Fin 2) : CAT0CoposMetric n where
  d := cut z
  symm := fun i j => (by decide +kernel :
    ∀ a b, simplex 2 1 a b = simplex 2 1 b a) (z i) (z j)
  hollow := fun i => (by decide +kernel : ∀ a, simplex 2 1 a a = 0) (z i)
  nonneg := fun i j => (by decide +kernel : ∀ a b, 0 ≤ simplex 2 1 a b) (z i) (z j)
  tri := fun i j k => (by decide +kernel :
    ∀ a b c, simplex 2 1 a c ≤ simplex 2 1 a b + simplex 2 1 b c) (z i) (z j) (z k)
  mass := fun x _ => cut_psd z x
  four := fun a b c d => simplex_four 1 (z a) (z b) (z c) (z d)

theorem sharp_cuts :
    (∃ z : Fin 8 → Fin 2, wagner (cutMetric z).d = 10) ∧
    (∃ z : Fin 7 → Fin 2, moser (cutMetric z).d = 8) ∧
    (∃ z : Fin 5 → Fin 2, pentagon (cutMetric z).d = 4) ∧
    (∀ z : Fin 5 → Fin 2, pentagon (cutMetric z).d ≤ 4) := by
  refine ⟨⟨fun i => if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 then 1 else 0, by decide +kernel⟩,
    ⟨fun i => if i = 0 ∨ i = 3 ∨ i = 4 then 1 else 0, by decide +kernel⟩,
    ⟨fun i => if i = 0 ∨ i = 2 then 1 else 0, by decide +kernel⟩, ?_⟩
  have h : ∀ a b c d e, simplex 2 1 a b + simplex 2 1 b c + simplex 2 1 c d +
      simplex 2 1 d e + simplex 2 1 e a ≤ 4 := by decide +kernel
  exact fun z => h (z 0) (z 1) (z 2) (z 3) (z 4)

end ATG.Geometry.CopositiveGraphBound
