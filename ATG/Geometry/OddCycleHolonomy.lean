import ATG.Geometry.CopositiveGraphBound

/-! Volume X, Chapter XL. Ordered sums and rational distances as in Strike 4. -/
namespace ATG.Geometry.OddCycleHolonomy
open ATG.Geometry.CopositiveGraphBound Lean.Grind Std

variable {n m : Nat}

private theorem constT (c : Rat) : total (n := n) (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Rat.natCast_add]; grind

private theorem scale (c : Rat) (x : Fin n → Rat) :
    total (fun i => c * x i) = c * total x := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih]; grind

private theorem addT (x y : Fin n → Rat) :
    total (fun i => x i + y i) = total x + total y := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih => rw [total, total, total, ih]; grind

private theorem subT (x y : Fin n → Rat) :
    total (fun i => x i - y i) = total x - total y := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih => rw [total, total, total, ih]; grind

private theorem posT {x : Fin n → Rat} (h : ∀ i, 0 ≤ x i) : 0 ≤ total x := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg (h 0) (ih fun i => h i.succ)

private theorem monoT {x y : Fin n → Rat} (h : ∀ i, x i ≤ y i) : total x ≤ total y := by
  have p := posT (x := fun i => y i - x i) (fun i => by have := h i; grind)
  rw [subT] at p
  grind

private theorem swap (f : Fin n → Fin m → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp [total, constT]
  | succ n ih =>
    rw [total, ih]
    conv => rhs; arg 1; ext; rw [total]
    rw [addT]

private def pre (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | a+1 => pre f a + f a

private theorem preShift (f : Nat → Rat) (a : Nat) :
    pre f (a+1) = f 0 + pre (fun j => f (j+1)) a := by
  induction a with
  | zero => simp [pre]; grind
  | succ a ih => rw [pre, ih, pre]; grind

private theorem toPre (f : Nat → Rat) (a : Nat) :
    total (n := a) (fun i => f i.val) = pre f a := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih => rw [total, preShift, ← ih]; rfl

private def idx (n i : Nat) : Fin (n+1) := ⟨i%(n+1), Nat.mod_lt _ (by omega)⟩

private theorem idx_add (i j : Nat) :
    idx n (i+j) = idx n i + idx n j := by
  apply Fin.ext
  simp only [idx, Fin.val_add, ← Nat.add_mod]

private theorem idval (i : Fin (n+1)) : idx n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem rot (f : Fin (n+1) → Rat) (a : Fin (n+1)) :
    total (fun i => f (a+i)) = total f := by
  suffices h : ∀ k, pre (fun j => f (idx n (k+j))) (n+1) =
      pre (fun j => f (idx n j)) (n+1) by
    simpa only [← toPre, idx_add, idval] using h a.val
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, preShift (fun j => f (idx n (k+j))) n, pre]
    have e : (fun j => f (idx n (k+1+j))) = (fun j => f (idx n (k+(j+1)))) := by
      funext j; rw [show k+1+j=k+(j+1) by omega]
    have z : idx n (k+1+n) = idx n k := by
      apply Fin.ext
      simp [idx, show k+1+n=k+(n+1) by omega]
    rw [z, e, Nat.add_zero, Rat.add_comm]

def cycle (d : Matrix (n+1)) := total fun i => d i (i + idx n 1)

private def chord (d : Matrix (n+1)) (r : Nat) :=
  total fun i => d i (i + idx n r)

private theorem pairBound (P : CoposMetric (n+1)) (r : Nat) :
    cycle P.d ≤ chord P.d r + chord P.d (r+1) := by
  unfold cycle chord
  rw [← rot (fun i => P.d i (i + idx n 1)) (idx n r), ← addT]
  apply monoT
  intro i
  rw [idx_add, Fin.add_comm (idx n r) i, ← Fin.add_assoc, P.symm i (i + idx n r)]
  exact P.tri _ _ _

private theorem chordSum (P : CoposMetric (n+1)) :
    pre (chord P.d) (n+1) = energy P.d (fun _ => 1) := by
  rw [← toPre]
  unfold chord energy
  simp only [idval, Rat.mul_one, Rat.one_mul]
  rw [swap (fun (i j : Fin (n+1)) => P.d j (j+i))]
  exact congrArg total (funext fun j => rot (P.d j) j)

private theorem dual (P : CoposMetric (2*m+1)) (_hm : 1 ≤ m) :
    ((m : Rat)+1) * cycle P.d ≤ energy P.d (fun _ => 1) := by
  let f := chord P.d
  have base : f 0 = 0 := by
    have z : idx (2*m) 0 = 0 := by apply Fin.ext; simp [idx]
    simp [f, chord, z, P.hollow, constT]
  have last : f (2*m) = cycle P.d := by
    unfold cycle
    rw [← rot (fun i => P.d i (i + idx (2*m) 1)) (idx (2*m) (2*m))]
    have z : idx (2*m) (2*m) + idx (2*m) 1 = 0 := by
      rw [← idx_add]; apply Fin.ext; simp [idx]
    apply congrArg total
    funext i
    rw [Fin.add_comm (idx (2*m) (2*m)), Fin.add_assoc, z, Fin.add_zero]
    exact P.symm _ _
  have h (j : Nat) : (j : Rat) * cycle P.d ≤ pre f (2*j) := by
    induction j with
    | zero => simp [pre]
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+1+1 by omega, pre, Rat.natCast_add]
      by_cases u : j = 0
      · subst j
        have q : f 1 = cycle P.d := rfl
        simp [pre, base, q]; grind
      · rw [pre]
        have a : cycle P.d ≤ f (2*j) + f (2*j+1) := pairBound P _
        have b : (j : Rat)*cycle P.d + cycle P.d ≤ pre f (2*j)+ (f (2*j)+f (2*j+1)) := by grind
        grind
  rw [← chordSum, pre]
  have := h m
  change _ ≤ pre f (2*m) + f (2*m)
  rw [last]
  grind

private def sign (i : Fin n) : Rat := if i.val % 2 = 0 then 1 else -1

private theorem signSum (m : Nat) : total (sign (n := 2*m+1)) = 1 := by
  let f := fun i : Nat => if i%2 = 0 then (1:Rat) else -1
  change total (n := 2*m+1) (fun i => f i.val) = 1
  rw [toPre]
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, pre, pre, ih]
    have a : f (2*m+1) = -1 := by unfold f; split <;> grind
    have b : f (2*m+1+1) = 1 := by unfold f; split <;> grind
    grind

def splitD (s : Fin n → Rat) : Matrix n := fun i j => (1-s i*s j)/2

private theorem cutScore (m : Nat) :
    cycle (splitD (sign (n := 2*m+1))) = 2*(m : Rat) := by
  let f := fun i => splitD sign (idx (2*m) i) (idx (2*m) (i+1))
  have h : ∀ j, j ≤ 2*m → pre f j = j := by
    intro j
    induction j with
    | zero => simp [pre]
    | succ j ih =>
      intro hj
      have e : f j = 1 := by
        simp only [f, splitD, sign, idx, Nat.mod_eq_of_lt (show j < 2*m+1 by omega),
          Nat.mod_eq_of_lt (show j+1 < 2*m+1 by omega)]
        split <;> split <;> first | omega | decide +kernel
      rw [pre, ih (by omega), e, Rat.natCast_add]; grind
  have z : f (2*m) = 0 := by
    simp only [f, splitD, sign, idx, Nat.mod_eq_of_lt (show 2*m < 2*m+1 by omega),
      Nat.mod_self, show 2*m%2=0 by omega]
    decide +kernel
  have t := toPre f (2*m+1)
  rw [pre, h _ (by omega), z, Rat.natCast_mul] at t
  simp only [f, idx_add, idval] at t
  unfold cycle
  grind

private theorem cutEnergy (s x : Fin n → Rat) :
    2 * energy (splitD s) x = (total x)^2 - (total (fun i => s i*x i))^2 := by
  let v := fun i => s i * x i
  have e (i j : Fin n) : splitD s i j*x j = (1/2)*x j - (s i/2)*v j := by
    unfold splitD v; grind
  have a (i : Fin n) : x i * (1/2 * total x - s i/2 * total v) =
      (total x/2)*x i - (total v/2)*v i := by unfold v; grind
  simp only [energy, e, subT, scale, a]
  unfold v
  grind

private def spin (t i : Fin (n+1)) := sign (i+t)
private def mix (n : Nat) (w : Rat) : Matrix (n+1) :=
  fun i j => w * total fun t => splitD (spin t) i j

private theorem mixEnergy (w : Rat) (x : Fin (n+1) → Rat) :
    2 * energy (mix n w) x =
      w * total (fun t => (total x)^2 - (total (fun i => spin t i*x i))^2) := by
  let D := fun t : Fin (n+1) => splitD (spin t)
  have e (i j : Fin (n+1)) : mix n w i j * x j =
      w * total (fun t => D t i j * x j) := by
    unfold mix D
    rw [Rat.mul_assoc, Rat.mul_comm _ (x j), ← scale]
    simp only [Rat.mul_comm (x j)]
  have r (i : Fin (n+1)) : x i * total (fun j => mix n w i j*x j) =
      w * total (fun t => x i * total (fun j => D t i j*x j)) := by
    simp only [e, scale]
    rw [swap (fun j t => D t i j*x j)]
    grind
  unfold energy
  simp only [r]
  rw [scale, swap (fun i t => x i * total (fun j => D t i j*x j))]
  simp only [← cutEnergy, energy, scale, D]
  grind

private theorem variance (v : Fin n → Rat) :
    (total v)^2 ≤ n * total (fun i => v i ^ 2) := by
  have h := posT (x := fun i => ((n : Rat)*v i - total v)^2)
    (fun _ => OrderedRing.sq_nonneg)
  have e (i : Fin n) : ((n : Rat)*v i - total v)^2 =
      ((n : Rat)^2*v i^2 - (2*n*total v)*v i) + (total v)^2 := by grind
  simp only [e, addT, subT, scale, constT] at h
  cases n with
  | zero => simp [total]; grind
  | succ n =>
    have p : 0 < ((n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    apply Rat.le_of_mul_le_mul_left _ p
    grind

private theorem mixMass (w : Rat) (hw : 0 ≤ w)
    (eq : w * (((2*m+1 : Nat) : Rat)^2-1) = (2*m+1 : Nat)) :
    PSDMass (mix (2*m) w) := by
  intro x
  let v := fun t : Fin (2*m+1) => total (fun i => spin t i * x i)
  have s : total v = total x := by
    unfold v
    rw [swap (fun t i => spin t i * x i)]
    apply congrArg total
    funext i
    simp only [spin, Rat.mul_comm _ (x i), scale, rot sign, signSum, Rat.mul_one]
  have b := variance v
  rw [s] at b
  rw [mixEnergy, subT, constT]
  have p : 0 < ((2*m+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_left _ p
  have a := Rat.mul_le_mul_of_nonneg_left b hw
  have u := congrArg (fun z => z*(total x)^2) eq
  unfold v at a
  grind

private theorem mixScore (w : Rat) :
    cycle (mix (2*m) w) = w * ((2*m+1 : Nat) * (2*(m : Rat))) := by
  have r (t : Fin (2*m+1)) :
      cycle (splitD (spin t)) = 2*(m : Rat) := by
    rw [← cutScore, cycle, cycle, ← rot (fun i => splitD sign i (i + idx (2*m) 1)) t]
    apply congrArg total
    funext i
    unfold splitD spin
    rw [Fin.add_comm i t, Fin.add_comm (i+_) t, Fin.add_assoc]
  unfold cycle at *
  unfold mix
  rw [scale, swap (fun i t => splitD (spin t) i (i + idx (2*m) 1))]
  simp only [r, constT]

private theorem spinCases (i : Fin (n+1)) (t : Fin (n+1)) :
    spin t i = 1 ∨ spin t i = -1 := by unfold spin sign; split <;> simp

private theorem mixMetric (w : Rat) (hw : 0 ≤ w) (h : PSDMass (mix n w)) :
    ∃ P : CoposMetric (n+1), P.d = mix n w := by
  refine ⟨⟨mix n w, ?_, ?_, ?_, ?_, fun x _ => h x⟩, rfl⟩
  · intro i j
    unfold mix
    congr 1
    apply congrArg total
    funext t
    unfold splitD; grind
  · intro i
    have z (t : Fin (n+1)) : splitD (spin t) i i = 0 := by
      unfold splitD; have := spinCases i t; grind
    simp [mix, z, constT]
  · intro i j
    apply Rat.mul_nonneg hw
    apply posT
    intro t
    unfold splitD
    rcases spinCases i t with e|e <;> rcases spinCases j t with f|f <;>
      rw [e, f] <;> decide +kernel
  · intro i j k
    unfold mix
    rw [← Rat.mul_add, ← addT]
    apply Rat.mul_le_mul_of_nonneg_left _ hw
    apply monoT
    intro t
    unfold splitD
    rcases spinCases i t with e|e <;> rcases spinCases j t with f|f <;>
      rcases spinCases k t with g|g <;> rw [e, f, g] <;> decide +kernel

def cop (m : Nat) : Rat := (2*(m : Rat)+1)^2 / (2*((m : Rat)+1))

private theorem cancelR {a b c : Rat} (p : 0 < c) (h : a*c=b*c) : a=b := by
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ p <;> grind

theorem odd_cycle_copos_exact (m : Nat) (hm : 1 ≤ m) :
    (∃ P : CoposMetric (2*m+1), PSDMass P.d ∧ cycle P.d = cop m) ∧
    (∀ P : CoposMetric (2*m+1), cycle P.d ≤ cop m) ∧
    cop m = 2*(m : Rat) + 1/(2*((m : Rat)+1)) := by
  have a : (1 : Rat) ≤ m := Rat.natCast_le_natCast.mpr hm
  have p : 0 < 2*((m : Rat)+1) := by grind
  have q : cop m * (2*((m : Rat)+1)) = (2*(m : Rat)+1)^2 := Rat.div_mul_cancel (by grind)
  have e : ((2*m+1 : Nat) : Rat) = 2*(m : Rat)+1 := by
    rw [Rat.natCast_add, Rat.natCast_mul]; grind
  refine ⟨?_, ?_, ?_⟩
  · let w : Rat := (2*(m : Rat)+1) / (4*(m : Rat)*((m : Rat)+1))
    have b : 0 < 4*(m : Rat)*((m : Rat)+1) := Rat.mul_pos (by grind) (by grind)
    have u : w * (4*(m : Rat)*((m : Rat)+1)) = 2*(m : Rat)+1 := Rat.div_mul_cancel (by grind)
    have hw : 0 ≤ w := by apply Rat.le_of_mul_le_mul_left _ b; grind
    have ps := mixMass (m := m) w hw (by rw [e]; grind)
    obtain ⟨P,h⟩ := mixMetric w hw ps
    refine ⟨P, h ▸ ps, ?_⟩
    rw [h, mixScore, e]
    apply cancelR p
    have := congrArg (fun t => t*(2*(m : Rat)+1)) u
    grind
  · intro P
    have t := dual P hm
    have u := P.mass (fun _ => 1) (fun _ => by decide)
    rw [constT, e] at u
    apply Rat.le_of_mul_le_mul_left _ p
    rw [Rat.mul_comm _ (cop m), q, Rat.mul_assoc]
    rw [Rat.mul_one] at u
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left t (by decide)) u
  · apply cancelR p
    have t : 1/(2*((m : Rat)+1)) * (2*((m : Rat)+1)) = 1 := Rat.div_mul_cancel (by grind)
    grind

/-- A rational orthogonal coordinate system. The vertical basis has squared
length h, so ordinary Cartesian coordinates multiply its component by √h. -/
def Plane (d : Matrix n) : Prop := ∃ h : Rat, 0 < h ∧ ∃ x y : Fin n → Rat,
  ∀ i j, d i j ^ 2 = (x i - x j)^2 + h*(y i - y j)^2

inductive Site where
  | A | B | C
  deriving DecidableEq

open Site

private def dist (a b : Rat) (i j : Site) :=
  if i = j then 0 else if i = C ∨ j = C then b else a

private def horizontal : Site → Rat
  | A => 1
  | B => -1
  | C => 0

private def height : Site → Rat
  | A | B => 0
  | C => 1

private theorem planar (c : Fin n → Site) {a b : Rat} (h : 0 < b^2 - (a/2)^2) :
    Plane (fun i j => dist a b (c i) (c j)) := by
  refine ⟨_, h, fun i => horizontal (c i)*a/2, fun i => height (c i), ?_⟩
  intro i j
  cases c i <;> cases c j <;> simp [dist, horizontal, height] <;> grind

private def vert (u : Rat) (i : Site) := if i = C then -1 else u

private theorem feature (u : Rat) (i j : Site) :
    2 * dist (1-u^2) ((1+u)/2) i j =
    1 - (1-u^2)*horizontal i*horizontal j - vert u i * vert u j := by
  cases i <;> cases j <;> simp [dist, horizontal, vert] <;> grind

private theorem foldMass (c : Fin n → Site) {u : Rat} (hu : 0 ≤ 1-u^2) :
    PSDMass (fun i j => dist (1-u^2) ((1+u)/2) (c i) (c j)) := by
  intro x
  let v := fun i => horizontal (c i)*x i
  let z := fun i => vert u (c i)*x i
  have e (i j : Fin n) : dist (1-u^2) ((1+u)/2) (c i) (c j)*x j =
      (1/2)*x j - ((1-u^2)*horizontal (c i)/2)*v j - (vert u (c i)/2)*z j := by
    have := congrArg (fun r => r*x j) (feature u (c i) (c j))
    unfold v z; grind
  have r (i : Fin n) : x i * ((1/2)*total x - ((1-u^2)*horizontal (c i)/2)*total v -
      (vert u (c i)/2)*total z) =
      (total x/2)*x i - ((1-u^2)*total v/2)*v i - (total z/2)*z i := by
    unfold v z; grind
  simp only [energy, e, subT, scale, r]
  have p : 0 ≤ (1-u^2)*(total v)^2 := Rat.mul_nonneg hu OrderedRing.sq_nonneg
  have q : 0 ≤ (total z)^2 := OrderedRing.sq_nonneg
  grind

set_option maxHeartbeats 3000000 in
private theorem foldMetric (c : Fin n → Site) (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ 2*b) (ps : PSDMass (fun i j => dist a b (c i) (c j))) :
    ∃ P : CAT0CoposMetric n, P.d = (fun i j => dist a b (c i) (c j)) := by
  refine ⟨⟨⟨_, ?_, ?_, ?_, ?_, fun x _ => ps x⟩, ?_⟩, rfl⟩
  · intro i j; simp [dist]; grind
  · intro i; simp [dist]
  · intro i j; unfold dist; grind
  · intro i j k
    cases c i <;> cases c j <;> cases c k <;> simp [dist] <;> grind
  · have h : 0 ≤ (2*b-a)*(2*b+a) := Rat.mul_nonneg (by grind) (by grind)
    have g := Rat.mul_nonneg ha hb
    have u : 0 ≤ a^2 := OrderedRing.sq_nonneg
    have v : 0 ≤ b^2 := OrderedRing.sq_nonneg
    have ah := Rat.mul_le_mul_of_nonneg_left hab ha
    intro i j k l
    dsimp only
    cases c i <;> cases c j <;> cases c k <;> cases c l <;>
      simp [dist] <;> grind

private def foldSite (i : Fin (n+1)) : Site :=
  if i.val = n then C else if i.val%2 = 0 then A else B

private theorem foldScore (a b : Rat) (hn : 1 ≤ n) :
    cycle (n := n) (fun i j => dist a b (foldSite i) (foldSite j)) =
    ((n : Rat)-1)*a + 2*b := by
  let f := fun i => dist a b (foldSite (idx n i)) (foldSite (idx n (i+1)))
  have h : ∀ j, j < n → pre f j = j*a := by
    intro j
    induction j with
    | zero => simp [pre]
    | succ j ih =>
      intro hj
      have e : f j = a := by
        simp only [f, foldSite, idx, Nat.mod_eq_of_lt (show j < n+1 by omega),
          Nat.mod_eq_of_lt (show j+1 < n+1 by omega), ite_eq_right (show j ≠ n by omega),
          ite_eq_right (show j+1 ≠ n by omega)]
        split <;> split <;> first | omega | simp [dist]
      rw [pre, ih (by omega), e, Rat.natCast_add]; grind
  have z : f n = b := by
    simp [f, foldSite, idx, dist, Nat.mod_eq_of_lt (show n < n+1 by omega),
      show 0 ≠ n by omega]
  have y : f (n-1) = b := by
    simp only [f, foldSite, idx, show n-1+1=n by omega,
      Nat.mod_eq_of_lt (show n < n+1 by omega),
      Nat.mod_eq_of_lt (show n-1 < n+1 by omega), ite_eq_right (show n-1 ≠ n by omega)]
    split <;> simp [dist]
  have t := toPre f (n+1)
  have e : pre f n = pre f (n-1) + f (n-1) := by
    rw [← pre, show (n-1).succ=n by omega]
  have w := Rat.natCast_add (n-1) 1
  rw [show n-1+1=n by omega] at w
  rw [pre, e, y, z, h _ (by omega)] at t
  simp only [f, idx_add, idval] at t
  unfold cycle
  grind

def eucl (m : Nat) : Rat := 2*(m : Rat) + 1/(4*(2*(m : Rat)-1))

theorem odd_cycle_eucl_lower (m : Nat) (hm : 1 ≤ m) :
    ∃ P : CAT0CoposMetric (2*m+1), Plane P.d ∧ PSDMass P.d ∧ cycle P.d = eucl m := by
  let k : Rat := 2*(m : Rat)-1
  let u := 1/(2*k)
  have hm' : (1 : Rat) ≤ m := Rat.natCast_le_natCast.mpr hm
  have hk : 1 ≤ k := by unfold k; grind
  have p : 0 < 2*k := by grind
  have e : u*(2*k) = 1 := Rat.div_mul_cancel (by grind)
  have lo : 0 < u := by apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt p); grind
  have hi : u ≤ 1/2 := by apply Rat.le_of_mul_le_mul_left _ p; grind
  have sq : 0 ≤ u^2 := OrderedRing.sq_nonneg
  have a : 0 ≤ 1-u^2 := by
    have := Rat.mul_nonneg (show 0 ≤ 1-u by grind) (show 0 ≤ 1+u by grind)
    grind
  let c := foldSite (n := 2*m)
  have ps := foldMass c a
  obtain ⟨P,h⟩ := foldMetric c (1-u^2) ((1+u)/2) a (by grind) (by grind) ps
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [h]
    apply planar
    have := Rat.mul_pos (show 0 < (1+u)/2 - (1-u^2)/2 by grind)
      (show 0 < (1+u)/2 + (1-u^2)/2 by grind)
    grind
  · rw [h]; exact ps
  · rw [h, foldScore _ _ (by omega), Rat.natCast_mul]
    have t : 1/(4*k)*(4*k) = 1 := Rat.div_mul_cancel (by grind)
    have v : 1/(4*k) = u/2 := by apply cancelR (show 0 < 4*k by grind); grind
    have w := congrArg (fun z => z*u) e
    unfold eucl
    change _ = 2*(m : Rat) + 1/(4*k)
    rw [v]
    unfold k at w
    grind

theorem odd_cycle_eucl_gap (m : Nat) (hm : 1 ≤ m) :
    2*(m : Rat) < eucl m ∧ eucl m = (4*(m : Rat)-1)^2/(4*(2*(m : Rat)-1)) ∧
    (2 ≤ m → eucl m < cop m) := by
  have a : (1 : Rat) ≤ m := Rat.natCast_le_natCast.mpr hm
  let r := 4*(2*(m : Rat)-1)
  have p : 0 < r := by unfold r; grind
  have e : 1/r*r=1 := Rat.div_mul_cancel (by grind)
  have l : 0 < 1/r := by apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt p); grind
  change 2*(m : Rat) < 2*(m : Rat)+1/r ∧ 2*(m : Rat)+1/r = (4*(m : Rat)-1)^2/r ∧ _
  refine ⟨by grind, ?_, ?_⟩
  · apply cancelR p
    rw [Rat.div_mul_cancel (by grind)]
    unfold r at *
    grind
  · intro b
    have b' : (2 : Rat) ≤ m := Rat.natCast_le_natCast.mpr b
    rw [(odd_cycle_copos_exact m hm).2.2]
    let s := 2*((m : Rat)+1)
    have v : 0 < s := by unfold s; grind
    have w : 1/s*s=1 := Rat.div_mul_cancel (by grind)
    have x := Rat.mul_lt_mul_of_pos_left (show s < r by unfold s r; grind) l
    have y : 1/r < 1/s := by apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt v); grind
    change 2*(m : Rat)+1/r < 2*(m : Rat)+1/s
    grind

abbrev Tensor3 (n : Nat) := Fin n → Fin n → Fin n → Rat

def cubic (W : Tensor3 n) (x : Fin n → Rat) :=
  total fun i => x i * total (fun j => x j * total (fun k => W i j k*x k))

def splitWidth (s : Fin n → Fin 2) : Tensor3 n := fun i j k =>
  if s i = s j ∧ s j = s k then 0 else 1

private def monoBlock (s : Fin n → Fin 2) (a : Fin 2) (i : Fin n) : Rat :=
  if s i = a then 1 else 0

private theorem splitForm (s : Fin n → Fin 2) (x : Fin n → Rat) :
    cubic (splitWidth s) x =
      (total x)^3 - (total (fun i => monoBlock s 0 i*x i))^3 -
        (total (fun i => monoBlock s 1 i*x i))^3 := by
  let u := monoBlock s 0
  let v := monoBlock s 1
  let a := total (fun i => u i*x i)
  let b := total (fun i => v i*x i)
  have e (i j k : Fin n) : splitWidth s i j k*x k =
      x k - (u i*u j)*(u k*x k) - (v i*v j)*(v k*x k) := by
    have r : ∀ p q t : Fin 2, (if p=q ∧ q=t then (0:Rat) else 1) =
        1 - (if p=0 then 1 else 0)*(if q=0 then 1 else 0)*(if t=0 then 1 else 0) -
        (if p=1 then 1 else 0)*(if q=1 then 1 else 0)*(if t=1 then 1 else 0) := by
      decide +kernel
    unfold splitWidth
    rw [r]
    unfold u v monoBlock
    grind
  have f (i j : Fin n) : x j*(total x - u i*u j*a - v i*v j*b) =
      total x*x j - (u i*a)*(u j*x j) - (v i*b)*(v j*x j) := by grind
  have g (i : Fin n) : x i*(total x*total x - u i*a*a - v i*b*b) =
      (total x)^2*x i - a^2*(u i*x i) - b^2*(v i*x i) := by grind
  unfold cubic
  simp only [e, subT, scale]
  change total (fun i => x i*total (fun j => x j*(total x - u i*u j*a - v i*v j*b))) = _
  simp only [f, subT, scale]
  change total (fun i => x i*(total x*total x - u i*a*a - v i*b*b)) = _
  simp only [g, subT, scale]
  unfold a b u v
  grind

theorem cubic_cut_copositivity (s : Fin n → Fin 2) (x : Fin n → Rat)
    (hx : ∀ i, 0 ≤ x i) :
    cubic (splitWidth s) x ≤ 3/4*(total x)^3 := by
  rw [splitForm]
  let a := total (fun i => monoBlock s 0 i*x i)
  let b := total (fun i => monoBlock s 1 i*x i)
  have e : a+b = total x := by
    unfold a b
    rw [← addT]
    apply congrArg total
    funext i
    unfold monoBlock
    have : s i = 0 ∨ s i = 1 := by omega
    grind
  have q : 0 ≤ (a-b)^2 * total x := Rat.mul_nonneg OrderedRing.sq_nonneg (posT hx)
  change (total x)^3 - a^3 - b^3 ≤ _
  rw [← e] at q ⊢
  grind

def fano (W : Tensor3 7) := W 0 1 2 + W 0 3 4 + W 0 5 6 + W 1 3 5 +
  W 1 4 6 + W 2 3 6 + W 2 4 5

def halfPerimeter (d : Matrix n) : Tensor3 n :=
  fun i j k => (d i j + d i k + d j k)/2

set_option maxHeartbeats 2000000 in
private theorem fanoPairs (P : CoposMetric 7) :
    fano (halfPerimeter P.d) = clique P.d / 2 := by
  simp only [fano, halfPerimeter, clique, energy, total, P.hollow]
  have s := P.symm
  grind

private theorem fanoCut (s : Fin 7 → Fin 2) : fano (splitWidth s) ≤ 6 := by
  have t : ∀ a b c d e f g : Fin 2,
      (if a=b ∧ b=c then (0:Rat) else 1) + (if a=d ∧ d=e then 0 else 1) +
      (if a=f ∧ f=g then 0 else 1) + (if b=d ∧ d=f then 0 else 1) +
      (if b=e ∧ e=g then 0 else 1) + (if c=d ∧ d=g then 0 else 1) +
      (if c=e ∧ e=f then 0 else 1) ≤ 6 := by decide +kernel
  exact t (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)

theorem fano_max_cut_and_bound :
    (∀ s : Fin 7 → Fin 2, fano (splitWidth s) ≤ 6) ∧
    (∃ s : Fin 7 → Fin 2, fano (splitWidth s) = 6) ∧
    (∀ P : CoposMetric 7, fano (halfPerimeter P.d) ≤ 49/8) ∧
    (∃ P : CAT0CoposMetric 7, Euclidean P.d ∧ fano (halfPerimeter P.d) = 49/8 ∧
      cubic (halfPerimeter P.d) (fun _ => 1) = 3/4*7^3) := by
  refine ⟨fanoCut, ⟨fun i => if i.val < 3 then 1 else 0, by decide +kernel⟩, ?_, ?_⟩
  · intro P
    rw [fanoPairs]
    have h := clique_upper P
    have e : ((7 : Nat) : Rat)^2 / 4 = 49/4 := by decide +kernel
    rw [e] at h
    grind
  · obtain ⟨⟨P, h, g, _, _⟩, _⟩ := odd_clique_exact (n := 7) (by decide)
    refine ⟨P, g, ?_, ?_⟩ <;> rw [h] <;> decide +kernel

private theorem single (i : Fin n) (f : Fin n → Rat) :
    total (fun j => (if i = j then (1 : Rat) else 0) * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [total, constT, Ne.symm (Fin.succ_ne_zero _)]; grind
    | succ i =>
      simpa [total, Fin.succ_ne_zero, Rat.zero_add] using ih i (fun j => f j.succ)

private theorem diameter (P : CoposMetric n) (a b : Fin n) : 0 ≤ 1 - P.d a b := by
  let x := fun i => (if a=i then (1:Rat) else 0) + (if b=i then (1:Rat) else 0)
  have sum (f : Fin n → Rat) : total (fun i => x i * f i) = f a + f b := by
    simp only [x, Rat.add_mul, addT, single]
  have t := sum (fun _ => 1)
  simp only [Rat.mul_one] at t
  have h := P.mass x (by intro i; unfold x; split <;> split <;> decide +kernel)
  have row (i : Fin n) : total (fun j => P.d i j*x j) = P.d i a + P.d i b := by
    simp only [Rat.mul_comm _ (x _), sum]
  unfold energy at h
  rw [sum, row, row, t, P.hollow, P.hollow, P.symm b a] at h
  grind

private theorem triangle (P : CoposMetric n) (i j k : Fin n) :
    0 ≤ P.d i j + P.d j k - P.d i k := by have := P.tri i j k; grind

private theorem quad (P : CAT0CoposMetric n) (i j k l : Fin n) :
    0 ≤ P.d i j ^ 2 + P.d k l ^ 2 + 2 * P.d i l * P.d j k - P.d i k ^ 2 - P.d j l ^ 2 := by
  have := P.four i j k l
  grind

/- An independent cyclic certificate using just the uniform mass, diameter,
triangles and three four-point tests per rotation. -/
private def potential (P : CAT0CoposMetric 7) (a b c d e f g : Fin 7) : Rat :=
  (-1248) * P.d a b +
  (-1248) * P.d b c +
  (-594) * P.d a g +
  (2102) * P.d a c +
  (428) * P.d b d +
  (308) * P.d c e +
  (-2438) * P.d a f +
  (-2438) * P.d b g +
  (2856) * P.d a d +
  (2724) * P.d b e +
  (2376) * P.d c f +
  (1782) * P.d d g +
  (1530) * P.d a e +
  (-450) * P.d a c * P.d a e +
  (54) * P.d a d * P.d d f +
  (54) * P.d b e * P.d e g +
  (-138) * P.d a f * P.d c f +
  (-138) * P.d b g * P.d d g +
  (-3) * P.d a c * P.d e g +
  (93) * P.d b d * P.d e g +
  (93) * P.d a f * P.d c e +
  (93) * P.d b g * P.d d f +
  (96) * P.d a c * P.d a g +
  (-594) * P.d a d * P.d e f +
  (-462) * P.d b e * P.d f g +
  (-462) * P.d a g * P.d c f +
  (96) * P.d a b * P.d d g +
  (-600) * P.d b c * P.d e g +
  (-504) * P.d a b * P.d d f +
  (1065) * P.d a g * P.d b c +
  (594) * P.d a g * P.d e f +
  (969) * P.d a b * P.d f g +
  (-3) * P.d a g * P.d d f +
  (-96) * P.d a b * P.d a g +
  (-96) * P.d a b * P.d b c +
  (93) * P.d a c * P.d a d +
  (3) * P.d d f * P.d d g +
  (3) * P.d a e * P.d e g +
  (312) * P.d a f * P.d b f +
  (312) * P.d b g * P.d c g +
  (279) * P.d a b * P.d b f +
  (279) * P.d b c * P.d c g +
  (120) * P.d a d * P.d a d +
  (-102) * P.d a e * P.d a e +
  (15) * P.d b f * P.d b f +
  (15) * P.d c g * P.d c g +
  (-336) * P.d a c * P.d b d +
  (-117) * P.d a f * P.d b g +
  (-117) * P.d a c * P.d b g +
  (-3) * P.d a f * P.d a g +
  (375) * P.d a b * P.d b g +
  (279) * P.d a c * P.d b c +
  (216) * P.d a d * P.d b d +
  (-51) * P.d a e * P.d a f +
  (-168) * P.d b f * P.d b g +
  (-168) * P.d a c * P.d c g +
  (-507) * P.d a f * P.d f g +
  (-507) * P.d a g * P.d b g +
  (-600) * P.d a b * P.d a d +
  (-600) * P.d b c * P.d b e +
  (-507) * P.d b f * P.d f g +
  (-507) * P.d a g * P.d c g +
  (276) * P.d a d * P.d b g +
  (60) * P.d a c * P.d b e +
  (-51) * P.d a e * P.d d f +
  (-51) * P.d b f * P.d e g +
  (537) * P.d a f * P.d c g +
  (-24) * P.d a d * P.d d g +
  (192) * P.d a e * P.d b e +
  (51) * P.d a d * P.d a e +
  (147) * P.d b e * P.d b f +
  (147) * P.d c f * P.d c g +
  (63) * P.d b d * P.d d f +
  (63) * P.d c e * P.d e g +
  (453) * P.d a f * P.d d f +
  (453) * P.d b g * P.d e g +
  (261) * P.d a c * P.d a f +
  (-168) * P.d b d * P.d d g +
  (-384) * P.d a e * P.d c e +
  (6) * P.d b f * P.d d f +
  (6) * P.d c g * P.d e g +
  (192) * P.d a f * P.d a f +
  (192) * P.d b g * P.d b g +
  (171) * P.d a c * P.d a c +
  (-390) * P.d b f * P.d d g +
  (-390) * P.d a e * P.d c g +
  (60) * P.d a d * P.d b f +
  (60) * P.d b e * P.d c g +
  (588) * P.d b f * P.d c g +
  (780) * P.d a d * P.d c g +
  (-147) * P.d a d * P.d e g +
  (-240) * P.d a e * P.d b d +
  (-240) * P.d b f * P.d c e +
  (-240) * P.d c g * P.d d f +
  (3) * P.d a d * P.d a g +
  (-459) * P.d a b * P.d a b +
  (-459) * P.d b c * P.d b c +
  (-438) * P.d c d * P.d c d +
  (336) * P.d a d * P.d c e +
  (387) * P.d b e * P.d d f +
  (387) * P.d c f * P.d e g +
  (-192) * P.d a c * P.d b f +
  (-54) * P.d a b * P.d c g +
  (594) * P.d d g * P.d e f +
  (726) * P.d a e * P.d f g +
  (726) * P.d a g * P.d b f +
  (600) * P.d a b * P.d a f +
  (600) * P.d b c * P.d b g

private def localSum (P : CAT0CoposMetric 7) (a b c d e f g : Fin 7) : Rat :=
  624 * (P.d a d + P.d d b - P.d a b) +
  308 * (P.d a f + P.d f d - P.d a d) +
  96 * ((P.d a c + P.d c b - P.d a b) * (P.d a e + P.d e g - P.d a g)) +
  219 * ((P.d a d + P.d d b - P.d a b) * (P.d a c + P.d c d - P.d a d)) +
  168 * ((P.d a d + P.d d b - P.d a b) * (P.d b g + P.d g d - P.d b d)) +
  60 * ((P.d a d + P.d d b - P.d a b) * (P.d d c + P.d c f - P.d d f)) +
  93 * ((P.d a d + P.d d b - P.d a b) * (P.d e b + P.d b g - P.d e g)) +
  72 * ((P.d a d + P.d d b - P.d a b) * (1 - P.d a b)) +
  450 * ((P.d a d + P.d d b - P.d a b) * (1 - P.d b f)) +
  336 * ((P.d a d + P.d d b - P.d a b) * (1 - P.d c e)) +
  192 * ((P.d a d + P.d d b - P.d a b) * (1 - P.d c g)) +
  216 * ((P.d a e + P.d e b - P.d a b) * (P.d a c + P.d c e - P.d a e)) +
  132 * ((P.d a e + P.d e b - P.d a b) * (1 - P.d f g)) +
  192 * ((P.d a f + P.d f b - P.d a b) * (P.d a c + P.d c f - P.d a f)) +
  117 * ((P.d a f + P.d f b - P.d a b) * (P.d b g + P.d g f - P.d b f)) +
  390 * ((P.d a f + P.d f b - P.d a b) * (P.d d g + P.d g f - P.d d f)) +
  846 * ((P.d a f + P.d f b - P.d a b) * (1 - P.d a b)) +
  96 * ((P.d a f + P.d f b - P.d a b) * (1 - P.d b e)) +
  588 * ((P.d a f + P.d f b - P.d a b) * (1 - P.d c g)) +
  96 * ((P.d a d + P.d d c - P.d a c) * (1 - P.d b c)) +
  120 * ((P.d a e + P.d e c - P.d a c) * (1 - P.d a b)) +
  600 * ((P.d a f + P.d f c - P.d a c) * (1 - P.d c d)) +
  3 * ((P.d a f + P.d f d - P.d a d) * (P.d b a + P.d a d - P.d b d)) +
  51 * ((P.d a f + P.d f d - P.d a d) * (P.d b a + P.d a e - P.d b e)) +
  3 * ((P.d a f + P.d f d - P.d a d) * (P.d d a + P.d a g - P.d d g)) +
  594 * ((P.d a g + P.d g d - P.d a d) * (1 - P.d e f)) +
  1344 * ((1 - P.d a b) * (1 - P.d c d)) +
  252 * ((1 - P.d a b) * (1 - P.d c f)) +
  21 * (P.d a c ^ 2 + P.d b d ^ 2 + 2 * P.d a d * P.d c b - P.d a b ^ 2 - P.d c d ^ 2) +
  120 * (P.d a d ^ 2 + P.d b e ^ 2 + 2 * P.d a e * P.d d b - P.d a b ^ 2 - P.d d e ^ 2) +
  318 * (P.d a e ^ 2 + P.d b d ^ 2 + 2 * P.d a d * P.d e b - P.d a b ^ 2 - P.d e d ^ 2)

set_option maxHeartbeats 4000000 in
private theorem localPos (P : CAT0CoposMetric 7) (a b c d e f g : Fin 7) :
    0 ≤ localSum P a b c d e f g := by
  unfold localSum
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (quad P a e b d))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (quad P a d b e))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (quad P a c b d))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (diameter P.toCoposMetric a b) (diameter P.toCoposMetric c f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (diameter P.toCoposMetric a b) (diameter P.toCoposMetric c d)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a g d) (diameter P.toCoposMetric e f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f d) (triangle P.toCoposMetric d a g)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f d) (triangle P.toCoposMetric b a e)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f d) (triangle P.toCoposMetric b a d)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f c) (diameter P.toCoposMetric c d)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a e c) (diameter P.toCoposMetric a b)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d c) (diameter P.toCoposMetric b c)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f b) (diameter P.toCoposMetric c g)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f b) (diameter P.toCoposMetric b e)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f b) (diameter P.toCoposMetric a b)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f b) (triangle P.toCoposMetric d g f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f b) (triangle P.toCoposMetric b g f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a f b) (triangle P.toCoposMetric a c f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a e b) (diameter P.toCoposMetric f g)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a e b) (triangle P.toCoposMetric a c e)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (diameter P.toCoposMetric c g)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (diameter P.toCoposMetric c e)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (diameter P.toCoposMetric b f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (diameter P.toCoposMetric a b)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (triangle P.toCoposMetric e b g)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (triangle P.toCoposMetric d c f)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (triangle P.toCoposMetric b g d)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a d b) (triangle P.toCoposMetric a c d)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (triangle P.toCoposMetric a c b) (triangle P.toCoposMetric a e g)))
  refine Rat.add_nonneg ?_ (Rat.mul_nonneg (by decide) (triangle P.toCoposMetric a f d))
  exact Rat.mul_nonneg (by decide) (triangle P.toCoposMetric a d b)

set_option maxHeartbeats 8000000 in
private theorem localId (P : CAT0CoposMetric 7) (a b c d e f g : Fin 7) :
    1596 + 3724 * (P.d a b + P.d a c + P.d a d) - 9310 * P.d a b =
      localSum P a b c d e f g + potential P a b c d e f g - potential P b c d e f g a := by
  unfold localSum potential
  simp only [P.symm b a,
    P.symm c a,
    P.symm c b,
    P.symm d a,
    P.symm d b,
    P.symm d c,
    P.symm e a,
    P.symm e b,
    P.symm e c,
    P.symm e d,
    P.symm f a,
    P.symm f b,
    P.symm f c,
    P.symm f d,
    P.symm g a,
    P.symm g d,
    P.symm g f]
  grobner

/- A shorter independent upper certificate. The sharp selector proofs
for seven and nine vertices are checked by the rational verifier. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem C7_four_sharpen (P : CAT0CoposMetric 7) : cycle P.d ≤ 61/10 := by
  have h := clique_upper P.toCoposMetric
  have e : clique P.d =
    (P.d 0 1 + P.d 0 2 + P.d 0 3) +
    (P.d 1 2 + P.d 1 3 + P.d 1 4) +
    (P.d 2 3 + P.d 2 4 + P.d 2 5) +
    (P.d 3 4 + P.d 3 5 + P.d 3 6) +
    (P.d 4 5 + P.d 4 6 + P.d 4 0) +
    (P.d 5 6 + P.d 5 0 + P.d 5 1) +
    (P.d 6 0 + P.d 6 1 + P.d 6 2) := by
    rw [show clique P.d = 2 * fano (halfPerimeter P.d) by rw [fanoPairs P.toCoposMetric]; grind]
    unfold fano halfPerimeter
    have s := P.symm
    grind
  rw [e, show ((7 : Nat) : Rat)^2 / 4 = 49/4 by decide +kernel] at h
  have h0 := localId P 0 1 2 3 4 5 6
  have p0 := localPos P 0 1 2 3 4 5 6
  have h1 := localId P 1 2 3 4 5 6 0
  have p1 := localPos P 1 2 3 4 5 6 0
  have h2 := localId P 2 3 4 5 6 0 1
  have p2 := localPos P 2 3 4 5 6 0 1
  have h3 := localId P 3 4 5 6 0 1 2
  have p3 := localPos P 3 4 5 6 0 1 2
  have h4 := localId P 4 5 6 0 1 2 3
  have p4 := localPos P 4 5 6 0 1 2 3
  have h5 := localId P 5 6 0 1 2 3 4
  have p5 := localPos P 5 6 0 1 2 3 4
  have h6 := localId P 6 0 1 2 3 4 5
  have p6 := localPos P 6 0 1 2 3 4 5
  change P.d 0 1 + (P.d 1 2 + (P.d 2 3 + (P.d 3 4 + (P.d 4 5 + (P.d 5 6 + (P.d 6 0 + (0))))))) ≤ 61/10
  grind_linarith

/-- Every odd binary cycle has a monochromatic edge. -/
private theorem missed (z : Fin (2*m+1) → Fin 2) :
    ∃ i, z i = z (i + idx (2*m) 1) := by
  apply Classical.byContradiction
  intro h
  have ne (j : Nat) : z (idx (2*m) j) ≠ z (idx (2*m) (j+1)) := by
    rw [idx_add]
    exact fun e => h ⟨_, e⟩
  have same (k : Nat) : z (idx (2*m) (2*k)) = z (idx (2*m) 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      have := ne (2*k)
      have := ne (2*k+1)
      omega
  apply ne (2*m)
  rw [same, show idx (2*m) (2*m+1) = idx (2*m) 0 by apply Fin.ext; simp [idx]]

theorem odd_cycle_max_cut (m : Nat) :
    (∀ z : Fin (2*m+1) → Fin 2, cycle (cut z) ≤ 2*(m : Rat)) ∧
    (∃ z : Fin (2*m+1) → Fin 2, cycle (cut z) = 2*(m : Rat)) := by
  constructor
  · intro z
    obtain ⟨i,h⟩ := missed z
    let f := fun j => cut z j (j + idx (2*m) 1)
    have b : f (i+0) = 0 := by simp [f, cut, simplex, h]
    have t : total (n := 2*m) (fun j => f (i+j.succ)) ≤
        total (n := 2*m) (fun _ => 1) := by
      apply monoT
      intro j
      unfold f cut simplex
      split <;> decide +kernel
    change total f ≤ _
    rw [← rot f i, total, b, Rat.zero_add]
    rw [constT, Rat.natCast_mul] at t
    grind
  · let z : Fin (2*m+1) → Fin 2 := fun i => if i.val%2 = 0 then 0 else 1
    have h : cut z = splitD sign := by
      funext i j
      unfold cut simplex z splitD sign
      split <;> split <;> decide +kernel
    exact ⟨z, by rw [h, cutScore]⟩

/-- Full repeated-index cubic evaluation for every matrix. -/
theorem cubic_half_perimeter (d : Matrix n) (x : Fin n → Rat) :
    cubic (halfPerimeter d) x = 3/2 * total x * energy d x := by
  let r := fun i => total (fun j => d i j * x j)
  have e (i j k) : halfPerimeter d i j k * x k =
      (d i j/2)*x k + (1/2)*(d i k*x k) + (1/2)*(d j k*x k) := by
    unfold halfPerimeter; grind
  have f (i j) : x j*(d i j/2*total x + 1/2*r i + 1/2*r j) =
      (total x/2)*(d i j*x j) + (r i/2)*x j + (1/2)*(x j*r j) := by grind
  have g (i) : x i*(total x/2*r i + r i/2*total x + 1/2*energy d x) =
      total x*(x i*r i) + (energy d x/2)*x i := by grind
  unfold cubic
  simp only [e, addT, scale]
  change total (fun i => x i * total (fun j =>
    x j * (d i j/2*total x + 1/2*r i + 1/2*r j))) = _
  simp only [f, addT, scale]
  change total (fun i => x i*(total x/2*r i + r i/2*total x + 1/2*energy d x)) = _
  simp only [g, addT, scale]
  unfold energy r
  grind

theorem cubic_metric_bound (P : CoposMetric n) (x : Fin n → Rat) (hx : ∀ i, 0 ≤ x i) :
    cubic (halfPerimeter P.d) x ≤ 3/4 * (total x)^3 := by
  rw [cubic_half_perimeter]
  have := Rat.mul_le_mul_of_nonneg_left (P.mass x hx) (posT hx)
  grind

end ATG.Geometry.OddCycleHolonomy
