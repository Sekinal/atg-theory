import Std

/-! Integer certificates for Wall 3. The score is tested on entire prefix cylinders. -/

namespace ATG.Dynamics.OverlapExtinction

def block (p : Nat) (w : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => block p w j n * p + w (j+n)

theorem splitBlock (p : Nat) (w : Nat → Nat) (j d n : Nat) :
    block p w j (d+n) = block p w j d * p^n + block p w (j+d) n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.add_succ, block, ih, block, Nat.pow_succ, Nat.add_assoc j]
    grind

theorem smallBlock {p : Nat} {w : Nat → Nat} (hw : ∀ i, w i < p) (j n : Nat) :
    block p w j n < p^n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block, Nat.pow_succ]
    have h := Nat.mul_le_mul_right p ih
    rw [Nat.succ_mul] at h
    have := hw (j+n)
    omega

def Match (p : Nat) (w : Nat → Nat) (j d L : Nat) : Prop :=
  let x := block p w j L
  let y := block p w (j+d) L
  x = y ∨ x + y + 1 = p^L

def ZeroScore (p : Nat) (w : Nat → Nat) : Prop :=
  ∀ v : Nat, ∃ j m J N E : Nat, m % p ≠ 0 ∧ v*m*E < p^N ∧
    J*p^N ≤ m*block p w j N + E ∧ m*(block p w j N + 1) ≤ J*p^N + E

theorem bothSigns {p : Nat} (hp : 1 < p) (w : Nat → Nat) (hw : ∀ i, w i < p)
    (unbounded : ∀ k, ∃ j d, 0 < d ∧ Match p w j d (d+k)) : ZeroScore p w := by
  intro v
  let k := 2*v
  have big : 2*v < p^k := by
    exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp k)
  obtain ⟨j, d, hd, hit⟩ := unbounded k
  let L := d+k
  let Q := p^d
  have qpos : 1 < Q := Nat.one_lt_pow (by omega) hp
  have div : Q % p = 0 := by
    unfold Q
    rw [show d = d-1+1 by omega, Nat.pow_succ, Nat.mul_mod_left]
  have budget (m : Nat) (le : m ≤ 2*Q) : v*m*Q < p^(d+L) := by
    have h := Nat.mul_le_mul_left v le
    have h' := Nat.mul_lt_mul_of_pos_left big (show 0 < Q by omega)
    rw [Nat.pow_add, show p^L = Q*p^k from Nat.pow_add ..]
    rw [Nat.mul_comm (v*m)]
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    grind
  have h₁ := splitBlock p w j d L
  have h₂ := splitBlock p w j L d
  rw [Nat.add_comm L d] at h₂
  have hz := smallBlock hw (j+L) d
  change block p w j L = block p w (j+d) L ∨
    block p w j L + block p w (j+d) L + 1 = p^L at hit
  have h := congrArg (fun x => p^d*x) h₁
  rw [Nat.mul_add, Nat.mul_left_comm (p^d) (block p w j d)] at h
  unfold Q at *
  rw [Nat.mul_comm (block p w j L)] at h₂
  rcases hit with eq | eq
  · refine ⟨j, p^d-1, block p w j d, d+L, p^d, ?_, budget _ (by omega), ?_⟩
    · intro bad
      have h := Nat.add_mod (Q-1) 1 p
      rw [Nat.sub_add_cancel (by omega), div, bad, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hp] at h
      omega
    · rw [Nat.pow_add, Nat.mul_add (p^d-1), Nat.mul_one]
      rw [eq] at h₂
      have e := congrArg (fun z => z*block p w j (d+L))
        (show p^d-1+1 = p^d by omega)
      rw [Nat.add_mul, Nat.one_mul] at e
      omega
  · refine ⟨j, p^d+1, block p w j d+1, d+L, p^d, ?_, budget _ (by omega), ?_⟩
    · rw [Nat.add_mod, div, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]
      decide
    · rw [Nat.pow_add, Nat.mul_add (p^d+1), Nat.mul_one,
        Nat.add_mul _ 1, Nat.one_mul, Nat.add_mul _ 1, Nat.one_mul]
      have e := congrArg (fun z => p^d*z) eq
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at e
      omega

/-- A coordinatewise complement gives the plus sign of the block test. -/
theorem complementBlock {p : Nat} {w : Nat → Nat} {j d L : Nat}
    (h : ∀ i, i < L → w (j+i) + w (j+d+i) + 1 = p) :
    block p w j L + block p w (j+d) L + 1 = p^L := by
  induction L with
  | zero => simp [block]
  | succ L ih =>
    rw [block, block, Nat.pow_succ, ← ih (fun i hi => h i (by omega))]
    have := h L (by omega)
    grind

theorem equalBlock {p : Nat} {w : Nat → Nat} {j d L : Nat}
    (h : ∀ i, i < L → w (j+i) = w (j+d+i)) :
    block p w j L = block p w (j+d) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [block, block, ih (fun i hi => h i (by omega)), h L (by omega)]

/-- The surplus may exceed the requested precision and the sign can vary. -/
theorem signedOverlap {p : Nat} (hp : 1 < p) {w : Nat → Nat} (hw : ∀ i, w i < p)
    (hits : ∀ k, ∃ j d L, 0 < d ∧ d+k ≤ L ∧
      ((∀ i, i < L → w (j+i) = w (j+d+i)) ∨
       (∀ i, i < L → w (j+i) + w (j+d+i) + 1 = p))) : ZeroScore p w := by
  apply bothSigns hp w hw
  intro k
  obtain ⟨j,d,L,hd,hle,h⟩ := hits k
  refine ⟨j,d,hd,?_⟩
  rcases h with h | h
  · exact Or.inl (equalBlock (fun i hi => h i (by omega)))
  · exact Or.inr (complementBlock (fun i hi => h i (by omega)))

def tm : Nat → Nat
  | 0 => 0
  | n+1 => if (n+1) % 2 = 0 then tm ((n+1)/2) else 1 - tm ((n+1)/2)
termination_by n => n
decreasing_by all_goals omega

theorem tm_digit (n : Nat) : tm n < 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [tm]; decide
    | succ n =>
      rw [tm]
      split
      · exact ih _ (by omega)
      · omega

theorem tm_even (n : Nat) : tm (2*n) = tm n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, tm, ite_eq_left (by omega),
      show (2*n+1+1)/2 = n+1 by omega]

theorem tm_odd (n : Nat) : tm (2*n+1) = 1 - tm n := by
  rw [tm, ite_eq_right (by omega), show (2*n+1)/2 = n by omega]

/-- Dilation of the alternating factor at positions 2 through 5. -/
theorem tm_complement (r : Nat) :
    let D := 2^r
    ∀ i, i < 3*D → tm (2*D+i) + tm (2*D+D+i) = 1 := by
  induction r with
  | zero =>
    intro D i hi
    change i < 3 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h₀ : tm 0 = 0 := by rw [tm]
    have h₁ : tm 1 = 1 := by rw [tm_odd 0, h₀]
    have h₂ : tm 2 = 1 := by rw [tm_even 1, h₁]
    have h₃ : tm 3 = 0 := by rw [tm_odd 1, h₁]
    have h₄ : tm 4 = 1 := by rw [tm_even 2, h₂]
    have h₅ : tm 5 = 0 := by rw [tm_odd 2, h₂]
    rcases this with rfl | rfl | rfl <;> simp [D, h₂, h₃, h₄, h₅]
  | succ r ih =>
    simp only [Nat.pow_succ] at *
    intro i hi
    have h := ih (i/2) (by omega)
    let a := 2*2^r+i/2
    let b := 2*2^r+2^r+i/2
    change tm a + tm b = 1 at h
    by_cases e : i % 2 = 0
    · rw [show 2*(2^r*2)+i = 2*a by omega,
        show 2*(2^r*2)+2^r*2+i = 2*b by omega, tm_even, tm_even]
      exact h
    · rw [show 2*(2^r*2)+i = 2*a+1 by omega,
        show 2*(2^r*2)+2^r*2+i = 2*b+1 by omega, tm_odd, tm_odd]
      omega

theorem tm_zeroScore : ZeroScore 2 tm := by
  apply signedOverlap (by decide) tm_digit
  intro k
  have h : k < 2^k := Nat.lt_two_pow_self
  refine ⟨2*2^k, 2^k, 3*2^k, by omega, by omega, Or.inr ?_⟩
  intro i hi
  rw [tm_complement k i hi]

/-! ## Suffix losses and growth -/

theorem iterateRatio {a : Nat → Nat} {A C : Nat} (j k : Nat)
    (h : ∀ i, i < j+k → A*a i ≤ C*a (i+1)) :
    A^k * a j ≤ C^k * a (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = A*(A^k*a j) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ A*(C^k*a (j+k)) := Nat.mul_le_mul_left _ (ih fun i hi => h i (by omega))
      _ = C^k*(A*a (j+k)) := by ac_rfl
      _ ≤ C^k*(C*a (j+k+1)) := Nat.mul_le_mul_left _ (h _ (by omega))
      _ = _ := by rw [Nat.pow_succ, Nat.add_succ]; ac_rfl

/-- Before a length-d suffix can occur there is no loss. The indexing
uses n+1 for the length after appending the new letter. -/
theorem cutoffInvariant {p A C K d : Nat} (a : Nat → Nat)
    (hd : 1 ≤ d) (hp : A < p*C)
    (loss : K*C^d ≤ (p*C-A)*A^(d-1))
    (initial : ∀ n, n+1 < d → p*a n ≤ a (n+1))
    (step : ∀ n, d ≤ n+1 → p*a n ≤ a (n+1) + K*a (n+1-d)) :
    ∀ n, A*a n ≤ C*a (n+1) := by
  have hc : 0 < C := by
    cases C with
    | zero => simp at hp
    | succ => omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : n+1 < d
    · calc
        _ ≤ p*C*a n := Nat.mul_le_mul_right _ (Nat.le_of_lt hp)
        _ = C*(p*a n) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (initial n early)
    let j := n+1-d
    let k := d-1
    have hj : j+k = n := by omega
    have prev := iterateRatio (a := a) (A := A) (C := C) j k
      (fun i hi => ih i (by omega))
    rw [hj] at prev
    have paid : C*(K*a j) ≤ (p*C-A)*a n := by
      apply Nat.le_of_mul_le_mul_left (c := C^k) _ (Nat.pow_pos hc)
      calc
        _ = K*C^d*a j := by rw [show d = k+1 by omega, Nat.pow_succ]; ac_rfl
        _ ≤ (p*C-A)*A^k*a j := Nat.mul_le_mul_right _ loss
        _ = (p*C-A)*(A^k*a j) := by ac_rfl
        _ ≤ (p*C-A)*(C^k*a n) := Nat.mul_le_mul_left _ prev
        _ = _ := by ac_rfl
    have hs := Nat.mul_le_mul_left C (step n (by omega))
    rw [Nat.mul_add, ← Nat.mul_assoc C p, Nat.mul_comm C p,
      ← Nat.sub_add_cancel (Nat.le_of_lt hp), Nat.add_mul] at hs
    change C*(K*a (n+1-d)) ≤ (p*C-A)*a n at paid
    omega

/-- Cleared exponential lower bound, with growth factor A/C when A > C. -/
theorem cutoffGrowth {a : Nat → Nat} {A C : Nat}
    (h : ∀ n, A*a n ≤ C*a (n+1)) (n : Nat) :
    A^n*a 0 ≤ C^n*a n := by
  simpa using iterateRatio 0 n (fun i _ => h i)

/-- A concrete exponential rate. When A/C > 1, each C steps at least
double the count, so a positive initial count gives at least 2^k words. -/
theorem cutoffDoubling {a : Nat → Nat} {A C : Nat}
    (hc : 0 < C) (ha : C < A) (h : ∀ n, A*a n ≤ C*a (n+1)) (k : Nat) :
    2^k*a 0 ≤ a (C*k) := by
  have linear (j n : Nat) : C*a j + n*a j ≤ C*a (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have mono : a j ≤ a (j+n) := Nat.le_of_mul_le_mul_left (by omega) hc
      have step := Nat.le_trans (Nat.mul_le_mul_right (a (j+n)) ha) (h (j+n))
      rw [Nat.succ_mul] at step
      rw [Nat.succ_mul, Nat.add_succ, Nat.succ_eq_add_one (j+n)]
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    have twice : 2*a (C*k) ≤ a (C*k+C) := by
      apply Nat.le_of_mul_le_mul_left _ hc
      rw [Nat.mul_left_comm, Nat.two_mul]
      exact linear _ _
    rw [Nat.mul_succ, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) twice

/-! ## Reciprocal widths and separated rational centers -/

theorem radialBandWidth (m : Rat) (hm : 0 < m) :
    1/m^2 = (1+1/m)*(1/m - 1/(m+1)) := by
  grind

theorem fordSpacing (a b : Int) (m n : Nat) (hne : a*n ≠ b*m) :
    1 ≤ (a*n - b*m).natAbs := by
  omega

/-! ## Finite integer sums -/

variable {α β : Type}

def isum (l : List α) (f : α → Int) : Int := (l.map f).sum

@[simp] private theorem sum_nil (f : α → Int) : isum [] f = 0 := rfl

@[simp] private theorem sum_cons (x : α) (l : List α) (f : α → Int) :
    isum (x :: l) f = f x + isum l f := by simp [isum]

private theorem sum_congr {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    isum l f = isum l g := congrArg List.sum (List.map_inj_left.mpr h)

private theorem sum_perm {l r : List α} (h : l.Perm r) (f : α → Int) :
    isum l f = isum r f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [sum_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

private theorem sum_map (l : List α) (f : α → β) (g : β → Int) :
    isum (l.map f) g = isum l (fun i => g (f i)) := by simp [isum, Function.comp_def]

private theorem sum_flat (ls : List (List α)) (f : α → Int) :
    isum ls (fun l => isum l f) = isum ls.flatten f := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [sum_cons, ih, List.flatten_cons]
    simp [isum]

private theorem sum_const (l : List α) (c : Int) :
    isum l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; grind

private theorem sum_add (l : List α) (f g : α → Int) :
    isum l (fun i => f i + g i) = isum l f + isum l g := by
  induction l <;> simp_all only [sum_nil, sum_cons] <;> omega

private theorem sum_sub (l : List α) (f g : α → Int) :
    isum l (fun i => f i - g i) = isum l f - isum l g := by
  induction l <;> simp_all only [sum_nil, sum_cons] <;> omega

private theorem sum_left (l : List α) (a : Int) (f : α → Int) :
    isum l (fun i => a*f i) = a*isum l f := by
  induction l <;> simp_all [Int.mul_add]

private theorem sum_right (l : List α) (f : α → Int) (a : Int) :
    isum l (fun i => f i*a) = isum l f*a := by
  induction l <;> simp_all [Int.add_mul]

private theorem sum_swap (l : List α) (r : List β) (f : α → β → Int) :
    isum l (fun i => isum r (f i)) = isum r (fun j => isum l (fun i => f i j)) := by
  induction l with
  | nil => simp [sum_const]
  | cons x l ih => simp [ih, sum_add]

private theorem sum_nonneg {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ isum l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [sum_cons]
    exact Int.add_nonneg (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

def energy (l : List α) (u : α → Int) : Int := isum l fun i => u i ^ 2

def dot (l : List α) (u v : α → Int) : Int := isum l fun i => u i * v i

theorem cauchySchwarzIdentity (l : List α) (u v : α → Int) :
    isum l (fun i => isum l (fun j => (u i*v j-u j*v i)^2)) =
      2*(energy l u * energy l v - (dot l u v)^2) := by
  have row (i : α) : isum l (fun j => (u i*v j-u j*v i)^2) =
      (u i)^2*energy l v + (v i)^2*energy l u - (u i*v i)*(2*dot l u v) := by
    unfold energy dot
    rw [← sum_left, ← sum_left l (v i ^ 2), ← Int.mul_assoc, ← sum_left,
      ← sum_add, ← sum_sub]
    apply sum_congr
    intro j _
    grind
  simp only [row, sum_sub, sum_add, sum_right]
  unfold energy dot
  grind

theorem cauchySchwarz (l : List α) (u v : α → Int) :
    dot l u v ^ 2 ≤ energy l u * energy l v := by
  have h : 0 ≤ isum l (fun i => isum l (fun j => (u i*v j-u j*v i)^2)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Int.sq_nonneg _
  rw [cauchySchwarzIdentity] at h
  omega

/-! ## Prime residues and cosets

A list with no repetitions represents the subgroup. Closure and the identity
suffice, since multiplication by any nonzero residue is injective.
-/

def Prime (q : Nat) : Prop := 1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

section
variable {q : Nat} [NeZero q]

structure Subgroup (q : Nat) [NeZero q] where
  elems : List (Fin q)
  distinct : elems.Nodup
  one : 1 ∈ elems
  unit : ∀ x ∈ elems, x ≠ 0
  closed : ∀ x ∈ elems, ∀ y ∈ elems, x*y ∈ elems

def units (q : Nat) [NeZero q] := (List.finRange q).erase 0

@[simp] private theorem mem_units (x : Fin q) : x ∈ units q ↔ x ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    simp [units, (List.nodup_finRange q).not_mem_erase]
  · simp [units, List.mem_erase_of_ne hx, hx]

private theorem map_perm {l : List α} (hl : l.Nodup) (f : α → α)
    (inj : Function.Injective f) (into : ∀ x ∈ l, f x ∈ l) :
    (l.map f).Perm l := by
  have nd : (l.map f).Nodup := hl.map f (fun _ _ ne e => ne (inj e))
  have sub : l.map f ⊆ l := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact into y hy
  apply (List.perm_ext_iff_of_nodup nd hl).mpr
  intro x
  refine ⟨fun hx => sub hx, fun hx => ?_⟩
  by_cases h : x ∈ l.map f
  · exact h
  have bad := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset (l₂ := l) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact sub hy)
  simp at bad
  omega

private theorem coprime_inj {x : Fin q} (cop : Nat.Coprime q x.val) :
    Function.Injective (fun y : Fin q => y*x) := by
  intro a b hab
  have h : (a-b)*x = 0 := by grind
  have dv : q ∣ (a-b).val * x.val :=
    Nat.dvd_of_mod_eq_zero (Fin.val_eq_zero_iff.mpr h)
  have hz := Fin.val_eq_zero_iff.mp
    (Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_right dv) (a-b).isLt)
  grind

private theorem mul_inj (hq : Prime q) {x : Fin q} (hx : x ≠ 0) :
    Function.Injective (fun y : Fin q => y*x) := by
  apply coprime_inj
  · rcases hq.2 _ (Nat.gcd_dvd_left q x.val) with h | h
    · exact h
    have hd := Nat.gcd_dvd_right q x.val
    rw [h] at hd
    exact False.elim (hx (Fin.val_eq_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt hd x.isLt)))

private theorem mul_ne (hq : Prime q) {x y : Fin q} (hx : x ≠ 0) (hy : y ≠ 0) :
    x*y ≠ 0 := fun h => hx (mul_inj hq hy (a₁ := x) (a₂ := 0) (by simpa [Fin.zero_mul] using h))

def coset (H : Subgroup q) (x : Fin q) := H.elems.map (· * x)

private theorem coset_mem (H : Subgroup q) (x : Fin q) : x ∈ coset H x :=
  List.mem_map.mpr ⟨1,H.one,Fin.one_mul x⟩

private theorem coset_perm (hq : Prime q) (H : Subgroup q) {x y : Fin q}
    (hy : y ∈ coset H x) : (coset H y).Perm (coset H x) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  have hp := map_perm H.distinct (· * a) (mul_inj hq (H.unit a ha))
    (fun b hb => H.closed b hb a ha)
  have e := hp.map (· * x)
  simpa [coset, Function.comp_def, Fin.mul_assoc] using e

/-- Every nonzero residue occurs once. Each inner list is an actual H-coset. -/
structure CosetPartition (H : Subgroup q) (cs : List (List (Fin q))) : Prop where
  covers : cs.flatten.Perm (units q)
  orbit : ∀ c ∈ cs, ∀ x ∈ c, (coset H x).Perm c

private theorem partition_aux (hq : Prime q) (H : Subgroup q) (l : List (Fin q))
    (nd : l.Nodup) (nz : ∀ x ∈ l, x ≠ 0)
    (stable : ∀ x ∈ l, coset H x ⊆ l) :
    ∃ cs : List (List (Fin q)), cs.flatten.Perm l ∧
      ∀ c ∈ cs, ∀ x ∈ c, (coset H x).Perm c := by
  by_cases empty : l = []
  · exact ⟨[], by simp [empty], by simp⟩
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil l empty
  let c := coset H y
  let rest := l.filter (fun x => decide (x ∉ c))
  have mem (x) : x ∈ rest ↔ x ∈ l ∧ x ∉ c := by simp [rest]
  have shorter : rest.length < l.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨y, hy, by simp [c, coset_mem]⟩
  have nr : rest.Nodup := nd.filter _
  have nc : c.Nodup := H.distinct.map (· * y)
    (fun _ _ ne e => ne (mul_inj hq (nz y hy) e))
  have split : (c ++ rest).Perm l := by
    have disj : (c ++ rest).Nodup := List.nodup_append.mpr
      ⟨nc,nr,fun _ ha _ hb e => (mem _ |>.mp hb).2 (e ▸ ha)⟩
    apply (List.perm_ext_iff_of_nodup disj nd).mpr
    intro x
    rw [List.mem_append, mem]
    have sub : x ∈ c → x ∈ l := fun h => stable y hy h
    grind
  have closed : ∀ x ∈ rest, coset H x ⊆ rest := by
    intro x hx z hz
    obtain ⟨hl,hn⟩ := (mem x).mp hx
    refine (mem z).mpr ⟨stable x hl hz, fun h => hn ?_⟩
    have perm := (coset_perm hq H hz).symm.trans (coset_perm hq H h)
    exact perm.mem_iff.mp (coset_mem H x)
  obtain ⟨cs,cover,orb⟩ := partition_aux hq H rest nr
    (fun x hx => nz x ((mem x).mp hx).1) closed
  refine ⟨c :: cs, ?_, ?_⟩
  · rw [List.flatten_cons]
    exact (cover.append_left c).trans split
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact fun _ hx => coset_perm hq H hx
    · exact orb b hb
termination_by l.length
decreasing_by exact shorter

theorem cosetPartition_exists (hq : Prime q) (H : Subgroup q) :
    ∃ cs, CosetPartition H cs := by
  have stable : ∀ x ∈ units q, coset H x ⊆ units q := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (mem_units _).mpr (mul_ne hq (H.unit _ ha) ((mem_units _).mp hx))
  obtain ⟨cs,h₁,h₂⟩ := partition_aux hq H (units q) ((List.nodup_finRange q).erase _)
    (fun x hx => (mem_units x).mp hx) stable
  exact ⟨cs,h₁,h₂⟩

private theorem sum_translate (x : Fin q) (f : Fin q → Int) :
    isum (List.finRange q) (fun i => f (i+x)) = isum (List.finRange q) f := by
  rw [← sum_map (List.finRange q) (· + x) f]
  exact sum_perm (map_perm (List.nodup_finRange q) _ (by intro a b h; grind)
    (fun _ _ => List.mem_finRange _)) _

private theorem sum_units (f : Fin q → Int) :
    isum (units q) f = isum (List.finRange q) f - f 0 := by
  have h := sum_perm (List.perm_cons_erase (List.mem_finRange (0 : Fin q))) f
  rw [sum_cons] at h
  unfold units
  omega

private theorem sum_dilate (hq : Prime q) {a : Fin q} (ha : a ≠ 0) (f : Fin q → Int) :
    isum (units q) (fun i => f (i*a)) = isum (units q) f := by
  rw [← sum_map (units q) (· * a) f]
  exact sum_perm (map_perm ((List.nodup_finRange q).erase 0) _ (mul_inj hq ha)
    (fun _ hi => (mem_units _).mpr (mul_ne hq ((mem_units _).mp hi) ha))) _

/-- The coefficient identity of §6, tested against an arbitrary integer vector.
The diagonal contributes q-1. Every other difference has multiplicity t-1. -/
theorem cosetDifferences (hq : Prime q) {H : Subgroup q} {cs}
    (hc : CosetPartition H cs) (f : Fin q → Int) :
    isum cs (fun c => isum c (fun x => isum c (fun y => f (y-x)))) =
      (q - (H.elems.length : Int))*f 0 +
        ((H.elems.length : Int)-1)*isum (List.finRange q) f := by
  have changeVars (c) (h : c ∈ cs) (x) (hx : x ∈ c) :
      isum c (fun y => f (y-x)) = isum H.elems (fun a => f (x*(a-1))) := by
    rw [← sum_perm (hc.orbit c h x hx), coset, sum_map]
    apply sum_congr
    intro a _
    congr 1
    grind
  let F (a : Fin q) := isum (units q) (fun x => f (x*(a-1)))
  have diag : F 1 = ((q : Int)-1)*f 0 := by
    have eq : (units q).length = q-1 := by
      simp [units, List.length_erase_of_mem]
    have pos := hq.1
    simp only [F, Fin.sub_self, Fin.mul_zero, sum_const, eq]
    rw [Int.ofNat_sub (by omega)]
    rfl
  have other (a) (ha : a ∈ H.elems.erase 1) : F a = isum (units q) f := by
    have ne : a ≠ 1 := by
      intro e
      exact H.distinct.not_mem_erase (e ▸ ha)
    exact sum_dilate hq (show a-1 ≠ 0 by grind) f
  calc
    _ = isum cs (fun c => isum c (fun x => isum H.elems (fun a => f (x*(a-1))))) :=
      sum_congr fun c h => sum_congr (changeVars c h)
    _ = isum H.elems F := by
      rw [sum_flat, sum_perm hc.covers, sum_swap]
    _ = _ := by
      have len : ((H.elems.erase 1).length : Int) = (H.elems.length : Int)-1 := by
        have := List.length_pos_of_mem H.one
        rw [List.length_erase_of_mem H.one, Int.ofNat_sub (by omega)]
        rfl
      rw [sum_perm (List.perm_cons_erase H.one) F, sum_cons, diag, sum_congr other,
        sum_const, len, sum_units]
      grind

def cosetSum (c : List (Fin q)) (v : Fin q → Int) (i : Fin q) : Int :=
  isum c fun x => v (i+x)

def correlation (v : Fin q → Int) (z : Fin q) : Int :=
  isum (List.finRange q) fun i => v i * v (i+z)

private theorem correlation_zero (v : Fin q → Int) :
    correlation v 0 = energy (List.finRange q) v := by
  simp [correlation, energy, Int.pow_succ]

private theorem correlation_total (v : Fin q → Int) :
    isum (List.finRange q) (correlation v) = (isum (List.finRange q) v)^2 := by
  unfold correlation
  rw [sum_swap]
  have h (i : Fin q) : isum (List.finRange q) (fun z => v i * v (i+z)) =
      v i * isum (List.finRange q) v := by
    rw [sum_left, ← sum_translate i v]
    rw [show (fun z => v (i+z)) = (fun z => v (z+i)) by funext z; grind]
  simp only [h, sum_right, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem energy_expand (c : List (Fin q)) (v : Fin q → Int) :
    energy (List.finRange q) (cosetSum c v) =
      isum c (fun x => isum c (fun y => correlation v (y-x))) := by
  have row (i : Fin q) : cosetSum c v i ^ 2 =
      isum c (fun x => isum c (fun y => v (i+x)*v (i+y))) := by
    simp only [sum_left, sum_right, cosetSum, Int.pow_succ, Int.pow_zero, Int.one_mul]
  unfold energy
  simp only [row]
  rw [sum_swap]
  apply sum_congr
  intro x _
  rw [sum_swap]
  apply sum_congr
  intro y _
  unfold correlation
  rw [← sum_translate x (fun i => v i * v (i+(y-x)))]
  apply sum_congr
  intro i _
  rw [show i+x+(y-x) = i+y by grind]

theorem cosetOrthogonality (hq : Prime q) {H : Subgroup q} {cs}
    (hc : CosetPartition H cs) (v : Fin q → Int) :
    isum cs (fun c => energy (List.finRange q) (cosetSum c v)) =
      (q - (H.elems.length : Int))*energy (List.finRange q) v +
        ((H.elems.length : Int)-1)*(isum (List.finRange q) v)^2 := by
  simp only [energy_expand, cosetDifferences hq hc, correlation_zero, correlation_total]

/-! ## The centered interval and prime exclusion -/

private def indicator (R : Nat) (i : Fin q) : Int := if i.val < R then 1 else 0

section
omit [NeZero q]

private theorem count_interval (R : Nat) (hR : R ≤ q) :
    isum (List.finRange q) (indicator R) = R := by
  induction q generalizing R with
  | zero => simp [show R = 0 by omega, List.finRange]
  | succ n ih =>
    cases R with
    | zero => unfold indicator; simp [sum_const]
    | succ R =>
      rw [List.finRange_succ, sum_cons, sum_map]
      have eq : (fun i : Fin n => indicator (R+1) i.succ) = indicator R := by
        funext i
        simp [indicator]
      rw [eq, ih R (by omega)]
      simp [indicator, Int.add_comm]

def centered (R : Nat) (i : Fin q) : Int := q * indicator R i - R

theorem centered_sum (R : Nat) (hR : R ≤ q) :
    isum (List.finRange q) (centered R) = 0 := by
  unfold centered
  rw [sum_sub, sum_left, count_interval R hR, sum_const, List.length_finRange]
  omega

theorem centered_energy (R : Nat) (hR : R ≤ q) :
    energy (List.finRange q) (centered R) = (q : Int)*R*(q-R) := by
  have row (i : Fin q) : centered R i ^ 2 =
      ((q : Int)^2-2*q*R)*indicator R i + (R : Int)^2 := by
    unfold centered indicator
    split <;> grind
  simp only [energy, row, sum_add, sum_left, sum_const, count_interval R hR,
    List.length_finRange]
  grind

end

/-- The avoided cyclic interval is open, so equality at either endpoint is allowed. -/
def Avoids (R : Nat) (c : List (Fin q)) : Prop :=
  ∀ x ∈ c, R ≤ min x.val (q-x.val)

private theorem missed_interval (R : Nat) (x : Fin q) (hx : R ≤ min x.val (q-x.val)) :
    correlation (centered R) x = -(q : Int)*R^2 := by
  have row (i : Fin q) : centered R i * centered R (i+x) =
      (-(q : Int)*R)*indicator R i - (R : Int)*centered R (i+x) := by
    by_cases hi : i.val < R
    · have out : ¬ (i+x).val < R := by
        rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [centered, indicator, ite_eq_left hi, ite_eq_right out]
      grind
    · unfold centered
      rw [show indicator R i = 0 by simp [indicator, hi]]
      grind
  have hR : R ≤ q := by omega
  simp only [correlation, row, sum_sub, sum_left, count_interval R hR,
    sum_translate x (centered R), centered_sum R hR]
  grind

theorem avoided_dot {R : Nat} {c : List (Fin q)} (avoid : Avoids R c) :
    dot (List.finRange q) (centered R) (cosetSum c (centered R)) =
      -(q : Int)*c.length*R^2 := by
  unfold dot cosetSum
  simp only [← sum_left]
  rw [sum_swap]
  change isum c (correlation (centered R)) = _
  rw [sum_congr (fun x hx => missed_interval R x (avoid x hx)), sum_const]
  grind

omit [NeZero q] in
private theorem energy_le_total {cs : List (List (Fin q))} {c} (hc : c ∈ cs)
    (v : Fin q → Int) : energy (List.finRange q) (cosetSum c v) ≤
      isum cs (fun b => energy (List.finRange q) (cosetSum b v)) := by
  rw [sum_perm (List.perm_cons_erase hc), sum_cons]
  exact Int.le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Int.sq_nonneg _)

private theorem cancel_interval {Q T R : Int} (hq : 0 < Q) (hr : 0 < R)
    (h : (-Q*T*R^2)^2 ≤ Q*R*(Q-R)*((Q-T)*(Q*R*(Q-R)))) :
    (T*R)^2 ≤ (Q-T)*(Q-R)^2 := by
  have pos := Int.mul_pos hq hr
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pos pos)
  grind

/-- Uniform in the seed. The partition used here is constructed from H. -/
theorem primeCosetExclusion (hq : Prime q) (H : Subgroup q) {a : Fin q} (ha : a ≠ 0)
    {R : Nat} (avoid : Avoids R (coset H a)) :
    ((H.elems.length : Int)*R)^2 ≤ (q-(H.elems.length : Int))*((q : Int)-R)^2 := by
  obtain ⟨cs,part⟩ := cosetPartition_exists hq H
  obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp (part.covers.mem_iff.mpr ((mem_units a).mpr ha))
  have perm := part.orbit c hc a hm
  have len : c.length = H.elems.length := by simpa [coset] using perm.length_eq.symm
  have hav : Avoids R c := fun x hx => avoid x (perm.mem_iff.mpr hx)
  have hR : R ≤ q := by have := hav a hm; omega
  by_cases zero : R = 0
  · have bound := H.distinct.length_le_of_subset (l₂ := List.finRange q)
      (fun {_} _ => List.mem_finRange _)
    rw [List.length_finRange] at bound
    simp only [zero, Int.natCast_zero, Int.mul_zero, Int.sub_zero, Int.zero_pow (by decide : 2 ≠ 0)]
    exact Int.mul_nonneg (by omega) (Int.sq_nonneg _)
  have e := energy_le_total hc (centered R)
  rw [cosetOrthogonality hq part, centered_sum R hR, centered_energy R hR] at e
  have h := Int.le_trans (cauchySchwarz (List.finRange q) (centered R)
    (cosetSum c (centered R))) (Int.mul_le_mul_of_nonneg_left e
      (sum_nonneg fun _ _ => Int.sq_nonneg _))
  rw [avoided_dot hav, len, centered_energy R hR] at h
  apply cancel_interval (by have := hq.1; omega) (by omega)
  simpa using h

theorem primeOrderExclusion (hq : Prime q) (H : Subgroup q) {t R : Nat}
    (size : H.elems.length = t) (avoid : Avoids R H.elems) :
    ((t : Int)*R)^2 ≤ (q-(t : Int))*((q : Int)-R)^2 := by
  subst t
  apply primeCosetExclusion hq H (H.unit 1 H.one)
  simpa [coset, Fin.mul_one] using avoid

end

/-! ## Full fibres (§4)

Phases can be arbitrary natural representatives, for example a*p^j.
The orbit hypothesis says exactly that it contains all lifts of each phase.
-/

def distMod (n q : Nat) := min (n % q) (q - n % q)

def FullFibres (phase : Nat → Nat) (d b : Nat) : Prop :=
  ∀ k i, i < d → ∃ j, phase j % (d*b) = phase k % b + i*b

private theorem dist_scale (g n q : Nat) :
    distMod (g*n) (g*q) = g*distMod n q := by
  unfold distMod
  rw [Nat.mul_mod_mul_left, ← Nat.mul_sub]
  by_cases h : n%q ≤ q-n%q
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left _ h)]
  · have h' : q-n%q ≤ n%q := by omega
    rw [Nat.min_eq_right h', Nat.min_eq_right (Nat.mul_le_mul_left _ h')]

private theorem dist_lower {e b : Nat} (he : 0 < e) (hb : 0 < b) (n : Nat) :
    distMod n b ≤ distMod n (e*b) := by
  have h := Nat.div_add_mod' (n % (e*b)) b
  rw [Nat.mod_mul_left_mod] at h
  have lt := Nat.mod_lt n (Nat.mul_pos he hb)
  have le := Nat.mul_le_mul_right b ((Nat.div_lt_iff_lt_mul hb).mpr lt)
  rw [Nat.succ_mul] at le
  unfold distMod
  omega

private theorem affine_onto {e u : Nat} (he : 0 < e) (cop : Nat.Coprime u e)
    (s t : Nat) (ht : t < e) : ∃ i, i < e ∧ (s+i*u)%e = t := by
  letI : NeZero e := ⟨by omega⟩
  let x : Fin e := ⟨u%e, Nat.mod_lt _ he⟩
  let a : Fin e := ⟨s%e, Nat.mod_lt _ he⟩
  have hx : Nat.Coprime e x.val := by
    change Nat.Coprime e (u%e)
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact cop.symm
  let f (i : Fin e) := a + i*x
  have inj : Function.Injective f := by
    intro i j h
    unfold f at h
    apply coprime_inj hx
    grind
  have perm := map_perm (List.nodup_finRange e) f inj (fun _ _ => List.mem_finRange _)
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange ⟨t,ht⟩))
  refine ⟨i.val, i.isLt, ?_⟩
  have eq := congrArg Fin.val hi
  change (s%e + i.val*(u%e)%e)%e = t at eq
  rwa [Nat.mod_add_mod, Nat.mul_mod_mod, Nat.add_mod_mod] at eq

private theorem nearest_lift {e b u : Nat} (he : 0 < e) (hb : 0 < b)
    (cop : Nat.Coprime u e) (r : Nat) :
    ∃ i, i < e ∧ distMod (u*(r+i*b)) (e*b) = distMod (u*r) b := by
  let t := if 2*(u*r%b) ≤ b then 0 else e-1
  have ht : t < e := by unfold t; split <;> omega
  obtain ⟨i,hi,eq⟩ := affine_onto he cop (u*r/b) t ht
  refine ⟨i,hi,?_⟩
  have splitLift := Nat.div_add_mod' (u*(r+i*b) % (e*b)) b
  rw [Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, Nat.mul_add, ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ hb, Nat.mul_comm u i, eq, Nat.add_mul_mod_self_right] at splitLift
  have low := dist_lower he hb (u*(r+i*b))
  have base : u*(r+i*b)%b = u*r%b := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  unfold distMod at *
  rw [base] at low
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm u i] at low ⊢
  unfold t at splitLift
  split at splitLift
  · rw [Nat.zero_mul] at splitLift
    omega
  · rw [Nat.sub_mul, Nat.one_mul] at splitLift
    have := Nat.le_mul_of_pos_left b he
    omega

/-- Equation (3) for a fixed multiplier, with a witness over every base phase. -/
theorem fullLiftDistance {phase : Nat → Nat} {d b : Nat} (hd : 0 < d) (hb : 0 < b)
    (full : FullFibres phase d b) (m k : Nat) :
    let g := m.gcd d
    let cost := g * distMod (m/g * phase k) b
    cost ≤ distMod (m * phase k) (d*b) ∧
      ∃ j, distMod (m * phase j) (d*b) = cost := by
  intro g cost
  let u := m/g
  let e := d/g
  have gm : g*u = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)
  have gd : g*e = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)
  have he : 0 < e := by
    cases h : e with
    | zero => simp [h] at gd; omega
    | succ => omega
  have scale (x) : distMod (m*x) (d*b) = g*distMod (u*x) (e*b) := by
    rw [← dist_scale, ← Nat.mul_assoc, gm, ← Nat.mul_assoc, gd]
  constructor
  · rw [scale]
    exact Nat.mul_le_mul_left g (dist_lower he hb _)
  · have cop : Nat.Coprime u e := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd)
    obtain ⟨i,hi,hit⟩ := nearest_lift he hb cop (phase k % b)
    obtain ⟨j,hj⟩ := full k i (Nat.lt_of_lt_of_le hi (Nat.div_le_self _ _))
    refine ⟨j, ?_⟩
    calc
      _ = distMod (m*(phase k % b+i*b)) (d*b) := by
        unfold distMod
        rw [← hj, Nat.mul_mod_mod]
      _ = cost := by
        rw [scale, hit]
        unfold cost distMod u
        rw [Nat.mul_mod_mod]

/-- An attained minimum over eligible multipliers and all forward shifts. -/
def RunningMinimum (p B : Nat) (price : Nat → Nat → Nat) (z : Nat) : Prop :=
  (∀ m, m ≤ B → m%p ≠ 0 → ∀ j, z ≤ price m j) ∧
  ∃ m, m ≤ B ∧ m%p ≠ 0 ∧ ∃ j, price m j = z

/-- Both prices have denominator d*b. In particular the reduced multiplier
downstairs carries the square of the common factor. -/
theorem fullLiftScore {phase : Nat → Nat} {d b : Nat} (hd : 0 < d) (hb : 0 < b)
    (full : FullFibres phase d b) (p B z : Nat) :
    RunningMinimum p B (fun m j => m * distMod (m*phase j) (d*b)) z ↔
    RunningMinimum p B (fun m j =>
      let g := m.gcd d
      g^2 * (m/g * distMod (m/g*phase j) b)) z := by
  have scale (m x : Nat) : (m.gcd d)^2*(m/(m.gcd d)*x) = m*(m.gcd d*x) := by
    have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)
    calc
      _ = (m.gcd d*(m/(m.gcd d)))*(m.gcd d*x) := by rw [Nat.pow_two]; ac_rfl
      _ = _ := by rw [e]
  simp only [scale]
  constructor
  · rintro ⟨lo,m,hm,ok,j,eq⟩
    have lower (n) (hn : n ≤ B) (hnp : n%p ≠ 0) (k) :
        z ≤ n*(n.gcd d*distMod (n/(n.gcd d)*phase k) b) := by
      obtain ⟨i,hi⟩ := (fullLiftDistance hd hb full n k).2
      rw [← hi]
      exact lo n hn hnp i
    refine ⟨lower,m,hm,ok,j, Nat.le_antisymm ?_ (lower m hm ok j)⟩
    rw [← eq]
    exact Nat.mul_le_mul_left _ (fullLiftDistance hd hb full m j).1
  · rintro ⟨lo,m,hm,ok,j,eq⟩
    obtain ⟨i,hi⟩ := (fullLiftDistance hd hb full m j).2
    exact ⟨fun n hn hn' k => Nat.le_trans (lo n hn hn' k)
      (Nat.mul_le_mul_left _ (fullLiftDistance hd hb full n k).1),
      m,hm,ok,i, (congrArg (m * ·) hi).trans eq⟩

private theorem cancel_mod {q a x y : Nat} (hq : 0 < q) (ha : Nat.Coprime a q)
    (h : x*a%q = y*a%q) : x%q = y%q := by
  letI : NeZero q := ⟨by omega⟩
  let residue (n : Nat) : Fin q := ⟨n%q, Nat.mod_lt n hq⟩
  have cop : Nat.Coprime q (residue a).val := by
    change Nat.Coprime q (a%q)
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact ha.symm
  suffices residue x = residue y from congrArg Fin.val this
  apply coprime_inj cop
  apply Fin.ext
  exact (Nat.mul_mod x a q).symm.trans (h.trans (Nat.mul_mod y a q))

/-- An order of d*t upstairs and a return at t downstairs fill every fibre. -/
theorem fibres_of_order {p a t d b : Nat} (hd : 0 < d) (hb : 1 < b) (ht : 0 < t)
    (seed : Nat.Coprime a (d*b)) (unit : Nat.Coprime p (d*b))
    (down : p^t % b = 1) (order : ∀ n, p^n % (d*b) = 1 ↔ d*t ∣ n) :
    FullFibres (fun j => p^j*a) d b := by
  intro k i hi
  let q := d*b
  have hq : 1 < q := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_left _ hd)
  let r (x : Fin d) := p^(x.val*t+k)*a % q
  have same (x : Fin d) : r x % b = p^k*a % b := by
    unfold r q
    rw [Nat.mod_mul_left_mod, Nat.pow_add, Nat.mul_comm x.val, Nat.pow_mul, Nat.mul_assoc,
      ← Nat.mod_mul_mod, Nat.pow_mod, down, Nat.one_pow, Nat.mod_eq_of_lt hb, Nat.one_mul]
  have diff (x y : Fin d) (lt : x.val < y.val) (e : r x = r y) : False := by
    let n := (y.val-x.val)*t
    let z := p^(x.val*t+k)*a
    have eq : p^n*z%q = 1*z%q := by
      unfold z
      rw [Nat.one_mul, ← Nat.mul_assoc, ← Nat.pow_add,
        show n+(x.val*t+k) = y.val*t+k by
          unfold n
          rw [← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]]
      exact e.symm
    have ret := cancel_mod (by omega : 0 < q) ((unit.pow_left _).mul_left seed) eq
    rw [Nat.mod_eq_of_lt hq] at ret
    have dv := Nat.dvd_of_mul_dvd_mul_right ht ((order n).mp ret)
    have := Nat.le_of_dvd (by omega : 0 < y.val-x.val) dv
    omega
  let f (x : Fin d) : Fin d :=
    ⟨r x/b, (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (Nat.mod_lt _ (by omega : 0 < q))⟩
  have split (x) : r x = p^k*a%b + (f x).val*b := by
    rw [← same x, Nat.mul_comm]
    exact (Nat.mod_add_div _ _).symm
  have inj : Function.Injective f := by
    intro x y eq
    have h : r x = r y := by rw [split x, split y, eq]
    apply Fin.ext
    rcases Nat.lt_trichotomy x.val y.val with lt | he | gt
    · exact False.elim (diff x y lt h)
    · exact he
    · exact False.elim (diff y x gt h.symm)
  have perm := map_perm (List.nodup_finRange d) f inj (fun _ _ => List.mem_finRange _)
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange ⟨i,hi⟩))
  exact ⟨x.val*t+k, (split x).trans (by rw [hx])⟩

/-- An expanding affine return on a bounded tail must fix its initial value. -/
private theorem fixed_return (x : Nat → Nat) (P : Nat → Prop) (s b D c : Nat)
    (big : 1 < D) (bound : ∀ i, x i < b)
    (step : ∀ i, P i → P (i+s) ∧ x (i+s)+c = D*x i) (i : Nat) (h : P i) :
    x (i+s) = x i := by
  suffices ∀ n j k, P j → P k → x j < x k → n + x k ≤ b + x j by
    have hj := (step i h).1
    have h₁ := this b i (i+s) h hj
    have h₂ := this b (i+s) i hj h
    omega
  intro n
  induction n with
  | zero => intro j k _ _ _; have := bound k; omega
  | succ n ih =>
    intro j k hj hk lt
    obtain ⟨hj',ej⟩ := step j hj
    obtain ⟨hk',ek⟩ := step k hk
    have le := Nat.mul_le_mul_right (x k - x j) big
    rw [Nat.succ_mul, Nat.one_mul, Nat.mul_sub] at le
    have := ih (j+s) (k+s) hj' hk' (by omega)
    omega

/-- If all phases avoid the open 3/16 hole, a double forces 0011 or
1100 forever. In the absence of a double the digits alternate. -/
theorem binaryReturn {x : Nat → Nat} {b : Nat} (bound : ∀ i, x i < b)
    (step : ∀ i, x (i+1) = 2*x i % b)
    (safe : ∀ i, 3*b ≤ 16*min (x i) (b-x i)) :
    ∃ i, x (i+4) = x i := by
  have branch (i) : (2*x i < b ∧ x (i+1) = 2*x i) ∨
      (b ≤ 2*x i ∧ x (i+1)+b = 2*x i) := by
    have := bound i
    rw [step]
    by_cases h : 2*x i < b
    · exact Or.inl ⟨h,Nat.mod_eq_of_lt h⟩
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have next (i) : (2*x (i+1) < b ∧ x (i+2) = 2*x (i+1)) ∨
      (b ≤ 2*x (i+1) ∧ x (i+2)+b = 2*x (i+1)) := branch (i+1)
  have edge (i) : 4*x i ≠ b := by
    have := branch i
    have := next i
    have := safe (i+2)
    have := bound i
    omega
  have two (i) :
      (4*x i < b → 3*b ≤ 4*x (i+2) ∧ x (i+2) = 4*x i) ∧
      (3*b ≤ 4*x i → 4*x (i+2) < b ∧ x (i+2)+3*b = 4*x i) := by
    have := branch i
    have := next i
    have := edge (i+2)
    have := bound i
    have := safe i
    have := safe (i+1)
    have := safe (i+2)
    omega
  by_cases double : ∃ i, 4*x i < b
  · obtain ⟨i,hi⟩ := double
    refine ⟨i, fixed_return x (fun j => 4*x j < b) 4 b 16 (3*b) (by decide)
      bound ?_ i hi⟩
    intro j hj
    obtain ⟨high,eq⟩ := (two j).1 hj
    obtain ⟨low,eq'⟩ := (two (j+2)).2 high
    change x (j+4)+3*b = 4*x (j+2) at eq'
    exact ⟨low,by omega⟩
  have mid (i) : b ≤ 4*x i ∧ 4*x i < 3*b := by
    have h₁ : ¬4*x i < b := fun h => double ⟨i,h⟩
    have h₂ : ¬4*x (i+2) < b := fun h => double ⟨i+2,h⟩
    have := two i
    omega
  have alt (i) : (2*x i < b → b ≤ 2*x (i+1)) ∧ (b ≤ 2*x i → 2*x (i+1) < b) := by
    have := mid i
    have := branch i
    omega
  obtain ⟨i,hi⟩ : ∃ i, 2*x i < b := by
    by_cases h : 2*x 0 < b
    · exact ⟨0,h⟩
    · exact ⟨1,(alt 0).2 (by omega)⟩
  have pair (j) (hj : 2*x j < b) : 2*x (j+2) < b ∧ x (j+2)+b = 4*x j := by
    have h := (alt j).1 hj
    have := branch j
    have := next j
    exact ⟨(alt (j+1)).2 h, by omega⟩
  have fix := fixed_return x (fun j => 2*x j < b) 2 b 4 b (by decide) bound pair
  exact ⟨i, (fix (i+2) (pair i hi).1).trans (fix i hi)⟩

theorem binaryStrictHit {phase : Nat → Nat} {d b : Nat} (hd : 0 < d) (hb : 0 < b)
    (full : FullFibres phase d b)
    (step : ∀ i, phase (i+1)%b = 2*(phase i%b)%b)
    (long : ∀ i, phase (i+4)%b ≠ phase i%b) :
    ∃ j, 16*d*distMod (phase j) (d*b) < 3*(d*b) := by
  by_cases hit : ∃ k, 16*distMod (phase k) b < 3*b
  · obtain ⟨k,hk⟩ := hit
    obtain ⟨j,eq⟩ := (fullLiftDistance hd hb full 1 k).2
    simp at eq
    refine ⟨j, ?_⟩
    rw [eq, Nat.mul_comm 16, Nat.mul_assoc, Nat.mul_left_comm 3]
    exact Nat.mul_lt_mul_of_pos_left hk hd
  · have safe (i) : 3*b ≤ 16*distMod (phase i) b :=
      Nat.le_of_not_lt (fun h => hit ⟨i,h⟩)
    obtain ⟨i,hi⟩ := binaryReturn (x := fun i => phase i%b)
      (fun _ => Nat.mod_lt _ hb) step safe
    exact False.elim (long i hi)

/-- Order-based form of the strict binary estimate, valid for any full
lift with downstairs period greater than four. -/
theorem binaryOrderHit {a t d b : Nat} (hd : 0 < d) (hb : 1 < b) (ht : 4 < t)
    (seed : Nat.Coprime a (d*b)) (unit : Nat.Coprime 2 (d*b))
    (down : ∀ n, 2^n % b = 1 ↔ t ∣ n)
    (up : ∀ n, 2^n % (d*b) = 1 ↔ d*t ∣ n) :
    ∃ j, 16*d*distMod (2^j*a) (d*b) < 3*(d*b) := by
  have full := fibres_of_order hd hb (by omega : 0 < t) seed unit
    ((down t).mpr (Nat.dvd_refl _)) up
  apply binaryStrictHit hd (by omega) full
  · intro i
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_mod_mod]
  · intro i eq
    have cop := ((unit.pow_left i).mul_left seed).coprime_dvd_right (Nat.dvd_mul_left b d)
    have ret : 2^4 % b = 1 % b := by
      apply cancel_mod (by omega) cop
      rw [Nat.one_mul, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm 4]
      exact eq
    rw [Nat.mod_eq_of_lt hb] at ret
    exact Nat.not_le_of_lt ht (Nat.le_of_dvd (by decide : 0 < 4) ((down 4).mp ret))

/-! ## Integer cell tests and the elementary prefix count (§§5–6) -/

/-- Twice the signed midpoint error, with denominators cleared. -/
def midpointError (i j m D : Int) := (2*i+1)*m - 2*j*D

def cellMeets (i j m D u v : Int) : Prop :=
  v*m*((midpointError i j m D).natAbs - m) < 2*u*D

def cellInside (i j m D u v : Int) : Prop :=
  v*m*((midpointError i j m D).natAbs + m) < 2*u*D

/-- For intersection, the left endpoint lies below the upper edge and
the right endpoint lies above the lower edge. -/
theorem cellMeets_iff (i j m D u v : Int) (hm : 0 < m) (hv : 0 < v) :
    cellMeets i j m D u v ↔
    v*m*(i*m-j*D) < u*D ∧ v*m*(j*D-(i+1)*m) < u*D := by
  have pos := Int.mul_pos hv hm
  have a := Int.natAbs_eq (midpointError i j m D)
  have h₁ : v*m*midpointError i j m D ≤ v*m*(midpointError i j m D).natAbs :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h₂ : v*m*(-midpointError i j m D) ≤ v*m*(midpointError i j m D).natAbs :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold cellMeets
  unfold midpointError at *
  grind

theorem cellInside_iff (i j m D u v : Int) (hm : 0 < m) (hv : 0 < v) :
    cellInside i j m D u v ↔
    v*m*((i+1)*m-j*D) < u*D ∧ v*m*(j*D-i*m) < u*D := by
  have pos := Int.mul_pos hv hm
  have a := Int.natAbs_eq (midpointError i j m D)
  have h₁ : v*m*midpointError i j m D ≤ v*m*(midpointError i j m D).natAbs :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h₂ : v*m*(-midpointError i j m D) ≤ v*m*(midpointError i j m D).natAbs :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold cellInside
  unfold midpointError at *
  grind

/-- A hole of diameter at most one cell can meet at most two consecutive cells. -/
theorem twoSubcells {i k j m D u v : Int} (hm : 0 < m) (hv : 0 < v)
    (short : 2*u*D ≤ v*m*m) (hi : cellMeets i j m D u v) (hk : cellMeets k j m D u v) :
    i < k+2 := by
  have a := ((cellMeets_iff _ _ _ _ _ _ hm hv).mp hi).1
  have b := ((cellMeets_iff _ _ _ _ _ _ hm hv).mp hk).2
  apply Int.lt_of_mul_lt_mul_left (a := v*m*m) _ (Int.le_of_lt (Int.mul_pos (Int.mul_pos hv hm) hm))
  grind

/-- With coordinates in units of 1/G and m,n ≤ M, consecutive distinct
centers are at least gap apart whenever M²*gap ≤ G. -/
theorem gridGap {x y a b m n M gap G : Int}
    (hm : 0 < m) (hn : 0 < n) (lm : m ≤ M) (ln : n ≤ M)
    (hg : 0 < gap) (scale : M*M*gap ≤ G)
    (hx : x*m = a*G) (hy : y*n = b*G) (lt : x < y) :
    gap ≤ y-x := by
  have pos := Int.mul_pos hm hn
  have big := Int.mul_pos (Int.mul_pos (Int.lt_of_lt_of_le hm lm)
    (Int.lt_of_lt_of_le hm lm)) hg
  have eq : m*n*(y-x) = (b*m-a*n)*G := by grind
  have det : 1 ≤ b*m-a*n := by
    have p := Int.mul_pos pos (show 0 < y-x by omega)
    by_cases h : 1 ≤ b*m-a*n
    · exact h
    have := Int.mul_le_mul_of_nonneg_right (show b*m-a*n ≤ 0 by omega) (show 0 ≤ G by omega)
    rw [Int.zero_mul] at this
    omega
  apply Int.le_of_mul_le_mul_left _ pos
  have le₁ := Int.mul_le_mul_of_nonneg_right lm (show 0 ≤ n by omega)
  have le₂ := Int.mul_le_mul_of_nonneg_left ln (show 0 ≤ M by omega)
  have le₃ := Int.mul_le_mul_of_nonneg_right (Int.le_trans le₁ le₂) (show 0 ≤ gap by omega)
  have le₄ := Int.mul_le_mul_of_nonneg_right det (show 0 ≤ G by omega)
  rw [Int.one_mul] at le₄
  omega

/-- Telescope a sorted list of N+1 centers in an enlarged prefix. With
M = p^(s+1), the width allowance is 2*p² gaps. -/
theorem prefixPacking (x : Nat → Int) (N p : Nat) (gap : Int) (hg : 0 < gap)
    (sep : ∀ i, i < N → gap ≤ x (i+1)-x i)
    (width : x N - x 0 ≤ (2*(p : Int)^2)*gap) :
    N+1 ≤ 1+2*p^2 := by
  have tel (k : Nat) (hk : k ≤ N) : (k : Int)*gap ≤ x k-x 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := sep k hk
      have prev := ih (by omega)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have h : (N : Int) ≤ 2*(p : Int)^2 := Int.le_of_mul_le_mul_right
    (Int.le_trans (tel N (Nat.le_refl _)) width) hg
  rw [← Int.natCast_pow] at h
  omega

private def pack {m n : Nat} (x : Fin m) (y : Fin n) : Fin (m*n) :=
  ⟨x.val*n + y.val, by
    have := Nat.mul_le_mul_right n x.isLt
    rw [Nat.succ_mul] at this
    omega⟩

private theorem pack_eq {m n : Nat} {x x' : Fin m} {y y' : Fin n}
    (h : pack x y = pack x' y') : x = x' ∧ y = y' := by
  have e := congrArg Fin.val h
  change x.val*n+y.val = x'.val*n+y'.val at e
  have f := congrArg (· % n) e
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt y'.isLt] at f
  have g : x.val*n = x'.val*n := by omega
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) g),Fin.ext f⟩

/-- Label a newly bad word by its old prefix, ending band, and sorted
center number. For each label the cell index determines the word. Two
meeting cells with the same parity are identical. -/
theorem suffixLossCount {old lost p L : Nat}
    (pre : Fin lost → Fin old) (band : Fin lost → Fin L)
    (center : Fin lost → Fin (1+2*p^2)) (cell : Fin lost → Nat)
    (unique : ∀ i j, pre i = pre j → band i = band j → center i = center j →
      cell i = cell j → i = j)
    (near : ∀ i j, pre i = pre j → band i = band j → center i = center j →
      cell i < cell j + 2) :
    lost ≤ 2*(1+2*p^2)*L*old := by
  let parity (i : Fin lost) : Fin 2 := ⟨cell i % 2, by omega⟩
  let code (i : Fin lost) := pack (pack (pack (parity i) (center i)) (band i)) (pre i)
  have inj : Function.Injective code := by
    intro i j h
    obtain ⟨e,hp⟩ := pack_eq h
    obtain ⟨e,hb⟩ := pack_eq e
    obtain ⟨e,hc⟩ := pack_eq e
    have := near i j hp hb hc
    have := near j i hp.symm hb.symm hc.symm
    have eq : cell i % 2 = cell j % 2 := congrArg Fin.val e
    exact unique i j hp hb hc (by omega)
  have nd : ((List.finRange lost).map code).Nodup :=
    (List.nodup_finRange lost).map code (fun _ _ ne e => ne (inj e))
  simpa using nd.length_le_of_subset (l₂ := List.finRange (2*(1+2*p^2)*L*old))
    (fun {_} _ => List.mem_finRange _)

/-! ## Finite threshold certificates (§6)

The graph statements use finite walks only. The correspondence between
itineraries and a real survivor set is separate from these certificates.
-/

structure Endpoint where
  num : Nat
  den : Nat
  positive : 0 < den

def Endpoint.same (x y : Endpoint) : Prop := x.num*y.den = y.num*x.den

def Endpoint.before (x y : Endpoint) : Prop := x.num*y.den < y.num*x.den

def Endpoint.image (p : Nat) (x : Endpoint) : Endpoint :=
  ⟨p*x.num % x.den, x.den, x.positive⟩

theorem Endpoint.same_image {x y : Endpoint} (h : x.same y) (p : Nat) :
    (x.image p).same (y.image p) := by
  unfold same at h
  change (p*x.num%x.den)*y.den = (p*y.num%y.den)*x.den
  rw [← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right, Nat.mul_assoc,
    Nat.mul_assoc p, h, Nat.mul_comm x.den]

def Listed (marks : List Endpoint) (x : Endpoint) : Prop := ∃ y ∈ marks, x.same y

structure MarkCertificate (p : Nat) (safe : Endpoint → Prop)
    (boundary marks : List Endpoint) : Prop where
  ordered : marks.Pairwise Endpoint.before
  endpoints : ∀ x ∈ boundary, Listed marks x
  cuts : ∀ k ≤ p, ∀ x : Endpoint, x.num*p = k*x.den → safe x → Listed marks x
  closed : ∀ x ∈ marks, safe (x.image p) → Listed marks (x.image p)

theorem markForward {p : Nat} {safe : Endpoint → Prop} {boundary marks : List Endpoint}
    (cert : MarkCertificate p safe boundary marks)
    (respect : ∀ x y, Endpoint.same x y → safe x → safe y)
    {x : Endpoint} (marked : Listed marks x) (stays : safe (x.image p)) :
    Listed marks (x.image p) := by
  obtain ⟨y,hy,eq⟩ := marked
  have e := Endpoint.same_image eq p
  obtain ⟨z,hz,he⟩ := cert.closed y hy (respect _ _ e stays)
  refine ⟨z,hz,?_⟩
  unfold Endpoint.same at *
  apply Nat.eq_of_mul_eq_mul_right (y.image p).positive
  grind

/-- The list records successive destinations, omitting the initial vertex. -/
inductive Walk (edge : α → α → Prop) : α → List α → α → Prop
  | nil (x) : Walk edge x [] x
  | cons {x y z l} : edge x y → Walk edge y l z → Walk edge x (y::l) z

variable {edge : α → α → Prop} {x y z : α} {l r : List α}

theorem Walk.append (a : Walk edge x l y) (b : Walk edge y r z) :
    Walk edge x (l ++ r) z := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

def encodeLoops (l r : List α) : List Bool → List α
  | [] => []
  | b::bs => (if b then l ++ r else r ++ l) ++ encodeLoops l r bs

private theorem encode_inj (h : l ++ r ≠ r ++ l) (hl : 0 < l.length) :
    Function.Injective (encodeLoops l r) := by
  intro a b
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons b bs =>
      intro e
      have := congrArg List.length e
      cases b <;> simp only [encodeLoops, Bool.false_eq_true, ite_false, ite_true,
        List.length_append, List.length_nil] at this <;> omega
  | cons a as ih =>
    cases b with
    | nil =>
      intro e
      have := congrArg List.length e
      cases a <;> simp only [encodeLoops, Bool.false_eq_true, ite_false, ite_true,
        List.length_append, List.length_nil] at this <;> omega
    | cons b bs =>
      intro e
      rw [encodeLoops, encodeLoops] at e
      obtain ⟨eq,tail⟩ := List.append_inj e (by cases a <;> cases b <;> simp [Nat.add_comm])
      have : a = b := by cases a <;> cases b <;> simp_all [Ne.symm h]
      rw [this, ih tail]

/-- Two different initial edges on returns yield an injective encoding
of all bit strings, with a common length for each input length. -/
theorem branchCertificate (a : Walk edge x (y::l) x) (b : Walk edge x (z::r) x)
    (ne : y ≠ z) :
    ∃ D : Nat, 0 < D ∧ ∃ code : List Bool → List α, Function.Injective code ∧
      ∀ bits, Walk edge x (code bits) x ∧ (code bits).length = D*bits.length := by
  let D := (y::l).length + (z::r).length
  refine ⟨D, by simp [D]; omega, encodeLoops (y::l) (z::r), encode_inj (by simp [ne]) (by simp), ?_⟩
  intro bits
  induction bits with
  | nil => exact ⟨.nil _, by simp [encodeLoops]⟩
  | cons bit bs ih =>
    constructor
    · cases bit
      · exact (b.append a).append ih.1
      · exact (a.append b).append ih.1
    · rw [encodeLoops, List.length_append, ih.2, List.length_cons, Nat.mul_succ]
      cases bit <;> simp [D] <;> omega

/-- All edges increase rank weakly. At equal rank the next vertex is forced. -/
structure RankCertificate (edge : α → α → Prop) (rank : α → Nat) : Prop where
  mono : ∀ {x y}, edge x y → rank x ≤ rank y
  unique : ∀ {x y z}, edge x y → edge x z → rank y = rank x → rank z = rank x → y = z

def jumps (rank : α → Nat) (x : α) : List α → List (Nat × α)
  | [] => []
  | y::ys => if rank x = rank y then jumps rank y ys
      else (ys.length,y) :: jumps rank y ys

private theorem jump_bound (rank : α → Nat) (x : α) (l : List α) :
    ∀ a ∈ jumps rank x l, a.1 < l.length := by
  induction l generalizing x with
  | nil => simp [jumps]
  | cons y ys ih =>
    intro a ha
    rw [jumps] at ha
    have := ih y a
    simp only [List.length_cons]
    split at ha
    · exact Nat.lt_succ_of_lt (this ha)
    · rcases List.mem_cons.mp ha with rfl | mem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (this mem)

theorem rankLength {rank : α → Nat} (cert : RankCertificate edge rank)
    (w : Walk edge x l y) : rank x + (jumps rank x l).length ≤ rank y := by
  induction w with
  | nil => simp [jumps]
  | cons e _ ih =>
    have := cert.mono e
    rw [jumps]
    split
    · omega
    · rw [List.length_cons]; omega

/-- For fixed start and length only the strict jumps need recording.
Their number is bounded by the rank span independently of the length. -/
theorem rankDecode {rank : α → Nat} (cert : RankCertificate edge rank)
    (a : Walk edge x l y) (b : Walk edge x r z) (len : l.length = r.length)
    (same : jumps rank x l = jumps rank x r) : l = r := by
  induction a generalizing r z with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | @cons x u y us e w ih =>
    cases b with
    | nil => simp at len
    | @cons _ v _ vs f w' =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [jumps, jumps] at same
      split at same <;> split at same
      · rename_i hu hv
        have eq := cert.unique e f hu.symm hv.symm
        subst v
        rw [ih w' len same]
      · have h := jump_bound rank u us (vs.length,v) (by rw [same]; simp)
        omega
      · have h := jump_bound rank v vs (us.length,u) (by rw [← same]; simp)
        omega
      · obtain ⟨eq,tail⟩ := List.cons.inj same
        have uv : u = v := congrArg Prod.snd eq
        subst v
        rw [ih w' len tail]

theorem rankLoopUnique {rank : α → Nat} (cert : RankCertificate edge rank)
    (a : Walk edge x l x) (b : Walk edge x r x) (len : l.length = r.length) : l = r := by
  apply rankDecode cert a b len
  have empty {s} (h : Walk edge x s x) : jumps rank x s = [] := by
    have := rankLength cert h
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [empty a, empty b]

/-- The pure period with digits w[0..t) has numerator block p w 0 t
and denominator p^t - 1. Repeating it n times gives the cleared identity. -/
theorem periodicNumerator {p t : Nat} (hp : 1 < p) (w : Nat → Nat)
    (period : ∀ i, w (i+t) = w i) (n : Nat) :
    block p w 0 (t*n) * (p^t-1) = block p w 0 t * (p^(t*n)-1) := by
  have tail (k) : block p w t k = block p w 0 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [block, block, ih, Nat.add_comm t, period, Nat.zero_add]
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (t*n), splitBlock, Nat.zero_add, tail, Nat.pow_add]
    have h : p^t-1+1 = p^t := Nat.sub_add_cancel (Nat.pow_pos (by omega))
    have k : p^(t*n)-1+1 = p^(t*n) := Nat.sub_add_cancel (Nat.pow_pos (by omega))
    have g : p^t*p^(t*n)-1+1 = p^t*p^(t*n) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
    grind

def phasePrice (p a q m k : Nat) := m * distMod (m*p^k*a) q

theorem reduceShift {p q t : Nat} (ret : p^t % q = 1 % q) (a m k : Nat) :
    phasePrice p a q m k = phasePrice p a q m (k%t) := by
  have pw : (p^t)^(k/t) % q = 1 % q := by
    rw [Nat.pow_mod, ret, ← Nat.pow_mod, Nat.one_pow]
  have shift : p^k % q = p^(k%t) % q := by
    calc
      _ = p^(k%t+t*(k/t))%q := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pw, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_mod]
  have eq : m*p^k*a%q = m*p^(k%t)*a%q := by
    rw [Nat.mul_mod, Nat.mul_mod m, shift, ← Nat.mul_mod m, ← Nat.mul_mod]
  simp only [phasePrice, distMod, eq]

/-- A finite list of tests, with a strict attaining loss at M. -/
structure FirstLoss (p a q t u v M : Nat) : Prop where
  length : 0 < t
  period : p^t % q = 1 % q
  eligible : M%p ≠ 0
  hit : ∃ k : Fin t, v*phasePrice p a q M k.val < u*q
  earlier : ∀ m : Fin M, m.val%p ≠ 0 → ∀ k : Fin t, u*q ≤ v*phasePrice p a q m.val k.val

def Survives (p a q u v B : Nat) : Prop :=
  ∀ m, m ≤ B → m%p ≠ 0 → ∀ k, u*q ≤ v*phasePrice p a q m k

theorem firstLoss_iff {p a q t u v M : Nat} (cert : FirstLoss p a q t u v M) (B : Nat) :
    Survives p a q u v B ↔ B < M := by
  constructor
  · intro survives
    obtain ⟨k,hk⟩ := cert.hit
    exact Nat.lt_of_not_le (fun h => Nat.not_le_of_lt hk (survives M h cert.eligible k.val))
  · intro h m hm ok k
    rw [reduceShift cert.period]
    exact cert.earlier ⟨m,by omega⟩ ok ⟨k%t,Nat.mod_lt k cert.length⟩

/-- A complete nonempty list of candidate loops disappears at the
largest certified first loss. -/
theorem lastLoss_iff {p u v M : Nat} {loops : List α} {a q t loss : α → Nat}
    (cert : ∀ i ∈ loops, FirstLoss p (a i) (q i) (t i) u v (loss i))
    (upper : ∀ i ∈ loops, loss i ≤ M) (attain : ∃ i ∈ loops, loss i = M) (B : Nat) :
    (∃ i ∈ loops, Survives p (a i) (q i) u v B) ↔ B < M := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact Nat.lt_of_lt_of_le ((firstLoss_iff (cert i hi) B).mp h) (upper i hi)
  · intro h
    obtain ⟨i,hi,eq⟩ := attain
    exact ⟨i,hi,(firstLoss_iff (cert i hi) B).mpr (by omega)⟩

end ATG.Dynamics.OverlapExtinction
