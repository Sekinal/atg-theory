import Std

/-!
Finite certificates for the edge-support example in strike 01, §§3–4.
All indices start at zero. The two active marginals are rational. The
entropy maximum and its equality criterion are separate analytic statements.
-/
namespace ATG.Spectral.EdgeSupport

abbrev Row := Fin 3
abbrev Col := Fin 8
abbrev Graph := Row → Col → Prop
abbrev Triple := Row × Col × Row

/-! ## Finite sums and counts -/

def total {K : Type} [OfNat K 0] [Add K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + total (fun i => f i.succ)

variable {α β : Type} {n m k : Nat}

theorem total_congr {K : Type} [OfNat K 0] [Add K] {f g : Fin n → K}
    (h : ∀ i, f i = g i) : total f = total g := congrArg total (funext h)

/-- Only the counting laws needed for coordinate elimination. -/
class Counting (α : Type) where
  count : (α → Nat) → Nat
  plus (f g : α → Nat) : count (fun i => f i + g i) = count f + count g
  mono {f g : α → Nat} : (∀ i, f i ≤ g i) → count f ≤ count g
  point (a : α) [DecidableEq α] : count (fun i => if i = a then 1 else 0) = 1

open Counting

private theorem total_nat_add (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih (fun i => f i.succ) (fun i => g i.succ)]; omega

theorem total_const (v : Nat) : total (n := n) (fun _ => v) = n * v := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.succ_mul]; omega

private theorem total_point (a : Fin n) (v : Nat) :
    total (fun i => if i = a then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero => simp [total, Fin.succ_ne_zero, total_const]
    | succ a => simp [total, Ne.symm (Fin.succ_ne_zero a), ih]

instance : Counting (Fin n) where
  count := total
  plus := total_nat_add
  mono := by
    intro f g h
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.add_le_add (h 0) (ih fun i => h i.succ)
  point a := by
    intro inst
    have e := Subsingleton.elim inst (instDecidableEqFin n)
    subst inst
    exact total_point a 1

theorem count_zero [Counting α] : count (fun _ : α => 0) = 0 := by
  have h := plus (fun _ : α => 0) (fun _ => 0)
  simp at h
  exact h

instance [Counting α] [Counting β] : Counting (α × β) where
  count f := count fun i => count fun j => f (i,j)
  plus f g := by simp only [plus]
  mono h := mono fun i => mono fun j => h (i,j)
  point := by
    classical
    rintro ⟨a,b⟩ inst
    rw [← point a]
    apply congrArg count
    funext i
    by_cases h : i = a
    · subst i
      simp [point]
    · simp [h, count_zero]

open scoped Classical in
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
@[simp] theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit, h]

noncomputable def card [Counting α] (P : α → Prop) := count fun i => bit (P i)

theorem card_true : card (fun _ : Fin n => True) = n := by
  unfold card
  simp only [bit_yes trivial]
  exact (total_const 1).trans (Nat.mul_one _)

theorem card_single [Counting α] (a : α) : card (fun i => i = a) = 1 := by
  classical
  exact point a

theorem card_remove [Counting α] {P : α → Prop} {a : α} (h : P a) :
    card (fun i => P i ∧ i ≠ a) + 1 = card P := by
  rw [← card_single a]
  unfold card
  rw [← plus]
  apply congrArg count
  funext i
  by_cases e : i = a <;> simp [e, h]

theorem card_mono [Counting α] {P Q : α → Prop} (h : ∀ i, P i → Q i) : card P ≤ card Q :=
  mono fun i => by by_cases e : P i <;> simp [e, h i]

theorem card_le (P : Fin n → Prop) : card P ≤ n :=
  Nat.le_trans (card_mono (Q := fun _ => True) fun _ _ => trivial) (Nat.le_of_eq card_true)

theorem card_union [Counting α] (P Q : α → Prop) :
    card (fun i => P i ∨ Q i) ≤ card P + card Q := by
  unfold card
  rw [← plus]
  exact mono fun i => by by_cases h : P i <;> by_cases e : Q i <;> simp [h,e]

/-! ## Maximal triples and the pair obstruction -/

def tripleLe (s t : Fin n × Fin m × Fin k) :=
  s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2

def tripleLt (s t : Fin n × Fin m × Fin k) := tripleLe s t ∧ s ≠ t

theorem tripleLe_refl (s : Fin n × Fin m × Fin k) : tripleLe s s :=
  ⟨Fin.le_refl _, Fin.le_refl _, Fin.le_refl _⟩

theorem tripleLe_trans {s t u : Fin n × Fin m × Fin k}
    (a : tripleLe s t) (b : tripleLe t u) : tripleLe s u :=
  ⟨Fin.le_trans a.1 b.1, Fin.le_trans a.2.1 b.2.1, Fin.le_trans a.2.2 b.2.2⟩

theorem tripleLe_antisymm {s t : Fin n × Fin m × Fin k}
    (a : tripleLe s t) (b : tripleLe t s) : s = t :=
  Prod.ext (Fin.le_antisymm a.1 b.1)
    (Prod.ext (Fin.le_antisymm a.2.1 b.2.1) (Fin.le_antisymm a.2.2 b.2.2))

def IsMaxSupp (S : Fin n × Fin m × Fin k → Prop) (t : Fin n × Fin m × Fin k) :=
  S t ∧ ∀ t', S t' → ¬ tripleLt t t'

theorem maxSupp_inj_row_slice {S : Fin n × Fin m × Fin k → Prop}
    {i : Fin n} {j₁ j₂ : Fin m} {l : Fin k}
    (a : IsMaxSupp S (i,j₁,l)) (b : IsMaxSupp S (i,j₂,l)) : j₁ = j₂ := by
  by_cases h : j₁ = j₂
  · exact h
  rcases Nat.le_total j₁.val j₂.val with e | e
  · exact False.elim (a.2 _ b.1 ⟨⟨Fin.le_refl _, e, Fin.le_refl _⟩, by simp [h]⟩)
  · exact False.elim (b.2 _ a.1 ⟨⟨Fin.le_refl _, e, Fin.le_refl _⟩, by simp [Ne.symm h]⟩)

def maximalGraph (S : Triple → Prop) : Graph := fun i j => ∃ l, IsMaxSupp S (i,j,l)

private theorem fin3_cases (i : Row) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private theorem projection_bound (P : Fin k → Fin m → Prop)
    (one : ∀ l, card (P l) ≤ 1) : card (fun j => ∃ l, P l j) ≤ k := by
  induction k with
  | zero => simp [card,count_zero]
  | succ k ih =>
    have e := ih (fun i => P i.succ) (fun i => one i.succ)
    have u := card_union (P 0) (fun j => ∃ i : Fin k, P i.succ j)
    simp only [Fin.exists_fin_succ]
    have := one 0
    omega

theorem maxSupp_row_deg_le (S : Fin n × Fin m × Fin k → Prop) (i : Fin n) :
    card (fun j => ∃ l, IsMaxSupp S (i,j,l)) ≤ k := by
  apply projection_bound (fun l j => IsMaxSupp S (i,j,l))
  intro l
  by_cases h : ∃ j, IsMaxSupp S (i,j,l)
  · obtain ⟨j,hj⟩ := h
    apply Nat.le_trans _ (Nat.le_of_eq (card_single j))
    exact card_mono fun _ hx => maxSupp_inj_row_slice hx hj
  · have e (j : Fin m) : ¬ IsMaxSupp S (i,j,l) := fun hj => h ⟨j,hj⟩
    simp [card,e,count_zero]

theorem maxSupp_row_deg_le_three (S : Triple → Prop) (i : Row) :
    card (maximalGraph S i) ≤ 3 := maxSupp_row_deg_le S i

def pair (G : Graph) (a b : Row) := fun j => G a j ∨ G b j

theorem exists_pair_neighbors_le_five (G : Graph) (deg : ∀ i, card (G i) ≤ 3) :
    ∃ a b, a ≠ b ∧ card (pair G a b) ≤ 5 := by
  have bound : card (pair G 0 1) + card (pair G 0 2) + card (pair G 1 2) ≤
      card (G 0) + card (G 1) + card (G 2) + card (fun _ : Col => True) := by
    unfold card pair
    simp only [← plus]
    apply mono
    intro j
    by_cases a : G 0 j <;> by_cases b : G 1 j <;> by_cases c : G 2 j <;> simp [a,b,c]
  rw [card_true] at bound
  have := deg 0
  have := deg 1
  have := deg 2
  by_cases h : card (pair G 0 1) ≤ 5
  · exact ⟨0,1,by decide,h⟩
  by_cases h' : card (pair G 0 2) ≤ 5
  · exact ⟨0,2,by decide,h'⟩
  exact ⟨1,2,by decide,by omega⟩

/-! ## Marginal constraints -/

def Coupling (G : Graph) (P : Row → Col → Rat) : Prop :=
  (∀ i j, ¬G i j → P i j = 0) ∧ (∀ i j, 0 ≤ P i j) ∧
  (∀ i, total (P i) = 1/3) ∧ (∀ j, total (fun i => P i j) = 1/8)

private theorem pair_bound (a b : Row) (hne : a ≠ b) (f : Row → Rat)
    (h : ∀ i, 0 ≤ f i) : f a + f b ≤ total f := by
  change f a + f b ≤ f 0 + (f 1 + (f 2 + 0))
  have := h 0
  have := h 1
  have := h 2
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;> grind

private theorem sum_bound (f g : Fin n → Rat) (w : Fin n → Nat)
    (h : ∀ j, f j + g j ≤ (w j : Rat) * (1/8)) :
    total f + total g ≤ (↑(total w) : Rat) * (1/8) := by
  induction n with
  | zero => simp [total, Rat.add_zero]
  | succ n ih =>
    have e := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => w i.succ) (fun i => h i.succ)
    simp only [total, Rat.natCast_add, Rat.add_mul]
    have := h 0
    grind

theorem no_uniform_coupling (G : Graph) (deg : ∀ i, card (G i) ≤ 3) :
    ¬ ∃ P, Coupling G P := by
  rintro ⟨P,supp,pos,rows,cols⟩
  obtain ⟨a,b,ne,small⟩ := exists_pair_neighbors_le_five G deg
  have h : total (P a) + total (P b) ≤ (card (pair G a b) : Rat) * (1/8) := by
    apply sum_bound (P a) (P b) (fun j => bit (pair G a b j))
    intro j
    by_cases e : pair G a b j
    · rw [bit_yes e, Rat.natCast_ofNat, Rat.one_mul, ← cols j]
      exact pair_bound a b ne _ (fun i => pos i j)
    · rw [bit_no e, supp a j (fun t => e (.inl t)), supp b j (fun t => e (.inr t))]
      decide +kernel
  rw [rows, rows] at h
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small)
    (show (0 : Rat) ≤ 1/8 by decide +kernel)
  exact (by decide +kernel : ¬ ((1/3 + 1/3 : Rat) ≤ (↑(5 : Nat) : Rat) * (1/8))) (Rat.le_trans h upper)

theorem midpoint_strict : 4 * 30 < 11^2 ∧ 120 < 121 ∧ 16 > 15 := by decide

/-! ## Integral Hall allocation

Remove one unit from a positive row and an adjacent column. The union
of all tight sets avoiding that row is tight, so a column outside its
neighborhood can be chosen. This preserves every Hall inequality.
-/

def neighbors (G : Graph) (I : Row → Prop) (j : Col) := ∃ i, I i ∧ G i j

def Hall (G : Graph) := ∀ I, 3 * card (neighbors G I) ≥ 8 * card I

open scoped Classical in
noncomputable def mass [Counting α] (w : α → Nat) (I : α → Prop) :=
  count fun i => if I i then w i else 0

private theorem mass_const (v : Nat) (I : Fin n → Prop) :
    mass (fun _ => v) I = v * card I := by
  change total _ = v * total (fun i => bit (I i))
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, Nat.mul_add]
    rw [← ih (fun i => I i.succ)]
    by_cases h : I 0 <;> simp [h]

private theorem mass_empty [Counting α] (w : α → Nat) (I : α → Prop)
    (h : ∀ i, I i → w i = 0) : mass w I = 0 := by
  unfold mass
  exact Eq.trans (congrArg count (funext fun i => by split <;> grind)) (count_zero (α := α))

private theorem mass_witness [Counting α] {w : α → Nat} {I J : α → Prop}
    (h : mass w I < mass w J) : ∃ i, J i ∧ ¬I i ∧ 0 < w i := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt h
  apply mono
  intro i
  split <;> split <;> grind

private theorem mass_union [Counting α] (w : α → Nat) (I J : α → Prop) :
    mass w (fun i => I i ∨ J i) + mass w (fun i => I i ∧ J i) = mass w I + mass w J := by
  unfold mass
  rw [← plus, ← plus]
  apply congrArg count
  funext i
  by_cases a : I i <;> by_cases b : J i <;> simp [a,b]

private def dec [DecidableEq α] (w : α → Nat) (a : α) :=
  fun i => if i = a then w i - 1 else w i

private theorem mass_dec [Counting α] [DecidableEq α] {w : α → Nat} {a : α}
    (h : 0 < w a) (I : α → Prop) : mass (dec w a) I + bit (I a) = mass w I := by
  by_cases e : I a
  · rw [bit_yes e, ← point a]
    unfold mass
    rw [← plus]
    apply congrArg count
    funext i
    by_cases t : i = a
    · subst i; simp [e, dec]; omega
    · simp [dec,t]
  · rw [bit_no e, Nat.add_zero]
    apply congrArg count
    funext i
    by_cases t : i = a <;> simp [dec,t,e]

private def Feasible (G : Graph) (d : Row → Nat) (c : Col → Nat) :=
  ∀ I, mass d I ≤ mass c (neighbors G I)

private theorem tight_union {G : Graph} {d : Row → Nat} {c : Col → Nat}
    (ok : Feasible G d c) {I J : Row → Prop}
    (a : mass d I = mass c (neighbors G I)) (b : mass d J = mass c (neighbors G J)) :
    mass d (fun i => I i ∨ J i) = mass c (neighbors G (fun i => I i ∨ J i)) := by
  have sub : mass c (neighbors G (fun i => I i ∧ J i)) ≤
      mass c (fun j => neighbors G I j ∧ neighbors G J j) := by
    apply mono
    intro j
    split
    · next h =>
      obtain ⟨i,⟨hi,hj⟩,g⟩ := h
      simp only [ite_eq_left (show neighbors G I j ∧ neighbors G J j from ⟨⟨i,hi,g⟩,⟨i,hj,g⟩⟩), Nat.le_refl]
    · exact Nat.zero_le _
  have un : neighbors G (fun i => I i ∨ J i) = fun j => neighbors G I j ∨ neighbors G J j := by
    funext j
    simp [neighbors, or_and_right, exists_or]
  have e := mass_union c (neighbors G I) (neighbors G J)
  rw [← un] at e
  have := mass_union d I J
  have := ok (fun i => I i ∧ J i)
  have := ok (fun i => I i ∨ J i)
  omega


private theorem largest (P : (Row → Prop) → Prop) (ex : ∃ I, P I) :
    ∃ I, P I ∧ ∀ J, P J → card J ≤ card I := by
  suffices ∀ b : Nat, (∀ I, P I → card I ≤ b) → ∃ I, P I ∧ ∀ J, P J → card J ≤ card I from
    this 3 (fun I _ => card_le I)
  intro b
  induction b with
  | zero =>
    intro bd
    obtain ⟨I,h⟩ := ex
    exact ⟨I,h,fun J e => Nat.le_trans (bd J e) (Nat.zero_le _)⟩
  | succ b ih =>
    intro bd
    by_cases h : ∃ I, P I ∧ card I = b+1
    · obtain ⟨I,a,e⟩ := h
      exact ⟨I,a,fun J t => e.symm ▸ bd J t⟩
    · apply ih
      intro I a
      have := bd I a
      have ne : card I ≠ b+1 := fun e => h ⟨I,a,e⟩
      omega

private theorem peel {G : Graph} {d : Row → Nat} {c : Col → Nat}
    (ok : Feasible G d c) {r : Row} (hr : 0 < d r) :
    ∃ j, G r j ∧ 0 < c j ∧ Feasible G (dec d r) (dec c j) := by
  let T := fun I : Row → Prop => ¬ I r ∧ mass d I = mass c (neighbors G I)
  have empty : T (fun _ => False) := by
    refine ⟨id, ?_⟩
    rw [mass_empty d _ (by simp), mass_empty c _ (by simp [neighbors])]
  obtain ⟨I,⟨out,tight⟩,mx⟩ := largest T ⟨fun _ => False,empty⟩
  have grow : mass c (neighbors G I) < mass c (neighbors G (fun i => I i ∨ i = r)) := by
    have e := mass_union d I (fun i => i = r)
    rw [mass_empty d (fun i => I i ∧ i = r) (by grind)] at e
    have pos : 1 ≤ mass d (fun i => i = r) := by
      rw [← point r]
      apply mono
      intro i
      by_cases h : i = r <;> simp [h] <;> omega
    have := ok (fun i => I i ∨ i = r)
    omega
  obtain ⟨j,⟨i,hi,g⟩,away,hj⟩ := mass_witness grow
  have edge : G r j := by
    rcases hi with h|rfl
    · exact False.elim (away ⟨_,h,g⟩)
    · exact g
  refine ⟨j,edge,hj,?_⟩
  intro J
  have a := mass_dec hr J
  have b := mass_dec hj (neighbors G J)
  have e := ok J
  by_cases hn : neighbors G J j
  · rw [bit_yes hn] at b
    by_cases h : J r
    · rw [bit_yes h] at a; omega
    rw [bit_no h] at a
    by_cases eq : mass d J = mass c (neighbors G J)
    · obtain ⟨s,hs,gs⟩ := hn
      have ns : ¬I s := fun t => away ⟨s,t,gs⟩
      let U := fun i => I i ∨ J i
      have bd := mx U ⟨by simp [U,out,h],tight_union ok tight eq⟩
      have rm := card_remove (P := U) (a := s) (.inr hs)
      have inc : card I ≤ card (fun i => U i ∧ i ≠ s) :=
        card_mono fun i t => ⟨.inl t,fun z => ns (z ▸ t)⟩
      omega
    · omega
  · rw [bit_no hn] at b; omega

private theorem allocate (G : Graph) (d : Row → Nat) (c : Col → Nat)
    (ok : Feasible G d c) (bal : total d = total c) :
    ∃ A : Row → Col → Nat, (∀ i j, ¬G i j → A i j = 0) ∧
      (∀ i, total (A i) = d i) ∧ (∀ j, total (fun i => A i j) = c j) := by
  have eq {l : Nat} (w : Fin l → Nat) : mass w (fun _ => True) = total w := by
    simp [mass, count]
  have allzero {l : Nat} (w : Fin l → Nat) (z : total w = 0) (i : Fin l) : w i = 0 := by
    have h : total (fun k => if k = i then w i else 0) ≤ total w :=
      mono (α := Fin l) (f := fun k => if k = i then w i else 0) (g := w)
        fun k => by by_cases a : k = i <;> simp [a]
    rw [total_point,z] at h
    omega
  by_cases z : total d = 0
  · refine ⟨fun _ _ => 0,by simp,fun i => ?_,fun j => ?_⟩
    · rw [allzero d z i]; rfl
    · rw [allzero c (bal.symm.trans z) j]; rfl
  have pos : mass d (fun _ => False) < mass d (fun _ => True) := by
    rw [eq, mass_empty d _ (by simp)]; omega
  obtain ⟨r,_,_,hr⟩ := mass_witness pos
  obtain ⟨s,g,hs,ok'⟩ := peel ok hr
  have rd := mass_dec hr (fun _ => True)
  have sc := mass_dec hs (fun _ => True)
  rw [eq,eq,bit_yes trivial] at rd sc
  have lt : total (dec d r) < total d := by omega
  obtain ⟨A,supp,row,col⟩ := allocate G (dec d r) (dec c s) ok' (by omega)
  refine ⟨fun i j => A i j + if i = r ∧ j = s then 1 else 0, ?_, ?_, ?_⟩
  · intro i j h
    simp only [supp i j h]
    split <;> grind
  · intro i
    rw [total_nat_add,row]
    by_cases h : i = r
    · subst i; simp [dec,total_point]; omega
    · simp [h,dec,total_const]
  · intro j
    rw [total_nat_add,col]
    by_cases h : j = s
    · subst j; simp [dec,total_point]; omega
    · simp [h,dec,total_const]
termination_by total d
decreasing_by exact lt

private theorem normalize (f : Fin n → Nat) :
    total (fun i => (f i : Rat) * (1/24)) = (↑(total f) : Rat) * (1/24) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, Rat.natCast_add, Rat.add_mul, ih (fun i => f i.succ)]

theorem hall_implies_uniform_coupling_3x8 (G : Graph) (h : Hall G) :
    ∃ P, Coupling G P := by
  have ok : Feasible G (fun _ => 8) (fun _ => 3) := by
    intro I
    rw [mass_const, mass_const]
    exact h I
  obtain ⟨A,supp,row,col⟩ := allocate G _ _ ok (by decide)
  refine ⟨fun i j => (A i j : Rat) * (1/24), ?_, ?_, ?_, ?_⟩
  · intro i j e
    simp [supp i j e]
  · exact fun _ _ => Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
  · intro i
    rw [normalize (A i), row]
    decide +kernel
  · intro j
    rw [normalize (fun i => A i j), col]
    decide +kernel


/-! ## Scalar and coordinate algebra -/

class Field (K : Type) extends Zero K, OfNat K 1, Add K, Neg K, Sub K, Mul K, Inv K where
  zero_ne_one : (0 : K) ≠ 1
  add_assoc (x y z : K) : x + y + z = x + (y + z)
  add_comm (x y : K) : x + y = y + x
  add_zero (x : K) : x + 0 = x
  add_neg (x : K) : x + -x = 0
  sub_def (x y : K) : x - y = x + -y
  mul_assoc (x y z : K) : x * y * z = x * (y * z)
  mul_comm (x y : K) : x * y = y * x
  mul_one (x : K) : x * 1 = x
  mul_zero (x : K) : x * 0 = 0
  mul_add (x y z : K) : x * (y + z) = x * y + x * z
  mul_inv {x : K} : x ≠ 0 → x * x⁻¹ = 1
  inv_zero : (0 : K)⁻¹ = 0

instance : Field Rat where
  zero_ne_one := by decide +kernel
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  add_neg x := by rw [Rat.add_comm, Rat.neg_add_cancel]
  sub_def := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_one := Rat.mul_one
  mul_zero := Rat.mul_zero
  mul_add := Rat.mul_add
  mul_inv := Rat.mul_inv_cancel _
  inv_zero := Rat.inv_zero

/-- The two-element field with xor addition. -/
instance : Field Bool where
  zero := false
  ofNat := true
  add := Bool.xor
  neg := id
  sub := Bool.xor
  mul := Bool.and
  inv := id
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  sub_def := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_zero := by decide
  mul_add := by decide
  mul_inv := by decide
  inv_zero := by decide

variable {K : Type} [Field K]

open Field

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

theorem zero_add (x : K) : 0 + x = x := by rw [add_comm,add_zero]
theorem zero_mul (x : K) : 0 * x = 0 := by rw [mul_comm,mul_zero]
theorem one_mul (x : K) : 1 * x = x := by rw [mul_comm,mul_one]
theorem add_mul (x y z : K) : (x + y) * z = x*z + y*z := by
  rw [mul_comm,mul_add,mul_comm z,mul_comm z]
theorem sub_zero_iff {x y : K} : x - y = 0 ↔ x = y := by
  rw [sub_def]
  constructor
  · intro h
    have e := congrArg (fun t => y + t) h
    simp only [← add_assoc,add_comm y x,add_assoc x,add_neg,add_zero] at e
    exact e
  · rintro rfl; exact add_neg _
theorem neg_zero : -(0 : K) = 0 := by simpa only [zero_add] using add_neg (0 : K)
theorem mul_cancel_zero {x y : K} (h : y ≠ 0) (e : x * y = 0) : x = 0 := by
  have b := congrArg (fun t => t * y⁻¹) e
  simpa only [mul_assoc,mul_inv h,mul_one,zero_mul] using b

attribute [local simp] add_zero zero_add mul_zero zero_mul one_mul mul_one neg_zero add_neg

scoped instance [Zero β] : Zero (α → β) := ⟨fun _ => 0⟩
@[simp] theorem zero_apply [Zero β] (i : α) : (0 : α → β) i = 0 := rfl

def δ [DecidableEq α] (i j : α) : K := if j = i then 1 else 0

def axpy (x : α → K) (a : K) (y : α → K) := fun i => x i + a * y i

/-- Preservation of elementary linear combinations. -/
def Linear (F : (α → K) → β → K) :=
  ∀ x a y, F (axpy x a y) = axpy (F x) a (F y)

def On (P : α → Prop) (x : α → K) := ∀ i, ¬P i → x i = 0

def IndependentOn (P : α → Prop) (F : (α → K) → β → K) :=
  ∀ x, On P x → F x = 0 → x = 0

def Into (P : α → Prop) (Q : β → Prop) (F : (α → K) → β → K) :=
  ∀ x, On P x → On Q (F x)

private theorem lin_zero {F : (α → K) → β → K} (h : Linear F) : F 0 = 0 := by
  have e := h 0 (-(1 : K)) 0
  have t (x : K) : x + -1 * x = 0 := by
    calc
      _ = (1 + -1) * x := by rw [add_mul,one_mul]
      _ = 0 := by simp
  have z {γ : Type} (x : γ → K) : axpy x (-1) x = 0 := funext fun i => t (x i)
  rwa [z,z] at e


private theorem axpy_on {P : α → Prop} {x y : α → K}
    (hx : On P x) (a : K) (hy : On P y) : On P (axpy x a y) := by
  intro i h
  simp [axpy,hx i h,hy i h]

private theorem eliminate {F : (α → K) → β → K} (h : Linear F)
    (v : α → K) (j : β) (b : K) :
    Linear (fun x => F (axpy x (F x j * b) v)) := by
  intro x a y
  rw [← h]
  apply congrArg F
  rw [h]
  funext i
  simp only [axpy,add_mul,mul_add]
  ac_rfl

/-- Pivot on a nonzero coordinate, deleting one input and one output.
Equality in the dimension bound gives surjectivity as part of the induction. -/
theorem rank_bound [Counting α] [Counting β] (P : α → Prop) (Q : β → Prop)
    (F : (α → K) → β → K) (lin : Linear F) (into : Into P Q F)
    (ind : IndependentOn P F) :
    card P ≤ card Q ∧ (card P = card Q → ∀ y, On Q y → ∃ x, On P x ∧ F x = y) := by
  classical
  by_cases ex : ∃ i, P i
  · obtain ⟨i,hi⟩ := ex
    let v : α → K := δ i
    have hv : On P v := by
      intro k hk
      have ne : k ≠ i := by rintro rfl; contradiction
      simp [v,δ,ne]
    have nz : ∃ j, F v j ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have z := ind v hv (funext fun j => Classical.byContradiction fun e => no ⟨j,e⟩)
      exact zero_ne_one (K := K) (by simpa [v,δ] using (congrFun z i).symm)
    obtain ⟨j,hj⟩ := nz
    have q : Q j := Classical.byContradiction fun h => hj (into v hv j h)
    let b := (-1 : K) * (F v j)⁻¹
    have cancel (t : K) : t + t * b * F v j = 0 := by
      have e : (F v j)⁻¹ * F v j = 1 := by rw [mul_comm,mul_inv hj]
      calc
        _ = t * (1 + -1 * ((F v j)⁻¹ * F v j)) := by
          simp only [mul_add,mul_one,b,mul_assoc]
        _ = 0 := by simp [e]
    let R := fun x => axpy x (F x j * b) v
    let P' := fun k => P k ∧ k ≠ i
    let Q' := fun k => Q k ∧ k ≠ j
    have liftOn {x : α → K} (hx : On P' x) : On P (R x) :=
      axpy_on (fun k hk => hx k (fun t => hk t.1)) _ hv
    have into' : Into P' Q' (fun x => F (R x)) := by
      intro x hx k hk
      by_cases e : k = j
      · subst k
        simp only [R]
        rw [lin]
        exact cancel _
      · exact into _ (liftOn hx) k (fun t => hk ⟨t,e⟩)
    have ind' : IndependentOn P' (fun x => F (R x)) := by
      intro x hx hz
      have z := ind _ (liftOn hx) hz
      funext k
      by_cases e : k = i
      · exact hx k (fun t => t.2 e)
      · simpa [R,axpy,v,δ,e] using congrFun z k
    have rp := card_remove hi
    have rq := card_remove q
    obtain ⟨bd,onto⟩ := rank_bound P' Q' _ (eliminate lin v j b) into' ind'
    change card P' + 1 = card P at rp
    change card Q' + 1 = card Q at rq
    refine ⟨by omega, ?_⟩
    intro eq y hy
    let a := y j * b
    have hy' : On Q' (axpy y a (F v)) := by
      intro k hk
      by_cases e : k = j
      · subst k; exact cancel _
      · exact axpy_on hy a (into v hv) k (fun t => hk ⟨t,e⟩)
    obtain ⟨x,hx,fx⟩ := onto (by omega) _ hy'
    change F (R x) = _ at fx
    refine ⟨axpy (R x) (-a) v,axpy_on (liftOn hx) _ hv,?_⟩
    rw [lin,fx]
    funext k
    simp only [axpy,add_assoc,← add_mul,add_neg,zero_mul,add_zero]
  · have p0 : card P = 0 := by
      have e : P = fun _ => False := funext fun i => propext ⟨fun t => ex ⟨i,t⟩,False.elim⟩
      rw [e]
      simp [card,count_zero]
    refine ⟨by omega, ?_⟩
    intro eq y hy
    refine ⟨0,fun _ _ => rfl,?_⟩
    rw [lin_zero lin]
    funext j
    exact (hy j (fun t => by have := card_remove (P := Q) (a := j) t; omega)).symm
termination_by card P
decreasing_by omega


/-! ## Equation (5) and the kernel -/

abbrev Mat (K : Type) := Row → Row → K

def L (A : Mat K) (j : Col) : K :=
  match j.val with
  | 0 => A 2 2
  | 1 => A 2 1
  | 2 => A 1 2
  | 3 => A 0 2 - A 2 0
  | 4 => A 1 1 - A 2 0
  | 5 => A 1 0
  | 6 => A 0 1
  | _ => A 0 0

def outer (u z : Row → K) : Mat K := fun i l => u i * z l
def antiId3 (i l : Row) : K := if i.val + l.val = 2 then 1 else 0
scoped instance : SMul K (Mat K) := ⟨fun c A i l => c * A i l⟩

private def three {γ : Type} (x y z : γ) (i : Row) :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

private theorem fin8_cases (j : Col) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  revert j; decide

theorem L_surjective (y : Col → K) : ∃ A, L A = y := by
  refine ⟨three (three (y 7) (y 6) (y 3)) (three (y 5) (y 4) (y 2))
    (three 0 (y 1) (y 0)), ?_⟩
  funext j
  rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | (simp [L,three,sub_def]; rfl)

theorem ker_L_iff (A : Mat K) :
    L A = 0 ↔ ∃ c : K, A = c • antiId3 := by
  constructor
  · intro h
    have z (j : Col) : L A j = 0 := congrFun h j
    have a : A 0 2 = A 2 0 := sub_zero_iff.mp (z 3)
    have b : A 1 1 = A 2 0 := sub_zero_iff.mp (z 4)
    refine ⟨A 2 0,?_⟩
    funext i l
    change A i l = A 2 0 * antiId3 i l
    rcases fin3_cases i with rfl|rfl|rfl <;>
      rcases fin3_cases l with rfl|rfl|rfl <;> simp [antiId3] <;>
      first | exact a | exact b | exact z 0 | exact z 1 | exact z 2 | exact z 5 | exact z 6 | exact z 7
  · rintro ⟨c,rfl⟩
    funext j
    change L (fun i l => c * antiId3 i l) j = 0
    rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [L,antiId3,sub_def] <;> rfl

private theorem total3 (f : Row → K) : total f = f 0 + (f 1 + f 2) := by
  change f 0 + (f 1 + (f 2 + 0)) = _
  rw [add_zero]

theorem antiId3_full_row_rank {c : K} (hc : c ≠ 0) (u : Row → K)
    (h : ∀ l, total (fun i => u i * (c * antiId3 i l)) = 0) : u = 0 := by
  funext i
  apply mul_cancel_zero hc
  rcases fin3_cases i with rfl|rfl|rfl
  · simpa [total3,antiId3] using h 2
  · simpa [total3,antiId3] using h 1
  · simpa [total3,antiId3] using h 0

private theorem neg_unique {x y : K} (h : x + y = 0) : y = -x := by
  calc
    y = (x + -x) + y := by simp
    _ = (x + y) + -x := by ac_rfl
    _ = -x := by simp [h]

private theorem sub_axpy (x y a z w : K) :
    (x + a * y) - (z + a * w) = (x - z) + a * (y - w) := by
  have h : -z + a * -w = -(z + a * w) := by
    apply neg_unique
    calc
      _ = (z + -z) + a * (w + -w) := by rw [mul_add]; ac_rfl
      _ = 0 := by simp
  simp only [sub_def,← h,mul_add]
  ac_rfl

def flatten (A : Mat K) (p : Row × Row) := A p.1 p.2
def flatL (x : Row × Row → K) := L fun i l => x (i,l)

theorem L_linear : Linear (flatL (K := K)) := by
  intro x a y
  funext j
  rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | exact sub_axpy _ _ _ _ _


/-! ## Linear combinations and bases -/

def combine (V : Fin n → α → K) (x : Fin n → K) (j : α) :=
  total fun i => x i * V i j

def Independent (V : Fin n → α → K) := ∀ x, combine V x = 0 → x = 0
def Spans (V : Fin n → α → K) := ∀ y, ∃ x, combine V x = y

private theorem total_axpy (f g : Fin n → K) (a : K) :
    total (axpy f a g) = total f + a * total g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total.eq_2 n f,total.eq_2 n g]
    change _ + total (axpy (fun i => f i.succ) a (fun i => g i.succ)) = _
    rw [ih]
    simp only [axpy,mul_add]
    ac_rfl

theorem combine_linear (V : Fin n → α → K) : Linear (combine V) := by
  intro x a y
  funext j
  unfold combine axpy
  rw [← total_axpy]
  simp only [add_mul,mul_assoc]
  rfl

private theorem combine_step (V : Fin (n+1) → α → K) (x : Fin (n+1) → K) :
    combine V x = axpy (combine (fun i => V i.succ) (fun i => x i.succ)) (x 0) (V 0) := by
  funext j
  exact add_comm _ _

theorem map_combine {F : (α → K) → β → K} (lin : Linear F)
    (V : Fin n → α → K) (x : Fin n → K) :
    F (combine V x) = combine (fun i => F (V i)) x := by
  induction n with
  | zero => exact lin_zero lin
  | succ n ih =>
    rw [combine_step V,combine_step (fun i => F (V i)),lin,ih]

private theorem combine_on {V : Fin n → α → K} {x : Fin n → K} {P : Fin n → Prop}
    {Q : α → Prop} (hx : On P x) (hv : ∀ i, P i → On Q (V i)) :
    On Q (combine V x) := by
  intro j hj
  have e : (fun i => x i * V i j) = 0 := by
    funext i
    by_cases h : P i
    · simp [hv i h j hj]
    · simp [hx i h]
  unfold combine
  rw [e]
  clear hx hv e V x P
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,zero_apply,zero_add]
    exact ih

theorem basis_spans {V : Fin n → Fin n → K} (h : Independent V) : Spans V := by
  have r := rank_bound (fun _ : Fin n => True) (fun _ : Fin n => True)
    (combine V) (combine_linear _) (fun _ _ _ t => False.elim (t trivial)) (fun x _ => h x)
  intro y
  obtain ⟨x,_,e⟩ := r.2 rfl y (fun _ t => False.elim (t trivial))
  exact ⟨x,e⟩

def slice (u : Row → K) (l : Row) := L (outer u (δ l))

/-- At slice l the column of the coefficient matrix is the indicated
linear combination of rows. -/
def mix (U : Fin n → Row → K) (x : Fin n × Row → K) (p : Row × Row) :=
  combine U (fun i => x (i,p.2)) p.1

def sliceSum (U : Fin n → Row → K) (x : Fin n × Row → K) :=
  flatL (mix U x)

theorem sliceSum_linear (U : Fin n → Row → K) : Linear (sliceSum U) := by
  intro x a y
  unfold sliceSum
  rw [← L_linear]
  apply congrArg flatL
  funext p
  exact congrFun (combine_linear U (fun i => x (i,p.2)) a (fun i => y (i,p.2))) p.1

private theorem outer_linear (z : Row → K) :
    Linear (fun u => flatten (outer u z)) := by
  intro x a y
  funext p
  simp only [flatten,outer,axpy,add_mul,mul_assoc]

private theorem slice_linear (l : Row) :
    Linear (fun u : Row → K => slice u l) := by
  intro x a y
  change flatL (flatten (outer (axpy x a y) (δ l))) = _
  exact (congrArg flatL (outer_linear (δ l) x a y)).trans (L_linear _ _ _)

/-- Explicit sum of the 3n individual slice images, grouped by slice. -/
theorem sliceSum_eq (U : Fin n → Row → K) (x : Fin n × Row → K) (j : Col) :
    sliceSum U x j = total (fun l : Row =>
      total fun i => x (i,l) * slice (U i) l j) := by
  let v := fun l : Row => combine U (fun i => x (i,l))
  let B := fun l : Row => flatten (outer (v l) (δ l))
  have e : mix U x = combine B (fun _ => 1) := by
    funext ⟨i,l⟩
    rcases fin3_cases l with rfl|rfl|rfl <;> simp [mix,combine,total3,B,v,flatten,outer,δ]
  unfold sliceSum
  rw [e,map_combine L_linear]
  have f (l : Row) : flatL (B l) j = total (fun i => x (i,l) * slice (U i) l j) :=
    congrFun (map_combine (slice_linear l) U (fun i => x (i,l))) j
  exact total_congr fun l => (one_mul _).trans (f l)


/-! ## Exact expansion -/

def rowsIn (I : Fin n → Prop) (p : Fin n × Row) := I p.1

theorem rowsIn_card (I : Fin n → Prop) : card (rowsIn I) = 3 * card I := by
  rw [← mass_const]
  change total (fun i => total (n := 3) (fun _ => bit (I i))) = total _
  apply total_congr
  intro i
  by_cases h : I i <;> simp [h,total_const]

/-- If the coefficient matrix were a nonzero multiple of the anti-identity,
its three columns would give independent coefficient vectors supported on I. -/
private theorem kernel_large {I : Fin n → Prop} {U : Fin n → Row → K}
    {x : Fin n × Row → K} (hx : On (rowsIn I) x) {c : K} (hc : c ≠ 0)
    (h : ∀ i l, mix U x (i,l) = c * antiId3 i l) : 3 ≤ card I := by
  let V := fun (l : Row) (r : Fin n) => x (r,l)
  have ind : Independent V := by
    intro u hu
    have z := map_combine (combine_linear U) V u
    rw [hu,lin_zero (combine_linear U)] at z
    apply antiId3_full_row_rank hc
    intro i
    have e (l : Row) : combine U (V l) i = c * antiId3 l i := by
      rw [show (antiId3 l i : K) = antiId3 i l by simp [antiId3,Nat.add_comm]]
      exact h i l
    exact (total_congr (fun l => congrArg (u l * ·) (e l).symm)).trans (congrFun z.symm i)
  have into : Into (fun _ => True) I (combine V) := by
    intro u hu
    exact combine_on hu (fun l _ i hi => hx (i,l) hi)
  have bd := (rank_bound _ _ _ (combine_linear V) into (fun u _ => ind u)).1
  rwa [card_true] at bd

theorem proper_expansion {U : Fin n → Row → K} (ind : Independent U)
    {I : Fin n → Prop} (small : card I < 3) :
    IndependentOn (rowsIn I) (sliceSum U) := by
  intro x hx h
  obtain ⟨c,e⟩ := (ker_L_iff (fun i l => mix U x (i,l))).mp h
  have eq (i l : Row) : mix U x (i,l) = c * antiId3 i l := congrFun (congrFun e i) l
  have z : c = 0 := Classical.byContradiction fun ne =>
    Nat.not_le_of_lt small (kernel_large hx ne eq)
  have each (l : Row) : (fun i => x (i,l)) = 0 := by
    apply ind
    funext i
    exact (eq i l).trans (by rw [z,zero_mul]; rfl)
  funext ⟨i,l⟩
  exact congrFun (each l) i

theorem one_row_independent (u : Row → K) (ne : u ≠ 0) : Independent (slice u) := by
  let U : Fin 1 → Row → K := fun _ => u
  have ind : Independent U := by
    intro x z
    have nz : ∃ i, u i ≠ 0 := by
      apply Classical.byContradiction
      intro h
      exact ne (funext fun i => Classical.byContradiction fun t => h ⟨i,t⟩)
    obtain ⟨i,hi⟩ := nz
    have e : x 0 * u i = 0 := by simpa [combine,total,U] using congrFun z i
    funext r
    have hr : r = 0 := by omega
    subst r
    exact mul_cancel_zero hi e
  intro a h
  let x : Fin 1 × Row → K := fun p => a p.2
  have z : sliceSum U x = 0 := by
    funext j
    rw [sliceSum_eq]
    simpa [U,x,combine,total] using congrFun h j
  have e := proper_expansion ind (I := fun _ => True) (by rw [card_true]; decide)
    x (fun _ t => False.elim (t trivial)) z
  exact funext fun l => congrFun e (0,l)

theorem two_rows_independent (U : Fin 2 → Row → K) (h : Independent U)
    (x : Fin 2 × Row → K)
    (z : ∀ j, total (fun l : Row => total fun i => x (i,l) * slice (U i) l j) = 0) :
    x = 0 := by
  apply proper_expansion h (I := fun _ => True) (by rw [card_true]; decide) x
    (fun _ t => False.elim (t trivial))
  exact funext fun j => (sliceSum_eq U x j).trans (z j)

theorem three_rows_span (U : Row → Row → K) (h : Independent U) (y : Col → K) :
    ∃ x, sliceSum U x = y := by
  obtain ⟨A,e⟩ := L_surjective y
  have col (l : Row) := basis_spans h (fun i => A i l)
  let x : Row × Row → K := fun p => Classical.choose (col p.2) p.1
  have eq : mix U x = flatten A := by
    funext ⟨i,l⟩
    exact congrFun (Classical.choose_spec (col l)) i
  exact ⟨x, (congrArg flatL eq).trans e⟩

theorem expansion_arithmetic : 3 * 3 > 8 * 1 ∧ 3 * 6 > 8 * 2 ∧ 3 * 8 = 8 * 3 := by
  decide


/-! ## Support in arbitrary ordered bases

U and Z list the two contracting bases. Y lists the images of the
standard target vectors under the new coordinate map. All three
families range independently over all ordered bases.
-/

def basisSupport (U : Row → Row → K) (Y : Col → Col → K) (Z : Row → Row → K)
    (t : Triple) : Prop := combine Y (L (outer (U t.1) (Z t.2.2))) t.2.1 ≠ 0

def project (S : Triple → Prop) : Graph := fun i j => ∃ l, S (i,j,l)

def fullGraph (U : Row → Row → K) (Y : Col → Col → K) (Z : Row → Row → K) :=
  project (basisSupport U Y Z)

private theorem contract_linear (u : Row → K) (Y : Col → Col → K) :
    Linear (fun z => combine Y (L (outer u z))) := by
  intro x a y
  have e : flatten (outer u (axpy x a y)) =
      axpy (flatten (outer u x)) a (flatten (outer u y)) := by
    funext p
    simp only [flatten,outer,axpy,mul_add]
    ac_rfl
  change combine Y (flatL (flatten (outer u (axpy x a y)))) = _
  rw [e,L_linear,combine_linear]
  rfl

private theorem supported_slice {U : Row → Row → K} {Y : Col → Col → K}
    {Z : Row → Row → K} (hz : Independent Z) {I : Row → Prop}
    {i : Row} (hi : I i) (z : Row → K) :
    On (neighbors (fullGraph U Y Z) I) (combine Y (L (outer (U i) z))) := by
  obtain ⟨a,rfl⟩ := basis_spans hz z
  let F := fun v => combine Y (L (outer (U i) v))
  change On _ (F (combine Z a))
  have lin : Linear F := contract_linear _ _
  rw [map_combine lin]
  apply combine_on (P := fun _ => True) (fun _ t => False.elim (t trivial))
  intro l _ j hj
  exact Classical.byContradiction fun ne => hj ⟨i,hi,l,ne⟩

private theorem supported_sum (U : Row → Row → K) (Y : Col → Col → K)
    {Z : Row → Row → K} (hz : Independent Z) (I : Row → Prop) :
    Into (rowsIn I) (neighbors (fullGraph U Y Z) I) (fun x => combine Y (sliceSum U x)) := by
  intro x hx
  let V := fun (l : Row) (i : Row) => slice (U i) l
  let W := fun l => combine (V l) (fun i => x (i,l))
  have eq : sliceSum U x = combine W (fun _ => 1) := by
    funext j
    rw [sliceSum_eq]
    exact total_congr fun l => (one_mul (W l j)).symm
  simp only [eq]
  rw [map_combine (combine_linear Y)]
  apply combine_on (P := fun _ => True) (fun _ t => False.elim (t trivial))
  intro l _
  change On _ (combine Y (combine (V l) (fun i => x (i,l))))
  rw [map_combine (combine_linear Y)]
  exact combine_on (P := I) (fun i t => hx (i,l) t)
    (fun _ hi => supported_slice hz hi (δ l))

theorem full_support_hall {U : Row → Row → K} {Y : Col → Col → K}
    {Z : Row → Row → K} (hu : Independent U) (hy : Independent Y) (hz : Independent Z) :
    Hall (fullGraph U Y Z) := by
  intro I
  have into := supported_sum U Y hz I
  by_cases small : card I < 3
  · have lin : Linear (fun x => combine Y (sliceSum U x)) := by
      intro x a y
      simp only [sliceSum_linear U x a y,combine_linear Y _ a _]
    have b := (rank_bound _ _ _ lin into
      (fun x hx h => proper_expansion hu small x hx (hy _ h))).1
    rw [rowsIn_card] at b
    omega
  · have all (i : Row) : I i := by
      apply Classical.byContradiction
      intro h
      have a := card_remove (P := fun _ : Row => True) (a := i) trivial
      rw [card_true] at a
      have b : card I ≤ card (fun r => True ∧ r ≠ i) :=
        card_mono fun r hr => ⟨trivial,fun e => h (e ▸ hr)⟩
      omega
    have every (j : Col) : neighbors (fullGraph U Y Z) I j := by
      obtain ⟨y,ey⟩ := basis_spans hy (δ j)
      obtain ⟨x,ex⟩ := three_rows_span U hu y
      apply Classical.byContradiction
      intro h
      have e := into x (fun p t => False.elim (t (all p.1))) j h
      exact zero_ne_one (K := K) (by simpa [ex,ey,δ] using e.symm)
    have b := card_mono (P := fun _ => True) fun j _ => every j
    rw [card_true] at b
    have := card_le I
    change card I ≤ 3 at this
    change 8 ≤ _ at b
    omega

/-- In every basis the full projection admits exact uniform marginals,
while the maximal projection rules them out. -/
theorem edge_separation {U : Row → Row → K} {Y : Col → Col → K}
    {Z : Row → Row → K} (hu : Independent U) (hy : Independent Y) (hz : Independent Z) :
    (∃ P, Coupling (fullGraph U Y Z) P) ∧
    ¬ ∃ P, Coupling (maximalGraph (basisSupport U Y Z)) P :=
  ⟨hall_implies_uniform_coupling_3x8 _ (full_support_hall hu hy hz),
    no_uniform_coupling _ (maxSupp_row_deg_le_three _)⟩


/-! ## Displayed basis, with zero-based indices -/

def label : Row → Row → Col :=
  three (three 7 6 3) (three 5 4 2) (three 4 1 0)

def S₀ (t : Triple) : Prop := t.2.1 = label t.1 t.2.2 ∨ t = (2,3,0)

def M₀ (i : Row) (j : Col) : Prop :=
  (i = 0 ∧ (j = 7 ∨ j = 6 ∨ j = 3)) ∨
  (i = 1 ∧ (j = 5 ∨ j = 4 ∨ j = 2)) ∨
  (i = 2 ∧ (j = 4 ∨ j = 1 ∨ j = 0))

instance (t : Triple) : Decidable (S₀ t) := by unfold S₀; infer_instance
instance (i : Row) (j : Col) : Decidable (M₀ i j) := by unfold M₀; infer_instance

private theorem kronecker_sum (x : Fin n → K) (j : Fin n) :
    total (fun i => x i * δ i j) = x j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have z : total (fun _ : Fin n => (0 : K)) = 0 := by
        clear x ih
        induction n with
        | zero => rfl
        | succ n ih => rw [total,zero_add]; exact ih
      have ne (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp [total,δ,ne,z]
    | succ j =>
      rw [total]
      simpa [δ,Fin.succ_ne_zero] using ih (fun i => x i.succ) j

theorem standard_independent : Independent (δ (α := Fin n) (K := K)) := by
  intro x h
  exact funext fun j => (kronecker_sum x j).symm.trans (congrFun h j)

set_option maxHeartbeats 2000000 in
theorem displayed_support :
    basisSupport (δ (K := K)) δ δ = S₀ := by
  funext ⟨i,j,l⟩
  apply propext
  change total (fun r => L (outer (δ i) (δ l)) r * δ r j : Col → K) ≠ 0 ↔ _
  rw [kronecker_sum]
  have nz : (1 : K) ≠ 0 := Ne.symm zero_ne_one
  have nn : -(1 : K) ≠ 0 := by
    intro h
    have e := add_neg (1 : K)
    rw [h,add_zero] at e
    exact nz e
  have v3 : (3 : Col).val = 3 := rfl
  have v4 : (4 : Col).val = 4 := rfl
  have v5 : (5 : Col).val = 5 := rfl
  have v6 : (6 : Col).val = 6 := rfl
  have v7 : (7 : Col).val = 7 := rfl
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases l with rfl|rfl|rfl <;>
    rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp +decide [L,outer,δ,sub_def,nz,nn,v3,v4,v5,v6,v7]

theorem unique_nonmaximal (t : Triple) :
    (S₀ t ∧ ¬ IsMaxSupp S₀ t) ↔ t = (2,3,0) := by
  suffices ∀ i : Row, ∀ j : Col, ∀ l : Row,
      (S₀ (i,j,l) ∧ ¬ (S₀ (i,j,l) ∧ ∀ a : Row, ∀ b : Col, ∀ c : Row,
        S₀ (a,b,c) → ¬tripleLt (i,j,l) (a,b,c))) ↔ (i,j,l) = ((2,3,0) : Triple) by
    simpa only [IsMaxSupp, Prod.forall] using this t.1 t.2.1 t.2.2
  unfold tripleLt tripleLe
  decide +kernel

theorem maximal_graph_displayed : maximalGraph S₀ = M₀ := by
  have check : ∀ i j, (∃ l, S₀ (i,j,l) ∧ (i,j,l) ≠ ((2,3,0) : Triple)) ↔ M₀ i j := by
    decide +kernel
  funext i j
  apply propext
  rw [← check]
  apply exists_congr
  intro l
  have := unique_nonmaximal (i,j,l)
  have sub : IsMaxSupp S₀ (i,j,l) → S₀ (i,j,l) := And.left
  grind


/-- The conditional law on the singleton row and its three columns. -/
def singleLaw (i : Row) (j : Col) : Rat :=
  if i = 0 ∧ M₀ i j then 1/3 else 0

/-- In the other block the common column has two entries of weight 1/10. -/
def pairLaw (i : Row) (j : Col) : Rat :=
  if i ≠ 0 ∧ M₀ i j then (if j = 4 then 1/10 else 1/5) else 0

def singleCols (j : Col) := j = 7 ∨ j = 6 ∨ j = 3
instance (j : Col) : Decidable (singleCols j) := by unfold singleCols; infer_instance

def BlockLaw (G : Graph) (P : Row → Col → Rat) (r : Row → Rat) (c : Col → Rat) :=
  (∀ i j, 0 ≤ P i j ∧ (¬G i j → P i j = 0)) ∧
  (∀ i, total (P i) = r i) ∧ (∀ j, total (fun i => P i j) = c j) ∧
  total (fun i => total (P i)) = 1

theorem displayed_singleton :
    BlockLaw (maximalGraph S₀) singleLaw (fun i => if i = 0 then 1 else 0)
      (fun j => if singleCols j then 1/3 else 0) := by
  rw [maximal_graph_displayed]
  unfold BlockLaw
  decide +kernel

theorem displayed_pair :
    BlockLaw (maximalGraph S₀) pairLaw (fun i => if i = 0 then 0 else 1/2)
      (fun j => if singleCols j then 0 else 1/5) ∧
    pairLaw 1 4 = 1/10 ∧ pairLaw 2 4 = 1/10 := by
  rw [maximal_graph_displayed]
  unfold BlockLaw
  decide +kernel

theorem displayed_blocks (j : Col) :
    (maximalGraph S₀ 0 j ↔ singleCols j) ∧
    (pair (maximalGraph S₀) 1 2 j ↔ ¬ singleCols j) := by
  rw [maximal_graph_displayed]
  revert j
  unfold pair
  decide +kernel

/-- A law on the projection lifts with exactly the prescribed edge masses.
This applies both before and after taking maximal triples. -/
theorem lift_projection (S : Triple → Prop) (P : Row → Col → Rat)
    (pos : ∀ i j, 0 ≤ P i j) (supp : ∀ i j, ¬project S i j → P i j = 0) :
    ∃ T : Triple → Rat, (∀ t, 0 ≤ T t ∧ (¬S t → T t = 0)) ∧
      ∀ i j, total (fun l => T (i,j,l)) = P i j := by
  classical
  let pick (i : Row) (j : Col) : Row :=
    if h : project S i j then Classical.choose h else 0
  refine ⟨fun t => if t.2.2 = pick t.1 t.2.1 then P t.1 t.2.1 else 0, ?_, ?_⟩
  · rintro ⟨i,j,l⟩
    dsimp only
    split
    · next e =>
      refine ⟨pos _ _,fun hs => supp i j (fun h => hs ?_)⟩
      rw [e]
      simpa [pick,h] using Classical.choose_spec h
    · exact ⟨Rat.le_refl,fun _ => rfl⟩
  · intro i j
    dsimp only
    rcases fin3_cases (pick i j) with h|h|h <;>
      simp +decide [total3,h]


/-! ## Strict rational-power witnesses

Use integer AM–GM with a prescribed integral mean. Replacing a pair
a,b by w,a+b-w keeps its sum and strictly increases its product when
w lies strictly between them. Doing this for all copies of the less
frequent value reduces the total number of factors.
-/

private theorem between_mean {a b w p r : Nat} (hp : 0 < p) (hr : 0 < r)
    (ab : a < b) (mean : p*a + r*b = (p+r)*w) :
    a < w ∧ w < b := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := p+r)
    rw [← mean,Nat.add_mul]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ab hr) _
  · apply Nat.lt_of_mul_lt_mul_left (a := p+r)
    rw [← mean,Nat.add_mul]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ab hp) _

private theorem improve_pair {a b w : Nat} (lo : a < w) (hi : w < b) :
    a*b < w*(a+b-w) := by
  have e : a*b + (w-a)*(b-w) = w*(a+b-w) := by
    have t : a + (w-a) = w := by omega
    have s : w + (b-w) = b := by omega
    have u : a + b - w = a + (b-w) := by omega
    rw [u]
    calc
      _ = a*(w+(b-w)) + (w-a)*(b-w) := by rw [s]
      _ = w*a + (a+(w-a))*(b-w) := by grind
      _ = _ := by rw [t,Nat.mul_add]
  have := Nat.mul_pos (show 0 < w-a by omega) (show 0 < b-w by omega)
  omega

private theorem amgm_step (a b w p r : Nat) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hr : 0 < r) (le : p ≤ r) (ne : a ≠ b)
    (mean : p*a + r*b = (p+r)*w)
    (ih : ∀ x y i j : Nat, i+j < p+r → 0 < x → 0 < y → 0 < i → 0 < j → x ≠ y →
      i*x + j*y = (i+j)*w → x^i * y^j < w^(i+j)) :
    a^p * b^r < w^(p+r) := by
  let c := a + b - w
  have facts : 0 < c ∧ c ≠ b ∧ c + w = a+b ∧ a*b < w*c := by
    unfold c
    rcases Nat.lt_or_gt_of_ne ne with ab|ba
    · obtain ⟨lo,hi⟩ := between_mean hp hr ab mean
      exact ⟨by omega,by omega,by omega,improve_pair lo hi⟩
    · have mean' : r*b + p*a = (r+p)*w := by rw [Nat.add_comm r,Nat.add_comm (r*b),mean]
      obtain ⟨lo,hi⟩ := between_mean hr hp ba mean'
      have e := improve_pair lo hi
      rw [Nat.mul_comm b,Nat.add_comm b] at e
      exact ⟨by omega,by omega,by omega,e⟩
  obtain ⟨hc,cb,eq,lt⟩ := facts
  let d := r-p
  have rd : p+d = r := by omega
  have avg : p*c + d*b = (p+d)*w := by
    have eq₁ := congrArg (p * ·) eq
    have eq₂ := congrArg (· * b) rd
    have eq₃ := congrArg (· * w) rd
    simp only [Nat.mul_add,Nat.add_mul] at eq₁ eq₂ eq₃ mean ⊢
    omega
  have smaller : c^p * b^d ≤ w^(p+d) := by
    by_cases z : d = 0
    · simp [z] at avg ⊢
      have cw := Nat.eq_of_mul_eq_mul_left hp avg
      rw [cw]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (ih c b p d (by omega) hc hb hp (by omega) cb avg)
  calc
    a^p * b^r = (a*b)^p * b^d := by rw [← rd,Nat.pow_add,Nat.mul_pow,Nat.mul_assoc]
    _ < (w*c)^p * b^d := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left lt (by omega)) (Nat.pow_pos hb)
    _ = w^p * (c^p * b^d) := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ w^p * w^(p+d) := Nat.mul_le_mul_left _ smaller
    _ = w^(p+r) := by rw [rd,Nat.pow_add]

theorem strict_amgm (a b w p r : Nat) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hr : 0 < r) (ne : a ≠ b)
    (mean : p*a + r*b = (p+r)*w) : a^p * b^r < w^(p+r) := by
  rcases Nat.le_total p r with le|le
  · apply amgm_step a b w p r ha hb hp hr le ne mean
    intro x y i j small
    exact strict_amgm x y w i j
  · rw [Nat.mul_comm,Nat.add_comm]
    rw [Nat.add_comm (p*a),Nat.add_comm p] at mean
    apply amgm_step b a w r p hb ha hr hp le (Ne.symm ne) mean
    intro x y i j small
    exact strict_amgm x y w i j
termination_by p+r
decreasing_by all_goals omega

/-- Divide both power inequalities by (16q)^q. The normalized bases
15/16 and 18/16 are (5/2)/(8/3) and 3/(8/3). Their strict upper bounds
after taking q-th roots have weighted sum exactly three. -/
theorem rational_concavity_witnesses (p q : Nat) (hp : 0 < p) (hq : p < q) :
    (15*q)^p * (16*q)^(q-p) < (16*q-p)^q ∧
    (18*q)^p * (16*q)^(q-p) < (16*q+2*p)^q ∧
    2*(16*q-p) + (16*q+2*p) = 3*(16*q) := by
  have e : p+(q-p) = q := by omega
  refine ⟨?_,?_,by omega⟩
  · have avg : p*(15*q) + (q-p)*(16*q) = (p+(q-p))*(16*q-p) := by
      rw [e]
      have t := congrArg (· * (16*q)) e
      have u := congrArg (q * ·) (show 16*q-p+p = 16*q by omega)
      grind
    have h := strict_amgm _ _ _ _ _ (by omega) (by omega) hp (by omega) (by omega) avg
    rwa [e] at h
  · have avg : p*(18*q) + (q-p)*(16*q) = (p+(q-p))*(16*q+2*p) := by
      rw [e]
      have t := congrArg (· * (16*q)) e
      grind
    have h := strict_amgm _ _ _ _ _ (by omega) (by omega) hp (by omega) (by omega) avg
    rwa [e] at h

end ATG.Spectral.EdgeSupport
