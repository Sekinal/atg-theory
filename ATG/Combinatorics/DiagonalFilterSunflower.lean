import ATG.Core.SliceRankSeparation
import ATG.Spectral.SpectralQuantization

/-! Volume XI, Chapter XLIII. Finite filters, links and sparse repairs. -/
namespace ATG.Combinatorics.DiagonalFilterSunflower
open ATG.Core ATG.Core.TensorSemiring ATG.Core.SliceRankSeparation
open ATG.Core.ConstructivePrice ATG.Core.StrassenExistence
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {m n r : Nat} {X Y : Type}

abbrev Bit := Fin 2
abbrev Word (n : Nat) := Fin n → Bit
def localP (a b c : Bit) : Rat := 2 - a.val - b.val - c.val
abbrev filterP : Ten 3 := ⟨fun _ => 2, fun x => localP (x 0) (x 1) (x 2)⟩

def changeW (x y : Bit) : Rat := if y = 0 then 1 else 2/3 - x.val
def backW (x y : Bit) : Rat :=
  if x = 0 then (if y = 0 then 1/3 else 2/3) else (if y = 0 then 1 else -1)

theorem naslund_sawin_equiv_W : Restr filterP tenW ∧ Restr tenW filterP := by
  constructor
  · refine ⟨fun _ => changeW,fun x => ?_⟩
    rw [← eta3 x]
    exact (by decide +kernel : ∀ a b c : Bit, localP a b c =
      mass tenW (action (d := filterP.dim) (fun _ => changeW) (triple a b c))) _ _ _
  · refine ⟨fun _ => backW,fun x => ?_⟩
    rw [← eta3 x]
    exact (by decide +kernel : ∀ a b c : Bit, at3 tenW a b c =
      mass filterP (action (d := tenW.dim) (fun _ => backW) (triple a b c))) _ _ _

def localS (x y z : Bit) : Rat :=
  let a : Rat := x.val
  let b : Rat := y.val
  let c : Rat := z.val
  1-a*b-a*c-b*c+3*a*b*c

theorem S_values : ∀ x y z : Bit,
    localS x y z = if x.val+y.val+z.val = 2 then 0 else 1 := by decide +kernel

theorem pencil_formula (A B C D E u v : Rat) :
    (A*u+D*v)*(E*v)-(B*u)*(C*u) = -B*C*u^2 + A*E*u*v + D*E*v^2 := by grind

/-- Exact two-cube decomposition of S, over any splitting field in which
the roots are distinct. The coordinates on the right are indexed by weight. -/
theorem S_split {K : Type} [Lean.Grind.Field K] (t s : K)
    (ht : t^2+t-1 = 0) (hs : s^2+s-1 = 0) (ne : t ≠ s) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a+b = 1 ∧ a*t+b*s = 1 ∧
      a*t^2+b*s^2 = 0 ∧ a*t^3+b*s^3 = 1 := by
  let a := (1-s)/(t-s)
  have div : a*(t-s) = 1-s := Lean.Grind.Field.div_mul_cancel (by grind)
  let b := 1-a
  have x : a+b = 1 := by unfold b; grind
  have y : a*t+b*s = 1 := by grind
  have z : a*t^2+b*s^2 = 0 := by
    have := congrArg (a * ·) ht
    have := congrArg (b * ·) hs
    grind
  refine ⟨a,b,?_,?_,x,y,z,?_⟩
  · intro e
    have : s = 1 := by grind
    grind
  · intro e
    have : t = 1 := by grind
    grind
  · have := congrArg (a*t * ·) ht
    have := congrArg (b*s * ·) hs
    grind

theorem double_root_to_P (A B C D E : Rat) (ha : A ≠ 0)
    (hb : B ≠ 0) (hc : C ≠ 0) (hd : D ≠ 0) (h : A^2 * E = -4*B*C*D) :
    ∃ x y z : Rat, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      B*x = A/2 ∧ C*y = A/2 ∧ D*z = A/2 ∧ E*x*y*z = -(A/2) := by
  have scale (b : Rat) (hn : b ≠ 0) : ∃ x, x ≠ 0 ∧ b*x = A/2 := by
    have e : (A/2)/b*b = A/2 := Rat.div_mul_cancel hn
    exact ⟨(A/2)/b,by intro z; rw [z] at e; grind,by rw [Rat.mul_comm,e]⟩
  obtain ⟨x,hx,u⟩ := scale B hb
  obtain ⟨y,hy,v⟩ := scale C hc
  obtain ⟨z,hz,w⟩ := scale D hd
  refine ⟨x,y,z,hx,hy,hz,u,v,w,?_⟩
  have eq : A*(A*(E*x*y*z+A/2)) = 0 := by
    have r := congrArg (· * y * z) (congrArg (· * x) h)
    have p : B*x*(C*y)*(D*z) = A/2*(A/2)*(A/2) := by rw [u,v,w]
    grind
  rw [Rat.mul_eq_zero,Rat.mul_eq_zero] at eq
  grind

/-- Rows (1,t),(1,s) of the slice change. Each resulting matrix is
rank one since its determinant vanishes and B is nonzero. -/
theorem distinct_pencil {K : Type} [Lean.Grind.Field K] (A B C D E t s : K)
    (h : (A*E)^2+4*B*C*D*E ≠ 0)
    (ht : -B*C + A*E*t + D*E*t^2 = 0)
    (sum : D*E*(t+s) = -A*E) :
    t ≠ s ∧ (A+D*t)*(E*t) = B*C ∧ (A+D*s)*(E*s) = B*C := by
  have e := congrArg (fun x => 4*D*E*x) ht
  have w : (A*E + 2*D*E*t)^2 = (A*E)^2+4*B*C*D*E := by grind
  refine ⟨?_,by grind,by grind⟩
  intro eq
  have z : A*E + 2*D*E*t = 0 := by grind
  grind

theorem filter_discriminant_dichotomy (A B C D E : Rat)
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (hd : D ≠ 0) (he : E ≠ 0) :
    ((A*E)^2+4*B*C*D*E = 0 ↔ A^2*E = -4*B*C*D) ∧
    (A^2*E = -4*B*C*D → ∃ x y z : Rat, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      B*x = A/2 ∧ C*y = A/2 ∧ D*z = A/2 ∧ E*x*y*z = -(A/2)) ∧
    (Restr filterP tenW ∧ Restr tenW filterP) ∧
    (∀ (K : Type) [Lean.Grind.Field K] (t s : K),
      (1+t)*t-1 = t^2+t-1 ∧ (t^2+t-1 = 0 → s^2+s-1 = 0 → t ≠ s →
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a+b = 1 ∧ a*t+b*s = 1 ∧
        a*t^2+b*s^2 = 0 ∧ a*t^3+b*s^3 = 1)) := by
  refine ⟨?_,double_root_to_P A B C D E ha hb hc hd,naslund_sawin_equiv_W,?_⟩
  · have e : (A*E)^2+4*B*C*D*E = (A^2*E+4*B*C*D)*E := by grind
    rw [e,Rat.mul_eq_zero]
    grind
  · intro K _ t s
    exact ⟨by grind,S_split t s⟩

def encode : (n : Nat) → Word n → (i : Fin 3) → Fin ((powTen filterP n).dim i)
  | 0, _, _ => ⟨0,Nat.zero_lt_one⟩
  | n+1, x, i => pack (encode n (fun j => x j.succ) i) (x 0)

def Good (x y z : Word n) := ∀ i, (x i).val + (y i).val + (z i).val ≠ 2

private theorem survives (x y z : Word n) :
    at3 (powTen filterP n) (encode n x 0) (encode n y 1) (encode n z 2) ≠ 0 ↔
    Good x y z := by
  induction n with
  | zero => exact iff_of_true (by change (1 : Rat) ≠ 0; decide) fun i => i.elim0
  | succ n ih =>
    let t := triple (d := (powTen filterP n).dim)
      (encode n (fun j => x j.succ) 0) (encode n (fun j => y j.succ) 1)
      (encode n (fun j => z j.succ) 2)
    let v := triple (d := filterP.dim) (x 0) (y 0) (z 0)
    have eq : triple (d := (powTen filterP (n+1)).dim)
        (encode _ x 0) (encode _ y 1) (encode _ z 2) = pair t v := by
      funext i; match i with | 0 | 1 | 2 => rfl
    have l : first (pair t v) = t := by funext; simp [first,pair]
    have s : second (pair t v) = v := by funext; simp [second,pair]
    unfold at3
    rw [eq]
    change (powTen filterP n).entry (first (pair t v)) *
      filterP.entry (second (pair t v)) ≠ 0 ↔ _
    rw [l,s,ne_eq,Rat.mul_eq_zero,not_or]
    have bit : ∀ a b c : Bit, localP a b c ≠ 0 ↔ a.val+b.val+c.val ≠ 2 := by decide +kernel
    exact (and_congr (ih _ _ _) (bit _ _ _)).trans
      (and_comm.trans (by unfold Good; rw [Fin.forall_fin_succ (n := n)]; rfl))

def Free (F : Fin m → Word n) :=
  ∀ i j k, Good (F i) (F j) (F k) → i = j ∨ j = k ∨ i = k
def Anti (F : Fin m → Word n) :=
  ∀ i j, (∀ t, F i t ≤ F j t) → i = j

private theorem repeat_le (x y : Word n) (h : Good x x y) : ∀ t, x t ≤ y t := by
  intro t
  have := h t
  exact (by decide : ∀ a b : Bit, a.val+a.val+b.val ≠ 2 → a ≤ b) _ _ this
private theorem mapped (l : List X) (f : X → Y) (g : Y → Rat) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total,Function.comp_def]

private theorem onGrid (l : List X) (s : List Y) (f : X × Y → Rat) :
    total (ATG.grid l s) f = total l (fun x => total s (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change total (s.map (Prod.mk x) ++ ATG.grid l s) f = _
    rw [total_cons,← ih,← mapped s (Prod.mk x) f]
    simp [total]

private theorem onWords {k : Nat} (d : Shape (k+1)) (f : Coord d → Rat) :
    total (words d) f = total elems (fun a =>
      total (words (fun i : Fin k => d i.succ)) (fun x => f (Fin.cases a x))) := by
  rw [words,mapped,onGrid]
  rfl

private theorem action3 {U : Ten 3} {d : Shape 3} (A : Maps d U.dim) (a b c) :
    mass U (action A (triple a b c)) =
    total elems (fun x => total elems (fun y => total elems (fun z =>
      at3 U x y z * (A 0 a x * A 1 b y * A 2 c z)))) := by
  change total (words U.dim) _ = _
  rw [onWords]
  congr 1; funext x; rw [onWords]
  congr 1; funext y; rw [onWords]
  congr 1; funext z
  change at3 U x y z * (A 0 a x * (A 1 b y * (A 2 c z * 1))) + 0 = _
  rw [Rat.add_zero,Rat.mul_one,Rat.mul_assoc]

private theorem restrictDiag (T : Ten 3) (f : Maps (natTen (k:=3) m).dim T.dim)
    (h : ∀ a b c : Fin m, mass T (action f (triple a b c)) =
      if a = b ∧ a = c then 1 else 0) : Restr (natTen m) T := by
  refine ⟨f,fun x => ?_⟩
  rw [← eta3 x,h]
  generalize x 0 = a, x 1 = b, x 2 = c
  change total elems (fun j : Fin m =>
    delta (triple (d := fun _ => m) a b c) (fun _ => j)) = _
  rw [total_single Indices.nodup (Indices.complete a)]
  · have e : triple (d := fun _ => m) a b c = (fun _ => a) ↔ a = b ∧ a = c := by
      constructor
      · intro g; exact ⟨(congrFun g 1).symm,(congrFun g 2).symm⟩
      · rintro ⟨rfl,rfl⟩; exact eta3 (d := fun _ => m) (fun _ => a)
    simp [delta,e]
  · intro j _ hj
    exact ite_eq_right (fun g => hj (congrFun g 0).symm)

private theorem project (T : Ten 3) (x : Fin m → Fin (T.dim 0))
    (y : Fin m → Fin (T.dim 1)) (z : Fin m → Fin (T.dim 2))
    (e : ∀ i j k, at3 T (x i) (y j) (z k) ≠ 0 ↔ i = j ∧ i = k) :
    Restr (natTen m) T := by
  let d := fun i => at3 T (x i) (y i) (z i)
  let A : Maps (natTen (k:=3) m).dim T.dim :=
    Fin.cases (fun i u => if u = x i then (d i)⁻¹ else 0)
      (Fin.cases (fun j v => delta v (y j))
        (Fin.cases (fun k w => delta w (z k)) (fun i => i.elim0)))
  apply restrictDiag T A
  intro i j k
  rw [action3]
  change total elems (fun u => total elems (fun v => total elems (fun w =>
    at3 T u v w * ((if u = x i then (d i)⁻¹ else 0) * delta v (y j) * delta w (z k))))) = _
  rw [total_single Indices.nodup (Indices.complete (x i)) (by
    intro u _ hu; apply total_zero; intro v _; apply total_zero; intro w _; simp [hu])]
  rw [total_single Indices.nodup (Indices.complete (y j)) (by
    intro v _ hv; apply total_zero; intro w _; simp [delta,hv])]
  rw [total_single Indices.nodup (Indices.complete (z k)) (by
    intro w _ hw; simp [delta,hw])]
  simp only [delta,ite_true,Rat.mul_one]
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact Rat.mul_inv_cancel _ ((e i i i).mpr ⟨rfl,rfl⟩)
  · next h =>
    rw [Classical.byContradiction (fun g => h ((e i j k).mp g)),Rat.zero_mul]

theorem sunflower_restriction {F : Fin m → Word n} (hf : Free F) (ha : Anti F) :
    Restr (natTen m) (powTen tenW n) := by
  apply Restr.trans (U := powTen filterP n)
  · apply project _ (fun i => encode _ (F i) 0) (fun i => encode _ (F i) 1)
      (fun i => encode _ (F i) 2)
    intro i j k
    rw [survives]
    constructor
    · intro h
      rcases hf i j k h with rfl | rfl | rfl
      · exact ⟨rfl,ha _ _ (repeat_le _ _ h)⟩
      · have e := ha j i (repeat_le _ _ (fun t => by have := h t; omega))
        exact ⟨e.symm,e.symm⟩
      · exact ⟨ha i j (repeat_le _ _ (fun t => by have := h t; omega)),rfl⟩
    · rintro ⟨rfl,rfl⟩ t; omega
  · clear hf ha F
    induction n with
    | zero => exact Restr.refl _
    | succ n ih => exact Restr.mul ih naslund_sawin_equiv_W.1
private theorem growth (b C : Nat) (hb : 0 < b) :
    ∃ n, C*b^n < (b+1)^n := by
  have est (n : Nat) : (b+n)*b^n ≤ b*(b+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := Nat.mul_le_mul_right (b+1) ih
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc b ((b+1)^n)]
      apply Nat.le_trans _ t
      rw [show (b+n.succ)*(b^n*b) = ((b+n+1)*b)*b^n by ac_rfl,
          show (b+n)*b^n*(b+1) = ((b+n)*(b+1))*b^n by ac_rfl]
      exact Nat.mul_le_mul_right _ (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]; omega)
  refine ⟨b*C,Nat.lt_of_mul_lt_mul_left (a := b) ?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hb)) (est _)

theorem sunflower_antichain_bound {F : Fin m → Word n} (hf : Free F) (ha : Anti F) :
    m ≤ 3 * lowWeightCount n ∧ 4^n * m^3 ≤ 27^n := by
  have h := sunflower_restriction hf ha
  refine ⟨tao_slice_diag (sliceDecomp_mono h (W_power_slices n)),?_⟩
  apply Nat.le_of_not_gt
  intro g
  obtain ⟨k,hk⟩ := growth (27^n) 27 (Nat.pow_pos (by decide))
  have d : Restr (natTen (m^k)) (powTen tenW (n*k)) := by
    rw [← tensorLe_cls,powTen_cls,← cast_cls,← power_cast,cast_cls]
    let a := cls tenW
    have add (i j : Nat) : power a (i+j) = power a i * power a j := by
      induction j with
      | zero => rw [Nat.add_zero,power,StrassenSemiring.mul_one]
      | succ j ih => rw [Nat.add_succ,power,ih,power,StrassenSemiring.mul_assoc]
    have mul (j : Nat) : power a (n*j) = power (power a n) j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ,add,ih,power]
    rw [mul,← powTen_cls tenW]
    exact power_mono (tensorPreorder (by decide)) (tensorLe_cls.mpr h) k
  have t := tao_slice_diag (sliceDecomp_mono d (W_power_slices _))
  apply Nat.not_le_of_gt hk
  calc
    _ ≤ (4^n * m^3)^k := Nat.pow_le_pow_left g _
    _ = 4^(n*k) * (m^k)^3 := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 3 k]
    _ ≤ 4^(n*k) * (3*lowWeightCount (n*k))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)
    _ = 27 * (4^(n*k) * lowWeightCount (n*k)^3) := by
      rw [Nat.mul_pow,show 3^3 = 27 by decide]; ac_rfl
    _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.mul_le_mul_left _ (lowWeightCount_cube _)

/-- Integer chain weights, with the start of each interval supplied as a
potential. One may take the maximum weight of a chain strictly below i. -/
theorem sunflower_chain_weighted {F : Fin m → Word n} (hf : Free F)
    (w p : Fin m → Nat) (H : Nat) (top : ∀ i, p i + w i ≤ H)
    (ord : ∀ i j, i ≠ j → (∀ t, F i t ≤ F j t) → p i + w i ≤ p j) :
    4^n * ((elems.map w).sum)^3 ≤ 27^n * H^3 := by
  let level (t : Nat) (i : Fin m) := decide (p i ≤ t ∧ t < p i + w i)
  let L (t : Nat) := elems.filter (level t)
  have slice (t : Nat) : 4^n * (L t).length^3 ≤ 27^n := by
    have inj (a b : Fin (L t).length) (e : (L t).get a = (L t).get b) : a = b :=
      Fin.ext (List.Nodup.eq_of_getElem_eq (Indices.nodup.filter (level t)) a.isLt b.isLt e)
    have atL (a : Fin (L t).length) : p ((L t).get a) ≤ t ∧
        t < p ((L t).get a) + w ((L t).get a) :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem (L t) a)).2
    apply (sunflower_antichain_bound (F := fun a => F ((L t).get a)) ?_ ?_).2
    · intro a b c e
      exact (hf _ _ _ e).imp (inj _ _) (Or.imp (inj _ _) (inj _ _))
    · intro a b e
      apply inj
      apply Classical.byContradiction
      intro g
      have := ord _ _ g e
      have := atL a
      have := atL b
      omega
  let massAt (t : Nat) (i : Fin m) := min (w i) (t - p i)
  have avg (t : Nat) : ∃ k, 4^n * k^3 ≤ 27^n ∧ (elems.map (massAt t)).sum ≤ k*t := by
    induction t with
    | zero => exact ⟨0,by simp,by simp [massAt]; generalize (elems (X := Fin m)) = xs; induction xs <;> simp_all⟩
    | succ t ih =>
      obtain ⟨k,hk,g⟩ := ih
      have inc (xs : List (Fin m)) : (xs.map (massAt (t+1))).sum =
          (xs.map (massAt t)).sum + (xs.filter (level t)).length := by
        induction xs with
        | nil => rfl
        | cons i l ih =>
          simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
          split <;> simp [level,massAt] at * <;> omega
      refine ⟨max k (L t).length,?_,?_⟩
      · cases Nat.le_total k (L t).length with
        | inl h => rw [Nat.max_eq_right h]; exact slice t
        | inr h => rw [Nat.max_eq_left h]; exact hk
      rw [inc,Nat.mul_succ]
      exact Nat.add_le_add (Nat.le_trans g (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
        (Nat.le_max_right _ _)
  obtain ⟨k,hk,g⟩ := avg H
  have eq : massAt H = w := by funext i; simp only [massAt]; have := top i; omega
  rw [eq] at g
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 3))
  rw [Nat.mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hk

theorem sunflower_layer_bound {F : Fin m → Word n} (hf : Free F)
    (layer : Fin m → Nat) (h : ∀ i, layer i ≤ n)
    (ord : ∀ i j, i ≠ j → (∀ t, F i t ≤ F j t) → layer i < layer j) :
    4^n * m^3 ≤ 27^n * (n+1)^3 := by
  have u := sunflower_chain_weighted hf (fun _ => 1) layer (n+1)
    (fun i => Nat.succ_le_succ (h i)) ord
  have len (xs : List (Fin m)) : (xs.map fun _ => 1).sum = xs.length := by
    induction xs <;> simp_all [Nat.add_comm]
  rw [len,show (elems (X := Fin m)).length = m from List.length_finRange] at u
  exact u

private theorem fill {l t : List X} (hl : l.Nodup) (h : l ⊆ t)
    (g : t.length ≤ l.length) : t ⊆ l := by
  intro x hx
  apply Classical.byContradiction
  intro e
  have := (List.nodup_cons.mpr ⟨e,hl⟩).length_le_of_subset
    (show x::l ⊆ t from by intro a ha; rcases List.mem_cons.mp ha with rfl|u; exact hx; exact h u)
  simp only [List.length_cons] at this
  omega

private theorem greatestWeight (P : Nat → Prop) (zero : P 0) (H : Nat)
    (h : ∀ t, P t → t ≤ H) : ∃ k, P k ∧ ∀ t, P t → t ≤ k := by
  induction H with
  | zero => exact ⟨0,zero,h⟩
  | succ H ih =>
    by_cases e : P (H+1)
    · exact ⟨_,e,h⟩
    exact ih (fun t ht => by have := h t ht; grind)

def Above (F : Fin m → Word n) (i j : Fin m) :=
  j ≠ i ∧ ∀ t, F j t ≤ F i t

theorem weighted_chain_bound {F : Fin m → Word n} (hf : Free F)
    (inj : ∀ i j, F i = F j → i = j) (w : Fin m → Nat) (H : Nat)
    (chains : ∀ l : List (Fin m), l.Pairwise (Above F) → (l.map w).sum ≤ H) :
    4^n * ((elems.map w).sum)^3 ≤ 27^n * H^3 := by
  let occurs := fun i k => ∃ l : List (Fin m), (i::l).Pairwise (Above F) ∧ (l.map w).sum = k
  have best (i : Fin m) := greatestWeight (occurs i) ⟨[],by simp⟩ H (by
    rintro k ⟨l,g,rfl⟩
    exact chains _ (List.pairwise_cons.mp g).2)
  let p := fun i => (best i).choose
  apply sunflower_chain_weighted hf w p H
  · intro i
    obtain ⟨l,g,e⟩ := (best i).choose_spec.1
    have u := chains _ g
    rw [List.map_cons,List.sum_cons,e,Nat.add_comm] at u
    exact u
  intro i j ne le
  obtain ⟨l,g,e⟩ := (best i).choose_spec.1
  apply (best j).choose_spec.2
  refine ⟨i::l,List.pairwise_cons.mpr ⟨?_,g⟩,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨ne,le⟩
    have aBelow := ((List.pairwise_cons.mp g).1 a h).2
    exact ⟨fun eq => ne (inj i j (by subst a; funext t; exact Fin.le_antisymm (le t) (aBelow t))),
      fun t => Fin.le_trans (aBelow t) (le t)⟩
  · rw [List.map_cons,List.sum_cons,e,Nat.add_comm]

theorem sunflower_cube_bound {F : Fin m → Word n} (hf : Free F)
    (inj : ∀ i j, F i = F j → i = j) :
    4^n * m^3 ≤ 27^n * (n+1)^3 := by
  let layer := fun i => (elems.filter (fun t => F i t == 1)).length
  apply sunflower_layer_bound hf layer
  · intro i
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  intro i j ne le
  let l := elems.filter (fun t => F i t == 1)
  let s := elems.filter (fun t => F j t == 1)
  have sub : l ⊆ s := by
    intro t ht
    simp [l] at ht
    simp [s,ht.1]
    exact (by decide : ∀ a b : Bit, a ≤ b → a = 1 → b = 1) _ _ (le t) ht.2
  apply Nat.lt_of_not_ge
  intro g
  have r := fill (show l.Nodup from Indices.nodup.filter _) sub g
  apply ne
  apply inj
  funext t
  by_cases h : F j t = 1
  · have a := r (show t ∈ s from List.mem_filter.mpr ⟨Indices.complete _,by simp [h]⟩)
    simpa [h] using (List.mem_filter.mp a).2
  exact (by decide : ∀ a b : Bit, a ≤ b → b ≠ 1 → a = b) _ _ (le t) h

/-! Integer product prices. The smoothing step replaces x,y straddling
D by D and x+y-D. -/
private theorem amgm (D : Nat) (xs : List Nat) (h : xs.sum ≤ xs.length*D) :
    xs.prod ≤ D^xs.length := by
  by_cases sm : ∀ x ∈ xs, x ≤ D
  · clear h
    induction xs with
    | nil => simp
    | cons x l ih =>
      rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul (ih (by grind)) (sm x (by simp))
  obtain ⟨x,hx,large⟩ := Classical.not_forall.mp sm |>.imp fun _ g => not_imp.mp g
  have p := List.perm_cons_erase hx
  rw [p.sum_nat,p.length_eq,List.sum_cons,List.length_cons,Nat.succ_mul] at h
  have low : ∃ y ∈ xs.erase x, y ≤ D := by
    apply Classical.byContradiction
    intro e
    have aux (l : List Nat) (g : ∀ y ∈ l, D ≤ y) : l.length*D ≤ l.sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add (g _ (by simp)) (ih (by grind))
    have := aux (xs.erase x) (by grind)
    omega
  obtain ⟨y,hy,small⟩ := low
  have q := List.perm_cons_erase hy
  rw [q.sum_nat,q.length_eq,List.sum_cons,List.length_cons] at h
  let l := (xs.erase x).erase y
  have term : x*y ≤ D*(x+y-D) := by
    have u := Nat.mul_le_mul_right (D-y) (show D ≤ x by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at u
    rw [Nat.mul_sub,Nat.mul_add,Nat.mul_comm D x]
    have := Nat.mul_le_mul_left x small
    have := Nat.mul_le_mul_left D small
    omega
  have ih := amgm D ((x+y-D)::l) (by
    simp only [List.sum_cons,List.length_cons,l]; omega)
  rw [p.prod_nat,p.length_eq,List.prod_cons,List.length_cons,q.prod_nat,q.length_eq,
      List.prod_cons,← Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm _ D]
  apply Nat.le_trans (Nat.mul_le_mul_right _ term)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ih
termination_by xs.length
decreasing_by simp only [List.length_cons]; have := p.length_eq; have := q.length_eq; simp only [List.length_cons] at *; omega

private theorem pmul (l : List X) (f g : X → Nat) :
    (l.map (fun x => f x * g x)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl

private theorem ppow (l : List X) (f : X → Nat) (k : Nat) :
    (l.map (fun x => f x ^ k)).prod = (l.map f).prod ^ k := by
  induction l <;> simp_all [Nat.mul_pow]

private theorem pconst (l : List X) (k : Nat) :
    (l.map (fun _ => k)).prod = k^l.length := by
  induction l <;> simp_all [Nat.pow_succ,Nat.mul_comm]

private theorem ple (l : List X) (f g : X → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih (by grind))

abbrev Color := Fin 4
/-- The fifth symbol represents a vacant site. -/
structure Site (m : Nat) where
  missing : Color
  put : Fin m → Fin 5
  ok : ∀ i, (put i).val ≠ missing.val

def bit (c : Color) (s : Site m) (i : Fin m) := decide ((s.put i).val = c.val)
def Separated (S : List (Site m)) :=
  ∀ c i j, (∀ s ∈ S, bit c s i = bit c s j) → i = j

private theorem word_budget (l : List (Fin m)) (c : Color) (S : List (Site m))
    (w : Color → Bool → Nat) (hd : l.Nodup)
    (sep : ∀ i ∈ l, ∀ j ∈ l, (∀ s ∈ S, bit c s i = bit c s j) → i = j) :
    (l.map fun i => (S.map fun s => w s.missing (bit c s i)).prod).sum ≤
      (S.map fun s => w s.missing false + w s.missing true).prod := by
  induction S generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b l => exact False.elim ((List.nodup_cons.mp hd).1 (by
          rw [sep a (by simp) b (by simp) (by simp)]; simp))
  | cons s S ih =>
    let sub (b : Bool) := fun i => bit c s i == b
    let f (i : Fin m) := (S.map fun t => w t.missing (bit c t i)).prod
    have part (b : Bool) := ih (l.filter (sub b)) (hd.filter _) (by
      simp only [List.mem_filter,sub,beq_iff_eq]
      rintro i ⟨hi,ei⟩ j ⟨hj,ej⟩ h
      exact sep i hi j hj (by grind))
    have splitSum (xs : List (Fin m)) :
        (xs.map fun i => w s.missing (bit c s i) * f i).sum =
        w s.missing false * ((xs.filter (sub false)).map f).sum +
        w s.missing true * ((xs.filter (sub true)).map f).sum := by
      induction xs with
      | nil => simp
      | cons a xs h =>
        cases e : bit c s a <;>
          simp only [List.map_cons,List.sum_cons,h,List.filter_cons,sub,e] <;>
          simp [Nat.mul_add] <;> omega
    simp only [List.map_cons,List.prod_cons,Nat.add_mul]
    rw [splitSum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (part false)) (Nat.mul_le_mul_left _ (part true))

private theorem priced (c : Color) (S : List (Site m)) (w : Color → Bool → Nat)
    (sep : Separated S) :
    (elems.map fun i => m * (S.map fun s => w s.missing (bit c s i)).prod).prod ≤
      (S.map fun s => w s.missing false + w s.missing true).prod ^ m := by
  have b := word_budget elems c S w Indices.nodup (fun i _ j _ => sep c i j)
  let f := fun i => (S.map fun s => w s.missing (bit c s i)).prod
  have scale (xs : List (Fin m)) :
      (xs.map fun i => m * f i).sum = m * (xs.map f).sum := by
    induction xs <;> simp_all [Nat.mul_add]
  have e : (elems (X := Fin m)).length = m := List.length_finRange
  have h := amgm (S.map fun s => w s.missing false + w s.missing true).prod
    (elems.map fun i => m * f i) (by rw [scale,List.length_map,e]; exact Nat.mul_le_mul_left _ b)
  rw [List.length_map,e] at h
  exact h

private def mix4 (k : Nat) (u : Color → Nat) := u 0 * u 1 ^ k * u 2 ^ k * u 3 ^ k

private theorem mix_prod (l : List X) (k : Nat) (f : Color → X → Nat) :
    (l.map (fun i => mix4 k (fun c => f c i))).prod =
      mix4 k (fun c => (l.map (f c)).prod) := by
  simp only [mix4,pmul,ppow]

private theorem color_price (S : List (Site m)) (sep : Separated S) (k a d : Nat)
    (w : Color → Color → Bool → Nat)
    (lo : ∀ s ∈ S, ∀ i, a ≤ mix4 k (fun c => w c s.missing (bit c s i)))
    (hi : ∀ s ∈ S, mix4 k (fun c => w c s.missing false + w c s.missing true) ≤ d) :
    a^S.length * m^(1+k+k+k) ≤ d^S.length := by
  by_cases hm : m = 0
  · subst m; rw [Nat.zero_pow (by omega),Nat.mul_zero]; exact Nat.zero_le _
  let f := fun c i => (S.map (fun s => w c s.missing (bit c s i))).prod
  let g := fun c => (S.map (fun s => w c s.missing false + w c s.missing true)).prod
  have p (c : Color) : (elems.map (fun i => m * f c i)).prod ≤ g c ^ m :=
    priced c S (w c) sep
  have single (i : Fin m) : a^S.length * m^(1+k+k+k) ≤ mix4 k (fun c => m * f c i) := by
    have b := ple S (fun _ => a) (fun s => mix4 k (fun c => w c s.missing (bit c s i)))
      (fun s hs => lo s hs i)
    rw [pconst,mix_prod S k (fun c s => w c s.missing (bit c s i))] at b
    apply Nat.le_trans (Nat.mul_le_mul_right _ b)
    change mix4 k (fun c => f c i) * _ ≤ _
    apply Nat.le_of_eq
    simp only [mix4,Nat.pow_add,Nat.pow_one,Nat.mul_pow]
    ac_rfl
  have q := ple elems (fun _ => a^S.length * m^(1+k+k+k))
    (fun i => mix4 k (fun c => m * f c i)) (fun i _ => single i)
  rw [pconst,show (elems (X := Fin m)).length = m from List.length_finRange,
      mix_prod _ k (fun c i => m * f c i)] at q
  have b := ple S (fun s => mix4 k (fun c => w c s.missing false + w c s.missing true))
    (fun _ => d) hi
  rw [pconst,mix_prod S k (fun c s => w c s.missing false + w c s.missing true)] at b
  apply (Nat.pow_le_pow_iff_left hm).mp
  apply Nat.le_trans q
  apply Nat.le_trans _ (Nat.pow_le_pow_left b m)
  change _ ≤ mix4 k g ^ m
  have ex (x : Nat) : (x^k)^m = (x^m)^k := by rw [← Nat.pow_mul,Nat.mul_comm, Nat.pow_mul]
  simp only [mix4,Nat.mul_pow,ex]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (p 0) (Nat.pow_le_pow_left (p 1) _))
    (Nat.pow_le_pow_left (p 2) _)) (Nat.pow_le_pow_left (p 3) _)

private def odds (sym : Bool) (c o : Color) (v : Bool) : Nat :=
  if c = o then (if v then 0 else 1)
  else if sym then (if v then 1 else 2)
  else (if v then 18 else 25) ^ (if c = 0 then 5 else 1)

theorem four_color_sym_bound (b : Nat) (S : List (Site m)) (len : S.length = 4*b)
    (sep : Separated S) : 4^(4*b) * m^4 ≤ 27^(4*b) := by
  rw [← len]
  apply color_price S sep 1 4 27 (odds true)
  · intro s _ i
    exact (by decide +kernel : ∀ o : Color, ∀ x : Fin 5, x.val ≠ o.val →
      4 ≤ mix4 1 (fun c => odds true c o (decide (x.val = c.val)))) _ _ (s.ok i)
  · intro s _
    exact (by decide +kernel : ∀ o : Color,
      mix4 1 (fun c => odds true c o false + odds true c o true) ≤ 27) s.missing

def numC : Nat := 25^10 * 18^5
def denC : Nat := (18^5+25^5)*43^10

theorem four_color_asym_bound (b : Nat) (S : List (Site m)) (len : S.length = 3*b)
    (sep : Separated S) (h : ∀ s ∈ S, s.missing ≠ 0) :
    numC^(3*b) * m^16 ≤ denC^(3*b) := by
  rw [← len]
  apply color_price S sep 5 numC denC (odds false)
  · intro s hs i
    exact (by decide +kernel : ∀ o : Color, o ≠ 0 → ∀ x : Fin 5, x.val ≠ o.val →
      numC ≤ mix4 5 (fun c => odds false c o (decide (x.val = c.val)))) _ (h s hs) _ (s.ok i)
  · intro s hs
    exact (by decide +kernel : ∀ o : Color, o ≠ 0 →
      mix4 5 (fun c => odds false c o false + odds false c o true) ≤ denC) _ (h s hs)

theorem asym_base : denC^3 * (10^9)^16 < numC^3 * 3888394006^16 ∧
    3888394006 < 4 * 10^9 := by decide +kernel

/-- A cross selection is allowed exactly when no two selected colors
occupy the same site. -/
def Induced (S : List (Site m)) :=
  ∀ f : Color → Fin m, (∀ s ∈ S, ∀ c d, bit c s (f c) → bit d s (f d) → c = d) →
    ∀ c d, f c = f d

theorem induced_separated (S : List (Site m)) (h : Induced S) : Separated S := by
  intro c i j eq
  let f := fun d => if d = c then i else j
  have e (s) (hs : s ∈ S) (d) : bit d s (f d) = bit d s j := by
    unfold f; split
    · subst d; exact eq s hs
    rfl
  have k := h f (by
    intro s hs a b
    rw [e s hs a,e s hs b]
    simp only [bit,decide_eq_true_eq]
    intro u v; exact Fin.ext (u.symm.trans v))
  have ex : ∃ d : Color, d ≠ c :=
    (by decide : ∀ c : Color, ∃ d : Color, d ≠ c) c
  obtain ⟨d,hd⟩ := ex
  simpa [f,hd] using k c d

theorem asym_strict (b : Nat) (hb : b > 0)
    (h : numC^(3*b) * m^16 ≤ denC^(3*b)) : m < 4^b := by
  have u := Nat.pow_lt_pow_left
    (show denC^3 < numC^3 * 4^16 by decide +kernel) (Nat.ne_of_gt hb)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 16 b,Nat.pow_mul 4] at u
  exact (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h u))

/-! K4 bridge. C lists the complements. Equal intersections of the
original sets say precisely that the union of any pair contains every C k. -/
def CommonUnion (C : Fin r → List X) :=
  ∀ i j, i ≠ j → ∀ k x, x ∈ C k → x ∈ C i ∨ x ∈ C j

def Facets (C : Fin r → List X) :=
  ∃ v : Fin r → X, (∀ i j, v i = v j → i = j) ∧
    ∀ i x, x ∈ C i ↔ ∃ j, j ≠ i ∧ v j = x

/-- For r = 4 this transports the order-six tetrahedron bound from
Chapter XLVI (HypergraphTuranSOS.sunflower_density) to complements. -/
theorem complement_sunflower_iff_facets (hr : 2 ≤ r) (C : Fin r → List X)
    (nd : ∀ i, (C i).Nodup) (size : ∀ i, (C i).length = r-1)
    (distinct : ∀ i j, (∀ x, x ∈ C i ↔ x ∈ C j) → i = j) :
    CommonUnion C ↔ Facets C := by
  constructor
  · intro h
    have pick (i : Fin r) : ∃ x, x ∉ C i ∧ ∀ j, j ≠ i → x ∈ C j := by
      have other : ∃ j : Fin r, i ≠ j := by
        by_cases e : i.val = 0
        · exact ⟨⟨1,by omega⟩,fun g => by have : i.val = 1 := congrArg Fin.val g; omega⟩
        · exact ⟨⟨0,by omega⟩,fun g => e (congrArg Fin.val g)⟩
      obtain ⟨j,hj⟩ := other
      have miss : ¬ C j ⊆ C i := fun sub => hj (distinct i j fun _ =>
        ⟨fun a => fill (nd j) sub (by simp [size]) a,fun b => sub b⟩)
      have ex : ∃ x ∈ C j, x ∉ C i := by
        apply Classical.byContradiction; intro no
        exact miss fun {x} hx => Classical.byContradiction fun g => no ⟨x,hx,g⟩
      obtain ⟨x,hx,hy⟩ := ex
      exact ⟨x,hy,fun k hk => (h k i hk j x hx).resolve_right hy⟩
    let v := fun i => (pick i).choose
    have spec (i) : v i ∉ C i ∧ ∀ j, j ≠ i → v i ∈ C j := (pick i).choose_spec
    have inj (i j) (e : v i = v j) : i = j := by
      apply Classical.byContradiction
      intro g
      exact (spec i).1 (e.symm ▸ (spec j).2 i g)
    refine ⟨v,inj,fun i x => ?_⟩
    let l := (List.finRange r).erase i
    have mem (j) : j ∈ l ↔ j ≠ i := by
      unfold l; rw [(List.nodup_finRange r).mem_erase_iff]; simp
    have sub : l.map v ⊆ C i := by
      intro a ha; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact (spec j).2 i (Ne.symm ((mem j).mp hj))
    have d : (l.map v).Nodup :=
      (List.nodup_finRange r).erase i |>.map v (fun a b g e => g (inj a b e))
    have eq := fill d sub (by simp [size,l,List.length_erase_of_mem])
    have f : x ∈ C i ↔ x ∈ l.map v := ⟨fun a => eq a,fun a => sub a⟩
    simpa only [List.mem_map,mem] using f
  · rintro ⟨v,_,f⟩ i j h k x hx
    obtain ⟨a,_,rfl⟩ := (f k x).mp hx
    by_cases e : a = i
    · exact Or.inr ((f _ _).mpr ⟨a,e ▸ h,rfl⟩)
    · exact Or.inl ((f _ _).mpr ⟨a,e,rfl⟩)

/-- Edges are indexed by X. Each has two endpoints and each point
belongs to at most two edges. -/
def Link (l : List X) (inc : X → Y → Bool) :=
  (∀ i ∈ l, ∃ x y, ∀ z, inc i z = true ↔ z = x ∨ z = y) ∧
  (∀ x, (l.filter (fun i => inc i x)).length ≤ 2) ∧
  (∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, (¬ ∃ x, inc i x ∧ inc j x) →
    (¬ ∃ x, inc i x ∧ inc k x) → ∃ x, inc j x ∧ inc k x)

private theorem splitLen (l : List X) (p : X → Bool) :
    (l.filter p).length + (l.filter fun i => !p i).length = l.length := by
  simpa using (List.filter_append_perm p l).length_eq

private theorem hood (l : List X) (inc : X → Y → Bool) (h : Link l inc) (i : X) (hi : i ∈ l) :
    ∃ p : X → Bool, (l.filter p).length ≤ 3 ∧
      (∀ j, p j = true ↔ ∃ x, inc i x ∧ inc j x) ∧
      ((l.filter p).length = 3 → ∀ z, inc i z → (l.filter (fun j => inc j z)).length = 2) := by
  obtain ⟨x,y,e⟩ := h.1 i hi
  let a := fun j => inc j x
  let b := fun j => inc j y
  have u (t : List X) : (t.filter fun j => a j || b j).length +
      (t.filter fun j => a j && b j).length =
      (t.filter a).length + (t.filter b).length := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      cases ha : a j <;> cases hb : b j <;> simp [ha,hb] <;> omega
  have mem : i ∈ l.filter (fun j => a j && b j) :=
    List.mem_filter.mpr ⟨hi,by simp [a,b,e]⟩
  have pos := List.length_pos_of_mem mem
  have ax : (l.filter a).length ≤ 2 := h.2.1 x
  have by' : (l.filter b).length ≤ 2 := h.2.1 y
  have := u l
  refine ⟨fun j => a j || b j,by omega,?_,?_⟩
  · intro j
    simp only [Bool.or_eq_true,a,b,e]
    grind
  · intro g z hz
    rcases (e z).mp hz with rfl|rfl
    · change (l.filter a).length = 2; omega
    · change (l.filter b).length = 2; omega

private theorem disjoint_neighbours (l : List X) (inc : X → Y → Bool) (h : Link l inc)
    (i : X) (hi : i ∈ l) (p : X → Bool)
    (ep : ∀ j, p j = true ↔ ∃ x, inc i x ∧ inc j x) :
    (l.filter (fun j => !p j)).length ≤ 3 := by
  let t := l.filter fun j => !p j
  change t.length ≤ 3
  by_cases em : t = []
  · simp [em]
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil t em
  have rest (k) (hk : k ∈ t) : k ∈ l ∧ ¬ ∃ x, inc i x ∧ inc k x := by
    simpa [t,← ep] using hk
  obtain ⟨q,hq,eq,_⟩ := hood l inc h j (rest j hj).1
  have le (s : List X) (hs : s ⊆ l) : (s.filter (fun k => !p k)).length ≤ (s.filter q).length
      := by
    induction s with
    | nil => simp
    | cons a s ih =>
      have b := ih (fun _ g => hs (List.mem_cons_of_mem _ g))
      have u : p a = false → q a = true := by
        intro g
        have ha := hs (List.mem_cons_self ..)
        exact (eq a).mpr (h.2.2 i hi j (rest j hj).1 a ha (rest j hj).2
          (fun f => by have := (ep a).mpr f; grind))
      cases v : p a with
      | false => simp [v,u v,b]
      | true => cases w : q a <;> simp [v,w] <;> omega
  exact Nat.le_trans (le l (fun _ g => g)) hq

theorem link_six (l : List X) (inc : X → Y → Bool) (h : Link l inc) : l.length ≤ 6 := by
  by_cases ne : l = []
  · simp [ne]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l ne
  obtain ⟨p,hp,ep,_⟩ := hood l inc h i hi
  have := disjoint_neighbours l inc h i hi p ep
  have := splitLen l p
  omega

theorem link_tight (l : List X) (inc : X → Y → Bool) (h : Link l inc) (sz : l.length = 6)
    (i : X) (hi : i ∈ l) (x : Y) (hx : inc i x) :
    (l.filter fun j => inc j x).length = 2 := by
  obtain ⟨p,hp,ep,eq⟩ := hood l inc h i hi
  have := disjoint_neighbours l inc h i hi p ep
  have := splitLen l p
  exact eq (by omega) x hx

def triangles (i x : Fin 6) : Bool :=
  decide (i.val/3 = x.val/3 ∧ i ≠ x)

theorem f23_eq_six :
    (∀ (l : List X) (inc : X → Y → Bool), Link l inc → l.length ≤ 6) ∧
    Link (List.finRange 6) triangles := by
  refine ⟨link_six,?_,?_,?_⟩
  · have h : ∀ i, ∃ x y, ∀ z, triangles i z = true ↔ z = x ∨ z = y := by decide +kernel
    exact fun i _ => h i
  · decide +kernel
  · have h : ∀ i j k, (¬ ∃ x, triangles i x ∧ triangles j x) →
        (¬ ∃ x, triangles i x ∧ triangles k x) → ∃ x, triangles j x ∧ triangles k x := by
      decide +kernel
    exact fun i _ j _ k _ => h i j k

private theorem sumBound (l : List X) (f : X → Nat) (k : Nat) (h : ∀ x ∈ l, f x ≤ k) :
    (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (by grind)) (h a (by simp))

private theorem doubleCount (l : List X) (s : List Y) (p : X → Y → Bool) :
    (l.map fun x => (s.filter (p x)).length).sum =
    (s.map fun y => (l.filter fun x => p x y).length).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil]
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.map_cons,List.sum_cons,Nat.zero_add]; exact ih
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction s with
    | nil => simp
    | cons b s ih =>
      cases h : p a b <;> simp [h] <;> omega

/-- S enumerates the (k-2)-cores and F the blocks. Each block
contains choose(k,2) cores. No multiplicity convention is implicit. -/
theorem link_bound {Z : Type} (k : Nat) (F : List X) (S : List Y) (inside : X → Y → Bool)
    (inc : Y → X → Z → Bool)
    (deg : ∀ x ∈ F, (S.filter (inside x)).length = choose k 2)
    (links : ∀ y ∈ S, Link (F.filter fun x => inside x y) (inc y)) :
    choose k 2 * F.length ≤ 6 * S.length := by
  have h := sumBound S (fun y => (F.filter fun x => inside x y).length) 6
    (fun y hy => link_six _ _ (links y hy))
  rw [← doubleCount F S inside, List.map_inj_left.mpr deg,Nat.mul_comm _ 6] at h
  have e (l : List X) : (l.map fun _ => choose k 2).sum = choose k 2*l.length := by
    induction l <;> simp_all [Nat.mul_succ,Nat.add_comm]
  rwa [e] at h

/-! Finite type certificates. Outside triples are represented by their
nonempty traces. Private fresh points do not affect any pair intersection. -/
def flower (a b c : Nat) : Bool := ((a &&& b) == (a &&& c)) && ((a &&& b) == (b &&& c))
def extendsFree (G : List Nat) (a : Nat) :=
  G.all fun x => G.all fun y => x == y || !flower x y a
def clean : List Nat → Bool
  | [] => true
  | a::G => !(G.contains a) && extendsFree G a && clean G

def types8 : List (List Nat) :=
  [[7,11,21,28,41,44,49,50],[13,14,19,21,26,35,38,41],
   [13,14,21,22,25,26,35,67],[11,13,19,22,28,37,38,42,49],
   [7,11,21,26,28,38,41,44,49,50]]

private def width (G : List Nat) := (G.foldl (· ||| ·) 0).log2 + 1

def obstruction (G : List Nat) :=
  let n := width G
  let traces := (List.range (2^n)).filter fun a =>
    a != 0 && ((List.range n).filter a.testBit).length ≤ 3 &&
      !(G.contains a) && extendsFree G a
  traces.all fun a => traces.all fun b =>
    !((a &&& b) == 0 && G.all (fun x => ((a ||| b) &&& x) != 0) && extendsFree (a::G) b)

theorem eight_triple_exclusion : types8.all obstruction = true := by decide +kernel

def seven : List Nat := [7,25,26,41,42,49,50]
def ten : List Nat := [7,11,21,26,28,38,41,44,49,50]
theorem triple_witness :
    (seven.all fun x => seven.all fun y => (x &&& y) != 0) = true ∧
    (seven.all fun x => ((67 ||| 388) &&& x) != 0) = true ∧
    ([67,388].all fun y => seven.any fun x => (x &&& y) != 0) = true ∧
    clean (seven ++ [67,388]) = true ∧
    (67 &&& 388 : Nat) = 0 ∧
    ((ten ++ ten.map (· * 64)).all fun x =>
      ((List.range 12).filter x.testBit).length == 3) = true ∧
    clean (ten ++ ten.map (· * 64)) = true ∧ (ten ++ ten.map (· * 64)).length = 20 := by
  decide +kernel

theorem f33_count (a b c d e : Nat) (ha : a ≤ 6) (hb : b ≤ 6) (hc : c ≤ 6)
    (hd : d ≤ 7) (he : (if a = 6 ∨ b = 6 then 1 else 0) +
      (if a = 6 ∨ c = 6 then 1 else 0) + (if b = 6 ∨ c = 6 then 1 else 0) ≤ e) :
    a+b+c-2-e+d ≤ 20 := by split at he <;> split at he <;> split at he <;> omega

/-! Extension certificates. Each hexadecimal digit gives the new
label of one old point (least significant first). The kernel checks
the whole frontier, not just the extensions selected by a search. -/
private def moves (G : List Nat) :=
  let n := width G
  let l := List.range (n+2)
  l.flatMap fun i => (l.drop (i+1)).flatMap fun j =>
    (l.drop (j+1)).filterMap fun k =>
      let a := 2^i+2^j+2^k
      if (k == n+1 && j != n) || G.contains a ||
          G.any (fun x => (a &&& x) == 0) || !extendsFree G a then none else some a

private def renameOK (G : List Nat) (targets : List (List Nat)) (code : Nat) :=
  let l := List.range (width G)
  let p := fun i => (code >>> (4*i)) % 16
  let image := fun a : Nat => ((l.filter a.testBit).map fun i => 2^(p i)).sum
  let t := G.map image
  (l.all fun i => p i < l.length) && (l.map p).all (fun i => (l.map p).count i == 1)
    && targets.any (fun H => H.length == t.length && t.all H.contains)

private def stepOK (src targets codes : List (List Nat)) :=
  src.length == codes.length && (src.zip codes).all fun (g,ps) =>
    let ms := moves g
    ms.length == ps.length &&
      (ms.zip ps).all (fun (a,p) => renameOK (a::g) targets p)
private def layer1 : List (List Nat) :=
  [[7]]
private def perms1 : List (List Nat) :=
  [[0x2301, 0x2031, 0x12340, 0x2013, 0x12304, 0x12034]]
private def layer2 : List (List Nat) :=
  [[7, 11],
   [7, 25]]
private def perms2 : List (List Nat) :=
  [[0x1230, 0x34120, 0x31420, 0x124530, 0x1203, 0x34102, 0x31402, 0x124503, 0x20134],
   [0x31420, 0x13420, 0x412530, 0x31240, 0x13240, 0x412350, 0x453120, 0x435120, 0x20341, 0x2341, 0x34201, 0x340512, 0x304512, 0x34021, 0x340152, 0x304152]]
private def layer3 : List (List Nat) :=
  [[7, 11, 13],
   [7, 11, 21],
   [7, 25, 26],
   [7, 25, 41],
   [11, 21, 38]]
private def perms3 : List (List Nat) :=
  [[0x123450, 0x123, 0x42013, 0x40213, 0x40123],
   [0x12340, 0x341250, 0x314520, 0x42031, 0x24301, 0x345012, 0x23401, 0x425301, 0x32041, 0x452031],
   [0x23401, 0x32401, 0x423501, 0x30421, 0x3421, 0x531420, 0x513420, 0x30412, 0x3412, 0x531402, 0x513402, 0x450123, 0x405123],
   [0x351420, 0x531420, 0x3562410, 0x351240, 0x531240, 0x3562140, 0x345120, 0x450231, 0x531420, 0x351420, 0x3560421, 0x235410, 0x531240, 0x351240, 0x3560241, 0x235140],
   [0x345012, 0x435201, 0x345210, 0x5346201, 0x453021, 0x354120, 0x5364021, 0x245130, 0x254310, 0x543012, 0x534102, 0x5634012, 0x425103, 0x524301, 0x452013, 0x542031, 0x12345]]
private def layer4 : List (List Nat) :=
  [[7, 11, 13, 14],
   [7, 11, 21, 25],
   [7, 11, 21, 38],
   [7, 25, 41, 49],
   [7, 25, 42, 52],
   [11, 13, 14, 19],
   [11, 13, 19, 22],
   [11, 14, 21, 35],
   [11, 19, 37, 69],
   [11, 21, 35, 37],
   [13, 14, 19, 35],
   [13, 22, 35, 67],
   [14, 19, 37, 41]]
private def perms4 : List (List Nat) :=
  [[],
   [0x41230, 0x14320, 0x13420, 0x304512, 0x31240, 0x340152],
   [0x253140, 0x235410, 0x523104, 0x325401, 0x532014, 0x352041],
   [0x2456310, 0x2456130, 0x423510, 0x243510, 0x234510, 0x423150, 0x243150, 0x234150],
   [0x403215, 0x43251, 0x421035, 0x34521, 0x25431, 0x52341, 0x241053, 0x214503, 0x205413, 0x502314, 0x250143, 0x520134],
   [0x43120, 0x453120, 0x43102, 0x453102, 0x510423],
   [0x34120, 0x534120, 0x513240, 0x43102, 0x543102, 0x531204, 0x3124, 0x501423],
   [0x453210, 0x453120, 0x5463120, 0x534210, 0x452130, 0x534201, 0x435021, 0x4536102, 0x425301, 0x452031, 0x240351],
   [0x2345160, 0x4523610, 0x5643120, 0x5634120, 0x4356210, 0x3456210, 0x34567120, 0x2356410, 0x5623140],
   [0x145230, 0x453120, 0x435210, 0x345120, 0x3645120, 0x425310, 0x452130, 0x123450],
   [0x543210, 0x453210, 0x4563210, 0x542310, 0x452310, 0x4562310, 0x543201, 0x453201, 0x4563201, 0x542301, 0x452301, 0x4562301, 0x345012, 0x340512],
   [0x5634210, 0x4635210, 0x6435210, 0x46735120, 0x5624310, 0x5643201, 0x4653201, 0x6453201, 0x46753102, 0x5642301],
   [0x352410, 0x354210, 0x5462310, 0x452310, 0x452130, 0x451230, 0x254310, 0x253410, 0x153402, 0x531240, 0x523140, 0x521340]]
private def layer5 : List (List Nat) :=
  [[7, 11, 21, 26, 28],
   [7, 11, 21, 41, 49],
   [7, 11, 49, 81, 97],
   [11, 13, 14, 19, 21],
   [11, 13, 14, 19, 37],
   [11, 21, 22, 37, 38],
   [13, 14, 19, 21, 35],
   [13, 14, 21, 25, 35],
   [13, 14, 21, 26, 35],
   [13, 14, 21, 35, 67],
   [13, 19, 22, 25, 35],
   [14, 19, 21, 35, 41],
   [14, 19, 35, 69, 133],
   [14, 19, 37, 67, 69],
   [14, 21, 25, 35, 67],
   [14, 22, 25, 35, 37],
   [21, 26, 35, 38, 41]]
private def perms5 : List (List Nat) :=
  [[0x520341, 0x502431, 0x523014, 0x504213, 0x540123],
   [0x145230, 0x412530, 0x234510, 0x421350, 0x243150],
   [0x1234560, 0x4235610, 0x2435610, 0x2345610],
   [0x34012, 0x354012, 0x510342],
   [0x354021, 0x534201, 0x3456012, 0x230451],
   [0x543201, 0x453201, 0x3564201, 0x345210, 0x345201, 0x14523],
   [0x452310, 0x345201, 0x345201, 0x5643102, 0x542301, 0x345012, 0x530421],
   [0x5642310, 0x534210, 0x532410, 0x245130, 0x241530],
   [0x542301, 0x5642301, 0x532410, 0x532410, 0x534201, 0x534201, 0x524103, 0x521430],
   [0x5642310, 0x3456201, 0x5364210, 0x3564210, 0x36745201, 0x5642301],
   [0x435120, 0x542310, 0x541302, 0x325140, 0x204351],
   [0x452310, 0x453120, 0x541320, 0x452301, 0x245031, 0x420531],
   [0x67354120, 0x67534120, 0x35674210, 0x53674210, 0x356784012],
   [0x3546021, 0x3456201, 0x6345120, 0x65347012],
   [0x5642310, 0x5624310, 0x5623410],
   [0x534120, 0x543120, 0x534210, 0x543210, 0x453210, 0x435210, 0x453120, 0x435120, 0x45231],
   [0x432501, 0x435210, 0x452310, 0x453201, 0x452310, 0x540213, 0x105432, 0x104523]]
private def layer6 : List (List Nat) :=
  [[7, 11, 13, 49, 81, 97],
   [7, 11, 28, 44, 49, 50],
   [11, 13, 14, 19, 21, 22],
   [11, 13, 19, 22, 37, 38],
   [11, 14, 21, 22, 35, 69],
   [11, 19, 21, 22, 37, 38],
   [11, 19, 37, 38, 69, 70],
   [11, 19, 37, 69, 134, 262],
   [11, 21, 38, 67, 69, 70],
   [13, 14, 19, 21, 26, 35],
   [13, 14, 19, 21, 35, 41],
   [13, 14, 21, 22, 25, 35],
   [13, 14, 21, 25, 35, 67],
   [13, 14, 21, 26, 35, 67],
   [13, 19, 22, 35, 42, 49],
   [13, 22, 37, 38, 67, 131],
   [14, 19, 21, 26, 38, 41],
   [14, 21, 22, 25, 35, 37],
   [19, 21, 26, 35, 38, 41],
   [19, 28, 37, 38, 41, 42]]
private def perms6 : List (List Nat) :=
  [[],
   [0x315240, 0x43152, 0x312540, 0x41352, 0x315204, 0x43125, 0x312504, 0x41325],
   [0x201345],
   [0x345120, 0x354102, 0x534012, 0x12345],
   [],
   [0x104523],
   [0x3456210, 0x3456201],
   [],
   [],
   [0x532410, 0x534201, 0x425013, 0x420531],
   [0x354210, 0x532410, 0x254130, 0x431520],
   [0x5634210, 0x234501, 0x423510],
   [0x5634210, 0x5632410],
   [0x5632410, 0x5634201],
   [0x254130, 0x521430],
   [],
   [0x453201, 0x452310, 0x450231, 0x42351, 0x301524],
   [0x534120, 0x524310, 0x452031, 0x325041],
   [0x452310, 0x453201, 0x14532, 0x15423],
   [0x541023, 0x540123, 0x542310, 0x542301]]
private def layer7 : List (List Nat) :=
  [[7, 11, 21, 26, 38, 44, 49],
   [7, 25, 26, 41, 42, 49, 50],
   [7, 25, 26, 41, 44, 50, 52],
   [11, 14, 21, 22, 25, 35, 37],
   [13, 14, 21, 22, 25, 35, 67],
   [13, 14, 21, 26, 35, 38, 41],
   [13, 19, 21, 26, 35, 38, 41],
   [13, 19, 28, 37, 38, 41, 42]]
private def perms7 : List (List Nat) :=
  [[0x214350, 0x421503, 0x142035],
   [0x5234601],
   [0x23145, 0x203415, 0x230451],
   [0x425301, 0x452031, 0x145230],
   [0x5623401],
   [0x452310, 0x215043, 0x210534],
   [0x452310, 0x251340, 0x432150],
   []]
private def layer8 : List (List Nat) :=
  [[7, 11, 21, 28, 41, 44, 49, 50],
   [13, 14, 19, 21, 26, 35, 38, 41],
   [13, 14, 21, 22, 25, 26, 35, 67]]
private def perms8 : List (List Nat) :=
  [[0x43251, 0x312450],
   [0x345201, 0x342510],
   []]
private def layer9 : List (List Nat) :=
  [[11, 13, 19, 22, 28, 37, 38, 42, 49]]
private def perms9 : List (List Nat) :=
  [[0x12543]]
private def layer10 : List (List Nat) :=
  [[7, 11, 21, 26, 28, 38, 41, 44, 49, 50]]
private def perms10 : List (List Nat) :=
  [[]]
private def layer11 : List (List Nat) := []
theorem level1_closed : stepOK layer1 layer2 perms1 = true := by decide +kernel
theorem level2_closed : stepOK layer2 layer3 perms2 = true := by decide +kernel
theorem level3_closed : stepOK layer3 layer4 perms3 = true := by decide +kernel
theorem level4_closed : stepOK layer4 layer5 perms4 = true := by decide +kernel
theorem level5_closed : stepOK layer5 layer6 perms5 = true := by decide +kernel
theorem level6_closed : stepOK layer6 layer7 perms6 = true := by decide +kernel
theorem level7_closed : stepOK layer7 layer8 perms7 = true := by decide +kernel
theorem level8_closed : stepOK layer8 layer9 perms8 = true := by decide +kernel
theorem level9_closed : stepOK layer9 layer10 perms9 = true := by decide +kernel
theorem level10_closed : stepOK layer10 layer11 perms10 = true := by decide +kernel
theorem type_endpoints : layer1 = [[7]] ∧ layer8 ++ layer9 ++ layer10 = types8 ∧ layer11 = [] := by decide +kernel

/-! K3 bridge. An elementary cover proof keeps the matching number
on the actual edited rectangle, including repeated row or column edits. -/
def Matching (G M : List (X × Y)) :=
  M ⊆ G ∧ (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup

private theorem avoid [DecidableEq X] (M : List (X × Y)) (U : List X)
    (d : (M.map Prod.fst).Nodup) :
    M.length ≤ (M.filter fun e => decide (e.1 ∉ U)).length + U.length := by
  let p := fun e : X × Y => decide (e.1 ∉ U)
  have h := (List.filter_append_perm p M).length_eq
  rw [List.length_append] at h
  have g : ((M.filter (fun e => !p e)).map Prod.fst).Nodup :=
    d.sublist (List.filter_sublist.map _)
  have b := g.length_le_of_subset (l₂ := U) (by
    intro a ha; obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    simpa [p] using (List.mem_filter.mp he).2)
  rw [List.length_map] at b
  change M.length ≤ (M.filter p).length + _
  omega

private theorem konig [DecidableEq X] [DecidableEq Y] (G : List (X × Y)) (k : Nat)
    (bound : ∀ M, Matching G M → M.length ≤ k) :
    ∃ U : List X, ∃ V : List Y, U.length + V.length ≤ k ∧
      ∀ e ∈ G, e.1 ∈ U ∨ e.2 ∈ V := by
  cases G with
  | nil => exact ⟨[],[],by simp⟩
  | cons e G =>
    obtain ⟨x,y⟩ := e
    have up {M} (h : Matching G M) : Matching ((x,y)::G) M :=
      ⟨fun _ g => List.mem_cons_of_mem _ (h.1 g),h.2⟩
    obtain ⟨U,V,sz,cov⟩ := konig G k (fun M h => bound M (up h))
    by_cases has : x ∈ U ∨ y ∈ V
    · exact ⟨U,V,sz,by simp [has]; exact fun a b => cov (a,b)⟩
    have pos := bound [(x,y)] (by simp [Matching])
    simp only [List.length_cons,List.length_nil] at pos
    let R := G.filter fun e => e.1 != x
    let C := G.filter fun e => e.2 != y
    by_cases row : ∀ M, Matching R M → M.length ≤ k-1
    · obtain ⟨u,v,t,c⟩ := konig R (k-1) row
      refine ⟨x::u,v,by simp only [List.length_cons]; omega,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · simp
      by_cases g : e.1 = x
      · simp [g]
      exact (c e (List.mem_filter.mpr ⟨h,by simp [g]⟩)).imp_left (List.mem_cons_of_mem _)
    by_cases col : ∀ M, Matching C M → M.length ≤ k-1
    · obtain ⟨u,v,t,c⟩ := konig C (k-1) col
      refine ⟨u,y::v,by simp only [List.length_cons]; omega,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · simp
      by_cases g : e.2 = y
      · simp [g]
      exact (c e (List.mem_filter.mpr ⟨h,by simp [g]⟩)).imp_right (List.mem_cons_of_mem _)
    obtain ⟨M,hm⟩ := Classical.not_forall.mp row
    obtain ⟨N,hn⟩ := Classical.not_forall.mp col
    obtain ⟨a,ma⟩ := not_imp.mp hm
    obtain ⟨b,nb⟩ := not_imp.mp hn
    let A := M.filter fun e => decide (e.1 ∉ U)
    let B := N.filter fun e => decide (e.2 ∉ V)
    have la : M.length ≤ A.length + U.length := avoid M U a.2.1
    have lb : N.length ≤ B.length + V.length := by
      have g := avoid (N.map Prod.swap) V (by simpa [Function.comp_def] using b.2.2)
      simpa [List.filter_map,B,Function.comp_def] using g
    have left (e) (he : e ∈ A) : e ∈ G ∧ e.1 ≠ x ∧ e.1 ∉ U ∧ e.2 ∈ V := by
      obtain ⟨i,j⟩ := List.mem_filter.mp he
      have h := a.1 i
      simp [R] at h
      exact ⟨h.1,h.2,of_decide_eq_true j,(cov e h.1).resolve_left (of_decide_eq_true j)⟩
    have right (e) (he : e ∈ B) : e ∈ G ∧ e.2 ≠ y ∧ e.2 ∉ V ∧ e.1 ∈ U := by
      obtain ⟨i,j⟩ := List.mem_filter.mp he
      have h := b.1 i
      simp [C] at h
      exact ⟨h.1,h.2,of_decide_eq_true j,(cov e h.1).resolve_right (of_decide_eq_true j)⟩
    have bridge {Z : Type} (f : X × Y → Z) (d : (M.map f).Nodup) (t : (N.map f).Nodup)
        (h : ∀ i ∈ A, f i ≠ f (x,y)) (g : ∀ j ∈ B, f j ≠ f (x,y))
        (e : ∀ i ∈ A, ∀ j ∈ B, f i ≠ f j) : (((x,y)::(A++B)).map f).Nodup := by
      rw [List.map_cons,List.map_append,List.nodup_cons,List.nodup_append]
      refine ⟨by simp; grind,d.sublist (List.filter_sublist.map _),
        t.sublist (List.filter_sublist.map _),?_⟩
      intro u hu v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      exact e i hi j hj
    have huge := bound ((x,y)::(A++B)) (by
      refine ⟨?_,bridge Prod.fst a.2.1 b.2.1 ?_ ?_ ?_,bridge Prod.snd a.2.2 b.2.2 ?_ ?_ ?_⟩
      · intro e he
        simp at he ⊢
        grind
      all_goals grind)
    rw [List.length_cons,List.length_append] at huge
    omega
termination_by G.length
decreasing_by all_goals subst_vars; first | exact Nat.lt_succ_self _ | exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem restore [DecidableEq X] [DecidableEq Y] (U : List X) (V : List Y)
    (A B : Mat X Y) (fb : HasFactorization B n)
    (h : ∀ i j, i ∉ U → j ∉ V → A i j = B i j) :
    HasFactorization A (n+V.length+U.length) := by
  induction U generalizing A with
  | cons x U ih =>
    let T := fun i j => if i = x then B i j else A i j
    have g := ih T (by intro i j a b; unfold T; split <;> grind)
    exact .add (delta x) (fun j => A x j - B x j)
      (by intro i j; simp only [T,delta]; split <;> grind) g
  | nil =>
    simp only [List.length_nil,Nat.add_zero]
    induction V generalizing A with
    | nil =>
      have : A = B := by funext i j; exact h i j (by simp) (by simp)
      exact this.symm ▸ fb
    | cons y V ih =>
      let T := fun i j => if j = y then B i j else A i j
      have g := ih T (by intro i j a b; unfold T; split <;> grind)
      exact .add (fun i => A i y - B i y) (delta y)
        (by intro i j; simp only [T,delta]; split <;> grind) g

theorem matching_rigidity_bound [Indices X] [Indices Y] (A B : Mat X Y)
    (I : Fin m → X) (J : Fin n → Y) (G : List (Fin m × Fin n))
    (edit : ∀ i j, A (I i) (J j) ≠ B (I i) (J j) → (i,j) ∈ G)
    (nu : Nat) (maximal : ∀ M, Matching G M → M.length ≤ nu) :
    matRank (fun i j => A (I i) (J j)) - nu ≤ matRank B := by
  obtain ⟨U,V,h,c⟩ := konig G nu maximal
  have pull {D : Mat X Y} {k} (g : HasFactorization D k) :
      HasFactorization (fun i j => D (I i) (J j)) k := by
    induction g with
    | zero z => exact .zero (fun _ _ => z _ _)
    | add u v e _ ih => exact .add (u ∘ I) (v ∘ J) (fun _ _ => e _ _) ih
  have f := restore U V (fun i j => A (I i) (J j)) _ (pull (pivots B).factor) (by
    intro i j a b
    exact Classical.byContradiction fun g => (c _ (edit i j g)).elim a b)
  have := (pivots _).lower f
  omega

/-! The Walsh lower bounds work for arbitrary rational replacement values. -/
abbrev Square (n : Nat) := Mat (Fin n) (Fin n)

def sign (b : Bool) : Rat := if b then -1 else 1
/-- Three binary coordinates suffice for the two orders used here. -/
def parity (i j : Fin n) : Bool :=
  let u := i.val &&& j.val
  (u.testBit 0 ^^ u.testBit 1) ^^ u.testBit 2

def H (n : Nat) : Square n := fun i j => sign (parity i j)
def diff (A B : Square n) (i j : Fin n) := decide (A i j ≠ B i j)
def cost (A B : Square n) (i : Fin n) := (elems.filter (diff A B i)).length
def edits (A B : Square n) := (elems.map (cost A B)).sum

def Repair (A : Square n) (k s : Nat) :=
  ∃ B, edits A B = s ∧ matRank B ≤ k
def Exact (A : Square n) (k s : Nat) :=
  Repair A k s ∧ ∀ B, matRank B ≤ k → s ≤ edits A B

private def pairBit (i j t : Fin n) := parity i t ^^ parity j t
private def Balanced (n : Nat) :=
  (∀ i j : Fin n, i ≠ j → ∀ a : Bool,
    (elems.filter fun t => pairBit i j t == a).length = n/2) ∧
  (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ a b : Bool,
    (elems.filter fun t => pairBit i j t == a && pairBit i k t == b).length = n/4)

private theorem walsh4 : Balanced 4 := by unfold Balanced; decide +kernel
private theorem walsh8 : Balanced 8 := by unfold Balanced; decide +kernel

private theorem budget (l : List X) (p q f : X → Bool)
    (h : ∀ t, p t = false → q t = false → f t = true) :
    l.length ≤ (l.filter p).length + (l.filter q).length + (l.filter f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    specialize h a
    cases u : p a <;> cases v : q a <;> cases w : f a <;> simp [u,v,w] at h ⊢ <;> omega

private def Independent (B : Square n) (i j : Fin n) :=
  ∀ a b : Rat, (∀ t, a*B i t + b*B j t = 0) → a = 0 ∧ b = 0

private theorem independent {B : Square n} (bal : Balanced n) {i j : Fin n}
    (h : i ≠ j) (d : n/2 < (elems.filter (fun t =>
      !(diff (H n) B i t || diff (H n) B j t))).length) : Independent B i j := by
  have ex (a : Bool) : ∃ t, H n i t = B i t ∧ H n j t = B j t ∧ pairBit i j t = a := by
    apply Classical.byContradiction
    intro no
    have sub : (elems.filter (fun t =>
        !(diff (H n) B i t || diff (H n) B j t))) ⊆
        (elems.filter fun t => pairBit i j t == !a) := by
      intro t ht
      simp [diff] at ht
      have ne : pairBit i j t ≠ a := fun e => no ⟨t,ht.2.1,ht.2.2,e⟩
      simp [ht.1]; grind
    have le := List.Nodup.length_le_of_subset (Indices.nodup.filter _) sub
    rw [bal.1 _ _ h] at le
    omega
  intro a b e
  have u (c : Bool) : a + b*sign c = 0 := by
    obtain ⟨t,f,g,rfl⟩ := ex c
    specialize e t
    rw [← f,← g] at e
    unfold H at e
    unfold pairBit
    cases s : parity i t <;> cases v : parity j t <;> simp [sign,s,v] at e ⊢ <;> grind
  have p := u false
  have q := u true
  simp [sign] at p q
  grind

private theorem cheap_indep {B : Square n} (bal : Balanced n) {i j : Fin n}
    (h : i ≠ j) (d : cost (H n) B i + cost (H n) B j + n/2 < n) : Independent B i j := by
  apply independent bal h
  have g := budget elems (diff (H n) B i) (diff (H n) B j)
    (fun t => !(diff (H n) B i t || diff (H n) B j t)) (by simp_all)
  rw [show (elems (X := Fin n)).length = n from List.length_finRange] at g
  unfold cost at d
  omega

private theorem vectors {B : Square n} (h : matRank B ≤ 2) :
    ∃ u v x y : Fin n → Rat, ∀ i t, B i t = u i * x t + v i * y t := by
  generalize e : matRank B = k at h
  have f := (pivots B).factor
  rw [e] at f
  cases f with
  | zero z => exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,by simp [z,Rat.add_zero]⟩
  | add u x p f =>
    cases f with
    | zero z => exact ⟨u,fun _ => 0,x,fun _ => 0,by simp [p,z]⟩
    | add v y q f =>
      cases f with
      | zero z => exact ⟨u,v,x,y,by simp [p,q,z,Rat.add_zero]⟩
      | add => omega

private theorem relation {B : Square n} (h : matRank B ≤ 2) {i j k : Fin n}
    (p : Independent B i j) (q : Independent B i k) (s : Independent B j k) :
    ∃ a b c : Rat, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      ∀ t, a*B i t + b*B j t + c*B k t = 0 := by
  obtain ⟨u,v,x,y,e⟩ := vectors h
  let d := fun i j => u i * v j - u j * v i
  have nz (i j) (g : Independent B i j) : d i j ≠ 0 := by
    unfold d
    intro z
    have r := g (u j) (-u i) (fun t => by
      rw [e,e]; have := congrArg (· * y t) z; grind)
    have w := g (v j) (-v i) (fun t => by
      rw [e,e]; have := congrArg (· * x t) z; grind)
    have bad := g 0 1 (by simp [e,r.1,w.1,Rat.add_zero])
    exact (by decide : (1 : Rat) ≠ 0) bad.2
  refine ⟨d j k,-d i k,d i j,nz _ _ s,by have := nz _ _ q; grind,nz _ _ p,?_⟩
  intro t
  rw [e,e,e]
  unfold d
  grind

private theorem unionLen (l : List X) (p q : X → Bool) :
    (l.filter fun t => p t || q t).length + (l.filter fun t => p t && q t).length =
      (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases u : p a <;> cases v : q a <;> simp [u,v] <;> omega

private theorem parity_obstruction {B : Square n} (bal : Balanced n) (rank : matRank B ≤ 2)
    {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p : cost (H n) B i + cost (H n) B j + n/2 < n)
    (q : cost (H n) B i + cost (H n) B k + n/2 < n)
    (s : (elems.filter (fun t => diff (H n) B j t || diff (H n) B k t)).length + n/2 < n)
    (total : cost (H n) B i + cost (H n) B j + cost (H n) B k + n/4 < n) : False := by
  let f := diff (H n) B
  have len : (elems (X := Fin n)).length = n := List.length_finRange
  have r : Independent B j k := by
    apply independent bal jk
    have g := (List.filter_append_perm (fun t => f j t || f k t) elems).length_eq
    rw [List.length_append,len] at g
    unfold f at g
    omega
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := relation rank (cheap_indep bal ij p) (cheap_indep bal ik q) r
  let cleanAt := fun t => !(f i t || f j t || f k t)
  have big : n/4 < (elems.filter cleanAt).length := by
    have g := budget elems (fun t => f i t || f j t) (f k) cleanAt
      (fun t e u => by unfold cleanAt; rw [e,u]; rfl)
    rw [len] at g
    have w := unionLen elems (f i) (f j)
    change (elems.filter (f i)).length + (elems.filter (f j)).length +
      (elems.filter (f k)).length + _ < _ at total
    omega
  have line (t) (ht : t ∈ elems.filter cleanAt) :
      a + b * sign (pairBit i j t) + c * sign (pairBit i k t) = 0 := by
    simp [cleanAt,f,diff] at ht
    specialize h t
    rw [← ht.2.1.1,← ht.2.1.2,← ht.2.2] at h
    unfold H at h
    unfold pairBit
    cases u : parity i t <;> cases v : parity j t <;> cases w : parity k t <;>
      simp [sign,u,v,w] at h ⊢ <;> grind
  obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (elems.filter cleanAt).length by omega)
  have fixed (x y z w : Bool) (l : a+b*sign x+c*sign y = 0)
      (g : a+b*sign z+c*sign w = 0) : x = z ∧ y = w := by
    cases x <;> cases y <;> cases z <;> cases w <;> simp [sign] at l g ⊢ <;> grind
  have sub : (elems.filter cleanAt) ⊆ (elems.filter fun u =>
      pairBit i j u == pairBit i j t && pairBit i k u == pairBit i k t) := by
    intro u hu
    exact List.mem_filter.mpr ⟨Indices.complete _,by simpa using fixed _ _ _ _ (line u hu) (line t ht)⟩
  have le := List.Nodup.length_le_of_subset (Indices.nodup.filter _) sub
  rw [bal.2 i j k ij ik jk] at le
  omega

private theorem mincost (l : List X) (f : X → Nat) (k : Nat) (h : ∀ i ∈ l, k ≤ f i) :
    l.length*k ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add (h a (by simp)) (ih (by grind))

private theorem disjointBudget (l : List (Fin n)) (f : Fin n → Fin n → Bool)
    (nd : l.Nodup) (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ t, f i t → f j t → False) :
    (l.map (fun i => (elems.filter (f i)).length)).sum ≤ n := by
  let u := l.flatMap fun i => elems.filter (f i)
  have d : u.Nodup := by
    unfold u
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.nodup_append]
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
      refine ⟨Indices.nodup.filter _,ih hl (by grind),?_⟩
      intro t ht v hv eq
      obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hv
      subst v
      exact h a (by simp) j (by simp [hj]) (by grind) t
        (List.mem_filter.mp ht).2 (List.mem_filter.mp hv).2
  have le := d.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at le
  simpa only [u,List.length_flatMap] using le

theorem H8_rank2_ge_16 (B : Square 8) (rank : matRank B ≤ 2) : 16 ≤ edits (H 8) B := by
  let f := diff (H 8) B
  let d := cost (H 8) B
  apply Nat.le_of_not_gt
  intro lt
  change (elems.map d).sum < 16 at lt
  have ex : ∃ i, d i ≤ 1 := by
    apply Classical.byContradiction
    intro no
    have g := mincost elems d 2 (by grind)
    rw [show (elems (X := Fin 8)).length = 8 from List.length_finRange] at g
    omega
  obtain ⟨i,hi⟩ := ex
  let rest := (List.finRange 8).erase i
  let pred := fun j => decide (d j ≤ 2)
  let l := rest.filter pred
  let u := rest.filter fun j => !pred j
  have small (j) (hj : j ∈ l) : j ≠ i ∧ d j ≤ 2 := by
    simpa [l,rest,pred,(List.nodup_finRange 8).mem_erase_iff] using hj
  have pair (j) (hj : j ∈ l) (k) (hk : k ∈ l) (ne : j ≠ k) :
      4 ≤ (elems.filter (fun t => f j t || f k t)).length := by
    obtain ⟨ij,aj⟩ := small j hj
    obtain ⟨ik,ak⟩ := small k hk
    apply Nat.le_of_not_gt
    intro e
    unfold d at aj ak hi
    unfold f at e
    exact parity_obstruction walsh8 rank (Ne.symm ij) (Ne.symm ik) ne
      (by omega) (by omega) (by omega) (by omega)
  have sep (j) (hj : j ∈ l) (k) (hk : k ∈ l) (ne : j ≠ k) :
      d j = 2 ∧ ∀ t, f j t → f k t → False := by
    have g := pair j hj k hk ne
    have h := unionLen elems (f j) (f k)
    have a := (small j hj).2
    have b := (small k hk).2
    change _ = d j + d k at h
    refine ⟨by omega,fun t v w => ?_⟩
    have mem : t ∈ elems.filter (fun t => f j t && f k t) :=
      List.mem_filter.mpr ⟨Indices.complete _,by simp [v,w]⟩
    have := List.length_pos_of_mem mem
    omega
  have total : d i + ((l.map d).sum + (u.map d).sum) < 16 := by
    have p := (List.perm_cons_erase (List.mem_finRange i)).map d
    have e := (List.filter_append_perm pred rest).map d
    have g := e.sum_nat
    rw [List.map_append,List.sum_append] at g
    change ((List.finRange 8).map d).sum < 16 at lt
    rw [p.sum_nat,List.map_cons,List.sum_cons] at lt
    rw [g]
    exact lt
  have size : l.length + u.length = 7 := by
    have e := (List.filter_append_perm pred rest).length_eq
    rw [List.length_append,show rest.length = 7 by simp [rest,List.length_erase_of_mem]] at e
    exact e
  have high := mincost u d 3 (by simp [u,pred]; intros; omega)
  have nd : l.Nodup := ((List.nodup_finRange 8).erase i).filter pred
  have cap : (l.map d).sum ≤ 8 := disjointBudget l f nd (fun j a k b e => (sep j a k b e).2)
  have low := mincost l d 2 (by
    intro j hj
    have someOther : ∃ k ∈ l, j ≠ k := by
      apply Classical.byContradiction
      intro no
      have b := nd.length_le_of_subset (l₂ := [j]) (by intro k hk; simp; grind)
      simp only [List.length_cons,List.length_nil] at b
      omega
    obtain ⟨k,hk,ne⟩ := someOther
    exact Nat.le_of_eq (sep j hj k hk ne).1.symm)
  omega

private theorem one_pair {B : Square 4} (h : matRank B ≤ 1) (i j : Fin 4)
    (ne : i ≠ j) : 2 ≤ cost (H 4) B i + cost (H 4) B j := by
  apply Nat.le_of_not_gt
  intro g
  have u := cheap_indep walsh4 ne (B := B) (by omega)
  have f := (pivots B).factor
  generalize e : matRank B = k at h f
  cases f with
  | zero z =>
    have := u 1 0 (by simp [z,Rat.add_zero])
    grind
  | add v x p q =>
    cases q with
    | add => omega
    | zero z =>
      have a := u (v j) (-v i) (fun t => by rw [p,p,z,z]; grind)
      have := u 0 1 (by simp [p,z,a.1,Rat.add_zero])
      grind

private theorem H4_lower_two {B : Square 4} (h : matRank B ≤ 2) : 3 ≤ edits (H 4) B := by
  let d := cost (H 4) B
  have g (i j k : Fin 4) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      2 ≤ d i + d j + d k := by
    apply Nat.le_of_not_gt
    intro e
    unfold d at e
    have u := unionLen elems (diff (H 4) B j) (diff (H 4) B k)
    change _ = cost (H 4) B j + cost (H 4) B k at u
    exact parity_obstruction walsh4 h a b c (by omega) (by omega) (by omega) (by omega)
  have := g 0 1 2 (by decide) (by decide) (by decide)
  have := g 0 1 3 (by decide) (by decide) (by decide)
  have := g 0 2 3 (by decide) (by decide) (by decide)
  have := g 1 2 3 (by decide) (by decide) (by decide)
  change 3 ≤ d 0 + (d 1 + (d 2 + (d 3 + 0)))
  omega

private theorem unchanged {A B : Square n} (h : edits A B = 0) : A = B := by
  have aux (l : List (Fin n)) (g : (l.map (cost A B)).sum = 0) :
      ∀ i ∈ l, cost A B i = 0 := by
    induction l <;> simp_all
  funext i j
  have e := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero
    (aux elems h i (Indices.complete _))) j (Indices.complete _)
  simpa [diff] using e

private theorem H4_full : matRank (H 4) = 4 := by
  rw [← eliminate_eq _ (show matRank (H 4) ≤ 4 from rank_rows _)]
  decide +kernel

private abbrev Factors := List (List Rat × List Rat)
private def outer (n : Nat) : Factors → Square n
  | [] => fun _ _ => 0
  | (u,v)::l => fun i j => u.getD i.val 0 * v.getD j.val 0 + outer n l i j

private theorem factor_bound (l : Factors) : matRank (outer n l) ≤ l.length := by
  apply (pivots _).lower
  induction l with
  | nil => exact .zero (by intros; rfl)
  | cons p l ih =>
    exact .add (fun i => p.1.getD i.val 0) (fun j => p.2.getD j.val 0) (by intros; rfl) ih

private def factors4_1 : Factors :=
  [([-1, 1, 1, 1], [1, -1, -1, -1])]

theorem H4_rank1_le_4 : Repair (H 4) 1 4 :=
  ⟨outer _ factors4_1,by decide +kernel,factor_bound _⟩

private def factors4_2 : Factors :=
  [([-1, 1, 1, 1], [1, -1, -1, 0]),
   ([1, -1, -1, 1], [0, 0, 0, 1])]

theorem H4_rank2_le_3 : Repair (H 4) 2 3 :=
  ⟨outer _ factors4_2,by decide +kernel,factor_bound _⟩

private def factors4_3 : Factors :=
  [([-3, 1, 1, 1], [1, 0, 0, -1]),
   ([1, -1, 1, -1], [0, 1, 0, -1]),
   ([1, 1, -1, -1], [0, 0, 1, -1])]

theorem H4_rank3_le_1 : Repair (H 4) 3 1 :=
  ⟨outer _ factors4_3,by decide +kernel,factor_bound _⟩

private def factors8_2 : Factors :=
  [([-1, -1, 1, 1, 1, 1, 1, 1], [1, 0, -1, 0, -1, 0, -1, 0]),
   ([-1, 1, 1, -1, 1, -1, 1, -1], [0, 1, 0, -1, 0, -1, 0, -1])]

theorem H8_rank2_le_16 : Repair (H 8) 2 16 :=
  ⟨outer _ factors8_2,by decide +kernel,factor_bound _⟩

private def factors8_4 : Factors :=
  [([1, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, -1, 0, -1, 1, -2]),
   ([1, -1, 1, -1, 1, -1, 1, 3], [0, 1, 0, 1, 0, 1, 0, 1]),
   ([1, 1, -1, -1, 1, 1, -1, -1], [0, 0, 1, 1, 0, 0, 1, 1]),
   ([1, 1, 1, 1, -1, 3, -1, -1], [0, 0, 0, 0, 1, 1, -1, 1])]

theorem H8_rank4_le_6 : Repair (H 8) 4 6 :=
  ⟨outer _ factors8_4,by decide +kernel,factor_bound _⟩

private def factors8_5 : Factors :=
  [([-3, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, -1, -1, -1]),
   ([1, -1, -3, -1, 1, -1, 1, -1], [0, 1, 0, 0, 0, -1, 0, 0]),
   ([1, -3, -1, -1, 1, 1, -1, -1], [0, 0, 1, 0, 0, 0, -1, 0]),
   ([1, -1, -1, -3, 1, -1, -1, 1], [0, 0, 0, 1, 0, 0, 0, -1]),
   ([1, 1, 1, 1, -1, -1, -1, -1], [0, 0, 0, 0, 1, -1, -1, -1])]

theorem H8_rank5_le_4 : Repair (H 8) 5 4 :=
  ⟨outer _ factors8_5,by decide +kernel,factor_bound _⟩

private def factors8_6 : Factors :=
  [([-3, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, -1, -1, 0]),
   ([1, -1, -3, -1, 1, -1, 1, -1], [0, 1, 0, 0, 0, -1, 0, 0]),
   ([1, -3, -1, -1, 1, 1, -1, -1], [0, 0, 1, 0, 0, 0, -1, 0]),
   ([1, -1, -1, 1, 1, -1, -1, 1], [0, 0, 0, 1, 0, 0, 0, 0]),
   ([1, 1, 1, 1, -1, -1, -1, -1], [0, 0, 0, 0, 1, -1, -1, 0]),
   ([1, -1, -1, 1, -1, 1, 1, -1], [0, 0, 0, 0, 0, 0, 0, 1])]

theorem H8_rank6_le_3 : Repair (H 8) 6 3 :=
  ⟨outer _ factors8_6,by decide +kernel,factor_bound _⟩

def sixErrors (i j : Fin 8) : Rat :=
  if (i,j) ∈ [(3,3),(3,7),(6,7)] then 4
  else if (i,j) ∈ [(4,6),(5,4),(7,1)] then -4 else 0

theorem H8_six_entries : ∀ i j, H 8 i j - outer 8 factors8_4 i j = sixErrors i j := by
  decide +kernel

theorem H8_rank2_exact : Exact (H 8) 2 16 := ⟨H8_rank2_le_16,H8_rank2_ge_16⟩

theorem H4_rigidity_exact : Exact (H 4) 1 4 ∧ Exact (H 4) 2 3 ∧ Exact (H 4) 3 1 := by
  refine ⟨⟨H4_rank1_le_4,?_⟩,⟨H4_rank2_le_3,fun _ => H4_lower_two⟩,H4_rank3_le_1,?_⟩
  · intro B h
    have := one_pair h 0 1 (by decide)
    have := one_pair h 2 3 (by decide)
    let d := cost (H 4) B
    change 4 ≤ d 0 + (d 1 + (d 2 + (d 3 + 0)))
    unfold d
    omega
  · intro B h
    by_cases e : edits (H 4) B = 0
    · rw [← unchanged e,H4_full] at h; omega
    omega

/-! DFT₃ over Q[z]/(z²+z+1). A pair denotes a+bz.
We use the determinantal definition of rank ≤ 1 and rank ≤ 2. -/
abbrev Cyclo3 := Rat × Rat
def times3 (x y : Cyclo3) : Cyclo3 :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def minus3 (x y : Cyclo3) : Cyclo3 := (x.1-y.1,x.2-y.2)

abbrev CMatrix := Fin 3 → Fin 3 → Cyclo3
def zpow (k : Nat) : Cyclo3 := if k%3 = 0 then (1,0) else if k%3 = 1 then (0,1) else (-1,-1)
def DFT3 : CMatrix := fun i j => zpow (i.val*j.val)
def minor2 (B : CMatrix) (i j t s : Fin 3) :=
  minus3 (times3 (B i t) (B j s)) (times3 (B i s) (B j t))
def det3 (B : CMatrix) :=
  minus3 (times3 (B 0 0) (minor2 B 1 2 1 2))
    (minus3 (times3 (B 0 1) (minor2 B 1 2 0 2)) (times3 (B 0 2) (minor2 B 1 2 0 1)))

def rowChanges (B : CMatrix) (i : Fin 3) :=
  (if DFT3 i 0 = B i 0 then 0 else 1) + (if DFT3 i 1 = B i 1 then 0 else 1) +
    (if DFT3 i 2 = B i 2 then 0 else 1)
def changes (B : CMatrix) := rowChanges B 0 + rowChanges B 1 + rowChanges B 2
def MinorsZero (B : CMatrix) := ∀ i j t s, minor2 B i j t s = (0,0)

private theorem dft_pair (B : CMatrix) (h : MinorsZero B) (i j : Fin 3) (ne : i ≠ j) :
    2 ≤ rowChanges B i + rowChanges B j := by
  have nz : ∀ i j t s : Fin 3, i ≠ j → t ≠ s → minor2 DFT3 i j t s ≠ (0,0) := by
    decide +kernel
  have block (a b : Fin 3) (ab : a ≠ b) (p : DFT3 i a = B i a) (q : DFT3 i b = B i b)
      (r : DFT3 j a = B j a) (s : DFT3 j b = B j b) : False := by
    apply nz i j a b ne ab
    unfold minor2
    rw [p,q,r,s]
    exact h i j a b
  have := block 0 1 (by decide)
  have := block 0 2 (by decide)
  have := block 1 2 (by decide)
  unfold rowChanges
  grind

def dftOne : CMatrix := fun i j =>
  zpow ((if i = 2 then 2 else 0)+(if j = 2 then 2 else 0))
def dftTwo : CMatrix := fun i j => if i = 0 ∧ j = 0 then (-2,0) else DFT3 i j

theorem DFT3_rigidity :
    (MinorsZero dftOne ∧ changes dftOne = 3 ∧ ∀ B, MinorsZero B → 3 ≤ changes B) ∧
    (det3 dftTwo = (0,0) ∧ changes dftTwo = 1 ∧ ∀ B, det3 B = (0,0) → 1 ≤ changes B) := by
  refine ⟨⟨by unfold MinorsZero; decide +kernel,by decide +kernel,?_⟩,
    by decide +kernel,by decide +kernel,?_⟩
  · intro B h
    have := dft_pair B h 0 1 (by decide)
    have := dft_pair B h 0 2 (by decide)
    have := dft_pair B h 1 2 (by decide)
    unfold changes
    omega
  · intro B h
    apply Nat.le_of_not_gt
    intro g
    have row (i : Fin 3) (e : rowChanges B i = 0) : DFT3 i = B i := by
      funext j
      unfold rowChanges at e
      match j with
      | 0 | 1 | 2 => grind
    unfold changes at g
    have eq : DFT3 = B := by
      funext i
      match i with
      | 0 | 1 | 2 => apply row; omega
    rw [← eq] at h
    exact (by decide +kernel : det3 DFT3 ≠ (0,0)) h

end ATG.Combinatorics.DiagonalFilterSunflower
