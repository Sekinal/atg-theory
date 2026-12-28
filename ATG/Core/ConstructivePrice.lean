import ATG.Core.Layout
import ATG.Core.Price

/-! Exact Gauss prices, the sparse-output obstruction, and cut ranks. -/
namespace ATG.Core.ConstructivePrice

variable {S X Y I J : Type}

def Prime (p : Nat) := 1 < p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

private theorem primeTest (p : Nat) (h : 1 < p)
    (test : ∀ a b : Fin p, a.val * b.val % p = 0 → a.val = 0 ∨ b.val = 0) :
    Prime p := by
  refine ⟨h, fun a b hab => ?_⟩
  simp only [Nat.dvd_iff_mod_eq_zero] at *
  rw [Nat.mul_mod] at hab
  exact test ⟨_,Nat.mod_lt a (by omega)⟩ ⟨_,Nat.mod_lt b (by omega)⟩ hab

theorem prime2 : Prime 2 := primeTest 2 (by decide) (by decide)
theorem prime3 : Prime 3 := primeTest 3 (by decide) (by decide)
theorem prime5 : Prime 5 := primeTest 5 (by decide) (by decide)

variable {p : Nat}

def orderP (p : Nat) (hp : Prime p) (n : Nat) : Nat :=
  if h : n ≠ 0 ∧ p ∣ n then orderP p hp (n / p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h.1) hp.1

private theorem decompose (hp : Prime p) (n : Nat) (hn : n ≠ 0) :
    ∃ u, n = p ^ orderP p hp n * u ∧ ¬p ∣ u := by
  rw [orderP]
  split
  next h =>
    have e := Nat.mul_div_cancel' h.2
    obtain ⟨u,hu,g⟩ := decompose hp (n / p) (by intro z; rw [z,Nat.mul_zero] at e; exact hn e.symm)
    refine ⟨u,?_,g⟩
    rw [Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc, ← hu,e]
  next h => exact ⟨n, by simp, fun g => h ⟨hn,g⟩⟩
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.1

private theorem power_le (hp : Prime p) {n k : Nat} (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ orderP p hp n := by
  obtain ⟨u,e,h⟩ := decompose hp n hn
  constructor
  · intro d
    apply Nat.le_of_not_gt
    intro gt
    have v := Nat.dvd_trans (Nat.pow_dvd_pow p (show orderP p hp n + 1 ≤ k by omega)) d
    rw [Nat.pow_succ] at v
    exact h (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1; omega))
      (Nat.dvd_trans v (show n ∣ p ^ orderP p hp n * u from ⟨1, by rw [Nat.mul_one]; exact e.symm⟩)))
  · exact fun le => Nat.dvd_trans (Nat.pow_dvd_pow p le) ⟨_,e⟩

private theorem order_mul (hp : Prime p) {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    orderP p hp (a*b) = orderP p hp a + orderP p hp b := by
  obtain ⟨u,e,hu⟩ := decompose hp a ha
  obtain ⟨v,f,hv⟩ := decompose hp b hb
  have g : a*b = p ^ (orderP p hp a + orderP p hp b) * (u*v) := by
    rw [Nat.pow_add, Nat.mul_mul_mul_comm, ← e, ← f]
  have l (k : Nat) := power_le (k := k) hp (Nat.mul_ne_zero ha hb)
  apply Nat.le_antisymm _ ((l _).mp ⟨_,g⟩)
  apply Nat.le_of_not_gt
  intro gt
  have d := (l (_+1)).mpr gt
  rw [Nat.pow_succ] at d
  have dv : p ∣ u*v := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1; omega))
    (Nat.dvd_trans d ⟨1, by rw [Nat.mul_one]; exact g.symm⟩)
  exact (hp.2 u v dv).elim hu hv

private def ord (hp : Prime p) (a : Int) := orderP p hp a.natAbs

private theorem ord_mul (hp : Prime p) {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord hp (a*b) = ord hp a + ord hp b := by
  unfold ord
  rw [Int.natAbs_mul, order_mul hp (by omega) (by omega)]

private theorem ord_add (hp : Prime p) {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a+b ≠ 0) : min (ord hp a) (ord hp b) ≤ ord hp (a+b) := by
  let k := min (ord hp a) (ord hp b)
  have d (x : Int) (hx : x ≠ 0) : k ≤ ord hp x ↔ (↑(p^k) : Int) ∣ x := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, power_le hp (by omega)]
    rfl
  exact (d _ h).mpr (Int.dvd_add ((d a ha).mp (Nat.min_le_left ..))
    ((d b hb).mp (Nat.min_le_right ..)))

def padicLog (hp : Prime p) (q : Rat) : Cost :=
  if q = 0 then none else some (((ord hp q.den : Int) - ord hp q.num : Int) : Rat)

private theorem fraction (hp : Prime p) {n : Int} {d : Nat} (hn : n ≠ 0) (hd : d ≠ 0) :
    padicLog hp (mkRat n d) = some (((ord hp d : Int) - ord hp n : Int) : Rat) := by
  obtain ⟨m,hm,e,f⟩ := Rat.normalize_num_den' n d hd
  rw [Rat.normalize_eq_mkRat hd] at e f
  have hz : (mkRat n d).num ≠ 0 := by intro z; simp [z,hn] at e
  have g := congrArg (ord hp) e
  have j := congrArg (fun t : Nat => ord hp t) f
  rw [ord_mul hp hz (by omega)] at g
  change ord hp d = ord hp ((↑(mkRat n d).den : Int) * m) at j
  rw [ord_mul hp (by have := (mkRat n d).den_nz; omega) (by omega)] at j
  unfold padicLog
  rw [ite_eq_right (fun z => hz (Rat.num_eq_zero.mpr z)), g,j]
  congr 2
  omega

def padicVal (p : Nat) (hp : Prime p) : Valuation where
  log := padicLog hp
  bot c := by simp [padicLog]
  one := by simp [padicLog,ord]
  mul a b := by
    by_cases ha : a = 0
    · simp [ha,padicLog,plus]
    by_cases hb : b = 0
    · simp [hb,padicLog,ha,plus]
    have na := mt Rat.num_eq_zero.mp ha
    have nb := mt Rat.num_eq_zero.mp hb
    rw [Rat.mul_def',fraction hp (Int.mul_ne_zero na nb) (Nat.mul_ne_zero a.den_nz b.den_nz),
      Int.natCast_mul,ord_mul hp (by have := a.den_nz; omega) (by have := b.den_nz; omega),
      ord_mul hp na nb]
    simp only [padicLog,ha,hb,ite_false,plus,Option.bind_some,Option.map_some,Option.some.injEq]
    rw [← Rat.intCast_add]
    congr 1
    omega
  ultra a b := by
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha,hb,padicLog,Rat.zero_add]
    by_cases hb : b = 0
    · simp [ha,hb,padicLog,Rat.add_zero]
    have na := mt Rat.num_eq_zero.mp ha
    have nb := mt Rat.num_eq_zero.mp hb
    have da : (a.den : Int) ≠ 0 := by have := a.den_nz; omega
    have db : (b.den : Int) ≠ 0 := by have := b.den_nz; omega
    rw [Rat.add_def']
    by_cases z : a.num * b.den + b.num * a.den = 0
    · rw [z, ← Rat.divInt_ofNat,Rat.zero_divInt]
      simp [padicLog]
    have m := ord_add hp (Int.mul_ne_zero na db) (Int.mul_ne_zero nb da) z
    rw [ord_mul hp na db,ord_mul hp nb da] at m
    rw [fraction hp z (Nat.mul_ne_zero a.den_nz b.den_nz), Int.natCast_mul,ord_mul hp da db]
    simp only [padicLog,ha,hb,ite_false,Option.max_some_some,Option.some_le_some,Rat.max_def]
    split <;> simp only [Rat.intCast_le_intCast] at * <;> omega


theorem padic_generator (hp : Prime p) : (padicVal p hp).log p = some (-1) := by
  have h := hp.1
  have g : orderP p hp 1 = 0 := by rw [orderP]; simp [Nat.not_dvd_of_pos_of_lt (by decide) h]
  have e : orderP p hp p = 1 := by
    rw [orderP, dite_eq_left ⟨by omega, Nat.dvd_refl _⟩, Nat.div_self (by omega),g]
  change padicLog hp p = _
  simp [padicLog,ord,show p ≠ 0 by omega,e,g]

section Gauss
private theorem reflC (c : Cost) : c ≤ c := by cases c <;> simp

private theorem maxC (a b c : Cost) : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  cases a <;> cases b <;> cases c <;> simp [Rat.max_def] <;> grind

private theorem bound (xs : List X) (f : X → Cost) (c : Cost) :
    supCost (xs.map f) ≤ c ↔ ∀ x ∈ xs, f x ≤ c := by
  induction xs with
  | nil => simp [supCost]
  | cons x xs ih =>
    change max (f x) (supCost (xs.map f)) ≤ _ ↔ _
    simp [maxC,ih]

private theorem memBound [Indices X] (f : X → Cost) (x : X) :
    f x ≤ supCost (elems.map f) :=
  (bound _ _ _).mp (reflC _) x (Indices.complete _)

private theorem attained (xs : List X) (f : X → Cost) :
    supCost (xs.map f) = none ∨ ∃ x ∈ xs, supCost (xs.map f) = f x := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    change max (f x) (supCost (xs.map f)) = none ∨
      ∃ y ∈ x::xs, max (f x) (supCost (xs.map f)) = f y
    have e (a b : Cost) : max a b = a ∨ max a b = b := by
      cases a <;> cases b <;> simp [Rat.max_def] <;> grind
    rcases e (f x) (supCost (xs.map f)) with h|h
    · exact .inr ⟨x,by simp,h⟩
    rw [h]
    grind

private theorem plusMono {a b c d : Cost} (h : a ≤ c) (g : b ≤ d) :
    plus a b ≤ plus c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [plus] <;> grind

private theorem totalBound (v : Valuation) (xs : List X) (f : X → Rat) (c : Cost)
    (h : ∀ x ∈ xs, v.log (f x) ≤ c) : v.log (total xs f) ≤ c := by
  induction xs with
  | nil => rw [show total [] f = 0 from rfl,(v.bot _).mpr rfl]; simp
  | cons x xs ih =>
    rw [total_cons]
    exact Cost.trans (v.ultra ..) ((maxC ..).mpr ⟨h x (by simp),ih (by grind)⟩)

def gauss (v : Valuation) [Indices X] (T : X → Rat) :=
  supCost (elems.map fun x => v.log (T x))

private theorem gauss_le (v : Valuation) [Indices X] (T : X → Rat) (c : Cost) :
    gauss v T ≤ c ↔ ∀ x, v.log (T x) ≤ c := by
  simp [gauss,bound,Indices.complete]

def gaussPriceOf (S : Type) (v : Valuation) :
    Price S v (fun _ => 0) (fun _ => supCost) where
  val _ := gauss v
  val_eq_bot _ T := by
    have h := gauss_le v T none
    simp [v.bot] at h
    simp [h,Live]
  val_tmul L M T U := by
    apply Cost.antisymm
    · apply (gauss_le ..).mpr
      intro q
      rw [tmul,v.mul]
      exact plusMono (memBound (fun x => v.log (T x)) _) (memBound (fun y => v.log (U y)) _)
    unfold gauss
    rcases attained elems (fun x => v.log (T x)) with h|⟨x,_,h⟩ <;> rw [h]
    · simp [plus]
    rcases attained elems (fun y => v.log (U y)) with g|⟨y,_,g⟩ <;> rw [g]
    · cases v.log (T x) <;> simp [plus]
    rw [← v.mul]
    exact memBound (fun q => v.log (tmul T U q)) (x,y)
  val_smul _ c T := by
    apply Cost.antisymm
    · apply (gauss_le ..).mpr
      intro x
      rw [smul,v.mul]
      exact plusMono (reflC _) (memBound (fun y => v.log (T y)) _)
    unfold gauss
    rcases attained elems (fun x => v.log (T x)) with h|⟨x,_,h⟩ <;> rw [h]
    · cases v.log c <;> simp [plus]
    rw [← v.mul]
    exact memBound (fun y => v.log (smul c T y)) x
  mono_kernel := by
    intro X Y _ _ L M k T _ hk
    apply (gauss_le ..).mpr
    intro y
    apply totalBound
    intro x _
    rw [v.mul]
    have e : plus (gauss v T) (some 0) = gauss v T := by
      cases gauss v T <;> simp [plus,Rat.add_zero]
    exact e ▸ (plusMono (memBound (fun z => v.log (T z)) x) (hk (x,y)))
  width_ext _ _ _ := rfl
  width_nonneg _ := Rat.le_refl
  width_singleton _ := rfl
  direct := by
    intro X I _ _ s L T hs _ hb
    simp only [soft,ite_true]
    apply Cost.antisymm
    · apply (gauss_le ..).mpr
      intro x
      apply totalBound
      intro i _
      exact Cost.trans (memBound (fun z => v.log (T i z)) x)
        (memBound (fun j => gauss v (T j)) i)
    apply (bound ..).mpr
    intro i _
    apply (gauss_le ..).mpr
    intro x
    by_cases hz : T i x = 0
    · rw [(v.bot _).mpr hz]; simp
    have e : blockSum T x = T i x := by
      obtain ⟨a,ha⟩ : ∃ a, a ∈ s := by cases s <;> simp_all
      apply total_single Indices.nodup (Indices.complete i)
      intro j _ ne
      exact Classical.byContradiction fun h => ne (hb a ha j i x x ((L.equiv a).refl x) h hz)
    rw [← e]
    exact memBound (fun z => v.log (blockSum T z)) x

def gaussPrice (S : Type) (p : Nat) (hp : Prime p) :
    Price S (padicVal p hp) (fun _ => 0) (fun _ => supCost) :=
  gaussPriceOf S (padicVal p hp)

end Gauss

open scoped Classical

def maxList (l : List Nat) := l.foldr max 0
def sumList (l : List Nat) := l.sum

/-- Common laws, with kernel monotonicity supplied separately below. -/
structure RankLaws (S : Type) (W : List S → Nat) where
  val {X : Type} [Indices X] : Layout S X → (X → Rat) → Nat
  val_eq_zero {X : Type} [Indices X] (L : Layout S X) (T) : val L T = 0 ↔ ¬ Live T
  val_tmul {X Y : Type} [Indices X] [Indices Y] (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T * val M U
  val_smul {X : Type} [Indices X] (L : Layout S X) (c T) :
    c ≠ 0 → val L (smul c T) = val L T
  width_ext : ∀ s t, (∀ a, a ∈ s ↔ a ∈ t) → W s = W t
  width_singleton : ∀ a, W [a] = 0
  direct {X I : Type} [Indices X] [Indices I] {s : List S} {L : Layout S X}
      {T : I → X → Rat} : s ≠ [] → L.Supported s → IsBlock s L T →
      (W s = 0 → val L (blockSum T) = maxList (elems.map fun i => val L (T i))) ∧
      (W s = 1 → val L (blockSum T) = sumList (elems.map fun i => val L (T i)))
  val_shared (s : List S) (hs : s ≠ []) (n : Nat) :
    val (Layout.shared s hs (Fin n)) (label (Fin n)) = if n = 0 then 0 else n ^ W s

structure MultPrice (S : Type) (W : List S → Nat) extends RankLaws S W where
  mono_kernel {X Y : Type} [Indices X] [Indices Y] {L : Layout S X} {M : Layout S Y}
    {k} (T) : (L.prod M).Pure k → val M (contract T k) ≤ val L T

theorem broadcast [Indices Y] : contract (label (Fin 1)) (fun _ : Fin 1 × Y => 1) = label Y := by
  funext y
  apply Eq.trans (total_single Indices.nodup (Indices.complete (0 : Fin 1))
    (by intro i _ ne; exact False.elim (ne (by omega))))
  simp [label]

theorem MultPrice.collapse {W : List S → Nat} (P : MultPrice S W)
    (s : List S) (hs : s ≠ []) : W s = 0 := by
  have h := P.mono_kernel (L := Layout.shared s hs (Fin 1))
    (M := Layout.shared s hs (Fin 2)) (label _) (.scalar 1)
  rw [broadcast,P.val_shared,P.val_shared] at h
  cases e : W s with
  | zero => rfl
  | succ k =>
    rw [e] at h
    simp [Nat.pow_succ] at h
    have := Nat.pow_pos (a := 2) (n := k) (by decide)
    omega

/-- Even logarithmic FlexPrice cannot charge positive log cost for these labels. -/
theorem flex_label_bound (v : Valuation) (P : FlexPrice S v) [Indices X]
    (L : Layout S X) : P.val L (label X) ≤ some 0 := by
  have h := P.mono_kernel (L := Layout.unit S) (M := L) FlexPrice.one (.scalar 1)
    (fun _ => by rw [v.one]; simp)
  have e : contract FlexPrice.one (fun _ : Unit × X => 1) = label X := by
    funext x
    change total [()] _ = _
    simp [total,FlexPrice.one,label,Rat.add_zero]
  rwa [e,P.val_unit] at h

/-- The sparse kernel rule actually determines the whole FlexPrice. -/
theorem flex_gauss (v : Valuation) (P : FlexPrice S v) (L : Layout S X)
    [Indices X] (T : X → Rat) : P.val L T = gauss v T := by
  classical
  have unit (c : Rat) : P.val (.unit S) (fun _ => c) = v.log c := by
    have h := P.val_smul (.unit S) c FlexPrice.one
    rw [P.val_unit,show smul c FlexPrice.one = fun _ => c by funext; simp [smul,FlexPrice.one]] at h
    cases e : v.log c <;> rw [e] at h <;> simpa [plus,Rat.add_zero] using h
  apply Cost.antisymm
  · by_cases live : Live T
    · obtain ⟨w,hw⟩ := live
      obtain ⟨x,e⟩ : ∃ x, gauss v T = v.log (T x) := by
        rcases attained elems (fun x => v.log (T x)) with h|⟨x,_,h⟩
        · have b := (gauss_le v T _).mp (reflC _) w
          change gauss v T = none at h
          rw [h] at b
          simp [v.bot,hw] at b
        exact ⟨x,h⟩
      have top := (gauss_le v T _).mp (reflC _)
      rw [e] at top
      have nz : T x ≠ 0 := by
        intro z
        have b := top w
        rw [(v.bot _).mpr z] at b
        simp [v.bot,hw] at b
      by_cases sites : Nonempty S
      · obtain ⟨a⟩ := sites
        obtain ⟨s,hs⟩ := L.finite
        let M := Layout.shared (a::s) (by simp) X
        let k (p : X × X) := T p.1 / T x * (if p.1 = p.2 then 1 else 0)
        have hk : (M.prod L).Pure k := by
          apply Layout.Pure.mul (k := fun p : X × X => T p.1 / T x)
            (l := fun p : X × X => if p.1 = p.2 then 1 else 0)
          · exact .localFactor a fun _ _ h => congrArg (fun y => T y / T x) (h.1 (by simp))
          apply L.pure_id.comap (M := M.prod L) id
          intro b p q h
          refine ⟨?_,h.2⟩
          by_cases hb : b ∈ s
          · exact (h.1 (by simp [hb])) ▸ (L.equiv b).refl _
          exact hs b hb _ _
        have bnd (p : X × X) : v.log (k p) ≤ some 0 := by
          by_cases q : p.1 = p.2
          · simp only [k,q,ite_true,Rat.mul_one,Rat.div_def,v.mul]
            have h := plusMono (top p.2) (reflC (v.log (T x)⁻¹))
            rwa [← v.mul (T x),Rat.mul_inv_cancel _ nz,v.one] at h
          simp [k,q,(v.bot 0).mpr rfl]
        have eq : contract (smul (T x) (label X)) k = T := by
          funext y
          unfold contract
          rw [total_single Indices.nodup (Indices.complete y) (by intro z _ ne; simp [k,ne])]
          simp only [k,smul,label,ite_true,Rat.mul_one]
          rw [Rat.mul_comm,Rat.div_mul_cancel nz]
        have h := P.mono_kernel (smul (T x) (label X)) hk bnd
        rw [eq,P.val_smul] at h
        rw [e]
        apply Cost.trans h
        have g := plusMono (reflC (v.log (T x))) (flex_label_bound v P M)
        have right (d : Cost) : plus d (some 0) = d := by cases d <;> simp [plus,Rat.add_zero]
        rwa [right] at g
      have eq : contract (fun _ : Unit => T x) (fun _ : Unit × X => 1) = T := by
        funext y
        have z := L.sep x y (fun a => False.elim (sites ⟨a⟩))
        change total [()] _ = _
        simp [total,z,Rat.add_zero]
      have h := P.mono_kernel (L := .unit S) (M := L) (fun _ => T x) (.scalar 1)
        (fun _ => by rw [v.one]; simp)
      rwa [eq,unit,← e] at h
    rw [(P.val_eq_bot _ _).mpr live]
    simp
  apply (gauss_le ..).mpr
  intro x
  let k (p : X × Unit) : Rat := if p.1 = x then 1 else 0
  have hk : (L.prod (.unit S)).Pure k :=
    L.pure_id.comap (M := L.prod (.unit S)) (fun p => (p.1,x))
      fun a _ _ h => ⟨h.1,(L.equiv a).refl _⟩
  have e : contract T k = fun _ => T x := by
    funext y
    unfold contract
    rw [total_single Indices.nodup (Indices.complete x) (by intro z _ ne; simp [k,ne])]
    simp [k]
  have h := P.mono_kernel T hk (by
    intro p
    by_cases b : p.1 = x <;> simp [k,b,v.one,(v.bot 0).mpr rfl])
  rwa [e,unit] at h

def Hits (U : S → Bool) (s : List S) (b : Bool) := ∃ a ∈ s, U a = b
noncomputable def cutWidth (U : S → Bool) (s : List S) :=
  if Hits U s true ∧ Hits U s false then 1 else 0

theorem no_crossing_price (U : S → Bool) {s : List S} (h : cutWidth U s = 1) :
    ¬ Nonempty (MultPrice S (cutWidth U)) := by
  rintro ⟨P⟩
  have hs : s ≠ [] := by intro e; simp [e,cutWidth,Hits] at h
  have := P.collapse s hs
  omega

/-! Matrix rank via Schur complements and outer-product certificates. -/

abbrev Mat (X Y : Type) := X → Y → Rat

def schur (A : Mat X Y) (i : X) (j : Y) : Mat X Y :=
  fun x y => A x y - A x j / A i j * A i y

inductive Pivots : Mat X Y → Nat → Prop
  | zero {A} : (∀ x y, A x y = 0) → Pivots A 0
  | step {A n i j} : A i j ≠ 0 → Pivots (schur A i j) n → Pivots A (n+1)

inductive HasFactorization : Mat X Y → Nat → Prop
  | zero {A} : (∀ x y, A x y = 0) → HasFactorization A 0
  | add {A B n} (u : X → Rat) (v : Y → Rat) :
      (∀ x y, A x y = u x * v y + B x y) → HasFactorization B n → HasFactorization A (n+1)

variable {A B : Mat X Y} {n m : Nat}

theorem Pivots.factor (h : Pivots A n) : HasFactorization A n := by
  induction h with
  | zero h => exact .zero h
  | @step A n i j _ _ ih =>
    exact .add (fun x => A x j / A i j) (A i) (by intro x y; simp only [schur]; grind) ih

private theorem HasFactorization.elimRow (h : HasFactorization A n) (i : X) (u : X → Rat) :
    HasFactorization (fun x y => A x y - u x * A i y) n := by
  induction h with
  | zero h => exact .zero (by simp [h,Rat.sub_self])
  | add f g e _ ih =>
    exact .add (fun x => f x - u x * f i) g (by intro x y; rw [e,e]; grind) ih

private theorem HasFactorization.elimCol (h : HasFactorization A n) (j : Y) (v : Y → Rat) :
    HasFactorization (fun x y => A x y - A x j * v y) n := by
  induction h with
  | zero h => exact .zero (by simp [h,Rat.sub_self])
  | add f g e _ ih =>
    exact .add f (fun y => g y - g j * v y) (by intro x y; rw [e,e]; grind) ih

private theorem strip (h : HasFactorization A n) (i : X) (j : Y) (nz : A i j ≠ 0) :
    ∃ k, ∃ u : X → Rat, n = k+1 ∧ HasFactorization (fun x y => A x y - u x * A i y) k := by
  induction h with
  | zero h => exact False.elim (nz (h i j))
  | @add A B n f g e hb ih =>
    by_cases z : f i = 0
    · have ne : B i j ≠ 0 := by simpa [e,z,Rat.zero_add] using nz
      obtain ⟨k,u,rfl,t⟩ := ih ne
      exact ⟨_,u,rfl,.add f g (by intro x y; rw [e,e,z]; grind) t⟩
    · refine ⟨_,fun x => f x / f i,rfl,?_⟩
      have eq : (fun x y => A x y - f x / f i * A i y) =
          (fun x y => B x y - f x / f i * B i y) := by
        funext x y
        rw [e,e]
        have := Rat.div_mul_cancel (a := f x) z
        grind
      rw [eq]
      exact hb.elimRow _ _

private theorem stripPivot (f : HasFactorization A m) {i j} (nz : A i j ≠ 0) :
    ∃ k, m = k+1 ∧ HasFactorization (schur A i j) k := by
    obtain ⟨k,u,rfl,t⟩ := strip f i j nz
    refine ⟨_,rfl,?_⟩
    have eq : schur A i j = fun x y =>
        A x y - u x * A i y - (A x j - u x * A i j) * (A i y / A i j) := by
      funext x y
      unfold schur
      have := Rat.div_mul_cancel (a := A i y) nz
      simp only [Rat.div_def] at *
      grind
    rw [eq]
    exact t.elimCol j (fun y => A i y / A i j)

theorem Pivots.lower (h : Pivots A n) (f : HasFactorization A m) : n ≤ m := by
  induction h generalizing m with
  | zero => exact Nat.zero_le _
  | step nz _ ih =>
    obtain ⟨k,rfl,t⟩ := stripPivot f nz
    exact Nat.succ_le_succ (ih t)

private theorem existsPivot (f : HasFactorization A m) : ∃ n, Pivots A n := by
  induction m generalizing A with
  | zero => cases f with | zero h => exact ⟨_,.zero h⟩
  | succ m ih =>
    by_cases nz : ∃ x y, A x y ≠ 0
    · obtain ⟨x,y,h⟩ := nz
      obtain ⟨k,e,t⟩ := stripPivot f h
      cases Nat.succ.inj e
      obtain ⟨n,hn⟩ := ih t
      exact ⟨_,.step h hn⟩
    exact ⟨_,.zero (by grind)⟩

private theorem finiteRows (A : Mat X Y) (l : List X) (h : ∀ x, x ∉ l → ∀ y, A x y = 0) :
    HasFactorization A l.length := by
  induction l generalizing A with
  | nil => exact .zero fun x => h x (by simp)
  | cons i l ih =>
    let B x y := if x = i then 0 else A x y
    refine .add (fun x => if x = i then 1 else 0) (A i) ?_ (ih B ?_)
    · intro x y
      by_cases e : x = i <;> simp [B,e,Rat.zero_add,Rat.add_zero]
    · intro x hx y
      unfold B
      split
      · rfl
      exact h x (by grind) y

private theorem pivotExists [Indices X] (A : Mat X Y) : ∃ n, Pivots A n :=
  existsPivot (finiteRows A elems fun x h => False.elim (h (Indices.complete x)))

noncomputable def matRank [Indices X] (A : Mat X Y) := Classical.choose (pivotExists A)

theorem pivots [Indices X] (A : Mat X Y) : Pivots A (matRank A) :=
  Classical.choose_spec (pivotExists A)

theorem Pivots.rank [Indices X] (h : Pivots A n) : matRank A = n :=
  Nat.le_antisymm ((pivots A).lower h.factor) (h.lower (pivots A).factor)

theorem rank_zero [Indices X] : matRank A = 0 ↔ ∀ x y, A x y = 0 := by
  constructor
  · intro e
    have h := pivots A
    rw [e] at h
    cases h with | zero h => exact h
  exact fun h => (Pivots.zero h).rank

/-- A pivot sequence can run unchanged beside a disjoint matrix. -/
theorem Pivots.disjointAdd (h : Pivots A n) (g : Pivots B m)
    (hr : ∀ x y z, A x y ≠ 0 → B x z = 0)
    (hc : ∀ x y z, A x y ≠ 0 → B z y = 0) :
    Pivots (fun x y => A x y + B x y) (n+m) := by
  induction h with
  | zero h => simpa [h,Rat.zero_add] using g
  | @step A n i j nz _ ih =>
    rw [Nat.succ_add]
    have r := hr i j
    have c := hc i j
    have ri (z) := r z nz
    have cj (z) := c z nz
    apply Pivots.step (i := i) (j := j)
    · simpa [ri,Rat.add_zero] using nz
    have e : schur (fun x y => A x y + B x y) i j =
        fun x y => schur A i j x y + B x y := by
      funext x y
      simp only [schur,ri,cj,Rat.add_zero]
      grind
    rw [e]
    apply ih
    · intro x y z a
      by_cases b : A x y = 0
      · exact hr x j z (by intro d; simp [schur,b,d,Rat.div_def,Rat.sub_self] at a)
      exact hr x y z b
    · intro x y z a
      by_cases b : A x y = 0
      · exact hc i y z (by intro d; simp [schur,b,d,Rat.sub_self] at a)
      exact hc x y z b

def kron (A : Mat X Y) (B : Mat I J) : Mat (X × I) (Y × J) :=
  fun x y => A x.1 y.1 * B x.2 y.2

/-- Eliminate a scaled copy of B on fibre (i,j). D vanishes along that
row and column of fibres and is left unchanged by every pivot. -/
private theorem fibre {B : Mat I J} (g : Pivots B m)
    (D : Mat (X × I) (Y × J)) (hd : Pivots D n) (u : X → Rat) (v : Y → Rat)
    (i : X) (j : Y) (hi : u i ≠ 0) (hj : v j ≠ 0)
    (r : ∀ a y, D (i,a) y = 0) (c : ∀ x b, D x (j,b) = 0) :
    Pivots (fun x y => u x.1 * v y.1 * B x.2 y.2 + D x y) (m+n) := by
  induction g with
  | zero h => simpa [h,Rat.zero_add] using hd
  | @step B m a b nz _ ih =>
    rw [Nat.succ_add]
    have ne : u i * v j * B a b ≠ 0 := by simp [Rat.mul_eq_zero,hi,hj,nz]
    apply Pivots.step (i := (i,a)) (j := (j,b))
    · simpa [r,Rat.add_zero] using ne
    have e : schur (fun x y => u x.1 * v y.1 * B x.2 y.2 + D x y) (i,a) (j,b) =
        fun x y => u x.1 * v y.1 * schur B a b x.2 y.2 + D x y := by
      funext x y
      simp only [schur,r,c,Rat.add_zero,Rat.div_def,Rat.inv_mul_rev]
      have := Rat.mul_inv_cancel _ hi
      have := Rat.mul_inv_cancel _ hj
      grind
    rw [e]
    exact ih

theorem Pivots.kron_mul {B : Mat I J} (h : Pivots A n) (g : Pivots B m) :
    Pivots (kron A B) (n*m) := by
  induction h with
  | zero h => rw [Nat.zero_mul]; exact .zero (by simp [kron,h])
  | @step A n i j nz _ ih =>
    let u x := A x j / A i j
    have eq : kron A B = fun x y => u x.1 * A i y.1 * B x.2 y.2 +
        kron (schur A i j) B x y := by
      funext x y
      simp only [u,kron,schur]
      grind
    rw [eq,Nat.succ_mul,Nat.add_comm]
    apply fibre g _ ih u (A i) i j _ nz
    · intro a y
      simp only [kron,schur]
      grind
    · intro x b
      simp only [kron,schur,Rat.div_mul_cancel nz]
      grind
    · unfold u
      grind

theorem rank_kron [Indices X] [Indices I] (A : Mat X Y) (B : Mat I J) :
    matRank (kron A B) = matRank A * matRank B :=
  ((pivots A).kron_mul (pivots B)).rank


private theorem rank_one_le [Indices X] (A : Mat X Y) (u : X → Rat) (v : Y → Rat)
    (e : ∀ x y, A x y = u x * v y) : matRank A ≤ 1 :=
  (pivots A).lower (.add u v (B := fun _ _ => 0) (by simp [e,Rat.add_zero]) (.zero (by simp)))

private theorem rank_scale_le [Indices X] (A : Mat X Y) (c : Rat) :
    matRank (fun x y => c * A x y) ≤ matRank A := by
  apply (pivots _).lower
  have f := (pivots A).factor
  generalize matRank A = n at *
  induction f with
  | zero h => exact .zero (by simp [h])
  | add u v e _ ih =>
    exact .add (fun x => c * u x) v (by intro x y; rw [e]; grind) ih

theorem rank_scale [Indices X] (A : Mat X Y) {c : Rat} (hc : c ≠ 0) :
    matRank (fun x y => c * A x y) = matRank A := by
  apply Nat.le_antisymm (rank_scale_le ..)
  have h := rank_scale_le (fun x y => c * A x y) c⁻¹
  simpa only [← Rat.mul_assoc,Rat.inv_mul_cancel _ hc,Rat.one_mul] using h

def side (U : S → Bool) (L : Layout S X) (b : Bool) := (L.map U).rel b

variable {U : S → Bool} {L : Layout S X} {M : Layout S Y}
private theorem both {x y : X} (h : side U L true x y) (g : side U L false x y) : x = y :=
  (L.map U).sep _ _ (by intro b; cases b <;> assumption)

noncomputable def mask (U : S → Bool) (L : Layout S X) (b : Bool) (x z : X) : Rat :=
  if side U L b x z then 1 else 0

noncomputable def flatOn (U : S → Bool) (L : Layout S X) (T : X → Rat)
    (l : List X) : Mat X X := fun x y =>
  total l fun z => T z * mask U L true x z * mask U L false y z

noncomputable def flat (U : S → Bool) [Indices X] (L : Layout S X) (T : X → Rat) :=
  flatOn U L T elems

noncomputable def cutRank (U : S → Bool) [Indices X] (L : Layout S X) (T : X → Rat) :=
  matRank (flat U L T)

variable [Indices X] [Indices Y]

theorem flat_at (T : X → Rat) {x y z : X}
    (r : side U L true x z) (c : side U L false y z) :
    flat U L T x y = T z := by
  unfold flat flatOn
  rw [total_single Indices.nodup (Indices.complete z) ?_]
  · simp [mask,r,c]
  intro w _ ne
  have hn : ¬ (side U L true x w ∧ side U L false y w) :=
    fun ⟨a,b⟩ => ne (both (((L.map U).equiv true).trans
      (((L.map U).equiv true).symm a) r) (((L.map U).equiv false).trans
      (((L.map U).equiv false).symm b) c))
  unfold mask
  split <;> split <;> simp <;> grind

theorem flat_diag (U : S → Bool) (L : Layout S X) (T : X → Rat) (x : X) :
    flat U L T x x = T x :=
  flat_at T (((L.map U).equiv true).refl x) (((L.map U).equiv false).refl x)

private theorem flat_witness {T : X → Rat} {x y : X} (h : flat U L T x y ≠ 0) :
    ∃ z, side U L true x z ∧ side U L false y z ∧ T z ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply total_zero
  intro z _
  unfold mask
  split <;> split <;> simp <;> grind

theorem cut_zero (U : S → Bool) (L : Layout S X) (T : X → Rat) :
    cutRank U L T = 0 ↔ ¬ Live T := by
  rw [cutRank,rank_zero]
  constructor
  · rintro h ⟨x,hx⟩
    exact hx ((flat_diag U L T x).symm.trans (h x x))
  intro h x y
  exact Classical.byContradiction fun ne => by
    obtain ⟨z,_,_,hz⟩ := flat_witness ne
    exact h ⟨z,hz⟩

omit [Indices X] [Indices Y] in
private theorem mask_prod (U : S → Bool) (L : Layout S X) (M : Layout S Y)
    (b : Bool) (x y : X × Y) :
    mask U (L.prod M) b x y = mask U L b x.1 y.1 * mask U M b x.2 y.2 := by
  have e : side U (L.prod M) b x y ↔ side U L b x.1 y.1 ∧ side U M b x.2 y.2 := by
    unfold side
    rw [Layout.map_prod]
    rfl
  simp only [mask,e]
  split <;> split <;> split <;> simp <;> grind

theorem flat_prod (U : S → Bool) (L : Layout S X) (M : Layout S Y) (T V) :
    flat U (L.prod M) (tmul T V) = kron (flat U L T) (flat U M V) := by
  funext x y
  unfold kron flat flatOn
  rw [← total_grid]
  change total (grid elems elems) _ = _
  congr 1
  funext z
  simp only [tmul,mask_prod]
  grind

theorem cut_mul (U : S → Bool) (L : Layout S X) (M : Layout S Y) (T V) :
    cutRank U (L.prod M) (tmul T V) = cutRank U L T * cutRank U M V := by
  rw [cutRank,flat_prod,rank_kron]
  rfl

theorem cut_scale (U : S → Bool) (L : Layout S X) (c T) (hc : c ≠ 0) :
    cutRank U L (smul c T) = cutRank U L T := by
  have e : flat U L (smul c T) = fun x y => c * flat U L T x y := by
    funext x y
    unfold flat flatOn
    rw [← total_scale]
    simp only [smul,Rat.mul_assoc]
  rw [cutRank,e,rank_scale _ hc]
  rfl

private theorem cold_rank {s : List S} (hL : L.Supported s) (hw : cutWidth U s = 0)
    (T : X → Rat) : cutRank U L T = if Live T then 1 else 0 := by
  split
  next live =>
    have nz := mt (cut_zero U L T).mp (fun h => h live)
    suffices cutRank U L T ≤ 1 by omega
    have trivialSide (b : Bool) (h : ¬ Hits U s b) (x y : X) : side U L b x y :=
      fun a e => hL a (fun ha => h ⟨a,ha,e⟩) x y
    by_cases a : Hits U s true
    · have b : ¬ Hits U s false := by intro b; simp [cutWidth,a,b] at hw
      apply rank_one_le _ T (fun _ => 1)
      intro x y
      rw [flat_at T (((L.map U).equiv true).refl x) (trivialSide _ b y x),Rat.mul_one]
    apply rank_one_le _ (fun _ => 1) T
    intro x y
    rw [flat_at T (trivialSide _ a x y) (((L.map U).equiv false).refl y),Rat.one_mul]
  next h => exact (cut_zero U L T).mpr h

omit [Indices X] in
private theorem maxLive (l : List I) (T : I → X → Rat) :
    maxList (l.map fun i => if Live (T i) then 1 else 0) =
      if ∃ i ∈ l, Live (T i) then 1 else 0 := by
  induction l with
  | nil => simp [maxList]
  | cons i l ih =>
    change max (if Live (T i) then 1 else 0) (maxList _) = _
    rw [ih]
    by_cases a : Live (T i) <;> by_cases b : ∃ j ∈ l, Live (T j) <;> simp [a,b]

private theorem flat_add (U : S → Bool) (L : Layout S X) (T V : X → Rat) :
    flat U L (fun x => T x + V x) = fun x y => flat U L T x y + flat U L V x y := by
  funext x y
  simp only [flat,flatOn,Rat.add_mul,total_add]

private theorem hot_blocks {s : List S} {T : I → X → Rat} (hb : IsBlock s L T)
    (hw : cutWidth U s = 1) (l : List I) (hl : l.Nodup) :
    cutRank U L (fun x => total l fun i => T i x) =
      (l.map fun i => cutRank U L (T i)).sum := by
  induction l with
  | nil =>
    apply (cut_zero ..).mpr
    exact fun ⟨_,h⟩ => h rfl
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp hl
    let V x := total l fun j => T j x
    have sep (b : Bool) (x y z : X) (r : side U L b x y) (c : side U L b x z)
        (t : T i y ≠ 0) (v : V z ≠ 0) : False := by
      have hits : Hits U s true ∧ Hits U s false := by
        unfold cutWidth at hw
        split at hw <;> grind
      obtain ⟨a,ha,e⟩ : Hits U s b := by cases b; exact hits.2; exact hits.1
      apply v
      apply total_zero
      intro j hj
      have rel := (L.equiv a).trans ((L.equiv a).symm (r a e)) (c a e)
      exact Classical.byContradiction fun ne => ni ((hb a ha i j y z rel t ne).symm ▸ hj)
    simp only [total_cons,List.map_cons,List.sum_cons,← ih nd]
    change matRank (flat U L (fun x => T i x + V x)) = _
    rw [flat_add]
    apply Pivots.rank
    apply (pivots _).disjointAdd (pivots _)
    · intro x y z h
      obtain ⟨a,r,_,t⟩ := flat_witness h
      apply Classical.byContradiction
      intro ne
      obtain ⟨d,c,_,v⟩ := flat_witness ne
      exact sep true x a d r c t v
    · intro x y z h
      obtain ⟨a,_,r,t⟩ := flat_witness h
      apply Classical.byContradiction
      intro ne
      obtain ⟨d,_,c,v⟩ := flat_witness ne
      exact sep false y a d r c t v


private theorem point_rank (U : S → Bool) (L : Layout S X) [DecidableEq X] (i : X) :
    cutRank U L (fun x => if x = i then 1 else 0) = 1 := by
  let D (x : X) : Rat := if x = i then 1 else 0
  have h : cutRank U L D ≠ 0 := fun e => (cut_zero ..).mp e ⟨i,by simp [D]⟩
  have le : cutRank U L D ≤ 1 := by
    apply rank_one_le _ (fun x => mask U L true x i) (fun y => mask U L false y i)
    intro x y
    unfold flat flatOn
    rw [total_single Indices.nodup (Indices.complete i) (by intro j _ ne; simp [D,ne])]
    simp [D]
  change cutRank U L D = 1
  omega

theorem cut_shared (U : S → Bool) (s : List S) (hs : s ≠ []) (n : Nat) :
    cutRank U (Layout.shared s hs (Fin n)) (label (Fin n)) =
      if n = 0 then 0 else n ^ cutWidth U s := by
  let L := Layout.shared s hs (Fin n)
  have support : L.Supported s := fun _ hn _ _ h => False.elim (hn h)
  by_cases hz : n = 0
  · rw [ite_eq_left hz]
    apply (cut_zero ..).mpr
    rintro ⟨i,_⟩
    have := i.isLt
    omega
  rw [ite_eq_right hz]
  by_cases hw : cutWidth U s = 0
  · have live : Live (label (Fin n)) := ⟨⟨0,by omega⟩,by simp [label]⟩
    rw [cold_rank support hw,ite_eq_left live,hw,Nat.pow_zero]
  have w : cutWidth U s = 1 := by unfold cutWidth at *; split <;> grind
  let D (i x : Fin n) : Rat := if x = i then 1 else 0
  have e : label (Fin n) = fun x => total elems fun i => D i x := by
    funext x
    rw [total_single Indices.nodup (Indices.complete x) (by intro i _ ne; simp [D,Ne.symm ne])]
    simp [label,D]
  rw [e,hot_blocks (T := D) (label_blocks s hs) w _ Indices.nodup,w,Nat.pow_one]
  simp only [D,point_rank,List.map_const']
  change (List.replicate (List.finRange n).length 1).sum = n
  simp

noncomputable def cutLaws (U : S → Bool) : RankLaws S (cutWidth U) where
  val := cutRank U
  val_eq_zero := cut_zero U
  val_tmul := cut_mul U
  val_smul := cut_scale U
  width_ext s t e := by
    have h (b) : Hits U s b = Hits U t b := propext (by simp [Hits,e])
    unfold cutWidth
    rw [h,h]
  width_singleton a := by cases h : U a <;> simp [cutWidth,Hits,h]
  direct hs hL hT := by
    constructor
    · intro hw
      simp only [cold_rank hL hw,live_block hs hT,maxLive,Indices.complete,true_and]
    · intro hw
      exact hot_blocks hT hw elems Indices.nodup
  val_shared := cut_shared U


/-! Two-sided linear maps and the precise output condition. -/

def act (P : Mat Y X) (u : X → Rat) (y : Y) := total elems fun x => P y x * u x

def mix (P Q : Mat Y X) (A : Mat X X) : Mat Y Y :=
  fun y z => act P (fun x => act Q (A x) z) y

omit [Indices Y] in
private theorem act_add (P : Mat Y X) (f g : X → Rat) (y) :
    act P (fun x => f x + g x) y = act P f y + act P g y := by
  simp only [act,Rat.mul_add,total_add]

omit [Indices Y] in
private theorem act_scale (P : Mat Y X) (f : X → Rat) (a : Rat) (y) :
    act P (fun x => a * f x) y = a * act P f y := by
  unfold act
  rw [← total_scale]
  congr 1
  funext x
  grind

omit [Indices Y] in
private theorem mix_add (P Q : Mat Y X) (A B : Mat X X) (y z) :
    mix P Q (fun i j => A i j + B i j) y z = mix P Q A y z + mix P Q B y z := by
  simp only [mix,act_add]

omit [Indices Y] in
private theorem mix_outer (P Q : Mat Y X) (u v : X → Rat) (y z) :
    mix P Q (fun i j => u i * v j) y z = act P u y * act Q v z := by
  simp only [mix,act_scale]
  rw [Rat.mul_comm (act P u y),← act_scale]
  congr 1
  funext x
  exact Rat.mul_comm ..

omit [Indices Y] in
private theorem mix_zero (P Q : Mat Y X) (y z) :
    mix P Q (fun _ _ => 0) y z = 0 := by
  apply total_zero
  intro i _
  simp only [show act Q (fun _ => 0) z = 0 from total_zero (by simp),Rat.mul_zero]

theorem rank_mix (P Q : Mat Y X) (A : Mat X X) :
    matRank (mix P Q A) ≤ matRank A := by
  apply (pivots _).lower
  have f := (pivots A).factor
  generalize matRank A = n at *
  induction f with
  | zero h =>
    apply HasFactorization.zero
    intro x y
    simp only [show _ = (fun _ _ => (0 : Rat)) from funext fun x => funext (h x),mix_zero]
  | @add A B n u v e _ ih =>
    apply HasFactorization.add (act P u) (act Q v) _ ih
    intro x y
    rw [show A = _ from funext fun i => funext (e i),mix_add,mix_outer]

def Rectangular (U : S → Bool) (L : Layout S X) :=
  ∀ x y, ∃ z, side U L true x z ∧ side U L false y z

def Local (U : S → Bool) (L : Layout S X) (M : Layout S Y) (b : Bool) (f : X × Y → Rat) :=
  ∀ x x' y y', side U L b x x' → side U M b y y' → f (x,y) = f (x',y')

omit [Indices X] [Indices Y] in
theorem split_kernel (U : S → Bool) {k} (h : (L.prod M).Pure k) :
    ∃ f g, Local U L M true f ∧ Local U L M false g ∧ ∀ p, k p = f p * g p := by
  induction h with
  | scalar c => exact ⟨fun _ => c, fun _ => 1, by simp [Local],by simp [Local],by simp⟩
  | @localFactor a k h =>
    cases e : U a with
    | true => exact ⟨k,fun _ => 1,fun _ _ _ _ r c => h _ _ ⟨r a e,c a e⟩,by simp [Local],by simp⟩
    | false => exact ⟨fun _ => 1,k,by simp [Local],fun _ _ _ _ r c => h _ _ ⟨r a e,c a e⟩,by simp⟩
  | mul _ _ i j =>
    obtain ⟨f,g,a,b,e⟩ := i
    obtain ⟨u,v,c,d,q⟩ := j
    refine ⟨fun x => f x * u x,fun x => g x * v x,?_,?_,?_⟩
    · intro x x' y y' r t
      simp only [a _ _ _ _ r t,c _ _ _ _ r t]
    · intro x x' y y' r t
      simp only [b _ _ _ _ r t,d _ _ _ _ r t]
    intro x
    simp only [e,q]
    grind

/-- Pick one representative per class, so duplicated rows contribute only once. -/
private noncomputable def rep (U : S → Bool) (L : Layout S X) (b : Bool) (x : X) :=
  Classical.choose (show ∃ z, side U L b z x from ⟨x,((L.map U).equiv b).refl x⟩)

omit [Indices X] in
private theorem rep_rel (U : S → Bool) (L : Layout S X) (b : Bool) (x : X) :
    side U L b (rep U L b x) x :=
  Classical.choose_spec (show ∃ z, side U L b z x from ⟨x,((L.map U).equiv b).refl x⟩)

omit [Indices X] in
private theorem rep_eq {b : Bool} {x y : X} (r : side U L b x y) :
    rep U L b x = rep U L b y := by
  have e := (L.map U).equiv b
  have eq : (fun z => side U L b z x) = (fun z => side U L b z y) :=
    funext fun _ => propext ⟨fun t => e.trans t r,fun t => e.trans t (e.symm r)⟩
  unfold rep
  congr

private noncomputable def transfer (U : S → Bool) (L : Layout S X) (b : Bool)
    (f : X × Y → Rat) : Mat Y X := fun y x => if x = rep U L b x then f (x,y) else 0

omit [Indices Y] in
private theorem transfer_mask {b : Bool} {f : X × Y → Rat} (h : Local U L M b f)
    (x : X) {y z : Y} (r : side U M b y z) :
    act (transfer U L b f) (fun i => mask U L b i x) y = f (x,z) := by
  have d := rep_rel U L b x
  unfold act
  rw [total_single Indices.nodup (Indices.complete (rep U L b x)) ?_]
  · simp only [transfer,mask,ite_eq_left d,ite_eq_left (rep_eq d).symm,Rat.mul_one]
    exact h _ _ _ _ d r
  intro i _ ne
  by_cases a : side U L b i x
  · simp [mask,transfer,rep_eq a,ne]
  simp [mask,a]

omit [Indices Y] in
private theorem mix_on {f g : X × Y → Rat} (hf : Local U L M true f)
    (hg : Local U L M false g) (T : X → Rat) (l : List X) {y z t : Y}
    (r : side U M true y t) (c : side U M false z t) :
    mix (transfer U L true f) (transfer U L false g) (flatOn U L T l) y z =
      total l (fun i => T i * (f (i,t) * g (i,t))) := by
  induction l with
  | nil => exact mix_zero ..
  | cons x l ih =>
    have e : flatOn U L T (x::l) = fun i j =>
        T x * mask U L true i x * mask U L false j x + flatOn U L T l i j := by
      funext i j
      exact total_cons ..
    rw [e,mix_add,mix_outer _ _ (fun i => T x * mask U L true i x)
      (fun j => mask U L false j x),act_scale,transfer_mask hf x r,transfer_mask hg x c,
      ih,total_cons,Rat.mul_assoc]

theorem cut_mono (T : X → Rat) {k} (hk : (L.prod M).Pure k) (rect : Rectangular U M) :
    cutRank U M (contract T k) ≤ cutRank U L T := by
  obtain ⟨f,g,hf,hg,e⟩ := split_kernel U hk
  have eq : flat U M (contract T k) =
      mix (transfer U L true f) (transfer U L false g) (flat U L T) := by
    funext y z
    obtain ⟨t,r,c⟩ := rect y z
    rw [flat_at _ r c,flat,mix_on hf hg T _ r c]
    simp only [contract,e]
  rw [cutRank,eq]
  exact rank_mix ..

structure RectPrice (S : Type) (U : S → Bool) extends RankLaws S (cutWidth U) where
  mono_kernel {X Y : Type} [Indices X] [Indices Y] {L : Layout S X} {M : Layout S Y}
    {k} (T) : (L.prod M).Pure k → Rectangular U M → val M (contract T k) ≤ val L T

noncomputable def cutRankPrice (U : S → Bool) : RectPrice S U where
  toRankLaws := cutLaws U
  mono_kernel T h r := cut_mono T h r


/-- Necessity can already be tested with one scalar broadcast. -/
theorem rectangular_iff (U : S → Bool) (M : Layout S Y) :
    Rectangular U M ↔ cutRank U M (label Y) ≤ 1 := by
  constructor
  · intro r
    apply rank_one_le _ (fun _ => 1) (fun _ => 1)
    intro x y
    obtain ⟨z,a,b⟩ := r x y
    rw [flat_at _ a b]
    simp [label]
  intro h x y
  let A := flat U M (label Y)
  have d (z : Y) : A z z = 1 := flat_diag U M (label Y) z
  have ne : matRank A ≠ 0 := fun e => by
    have g := rank_zero.mp e x x
    rw [d] at g
    contradiction
  change matRank A ≤ 1 at h
  have f := (pivots A).factor
  rw [show matRank A = 1 by omega] at f
  cases f with
  | add u v e g =>
    cases g with
    | zero z =>
      have eq (i j) : A i j = u i * v j := by rw [e,z,Rat.add_zero]
      have a : u x ≠ 0 := by intro q; have := d x; simp [eq,q] at this
      have b : v y ≠ 0 := by intro q; have := d y; simp [eq,q] at this
      have nz : A x y ≠ 0 := by simp [eq,Rat.mul_eq_zero,a,b]
      obtain ⟨t,r,c,_⟩ := flat_witness nz
      exact ⟨t,r,c⟩

theorem universal_target (U : S → Bool) (M : Layout S Y) :
    Rectangular U M ↔ ∀ {Z : Type} [Indices Z] (N : Layout S Z) (T : Z → Rat) (k),
      (N.prod M).Pure k → cutRank U M (contract T k) ≤ cutRank U N T := by
  constructor
  · intro h Z _ N T k hk
    exact cut_mono T hk h
  intro h
  apply (rectangular_iff U M).mpr
  let N : Layout S (Fin 1) := {
    rel := fun _ _ _ => True
    equiv := fun _ => ⟨by simp,by simp,by simp⟩
    sep := by intro x y _; omega
    finite := ⟨[],by simp⟩ }
  have a := h N (label _) _ (.scalar 1)
  rw [broadcast] at a
  apply Nat.le_trans a
  exact (rectangular_iff U N).mp fun x _ => ⟨x,fun _ _ => True.intro,fun _ _ => True.intro⟩

/-- The original interface is inhabited for exactly the noncrossing cuts. -/
noncomputable def uncutPrice (U : S → Bool) (h : ∀ s, cutWidth U s = 0) :
    MultPrice S (cutWidth U) where
  toRankLaws := cutLaws U
  mono_kernel := by
    intro X Y _ _ L M k T hk
    apply cut_mono T hk
    obtain ⟨s,hs⟩ := M.finite
    apply (rectangular_iff U M).mpr
    rw [cold_rank (L := M) (s := s) hs (h s)]
    split <;> decide

/-! Integer weights as multiplicities. The empty product is the live indicator. -/

def expandCuts : List (S → Bool) → List Nat → List (S → Bool)
  | u::us,c::cs => List.replicate c u ++ expandCuts us cs
  | _,_ => []

noncomputable def active (us : List (S → Bool)) (s : List S) :=
  us.filter fun u => decide (cutWidth u s = 1)

noncomputable def treeWidth (us : List (S → Bool)) (s : List S) := (active us s).length

noncomputable def weightedVal (us : List (S → Bool)) (L : Layout S X) (T : X → Rat) :=
  if Live T then (us.map fun u => cutRank u L T).prod else 0

theorem weighted_cons (u : S → Bool) (us : List (S → Bool)) (L : Layout S X) (T) :
    weightedVal (u::us) L T = cutRank u L T * weightedVal us L T := by
  by_cases h : Live T <;> simp [weightedVal,h]

theorem weighted_zero (us : List (S → Bool)) (L : Layout S X) (T) :
    weightedVal us L T = 0 ↔ ¬ Live T := by
  induction us with
  | nil => simp [weightedVal]
  | cons u us ih => rw [weighted_cons,Nat.mul_eq_zero,cut_zero,ih,or_self]

theorem weighted_mul (us : List (S → Bool)) (L : Layout S X) (M : Layout S Y) (T V) :
    weightedVal us (L.prod M) (tmul T V) = weightedVal us L T * weightedVal us M V := by
  induction us with
  | nil => by_cases a : Live T <;> by_cases b : Live V <;> simp [weightedVal,live_tmul,a,b]
  | cons u us ih =>
    rw [weighted_cons,weighted_cons,weighted_cons,cut_mul,ih,Nat.mul_mul_mul_comm]

theorem weighted_scale (us : List (S → Bool)) (L : Layout S X) (c T) (hc : c ≠ 0) :
    weightedVal us L (smul c T) = weightedVal us L T := by
  have h : Live (smul c T) ↔ Live T := by simp [Live,smul,Rat.mul_eq_zero,hc]
  simp [weightedVal,cut_scale _ _ _ _ hc,h]

theorem weighted_mono (us : List (S → Bool)) (T : X → Rat) {k} (hk : (L.prod M).Pure k)
    (h : ∀ u ∈ us, Rectangular u M) :
    weightedVal us M (contract T k) ≤ weightedVal us L T := by
  induction us with
  | nil =>
    have g : Live (contract T k) → Live T := by
      rintro ⟨y,a⟩
      apply Classical.byContradiction
      intro z
      exact a (total_zero fun x _ => by
        have : T x = 0 := Classical.byContradiction fun b => z ⟨x,b⟩
        simp [this])
    simp [weightedVal]
    grind
  | cons u us ih =>
    rw [weighted_cons,weighted_cons]
    exact Nat.mul_le_mul (cut_mono T hk (h u (by simp))) (ih (by grind))

theorem width_cons (u : S → Bool) (us : List (S → Bool)) (s : List S) :
    treeWidth (u::us) s = cutWidth u s + treeWidth us s := by
  by_cases h : cutWidth u s = 1
  · simp [treeWidth,active,h,Nat.add_comm]
  have z : cutWidth u s = 0 := by unfold cutWidth at *; split <;> grind
  simp [treeWidth,active,z]

theorem weighted_shared (us : List (S → Bool)) (s : List S) (hs : s ≠ []) (n : Nat) :
    weightedVal us (Layout.shared s hs (Fin n)) (label (Fin n)) =
      if n = 0 then 0 else n ^ treeWidth us s := by
  induction us with
  | nil =>
    have h : Live (label (Fin n)) ↔ n ≠ 0 := by
      constructor
      · rintro ⟨x,_⟩
        have := x.isLt
        omega
      exact fun hn => ⟨⟨0,by omega⟩,by simp [label]⟩
    by_cases hn : n = 0 <;> simp [weightedVal,h,treeWidth,active,hn]
  | cons u us ih =>
    rw [weighted_cons,ih,cut_shared,width_cons,Nat.pow_add]
    split <;> simp

theorem weighted_step (u : S → Bool) (us : List (S → Bool)) (c : Nat) (cs : List Nat)
    (L : Layout S X) (T) (s : List S) :
    weightedVal (expandCuts (u::us) (c::cs)) L T =
      cutRank u L T ^ c * weightedVal (expandCuts us cs) L T ∧
    treeWidth (expandCuts (u::us) (c::cs)) s =
      c * cutWidth u s + treeWidth (expandCuts us cs) s := by
  simp only [expandCuts]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ,List.cons_append,weighted_cons,width_cons,ih.1,ih.2,
      Nat.pow_succ,Nat.succ_mul]
    constructor
    · simp only [Nat.mul_assoc,Nat.mul_comm]
    omega

structure RectFlexPrice (S : Type) (us : List (S → Bool)) where
  val {X : Type} [Indices X] : Layout S X → (X → Rat) → Nat
  val_eq_zero {X : Type} [Indices X] (L : Layout S X) (T) : val L T = 0 ↔ ¬ Live T
  val_tmul {X Y : Type} [Indices X] [Indices Y] (L : Layout S X) (M : Layout S Y) (T V) :
    val (L.prod M) (tmul T V) = val L T * val M V
  val_smul {X : Type} [Indices X] (L : Layout S X) (c T) :
    c ≠ 0 → val L (smul c T) = val L T
  mono_kernel {X Y : Type} [Indices X] [Indices Y] {L : Layout S X} {M : Layout S Y}
    {k} (T) : (L.prod M).Pure k → (∀ u ∈ us, Rectangular u M) →
      val M (contract T k) ≤ val L T
  val_shared (s : List S) (hs : s ≠ []) (n : Nat) :
    val (Layout.shared s hs (Fin n)) (label (Fin n)) = if n = 0 then 0 else n ^ treeWidth us s

noncomputable def weightedCutFlexPrice (Us : List (S → Bool)) (cs : List Nat) :
    RectFlexPrice S (expandCuts Us cs) where
  val := weightedVal _
  val_eq_zero := weighted_zero _
  val_tmul := weighted_mul _
  val_smul := weighted_scale _
  mono_kernel T h r := weighted_mono _ T h r
  val_shared := weighted_shared _

variable [Indices I]

theorem active_value (us : List (S → Bool)) {s : List S} (hL : L.Supported s)
    (T : X → Rat) (ht : Live T) :
    weightedVal us L T = ((active us s).map fun u => cutRank u L T).prod := by
  induction us with
  | nil => simp [weightedVal,ht,active]
  | cons u us ih =>
    rw [weighted_cons,ih]
    by_cases h : cutWidth u s = 1
    · simp [active,h]
    have z : cutWidth u s = 0 := by unfold cutWidth at *; split <;> grind
    rw [cold_rank hL z,ite_eq_left ht]
    simp [active,z]

theorem weighted_blocks (us : List (S → Bool)) {s : List S} {T : I → X → Rat}
    (hs : s ≠ []) (hL : L.Supported s) (hb : IsBlock s L T) (ht : ∃ i, Live (T i)) :
    weightedVal us L (blockSum T) =
      ((active us s).map fun u => (elems.map fun i => cutRank u L (T i)).sum).prod := by
  rw [active_value us hL _ ((live_block hs hb).mpr ht)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro u hu
  exact hot_blocks hb (of_decide_eq_true (List.mem_filter.mp hu).2) elems Indices.nodup

/-! Concrete layouts. Matrix multiplication is the triangle of three shared wires. -/
def isolateZero (a : Nat) := decide (a = 0)

theorem wire (n : Nat) :
    (cutRankPrice isolateZero).val (Layout.shared [0,1] (by decide) (Fin n)) (label _) = n := by
  rw [(cutRankPrice isolateZero).val_shared]
  by_cases h : n = 0 <;> simp [cutWidth,Hits,isolateZero,h]

def triangle (n : Nat) : Layout Nat (Fin n × Fin n × Fin n) :=
  (Layout.shared [0,1] (by decide) _).prod
    ((Layout.shared [1,2] (by decide) _).prod (Layout.shared [2,0] (by decide) _))

theorem matrix_multiplication (n : Nat) :
    (cutRankPrice isolateZero).val (triangle n) (label _) = n*n := by
  unfold triangle
  rw [← label_tmul,← label_tmul,(cutRankPrice isolateZero).val_tmul,
    (cutRankPrice isolateZero).val_tmul,(cutRankPrice isolateZero).val_shared,
    (cutRankPrice isolateZero).val_shared,(cutRankPrice isolateZero).val_shared]
  by_cases h : n = 0 <;> simp [cutWidth,Hits,isolateZero,h]

theorem M2 : (cutRankPrice isolateZero).val (triangle 2) (label _) = 4 :=
  matrix_multiplication 2


/-! Hölder in any linearly ordered field. Roots are specified by equations.
The statement therefore also works in ordered subfields containing the roots. -/
section Holder
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

omit [Std.LawfulOrderLT K] in
private theorem posPow {t : K} (ht : 0 < t) (n : Nat) : 0 < t ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih ht

private theorem sumLower (l : List K) (t : K) (h : ∀ x ∈ l, t ≤ x) :
    (Nat.cast l.length : K) * t ≤ l.sum := by
  induction l with
  | nil => simp only [List.length_nil,List.sum_nil,Semiring.natCast_zero]; grind
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,List.sum_cons,Semiring.natCast_succ]
    grind

private theorem prodUpper (l : List K) {t : K} (ht : 0 ≤ t)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ t) : l.prod ≤ t ^ l.length := by
  induction l with
  | nil => rw [List.length_nil,List.prod_nil,Semiring.pow_zero]; grind
  | cons x l ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    have d := ih (fun y hy => h y (by simp [hy]))
    have q := OrderedRing.mul_le_mul_of_nonneg_left d a
    have p : 0 ≤ t ^ l.length := by
      generalize l.length = n
      induction n with
      | zero => rw [Semiring.pow_zero]; have : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
      | succ n g => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg g ht
    have r := OrderedRing.mul_le_mul_of_nonneg_left b p
    rw [List.length_cons,List.prod_cons,Semiring.pow_succ]
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem extract {l : List K} {x : K} (h : x ∈ l) :
    ∃ r : List K, l.length = r.length+1 ∧ l.sum = x + r.sum ∧ l.prod = x*r.prod ∧
      ∀ z, z ∈ l ↔ z = x ∨ z ∈ r := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e|g
    · subst a
      exact ⟨l,rfl,List.sum_cons,List.prod_cons,fun _ => List.mem_cons⟩
    obtain ⟨r,hl,hs,hp,hm⟩ := ih g
    refine ⟨a::r,by simp [hl],?_,?_,?_⟩
    · rw [List.sum_cons,List.sum_cons,hs]; grind
    · rw [List.prod_cons,List.prod_cons,hp]; grind
    grind

private theorem balance (l : List K) {t : K} (ht : 0 ≤ t)
    (nn : ∀ x ∈ l, 0 ≤ x) (hs : l.sum ≤ (Nat.cast l.length : K)*t)
    (hp : t^l.length ≤ l.prod) : ∀ x ∈ l, x = t := by
  by_cases big : ∃ x ∈ l, t < x
  · obtain ⟨x,hx,tx⟩ := big
    obtain ⟨r,len,s,p,mem⟩ := extract hx
    rw [len,Semiring.natCast_succ,s] at hs
    rw [len,Semiring.pow_succ,p] at hp
    have small : ∃ y ∈ r, y < t := by
      apply Classical.byContradiction
      intro no
      have := sumLower r t (by grind)
      grind
    obtain ⟨y,hy,yt⟩ := small
    obtain ⟨q,lr,sr,pr,mr⟩ := extract hy
    rw [lr,Semiring.natCast_succ,sr] at hs
    rw [lr,Semiring.pow_succ,pr] at hp
    have yn := nn y ((mem y).mpr (.inr hy))
    have pt : 0 < t := by grind
    let z := x+y-t
    have zn : 0 ≤ z := by unfold z; grind
    have pn : 0 < q.prod := by
      have pos := posPow pt (q.length+2)
      rw [Semiring.pow_succ,Semiring.pow_succ] at pos
      apply Classical.byContradiction
      intro hn
      have le := OrderedRing.mul_le_mul_of_nonneg_left (show q.prod ≤ 0 by grind) yn
      have := OrderedRing.mul_le_mul_of_nonneg_left le (show 0 ≤ x by grind)
      grind
    have less : x*y < t*z := by
      have := OrderedRing.mul_pos (show 0 < x-t by grind) (show 0 < t-y by grind)
      unfold z
      grind
    have strict := OrderedRing.mul_lt_mul_of_pos_right less pn
    have high : t^(z::q).length < (z::q).prod := by
      rw [List.length_cons,Semiring.pow_succ,List.prod_cons]
      apply Classical.byContradiction
      intro no
      have := OrderedRing.mul_le_mul_of_nonneg_left
        (show z*q.prod ≤ t^q.length*t by grind) ht
      grind
    have n' : ∀ a ∈ z::q, 0 ≤ a := by grind
    have s' : (z::q).sum ≤ (Nat.cast (z::q).length : K)*t := by
      rw [List.sum_cons,List.length_cons,Semiring.natCast_succ]
      unfold z
      grind
    have all := balance (z::q) ht n' s' (by grind)
    have := prodUpper (z::q) ht (fun a ha => ⟨n' a ha,by rw [all a ha]; grind⟩)
    grind
  intro x hx
  obtain ⟨r,len,s,p,mem⟩ := extract hx
  by_cases pos : 0 < t
  · have u := prodUpper r ht (by grind)
    have d := OrderedRing.mul_le_mul_of_nonneg_left u (nn x hx)
    rw [len,Semiring.pow_succ,p] at hp
    apply Classical.byContradiction
    intro ne
    have := OrderedRing.mul_lt_mul_of_pos_right (show x < t by grind) (posPow pos r.length)
    grind
  have := nn x hx
  grind
termination_by l.length
decreasing_by simp only [List.length_cons]; omega


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem sumConst (l : List K) (t : K) (h : ∀ x ∈ l, x = t) :
    l.sum = (l.length : K)*t := by
  induction l with
  | nil => rw [List.sum_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons a l ih =>
    rw [List.sum_cons,List.length_cons,Semiring.natCast_succ,ih (by grind),h a (by simp)]
    grind

private theorem meanBound (l : List K) {t : K} (ht : 0 ≤ t)
    (nn : ∀ x ∈ l, 0 ≤ x) (hp : t^l.length = l.prod) :
    (l.length : K)*t ≤ l.sum ∧ ((l.length : K)*t = l.sum ↔ ∀ x ∈ l, x = t) := by
  have aux (hs : l.sum ≤ (l.length : K)*t) := balance l ht nn hs (by rw [hp]; grind)
  constructor
  · apply Classical.byContradiction
    intro h
    have := sumConst l t (aux (by grind))
    grind
  exact ⟨fun h => aux (by grind),fun h => (sumConst l t h).symm⟩

omit [Indices I] in
private theorem sumCompare (l : List I) (f g : I → K) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum ∧
    ((l.map f).sum = (l.map g).sum ↔ ∀ i ∈ l, f i = g i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b,c⟩ := ih (by grind)
    have := h a (by simp)
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    grind

omit [Indices I] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem sumScale (l : List I) (f : I → K) (c : K) :
    (l.map fun i => c * f i).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

omit [Indices I] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem profileTotal (l : List I) (js : List J) (r : I → J → K)
    (h : ∀ j ∈ js, (l.map fun i => r i j).sum = 1) :
    (l.map fun i => (js.map (r i)).sum).sum = (js.length : K) := by
  induction js with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero]
    clear h
    induction l <;> simp_all [Semiring.add_zero]
  | cons j js ih =>
    have a := h j (by simp)
    have b := ih (by grind)
    have e (l : List I) : (l.map fun i => r i j + (js.map (r i)).sum).sum =
        (l.map fun i => r i j).sum + (l.map fun i => (js.map (r i)).sum).sum := by
      clear h a b ih
      induction l <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] <;> grind
    simp only [List.map_cons,List.sum_cons,e,a,b,List.length_cons,Semiring.natCast_succ]
    grind

omit [Indices I] in
theorem holder (l : List I) (js : List J) (hj : js ≠ []) (r : I → J → K) (t : I → K)
    (nn : ∀ i ∈ l, ∀ j ∈ js, 0 ≤ r i j)
    (norm : ∀ j ∈ js, (l.map fun i => r i j).sum = 1)
    (ht : ∀ i ∈ l, 0 ≤ t i) (root : ∀ i ∈ l, t i ^ js.length = (js.map (r i)).prod) :
    (l.map t).sum ≤ 1 ∧ ((l.map t).sum = 1 ↔ ∀ i ∈ l, ∀ j ∈ js, r i j = t i) := by
  have per (i) (hi : i ∈ l) : (js.length : K)*t i ≤ (js.map (r i)).sum ∧
      ((js.length : K)*t i = (js.map (r i)).sum ↔ ∀ j ∈ js, r i j = t i) := by
    have h := meanBound (js.map (r i)) (ht i hi) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact nn i hi j hj) (by rw [List.length_map,root i hi])
    simpa [List.mem_map] using h
  have d := sumCompare l (fun i => (js.length : K)*t i) (fun i => (js.map (r i)).sum)
    (fun i hi => (per i hi).1)
  rw [sumScale,profileTotal l js r norm] at d
  have pos : 0 < (js.length : K) := by
    cases js with
    | nil => contradiction
    | cons j js =>
      rw [List.length_cons,Semiring.natCast_succ]
      have : (0 : K) < 1 := OrderedRing.zero_lt_one
      have : 0 ≤ (js.length : K) := OrderedRing.natCast_nonneg
      grind
  have bound : (l.map t).sum ≤ 1 := by
    apply Classical.byContradiction
    intro no
    have := OrderedRing.mul_lt_mul_of_pos_left (show 1 < (l.map t).sum by grind) pos
    grind
  refine ⟨bound,?_,?_⟩
  · intro eq i hi
    exact (per i hi).2.mp (d.2.mp (by rw [eq,Semiring.mul_one]) i hi)
  intro g
  have e := d.2.mpr (fun i hi => (per i hi).2.mpr (g i hi))
  apply Classical.byContradiction
  intro ne
  have := OrderedRing.mul_lt_mul_of_pos_left (show (l.map t).sum < 1 by grind) pos
  grind


def share (K : Type) [Field K] (a b : Nat) : K := (b : K)⁻¹ * (a : K)

private theorem castPos {n : Nat} (h : n ≠ 0) : 0 < (n : K) := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Semiring.natCast_succ]
    have : (0 : K) < 1 := OrderedRing.zero_lt_one
    have : 0 ≤ (n : K) := OrderedRing.natCast_nonneg
    grind

private theorem shareNN (a b : Nat) (h : b ≠ 0) : 0 ≤ share K a b := by
  have p : 0 < (b : K) := castPos h
  have q : 0 ≤ (b : K)⁻¹ := by
    have e := Field.inv_mul_cancel (show (b : K) ≠ 0 by grind)
    apply Classical.byContradiction
    intro no
    have := OrderedRing.mul_lt_mul_of_pos_right (show (b : K)⁻¹ < 0 by grind) p
    have : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind
  exact OrderedRing.mul_nonneg q OrderedRing.natCast_nonneg

omit [Indices I] in
private theorem shareSum (l : List I) (f : I → Nat) (b : Nat) (h : b ≠ 0)
    (e : b = (l.map f).sum) : (l.map fun i => share K (f i) b).sum = 1 := by
  have eq (l : List I) : (l.map fun i => (f i : K)).sum = ((l.map f).sum : K) := by
    induction l with
    | nil => exact Semiring.natCast_zero.symm
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Semiring.natCast_add]
  unfold share
  rw [sumScale,eq,← e]
  have : 0 < (b : K) := castPos h
  exact Field.inv_mul_cancel (by grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem shareProd (l : List J) (a b : J → Nat) :
    share K (l.map a).prod (l.map b).prod = (l.map fun j => share K (a j) (b j)).prod := by
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil,share,Semiring.natCast_one,Field.inv_one,Semiring.one_mul]
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,← ih]
    simp only [share,Semiring.natCast_mul,Field.inv_mul]
    grind

theorem active_product (us : List (S → Bool)) {s : List S} (hL : L.Supported s)
    (w : treeWidth us s ≠ 0) (T : X → Rat) :
    weightedVal us L T = ((active us s).map fun u => cutRank u L T).prod := by
  by_cases ht : Live T
  · exact active_value us hL T ht
  rw [(weighted_zero ..).mpr ht]
  unfold treeWidth at w
  cases e : active us s with
  | nil => simp [e] at w
  | cons u l => simp [(cut_zero u L T).mpr ht]

/-- Exact normalized Hölder inequality. The gap is zero precisely when
each active cut assigns every block its common normalized share. -/
theorem weighted_holder (us : List (S → Bool)) {s : List S} {T : I → X → Rat}
    (hs : s ≠ []) (hL : L.Supported s) (hb : IsBlock s L T)
    (ht : ∃ i, Live (T i)) (hw : treeWidth us s ≠ 0)
    (t : I → K) (nn : ∀ i, 0 ≤ t i)
    (root : ∀ i, t i ^ treeWidth us s =
      share K (weightedVal us L (T i)) (weightedVal us L (blockSum T))) :
    (elems.map t).sum ≤ 1 ∧ ((elems.map t).sum = 1 ↔
      ∀ i, ∀ u ∈ active us s, share K (cutRank u L (T i)) (cutRank u L (blockSum T)) = t i) := by
  let r (i : I) (u : S → Bool) := share K (cutRank u L (T i)) (cutRank u L (blockSum T))
  have nz (u) : cutRank u L (blockSum T) ≠ 0 :=
    fun e => (cut_zero ..).mp e ((live_block hs hb).mpr ht)
  have h : active us s ≠ [] := by intro e; simp [treeWidth,e] at hw
  have norm (u) (hu : u ∈ active us s) : (elems.map fun i => r i u).sum = 1 := by
    apply shareSum _ _ _ (nz u)
    exact hot_blocks hb (of_decide_eq_true (List.mem_filter.mp hu).2) elems Indices.nodup
  have eq (i) (_ : i ∈ elems) : t i ^ (active us s).length = ((active us s).map (r i)).prod := by
    change t i ^ treeWidth us s = _
    rw [root,active_product us hL hw,active_product us hL hw,shareProd]
  simpa only [Indices.complete,true_implies,r] using
    holder elems (active us s) h r t (fun _ _ u _ => shareNN _ _ (nz u)) norm (fun i _ => nn i) eq

end Holder
end ATG.Core.ConstructivePrice
