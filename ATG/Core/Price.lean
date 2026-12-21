import ATG.Core.Layout

/-! Exact logarithmic prices. Bottom is absorbing for tensor addition.
The positive-width operation is a parameter since logarithms need not be rational. -/
namespace ATG
variable {S B C X Y I : Type}

abbrev Cost := Option Rat
def plus (a b : Cost) : Cost := a.bind fun x => b.map (x + ·)
def supCost (xs : List Cost) : Cost := xs.foldr max none
def trivial (c : Rat) : Cost := if c = 0 then none else some 0

structure Valuation where
  log : Rat → Cost
  bot : ∀ c, log c = none ↔ c = 0
  one : log 1 = some 0
  mul : ∀ a b, log (a*b) = plus (log a) (log b)
  ultra : ∀ a b, log (a+b) ≤ max (log a) (log b)

def triv : Valuation where
  log := trivial
  bot c := by simp [trivial]
  one := by decide
  mul a b := by
    by_cases h : a = 0 <;> by_cases g : b = 0 <;>
      simp [trivial, h, g, Rat.mul_eq_zero, plus, Rat.zero_add]
  ultra a b := by
    by_cases h : a = 0
    · subst a; rw [Rat.zero_add]; by_cases hb : b = 0 <;> simp [trivial,hb]
    by_cases g : b = 0
    · subst b; rw [Rat.add_zero]; simp [trivial,h]
    by_cases k : a+b = 0 <;> simp [trivial,h,g,k,Rat.max_def]

abbrev Warm := Rat → List Cost → Cost
def soft (F : Warm) (w : Rat) (cs : List Cost) : Cost :=
  if w = 0 then supCost cs else F w cs

def blockSum [Indices I] (T : I → X → Rat) (x : X) := total elems (fun i => T i x)

structure FlexPrice (S : Type) (v : Valuation) where
  val {X : Type} [Indices X] : Layout S X → (X → Rat) → Cost
  val_eq_bot {X : Type} [Indices X] (L : Layout S X) (T) : val L T = none ↔ ¬Live T
  val_tmul {X Y : Type} [Indices X] [Indices Y] (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = plus (val L T) (val M U)
  val_smul {X : Type} [Indices X] (L : Layout S X) (c T) :
    val L (smul c T) = plus (v.log c) (val L T)
  mono_kernel {X Y : Type} [Indices X] [Indices Y] {L : Layout S X} {M : Layout S Y}
      {k} (T) : (L.prod M).Pure k → (∀ p, v.log (k p) ≤ some 0) →
      val M (contract T k) ≤ val L T

structure Price (S : Type) (v : Valuation) (W : List S → Rat) (F : Warm)
    extends FlexPrice S v where
  width_ext : ∀ s t, (∀ a, a ∈ s ↔ a ∈ t) → W s = W t
  width_nonneg : ∀ s, 0 ≤ W s
  width_singleton : ∀ a, W [a] = 0
  direct {X I : Type} [Indices X] [Indices I] {s : List S} {L : Layout S X}
      {T : I → X → Rat} : s ≠ [] → L.Supported s → IsBlock s L T →
      val L (blockSum T) = soft F (W s) (elems.map fun i => val L (T i))

structure ColdPrice (S : Type) (W : List S → Rat) (F : Warm) (dilate : Rat → S → S)
    extends Price S triv W F where
  hom {X : Type} [Indices X] (L : Layout S X) (T) (r : Rat) : 0 < r →
    val (L.map (dilate r)) T = (val L T).map (r * ·)

variable {v : Valuation} {W : List S → Rat} {F : Warm}

namespace FlexPrice

def pull (P : FlexPrice S v) (f : B → S) : FlexPrice B v where
  val L := P.val (L.map f)
  val_eq_bot _ _ := P.val_eq_bot _ _
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul]
  val_smul _ _ _ := P.val_smul _ _ _
  mono_kernel T hk hi := by
    have h := hk.map f
    rw [Layout.map_prod] at h
    exact P.mono_kernel T h hi

@[simp] theorem pull_val [Indices X] (P : FlexPrice S v) (f : B → S)
    (L : Layout B X) (T) : (P.pull f).val L T = P.val (L.map f) T := rfl

theorem pull_comp (P : FlexPrice S v) (f : B → S) (g : C → B) :
    (P.pull f).pull g = P.pull (f ∘ g) := by
  unfold pull
  congr 1
  funext X inst L T
  simp [Layout.map_comp]

theorem pull_id (P : FlexPrice S v) : P.pull id = P := by
  unfold pull
  simp [Layout.map_id]

def one : Unit → Rat := fun _ => 1

theorem val_unit (P : FlexPrice S v) : P.val (.unit S) one = some 0 := by
  let L := Layout.unit S
  have bound {A : Type} (_ : A) : v.log 1 ≤ some 0 := by
    rw [v.one]
    exact Option.some_le_some.mpr Rat.le_refl
  have h := P.mono_kernel (L := L) (M := L.prod L) one (.scalar 1) bound
  have g := P.mono_kernel (L := L.prod L) (M := L) (tmul one one) (.scalar 1) bound
  have e : contract one (fun _ : Unit × Unit × Unit => 1) = tmul one one := by
    funext p; change total [()] _ = _; simp [total, one, tmul, Rat.add_zero]
  have d : contract (tmul one one) (fun _ : (Unit × Unit) × Unit => 1) = one := by
    funext p; change total [((),())] _ = _; simp [total, one, tmul, Rat.add_zero]
  rw [e, P.val_tmul] at h
  rw [d, P.val_tmul] at g
  change P.val L one = _
  cases he : P.val L one with
  | none => exact False.elim ((P.val_eq_bot _ _ |>.mp he) ⟨(), by decide⟩)
  | some a =>
    rw [he] at h g
    have h' : a+a ≤ a := Option.some_le_some.mp h
    have g' : a ≤ a+a := Option.some_le_some.mp g
    grind

theorem invariant (P : FlexPrice S triv) [Indices X] (L : Layout S X)
    (T) {c : Rat} (hc : c ≠ 0) : P.val L (smul c T) = P.val L T := by
  rw [P.val_smul]
  cases P.val L T <;> simp [triv, trivial, hc, plus, Rat.zero_add]

theorem nonneg (P : FlexPrice S triv) [Indices X] (L : Layout S X) {T} (h : Live T) :
    some (0 : Rat) ≤ P.val L T := by
  classical
  obtain ⟨x,hx⟩ := h
  let k (p : X × Unit) : Rat := if p.1 = x then 1 else 0
  have hk : (L.prod (.unit S)).Pure k :=
    L.pure_id.comap (M := L.prod (.unit S)) (fun p => (p.1,x)) fun a _ _ r => ⟨r.1, (L.equiv a).refl _⟩
  have hle := P.mono_kernel T hk (by
    intro p; by_cases e : p.1 = x <;> simp [triv,trivial,k,e])
  have e : contract T k = smul (T x) one := by
    funext p
    unfold contract
    rw [total_single Indices.nodup (Indices.complete x) (by intro y _ hy; simp [k,hy])]
    simp [smul,one,k]
  rwa [e, P.invariant _ _ hx, P.val_unit] at hle

end FlexPrice

theorem ColdPrice.scalar {d : Rat → S → S} (P : ColdPrice S W F d)
    [Indices X] (L : Layout S X) (T) {c : Rat} (hc : c ≠ 0) :
    P.val L (smul c T) = P.val L T := P.invariant L T hc

def Price.pull (P : Price S v W F) (f : B → S) :
    Price B v (fun s => W (s.map f)) F where
  toFlexPrice := P.toFlexPrice.pull f
  width_ext s t h := P.width_ext _ _ (by simp [h])
  width_nonneg _ := P.width_nonneg _
  width_singleton a := P.width_singleton (f a)
  direct hs hL hT := P.direct (by simp [hs]) (hL.map f) (hT.map f)

theorem Price.pull_comp (P : Price S v W F) (f : B → S) (g : C → B) :
    ((P.pull f).pull g).toFlexPrice = (P.pull (f ∘ g)).toFlexPrice :=
  P.toFlexPrice.pull_comp f g

theorem Price.direct_zero (P : Price S v W F) [Indices X] [Indices I]
    {s : List S} {L : Layout S X} {T : I → X → Rat}
    (hs : s ≠ []) (hL : L.Supported s) (hT : IsBlock s L T) (hw : W s = 0) :
    P.val L (blockSum T) = supCost (elems.map fun i => P.val L (T i)) := by
  rw [P.direct hs hL hT, hw]; simp [soft]

/-- Any single reader prevents cancellation, even for a partial block sum. -/
theorem live_block [Indices I] {s : List S} {L : Layout S X} {T : I → X → Rat}
    (hs : s ≠ []) (hT : IsBlock s L T) : Live (blockSum T) ↔ ∃ i, Live (T i) := by
  constructor
  · rintro ⟨x,hx⟩
    apply Classical.byContradiction
    intro h
    exact hx (total_zero fun i _ => Classical.byContradiction fun hi => h ⟨i,x,hi⟩)
  · rintro ⟨i,x,hx⟩
    obtain ⟨a,ha⟩ : ∃ a, a ∈ s := by cases s <;> simp_all
    refine ⟨x, ?_⟩
    unfold blockSum
    rw [total_single Indices.nodup (Indices.complete i) ?_]
    · exact hx
    intro j _ ne
    exact Classical.byContradiction fun h => ne (hT a ha j i x x ((L.equiv a).refl _) h hx)

/-- Executable support test. -/
def tropicalVal [Indices X] (T : X → Rat) : Cost :=
  if elems.any (fun x => decide (T x ≠ 0)) then some 0 else none

open scoped Classical
theorem tropical_spec [Indices X] (T : X → Rat) :
    tropicalVal T = if Live T then some 0 else none := by
  have e : (elems.any fun x => decide (T x ≠ 0)) = true ↔ Live T := by
    rw [List.any_eq_true]; simp [Indices.complete, Live]
  unfold tropicalVal
  split <;> split <;> grind

theorem tropical_fold [Indices X] (is : List I) (T : I → X → Rat) :
    supCost (is.map fun i => tropicalVal (T i)) =
      if ∃ i ∈ is, Live (T i) then some 0 else none := by
  classical
  induction is with
  | nil => simp [supCost]
  | cons i is ih =>
    change max (tropicalVal (T i)) (supCost (is.map fun j => tropicalVal (T j))) = _
    rw [tropical_spec, ih]
    by_cases h : Live (T i) <;> by_cases g : ∃ j ∈ is, Live (T j) <;>
      simp [h,g,Rat.max_def]

def Tropical (S : Type) : Price S triv (fun _ => 0) (fun _ => supCost) where
  val _ T := tropicalVal T
  val_eq_bot _ T := by classical simp [tropical_spec]
  val_tmul _ _ T U := by
    classical
    by_cases h : Live T <;> by_cases g : Live U <;>
      simp [tropical_spec, live_tmul, h, g, plus, Rat.add_zero]
  val_smul _ c T := by
    classical
    have e : Live (smul c T) ↔ c ≠ 0 ∧ Live T := by
      simp only [Live, smul]
      grind
    rw [tropical_spec, e]
    by_cases h : Live T <;> by_cases g : c = 0 <;>
      simp [tropical_spec, h, g, triv, trivial, plus, Rat.add_zero]
  mono_kernel := by
    classical
    intro X Y _ _ L M k T _ _
    by_cases h : Live T
    · by_cases g : Live (contract T k) <;> simp [tropical_spec,h,g]
    have g : ¬Live (contract T k) := by
      rintro ⟨y,hy⟩
      apply hy
      apply total_zero
      intro x _
      have : T x = 0 := Classical.byContradiction fun e => h ⟨x,e⟩
      simp [this]
    simp [tropical_spec,h,g]
  width_ext _ _ _ := rfl
  width_nonneg _ := Rat.le_refl
  width_singleton _ := rfl
  direct hs _ hT := by
    classical
    simp only [soft, ite_true]
    rw [tropical_fold, tropical_spec, live_block hs hT]
    simp [Indices.complete]

theorem tropical_direct [Indices X] [Indices I] {s : List S} {L : Layout S X}
    {T : I → X → Rat} (hs : s ≠ []) (h : IsBlock s L T) :
    tropicalVal (blockSum T) = supCost (elems.map fun i => tropicalVal (T i)) := by
  classical
  rw [tropical_fold, tropical_spec, live_block hs h]
  simp [Indices.complete]

/-- Reveal on a shared register. Only the diagonal letters are occupied. -/
def reveal [DecidableEq I] (T : X → Rat) (signal : X → I) (p : X × I) : Rat :=
  if p.2 = signal p.1 then T p.1 else 0

theorem live_reveal [DecidableEq I] (T : X → Rat) (signal : X → I) :
    Live (reveal T signal) ↔ Live T := by
  constructor
  · rintro ⟨⟨x,i⟩,h⟩
    exact ⟨x, fun e => h (by simp [reveal,e])⟩
  · rintro ⟨x,h⟩
    exact ⟨(x,signal x), by simp [reveal,h]⟩

theorem tropical_reveal [Indices X] [Indices I] [DecidableEq I] (L : Layout S X)
    (T : X → Rat) (signal : X → I) (t : List S) (ht : t ≠ []) :
    (Tropical S).val (L.prod (.shared t ht I)) (reveal T signal) = (Tropical S).val L T := by
  classical
  change tropicalVal _ = tropicalVal _
  simp [tropical_spec, live_reveal]

theorem reveal_bounds [Indices X] [Indices I] [DecidableEq I] (L : Layout S X)
    (T : X → Rat) (signal : X → I) (t : List S) (ht : t ≠ []) :
    let p := (Tropical S).val L T
    let q := (Tropical S).val (L.prod (.shared t ht I)) (reveal T signal)
    p ≤ q ∧ q ≤ plus p (some 0) := by
  dsimp only
  rw [tropical_reveal]
  cases (Tropical S).val L T <;> simp [plus, Rat.add_zero]

theorem Cost.trans {a b c : Cost} (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all
  exact Rat.le_trans h g

theorem Cost.antisymm {a b : Cost} (h : a ≤ b) (g : b ≤ a) : a = b := by
  cases a <;> cases b <;> simp_all
  exact Rat.le_antisymm h g

theorem triv_bound (x : Rat) : triv.log x ≤ some 0 := by
  by_cases h : x = 0 <;> simp [triv,trivial,h]

theorem FlexPrice.mono_res (P : FlexPrice S triv) [Indices X] [Indices Y]
    {L : Layout S X} {M : Layout S Y} {T U} (h : Res L T M U) :
    P.val M U ≤ P.val L T := by
  induction h with
  | step k => exact P.mono_kernel _ k fun _ => triv_bound _
  | trans _ _ i j => exact Cost.trans j i

/-- Erasure is a single pure contraction, with exactly one contributing input. -/
theorem erase_reveal [Indices X] [Indices I] [DecidableEq I] (L : Layout S X)
    (T : X → Rat) (signal : X → I) (M : Layout S I) :
    Res (L.prod M) (reveal T signal) L T := by
  classical
  let k (p : (X × I) × X) : Rat := if p.1.1 = p.2 then 1 else 0
  have hk : ((L.prod M).prod L).Pure k :=
    L.pure_id.comap (M := (L.prod M).prod L) (fun p => (p.1.1,p.2))
      fun _ _ _ h => ⟨h.1.1,h.2⟩
  have e : contract (reveal T signal) k = T := by
    funext x
    unfold contract
    rw [total_single Indices.nodup (Indices.complete (x,signal x)) ?_]
    · simp [reveal,k]
    rintro ⟨y,i⟩ _ ne
    by_cases h : y = x
    · subst y
      have hi : i ≠ signal x := by grind
      simp [reveal,hi]
    simp [k,h]
  have g := Res.step (T := reveal T signal) hk
  rwa [e] at g

theorem FlexPrice.reveal_mono [Indices X] [Indices I] [DecidableEq I]
    (P : FlexPrice S triv) (L : Layout S X) (T : X → Rat) (signal : X → I)
    (M : Layout S I) : P.val L T ≤ P.val (L.prod M) (reveal T signal) :=
  P.mono_res (erase_reveal L T signal M)

/-- The shared alphabet has zero price at width zero, by decomposing into points. -/
theorem Price.shared_zero [Indices X] (P : Price S triv W F) {s : List S} (hs : s ≠ [])
    (hw : W s = 0) (x₀ : X) :
    P.val (Layout.shared s hs X) (fun _ => 1) = some 0 := by
  classical
  let L := Layout.shared s hs X
  let D (i x : X) : Rat := if x = i then 1 else 0
  have support : L.Supported s := fun _ h _ _ ha => False.elim (h ha)
  have block : IsBlock s L D := label_blocks s hs
  have add : blockSum D = fun _ => 1 := by
    funext x
    unfold blockSum
    rw [total_single Indices.nodup (Indices.complete x) ?_]
    · simp [D]
    intro y _ hy
    simp [D,Ne.symm hy]
  have point (i : X) : P.val L (D i) = tropicalVal (D i) := by
    have live : Live (D i) := ⟨i,by simp [D]⟩
    rw [tropical_spec, ite_eq_left live]
    apply Cost.antisymm _ (P.nonneg L live)
    obtain ⟨a,ha⟩ : ∃ a, a ∈ s := by cases s with | nil => contradiction | cons a s => exact ⟨a,by simp⟩
    let k (p : Unit × X) := D i p.2
    have hk : ((Layout.unit S).prod L).Pure k := by
      apply Layout.Pure.localFactor a
      intro p q h
      exact congrArg (D i) (h.2 ha)
    have h := P.mono_kernel FlexPrice.one hk fun _ => triv_bound _
    have e : contract FlexPrice.one k = D i := by
      funext x
      change total [()] _ = _
      simp [total,FlexPrice.one,k,Rat.add_zero]
    rwa [e,P.val_unit] at h
  change P.val L _ = _
  rw [← add,P.direct_zero hs support block hw]
  simp only [point]
  rw [← tropical_direct hs block,add,tropical_spec]
  exact ite_eq_left ⟨x₀,by simp⟩

/-- A label indexed by the entries generates the tensor by local tests. -/
theorem Price.zero_width [Indices X] (P : Price S triv W F)
    {s : List S} (hs : s ≠ []) (hw : W s = 0)
    {L : Layout S X} (hL : L.Supported s) (T : X → Rat) :
    P.val L T = tropicalVal T := by
  classical
  rw [tropical_spec]
  by_cases h : Live T
  · rw [ite_eq_left h]
    apply Cost.antisymm _ (P.nonneg L h)
    obtain ⟨x,hx⟩ := h
    obtain ⟨a,ha⟩ : ∃ a, a ∈ s := by cases s <;> simp_all
    let M := Layout.shared s hs X
    let k (p : X × X) : Rat := T p.1 * (if p.1 = p.2 then 1 else 0)
    have hk : (M.prod L).Pure k := by
      apply Layout.Pure.mul (k := fun p : X × X => T p.1) (l := fun p : X × X => if p.1 = p.2 then 1 else 0)
      · exact .localFactor a fun _ _ r => congrArg T (r.1 ha)
      apply L.pure_id.comap (M := M.prod L) id
      intro b p q r
      refine ⟨?_,r.2⟩
      by_cases hb : b ∈ s
      · exact (r.1 hb) ▸ (L.equiv b).refl _
      exact hL b hb _ _
    have e : contract (fun _ => 1) k = T := by
      funext y
      unfold contract
      rw [total_single Indices.nodup (Indices.complete y) ?_]
      · simp [k]
      intro u _ ne
      simp [k,ne]
    have g := P.mono_kernel (fun _ => 1) hk fun _ => triv_bound _
    rw [e] at g
    rwa [show P.val M (fun _ => 1) = some 0 from P.shared_zero hs hw x] at g
  rw [ite_eq_right h]
  exact (P.val_eq_bot _ _).mpr h

theorem Price.reveal_zero [Indices X] [Indices I] [DecidableEq I] (P : Price S triv W F)
    {s : List S} (hs : s ≠ []) (hw : W s = 0) {L : Layout S X} {M : Layout S I}
    (hL : L.Supported s) (hM : M.Supported s) (T : X → Rat) (signal : X → I) :
    P.val (L.prod M) (reveal T signal) = P.val L T := by
  have both : (L.prod M).Supported s :=
    fun a ha _ _ => ⟨hL a ha _ _,hM a ha _ _⟩
  rw [P.zero_width hs hw both, P.zero_width hs hw hL]
  simp only [tropical_spec,live_reveal]

@[simp] theorem Price.pull_val [Indices X] (P : Price S v W F) (f : B → S)
    (L : Layout B X) (T) : (P.pull f).val L T = P.val (L.map f) T := rfl

theorem Price.pull_id (P : Price S v W F) : (P.pull id).toFlexPrice = P.toFlexPrice :=
  P.toFlexPrice.pull_id

end ATG
