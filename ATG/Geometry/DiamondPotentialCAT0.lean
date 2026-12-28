import ATG.Geometry.ProductMetricFrontier
import ATG.Geometry.ToyodaCounterexample

/-! Volume XI, Chapter XLIV. All comparisons use squared distances. -/
namespace ATG.Geometry.DiamondPotentialCAT0
open Lean.Grind Std ATG.Geometry.ToyodaCounterexample
open Field.IsOrdered OrderedRing
attribute [local instance] Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {X : Type} {n : Nat}

abbrev Mark := Fin 8
def coords (i : Mark) : Int × Int × Int × Int :=
  match i.val with
  | 0 => (-16,0,0,0) | 1 => (16,0,0,0) | 2 => (0,-16,0,0) | 3 => (0,16,0,0)
  | 4 => (4,4,-16,0) | 5 => (4,4,16,0) | 6 => (5,3,8,-16) | _ => (5,3,8,16)

def refSq (i j : Mark) : Int :=
  let (a,b,c,d) := coords i
  let (e,f,g,h) := coords j
  (a-e)^2 + (b-f)^2 + (c-g)^2 + (d-h)^2

def eight (i j : Mark) : Int :=
  if (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 1025 else refSq i j

theorem table_checks : refSq 6 7 = 1024 ∧ eight 6 7 = 1025 ∧
    (∀ i, eight i i = 0) ∧ (∀ i j, eight i j = eight j i) ∧
    (∀ i j, i ≠ j → 0 < eight i j) ∧
    (∀ i j k, eight i k ≤ eight i j + eight j k ∨
      (eight i k - eight i j - eight j k)^2 ≤ 4*eight i j*eight j k) := by decide +kernel

/-! Extend the fraction-free pivot identity to singular faces. -/
def tailM (M : Matrix (n+1) Int) : Matrix n Int := fun i j => M i.succ j.succ

def psdTest : {d : Nat} → Matrix d Int → Bool
  | 0, _ => true
  | d+1, M =>
    if M 0 0 = 0 then
      decide (∀ i : Fin d, M 0 i.succ = 0 ∧ M i.succ 0 = 0) && psdTest (tailM M)
    else decide (0 < M 0 0 ∧ ∀ i : Fin d, M i.succ 0 = M 0 i.succ) && psdTest (schur M)

theorem psdTest_sound (M : Matrix n Int) (ok : psdTest M = true) :
    PSD (liftM (R := R) M) := by
  induction n with
  | zero => intro v; simp only [quad, sumF]; grind
  | succ d ih =>
    intro v
    rw [psdTest] at ok
    split at ok
    · rename_i z
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      have row (i : Fin d) := (ok.1 i).1
      have col (i : Fin d) := (ok.1 i).2
      have h := ih _ ok.2 (fun i => v i.succ)
      simpa only [quad, sumF, ToyodaCounterexample.liftM, tailM, z, row, col, Ring.intCast_zero,
        Semiring.mul_zero, Semiring.zero_mul, sum_zero, AddCommMonoid.zero_add] using h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      have hp := pos_intCast_of_pos (R := R) _ ok.1.1
      rw [← mul_le_mul_iff_of_pos_left hp, pivot_identity M v ok.1.2, Semiring.mul_zero]
      have ht := ih _ ok.2 (fun i => v i.succ)
      have hs := sq_nonneg (a := (M 0 0 : R)*v 0 +
        sumF (fun i : Fin d => (M 0 i.succ : R)*v i.succ))
      grind_linarith

def Euclidean (R : Type) [Field R] [LE R] (d : Nat) (T : Matrix n Int) :=
  ∃ G : Matrix d R, PSD G ∧ ∃ x : Fin n → Fin d → R,
    ∀ i j, quad G (fun k => x i k - x j k) = (T i j : R)

private theorem realize {d : Nat} (T : Matrix (d+1) Int)
    (hs : ∀ i j, T i j = T j i) (hz : ∀ i, T i i = 0)
    (hp : psdTest (B T) = true) (f : Fin n → Fin (d+1)) :
    Euclidean R d (fun i j => T (f i) (f j)) := by
  let G := liftM (R := R) (B T)
  let H := fun i j => (1/2 : R) * G i j
  have scaleQ (v : Fin d → R) : quad H v = (1/2)*quad G v := by
    simp only [quad, ← sum_mul]
    apply sum_congr
    intro i
    apply sum_congr
    intro j
    unfold H
    grobner
  refine ⟨H, fun v => ?_, fun i => vertex (f i), fun i j => ?_⟩
  · rw [scaleQ]
    exact mul_nonneg (by grind) (psdTest_sound _ hp _)
  · rw [scaleQ, anchored_realization T hs hz]
    grind

def five (a b c : Mark) (i : Fin 5) : Mark :=
  ((List.finRange 8).filter fun j => j != a && j != b && j != c).getD i 0

def six (a b : Mark) (i : Site) : Mark :=
  ((List.finRange 8).filter fun j => j != a && j != b).getD i 0

set_option maxHeartbeats 4000000 in
private theorem five_checks : ∀ a b : Mark, a < b → ∀ c : Mark, b < c →
    (∀ x, x ≠ a → x ≠ b → x ≠ c → ∃ i, five a b c i = x) ∧
    psdTest (B (fun i j => eight (five a b c i) (five a b c j))) = true := by
  decide +kernel

private theorem missing (l : List Mark) (h : l.length < 8) : ∃ a, a ∉ l := by
  apply Classical.byContradiction
  intro hn
  have ht := (List.nodup_finRange 8).length_le_of_subset (l₂ := l) (by grind)
  simp at ht
  omega

private theorem twoMissing (l : List Mark) (h : l.length ≤ 6) :
    ∃ a b, a < b ∧ a ∉ l ∧ b ∉ l := by
  obtain ⟨a,ha⟩ := missing l (by omega)
  obtain ⟨b,hb⟩ := missing (a::l) (by simp; omega)
  simp only [List.mem_cons, _root_.not_or] at hb
  by_cases hab : a < b
  · exact ⟨a,b,hab,ha,hb.2⟩
  · exact ⟨b,a,by grind,hb.2,ha⟩

private theorem small_eucl (f : Fin n → Mark) (l : List Mark) (hl : l.length ≤ 5)
    (sub : ∀ i, f i ∈ l) : Euclidean R 4 (fun i j => eight (f i) (f j)) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := twoMissing l (by omega)
  obtain ⟨z,hz⟩ := missing (x::y::l) (by simp; omega)
  simp only [List.mem_cons, _root_.not_or] at hz
  have sorted : ∃ a b c, a < b ∧ b < c ∧ a ∉ l ∧ b ∉ l ∧ c ∉ l := by
    by_cases h : z < x
    · exact ⟨z,x,y,h,hxy,hz.2.2,hx,hy⟩
    by_cases k : z < y
    · exact ⟨x,z,y,by grind,k,hx,hz.2.2,hy⟩
    exact ⟨x,y,z,hxy,by grind,hx,hy,hz.2.2⟩
  obtain ⟨a,b,c,ab,bc,ha,hb,hc⟩ := sorted
  obtain ⟨cover,hp⟩ := five_checks a b ab c bc
  have aux (i) := cover (f i) (by grind) (by grind) (by grind)
  let g := fun i => Classical.choose (aux i)
  have hg : (fun i => five a b c (g i)) = f := funext fun i => Classical.choose_spec (aux i)
  have hr := realize (R := R) (fun i j => eight (five a b c i) (five a b c j))
    (fun _ _ => table_checks.2.2.2.1 _ _) (fun _ => table_checks.2.2.1 _) hp g
  rw [← hg]
  exact hr

theorem eight_point_fivesets_eucl (f : Fin 5 → Mark) :
    Euclidean R 4 (fun i j => eight (f i) (f j)) :=
  small_eucl f (List.ofFn f) (by simp) (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- Indexed by the two omitted labels. Both alternatives share their first end. -/
def repairs (a b : Mark) : Mark × Mark × Int × Mark × Int :=
  match a.val, b.val with
  | 3, 5 => (6,7,1,2,2)
  | 3, 4 => (5,1,2,0,3)
  | 2, 5 => (1,0,1,3,1)
  | 2, 4 => (5,1,2,0,5)
  | 2, 3 => (5,1,3,4,4)
  | 1, 5 => (6,7,1,0,2)
  | 1, 4 => (5,2,2,3,2)
  | 1, 3 => (5,4,2,2,6)
  | 1, 2 => (6,7,1,3,6)
  | 0, 5 => (3,1,1,2,1)
  | 0, 4 => (5,1,3,3,3)
  | 0, 3 => (5,4,2,1,5)
  | 0, 2 => (5,4,2,1,7)
  | 0, 1 => (6,7,1,3,3)
  | _, _ => (0,1,0,2,0)

abbrev hit (x y i j : Mark) := (i = x ∧ j = y) ∨ (j = x ∧ i = y)
def fixed (x y : Mark) (k : Int) (i j : Mark) :=
  eight i j - if hit x y i j then k else 0

abbrev valid (a b x y : Mark) (k : Int) :=
  x ≠ y ∧ 0 ≤ k ∧ psdTest (B (fun i j => fixed x y k (six a b i) (six a b j))) = true

set_option maxHeartbeats 4000000 in
private theorem six_checks : ∀ a b : Mark, a < b →
    (∀ x, x ≠ a → x ≠ b → ∃ i, six a b i = x) ∧
    (let (x,y,k,z,l) := repairs a b
     y ≠ z ∧ valid a b x y k ∧ valid a b x z l) := by decide +kernel

def O3 (R : Type) [Field R] [LE R] (f : Site → Mark) :=
  ∃ d, ∃ G : Matrix d R, PSD G ∧ ∃ x : Site → Fin d → R,
    (∀ i j, demand i j → (eight (f i) (f j) : R) ≤ gramDist G x i j) ∧
    (∀ i j, i ≠ j → ¬demand i j → gramDist G x i j ≤ (eight (f i) (f j) : R))

private theorem repaired_O3 (f : Site → Mark) (a b x y : Mark) (k : Int)
    (hv : valid a b x y k) (g : Site → Site) (hg : ∀ i, six a b (g i) = f i)
    (avoid : ∀ i j, demand i j → ¬hit x y (f i) (f j)) : O3 R f := by
  obtain ⟨hne,hk,hp⟩ := hv
  have sym (i j) : fixed x y k i j = fixed x y k j i := by
    unfold fixed
    rw [table_checks.2.2.2.1 i j]
    unfold hit
    grind
  have diag (i) : fixed x y k i i = 0 := by
    simp [fixed, table_checks.2.2.1, hit]
    grind
  obtain ⟨G,hG,v,eq⟩ := realize (R := R)
    (fun i j => fixed x y k (six a b i) (six a b j)) (fun _ _ => sym _ _)
    (fun _ => diag _) hp g
  simp only [hg, fixed, Ring.intCast_sub] at eq
  refine ⟨5,G,hG,v,?_,?_⟩
  · intro i j h
    unfold gramDist
    rw [eq, ite_eq_right (avoid i j h), Ring.intCast_zero]
    grind
  · intro i j _ _
    unfold gramDist
    rw [eq]
    have := nonneg_intCast_of_nonneg (R := R) k hk
    split <;> grind

/-- No injectivity assumption. Any repeated labeling factors through a five-set. -/
theorem eight_point_all_O3 (f : Site → Mark) : O3 R f := by
  by_cases inj : ∀ i j, f i = f j → i = j
  · obtain ⟨a,b,ab,ha,hb⟩ := twoMissing (List.ofFn f) (by simp)
    obtain ⟨cover,h⟩ := six_checks a b ab
    have aux (i) : ∃ j, six a b j = f i :=
      cover _ (fun e => ha (List.mem_ofFn.mpr ⟨i,e⟩)) (fun e => hb (List.mem_ofFn.mpr ⟨i,e⟩))
    let g := fun i => Classical.choose (aux i)
    have hg : ∀ i, six a b (g i) = f i := fun i => Classical.choose_spec (aux i)
    generalize repairs a b = row at h
    obtain ⟨x,y,k,z,l⟩ := row
    obtain ⟨hne,hk,hl⟩ := h
    by_cases avoid : ∀ i j, demand i j → ¬hit x y (f i) (f j)
    · exact repaired_O3 f a b x y k hk g hg avoid
    apply repaired_O3 f a b x z l hl g hg
    have unique : ∀ i j k, demand i j → demand i k → j = k := by decide +kernel
    have flip : ∀ i j, demand i j → demand j i := by decide +kernel
    simp only [Classical.not_forall, not_not] at avoid
    obtain ⟨i,j,hij,hxy⟩ := avoid
    intro u v huv hxz
    rcases hxy with ⟨hi,hj⟩|⟨hj,hi⟩ <;> rcases hxz with ⟨hu,hv⟩|⟨hv,hu⟩ <;> grind
  · simp only [Classical.not_forall] at inj
    obtain ⟨i,j,hij,ne⟩ := inj
    let l := (List.finRange 6).erase i
    have len : (l.map f).length ≤ 5 := by
      simp [l, List.length_erase_of_mem (List.mem_finRange i)]
    have sub (k) : f k ∈ l.map f := by
      apply List.mem_map.mpr
      by_cases e : k = i
      · exact ⟨j,(List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange j), by rw [e,hij]⟩
      · exact ⟨k,(List.mem_erase_of_ne e).mpr (List.mem_finRange k),rfl⟩
    obtain ⟨G,hG,v,hv⟩ := small_eucl (R := R) f _ len sub
    exact ⟨4,G,hG,v,fun i j _ => by unfold gramDist; rw [hv]; grind,
      fun i j _ _ => by unfold gramDist; rw [hv]; grind⟩

section Obstruction
variable (C : CAT0Data R X)

/-- Vanishing at any interior parameter propagates along the whole segment. -/
theorem concave_deficit_interior_zero (w a b : X) (h : R) (hh : 0 < h) (hh' : h < 1)
    (zero : delta C w a b h = 0) (t : R) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    delta C w a b t = 0 := by
  have hn := delta_nonneg C w a b t ht ht'
  by_cases t0 : t = 0
  · unfold delta; rw [t0, C.start]; grobner
  by_cases t1 : t = 1
  · unfold delta; rw [t1, C.finish]; grobner
  by_cases th : t ≤ h
  · have hle := (delta_bounds C w a b t h (by grind) th hh').1
    rw [zero, Semiring.mul_zero] at hle; grind_linarith
  · have hle := (delta_bounds C w a b h t hh (by grind) (by grind)).2
    rw [zero, Semiring.mul_zero] at hle; grind_linarith

def mid (a b : X) := C.interp a b (1/2)
def tip (a b : X) := C.interp a b (3/4)

theorem midpoint_CN (a b z : X) :
    4*C.sq z (mid C a b) + C.sq a b ≤ 2*C.sq z a + 2*C.sq z b := by
  have := C.cat z a b (1/2) (by grind) (by grind)
  unfold mid
  grind

theorem broken (a b z : X) : C.sq a b ≤ 2*C.sq a z + 2*C.sq b z := by
  have := midpoint_CN C a b z
  have := C.nonneg z (mid C a b)
  rw [C.symm a z, C.symm b z]
  grind_linarith

private theorem pin (a b z : X) (d : C.sq a b = 1024)
    (ha : C.sq a z ≤ 256) (hb : C.sq b z ≤ 256) : C.sq a z = 256 ∧ C.sq b z = 256 := by
  have := broken C a b z
  grind_linarith

private theorem axis (a b z : X) (d : C.sq a b = 1024) :
    4*C.sq z (tip C a b) ≤ C.sq z a + 3*C.sq z b - 768 := by
  have := C.cat z a b (3/4) (by grind) (by grind)
  unfold tip
  grind

private theorem axis_pair (a b c d : X)
    (ab : C.sq a b = 1024) (cd : C.sq c d = 1024)
    (ac : C.sq a c = 512) (ad : C.sq a d = 512)
    (bc : C.sq b c = 512) (bd : C.sq b d = 512) :
    C.sq (tip C a b) (tip C c d) = 128 := by
  have ha := midpoint_CN C c d a
  have hb := midpoint_CN C c d b
  have eq := pin C a b (mid C c d) ab (by grind_linarith) (by grind_linarith)
  have hu := C.speed a b (3/4) 1 (by grind) (by grind) (by grind)
  rw [C.finish, C.symm] at hu
  have low := broken C b (mid C c d) (tip C a b)
  rw [C.symm (mid C c d) (tip C a b)] at low
  have hc := axis C a b c ab
  have hd := axis C a b d ab
  rw [C.symm c a, C.symm c b, C.symm c (tip C a b)] at hc
  rw [C.symm d a, C.symm d b, C.symm d (tip C a b)] at hd
  have bound := midpoint_CN C c d (tip C a b)
  change C.sq b (tip C a b) = _ at hu
  have hu64 : C.sq b (tip C a b) = 64 := by grind
  have tc : C.sq (tip C a b) c = 320 := by grind_linarith
  have td : C.sq (tip C a b) d = 320 := by grind_linarith
  rw [eq.2, hu64] at low
  rw [tc, td, cd] at bound
  have tm : C.sq (tip C a b) (mid C c d) = 64 := by apply IsPartialOrder.le_antisymm <;> grind_linarith
  have zero : delta C (tip C a b) c d (1/2) = 0 := by
    unfold delta
    unfold mid at tm
    rw [tc, td, tm, cd]
    grind
  have contact := concave_deficit_interior_zero C _ _ _ _ (by grind) (by grind) zero
    (3/4) (by grind) (by grind)
  unfold delta at contact
  unfold mid tip at *
  grind

private theorem pierce (u v a b : X) (uv : C.sq u v = 128) (ab : C.sq a b = 1024)
    (au : C.sq a u ≤ 288) (av : C.sq a v ≤ 288)
    (bu : C.sq b u ≤ 288) (bv : C.sq b v ≤ 288) :
    C.sq b (C.interp u v (1/4)) = 264 := by
  have := midpoint_CN C u v a
  have := midpoint_CN C u v b
  have eq := pin C a b (mid C u v) ab (by grind_linarith) (by grind_linarith)
  have zero : delta C b u v (1/2) = 0 := by
    unfold delta
    have left : C.sq b u = 288 := by grind_linarith
    have right : C.sq b v = 288 := by grind_linarith
    unfold mid at eq
    rw [left, right, uv, eq.2]
    grind
  have contact := concave_deficit_interior_zero C _ _ _ _ (by grind) (by grind) zero
    (1/4) (by grind) (by grind)
  unfold delta at contact
  grind

private theorem finish_bound (u v b z : X) (uv : C.sq u v = 128)
    (bp : C.sq b (C.interp u v (1/4)) = 264) (zb : C.sq z b = 322)
    (zu : C.sq z u ≤ 338) (zv : C.sq z v ≤ 370) :
    C.sq z (mid C b (C.interp u v (1/4))) ≤ 256 := by
  have := C.cat z u v (1/4) (by grind) (by grind)
  have := midpoint_CN C b (C.interp u v (1/4)) z
  grind

/-- Even the comparison data without point separation cannot realize the eight marks. -/
theorem eight_point_not_cat0 (f : Mark → X)
    (iso : ∀ i j, C.sq (f i) (f j) = (eight i j : R)) : False := by
  have val (i j : Mark) (k : Int) (h : eight i j = k) :
      C.sq (f i) (f j) = (k : R) := by rw [iso, h]
  have ab : C.sq (f 0) (f 1) = 1024 := by rw [val 0 1 1024 (by decide)]; grobner
  have cd : C.sq (f 2) (f 3) = 1024 := by rw [val 2 3 1024 (by decide)]; grobner
  have uv := axis_pair C _ _ _ _ ab cd
    (by rw [val 0 2 512 (by decide)]; grobner) (by rw [val 0 3 512 (by decide)]; grobner)
    (by rw [val 1 2 512 (by decide)]; grobner) (by rw [val 1 3 512 (by decide)]; grobner)
  have first (i : Mark) (h : i = 4 ∨ i = 5) :
      C.sq (f i) (tip C (f 0) (f 1)) ≤ 288 ∧ C.sq (f i) (tip C (f 2) (f 3)) ≤ 288 := by
    have l := axis C _ _ (f i) ab
    have r := axis C _ _ (f i) cd
    rw [val i 0 672 (by rcases h with rfl|rfl <;> decide),
      val i 1 416 (by rcases h with rfl|rfl <;> decide)] at l
    rw [val i 2 672 (by rcases h with rfl|rfl <;> decide),
      val i 3 416 (by rcases h with rfl|rfl <;> decide)] at r
    grind
  obtain ⟨au,av⟩ := first 4 (by decide)
  obtain ⟨bu,bv⟩ := first 5 (by decide)
  have bp := pierce C _ _ _ _ uv (by rw [val 4 5 1024 (by decide)]; grobner) au av bu bv
  let p := C.interp (tip C (f 0) (f 1)) (tip C (f 2) (f 3)) (1/4)
  have last (i : Mark) (h : i = 6 ∨ i = 7) : C.sq (f i) (mid C (f 5) p) ≤ 256 := by
    have l := axis C _ _ (f i) ab
    have r := axis C _ _ (f i) cd
    rw [val i 0 770 (by rcases h with rfl|rfl <;> decide),
      val i 1 450 (by rcases h with rfl|rfl <;> decide)] at l
    rw [val i 2 706 (by rcases h with rfl|rfl <;> decide),
      val i 3 514 (by rcases h with rfl|rfl <;> decide)] at r
    apply finish_bound C _ _ _ _ uv bp
    · rw [val i 5 322 (by rcases h with rfl|rfl <;> decide)]; grobner
    · grind
    · grind
  have := last 6 (by decide)
  have := last 7 (by decide)
  have bound := broken C (f 6) (f 7) (mid C (f 5) p)
  rw [val 6 7 1025 (by decide)] at bound
  grind
end Obstruction

/-! Cell inequalities and weighted telescoping. -/
def sides (C : CAT0Data R X) (a b u v : X) :=
  C.sq u a + C.sq u b + C.sq v a + C.sq v b

theorem diamond_cell (C : CAT0Data R X) (a b u v : X) :
    C.sq a b + C.sq u v ≤ sides C a b u v := by
  have := midpoint_CN C a b u
  have := midpoint_CN C a b v
  have := broken C u v (mid C a b)
  unfold sides
  grind_linarith

theorem laakso_cell (C : CAT0Data R X) (a b x y u v : X) :
    C.sq a b + 2*C.sq u v ≤ 4*(C.sq x a + C.sq y b) + 2*sides C x y u v := by
  have h := C.cat x a y (1/3) (by grind) (by grind)
  have h' := C.nonneg x (C.interp a y (1/3))
  have k := C.cat y a b (3/4) (by grind) (by grind)
  have k' := C.nonneg y (C.interp a b (3/4))
  rw [C.symm y a] at k
  have := diamond_cell C x y u v
  grind

/-- K3's factorization. Here t is the modulus of the signed parent slope,
and q is the squared horizontal stretch. -/
theorem rhombus_slope_short (t q : R) (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 1 ≤ q) :
    q - (t^2 + q*(1-t)^2) = t*(2*q*(1-t) + (q-1)*t) ∧
    t^2 + q*(1-t)^2 ≤ q := by
  have id : q - (t^2 + q*(1-t)^2) = t*(2*q*(1-t) + (q-1)*t) := by grobner
  have := mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ 1-t by grind)
  have := mul_nonneg (show 0 ≤ q-1 by grind) ht
  have := mul_nonneg ht (show 0 ≤ 2*q*(1-t) + (q-1)*t by grind)
  exact ⟨id, by grind⟩

/-- Each node records parent energy and transverse charge (B or 2B).
Child indices distinguish the historical edges even if their energies coincide. -/
inductive History (R : Type) (b : Nat) where
  | leaf (p : R)
  | cell (p charge : R) (child : Fin b → History R b)

attribute [local instance] Semiring.natCast
variable {b : Nat}

def root : History R b → R
  | .leaf p | .cell p _ _ => p

def weighted (w f : Fin b → R) := sumF fun i => w i * f i

def terminal (w : Fin b → R) : History R b → R
  | .leaf p => p
  | .cell _ _ c => weighted w (fun i => terminal w (c i))

def residual (w : Fin b → R) (p z : R) (c : Fin b → History R b) :=
  weighted w (fun i => root (c i)) - p - z

def charges (w : Fin b → R) : History R b → R
  | .leaf _ => 0
  | .cell p z c => z + residual w p z c + weighted w (fun i => charges w (c i))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem telescope (w : Fin b → R) (t : History R b) :
    terminal w t = root t + charges w t := by
  induction t with
  | leaf p => simp only [terminal, root, charges]; grobner
  | cell p z c ih =>
    simp only [terminal, root, charges, residual, weighted, ih, Semiring.left_distrib, sum_add]
    grobner

/-- q is the squared subdivision factor and g is twice the per-level gain.
Terminal graph edges have length one. -/
def Valid (w : Fin b → R) (q g T : R) : Nat → History R b → Prop
  | 0, .leaf p => p ≤ T
  | k+1, .cell p z c => 0 ≤ residual w p z c ∧ g*q^(k+1) ≤ 2*z ∧
      ∀ i, Valid w q g T k (c i)
  | _, _ => False

private theorem sum_mono (f h : Fin b → R) (le : ∀ i, f i ≤ h i) : sumF f ≤ sumF h := by
  induction b with
  | zero => simp only [sumF]; grind
  | succ b ih =>
    have h0 := le 0
    have hs := ih (fun i => f i.succ) (fun i => h i.succ) (fun i => le i.succ)
    simp only [sumF]
    grind_linarith

private theorem bound (w : Fin b → R) (q g T : R) (hw : ∀ i, 0 ≤ w i) (mass : sumF w = q)
    (k : Nat) (t : History R b) (h : Valid w q g T k t) :
    2*root t + (k:R)*g*q^k ≤ 2*T*q^k := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf p => simp only [Valid] at h; simp only [root, Semiring.pow_zero, Semiring.natCast_zero]; grind
    | cell => exact False.elim h
  | succ k ih =>
    cases t with
    | leaf => exact False.elim h
    | cell p z c =>
      obtain ⟨hr,hz,hc⟩ := h
      have H := sum_mono (fun i => 2*(w i * root (c i)))
        (fun i => (2*T*q^k - (k:R)*g*q^k)*w i) (by
          intro i
          have := mul_le_mul_of_nonneg_right (ih _ (hc i)) (hw i)
          grind)
      rw [sum_mul, sum_mul _ w, mass] at H
      unfold residual weighted at hr
      rw [root, Semiring.natCast_succ, Semiring.pow_succ]
      rw [Semiring.pow_succ] at hz
      grind

theorem pow_positive (q : R) (h : 0 < q) (k : Nat) : 0 < q^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; exact mul_pos ih h

def unitWeight (_ : Fin 4) : R := 1
def laaksoWeight (i : Fin 6) : R := if i.val < 2 then 4 else 2

/-- The exact sum over all historical forks and the normalized lower bound. -/
theorem diamond_telescoping_lower (t : History R 4) (T : R) (k : Nat)
    (h : Valid unitWeight 4 2 T k t) (start : 4^k ≤ root t) :
    terminal unitWeight t = root t + charges unitWeight t ∧ (k:R)+1 ≤ T := by
  refine ⟨telescope _ _, ?_⟩
  have h' := bound unitWeight 4 2 T (by intro i; unfold unitWeight; grind)
    (by simp only [unitWeight, sumF]; grobner) k t h
  rw [← mul_le_mul_iff_of_pos_right (pow_positive (4:R) (by grind) k)]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem laakso_weighted_identity (t : History R 6) :
    terminal laaksoWeight t = root t + charges laaksoWeight t :=
  telescope _ _

/-- k additional generations below the first central square. -/
theorem laakso_lower (t : Fin 4 → History R 6) (T : R) (k : Nat)
    (h : ∀ i, Valid laaksoWeight 16 1 T k (t i))
    (start : 8*16^k ≤ sumF (fun i => root (t i))) : 4 + (k:R) ≤ 2*T := by
  have per (i) := bound laaksoWeight 16 1 T
    (by intro j; unfold laaksoWeight; split <;> grind)
    (by simp only [laaksoWeight, sumF, Fin.val_succ, Fin.val_zero]; grind) k _ (h i)
  have total := sum_mono (fun i => 2*root (t i))
    (fun _ => 2*T*16^k - (k:R)*16^k) (by intro i; have := per i; grind)
  rw [sum_mul] at total
  simp only [sumF] at total start
  rw [← mul_le_mul_iff_of_pos_right (pow_positive (16:R) (by grind) k)]
  grind

/-! Interpret the energy trees on actual CAT(0) marks. A map is given by
its endpoints and the newly chosen vertices at every replacement. Only
the root and the transverse pairs need lower distance hypotheses. -/
section Maps
variable (C : CAT0Data R X) (T : R)

def diamondMap : Nat → X → X → History R 4 → Prop
  | 0, a, b, .leaf p => p = C.sq a b ∧ p ≤ T
  | k+1, a, b, .cell p z c => ∃ u v,
      p = C.sq a b ∧ z = C.sq u v ∧ 4^(k+1) ≤ z ∧
      diamondMap k u a (c 0) ∧ diamondMap k u b (c 1) ∧
      diamondMap k v a (c 2) ∧ diamondMap k v b (c 3)
  | _, _, _, _ => False

theorem diamond_valid (k : Nat) (a b : X) (t : History R 4) (h : diamondMap C T k a b t) :
    root t = C.sq a b ∧ Valid unitWeight 4 2 T k t := by
  induction k generalizing a b t with
  | zero => cases t <;> simp only [diamondMap, root, Valid] at * <;> grind
  | succ k ih =>
    cases t with
    | leaf => exact False.elim h
    | cell p z c =>
      obtain ⟨u,v,hp,hz,hcost,h0,h1,h2,h3⟩ := h
      obtain ⟨r0,t0⟩ := ih _ _ _ h0
      obtain ⟨r1,t1⟩ := ih _ _ _ h1
      obtain ⟨r2,t2⟩ := ih _ _ _ h2
      obtain ⟨r3,t3⟩ := ih _ _ _ h3
      refine ⟨hp, ?_, by grind_linarith, ?_⟩
      · have d := diamond_cell C a b u v
        unfold sides at d
        change 0 ≤ 1*root (c 0)+(1*root (c 1)+(1*root (c 2)+(1*root (c 3)+0))) - p - z
        grind
      · intro i
        have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases e with rfl|rfl|rfl|rfl <;> assumption

theorem diamond_CAT0_lower (k : Nat) (a b : X) (t : History R 4)
    (h : diamondMap C T k a b t) (start : 4^k ≤ C.sq a b) : (k:R)+1 ≤ T := by
  obtain ⟨eq,valid⟩ := diamond_valid C T _ _ _ _ h
  exact (diamond_telescoping_lower t T k valid (by rw [eq]; exact start)).2

def laaksoMap : Nat → X → X → History R 6 → Prop
  | 0, a, b, .leaf p => p = C.sq a b ∧ p ≤ T
  | k+1, a, b, .cell p z c => ∃ x y u v,
      p = C.sq a b ∧ z = 2*C.sq u v ∧ 16^(k+1) ≤ 4*C.sq u v ∧
      laaksoMap k x a (c 0) ∧ laaksoMap k y b (c 1) ∧
      laaksoMap k u x (c 2) ∧ laaksoMap k u y (c 3) ∧
      laaksoMap k v x (c 4) ∧ laaksoMap k v y (c 5)
  | _, _, _, _ => False

theorem laakso_valid (k : Nat) (a b : X) (t : History R 6) (h : laaksoMap C T k a b t) :
    root t = C.sq a b ∧ Valid laaksoWeight 16 1 T k t := by
  induction k generalizing a b t with
  | zero => cases t <;> simp only [laaksoMap, root, Valid] at * <;> grind
  | succ k ih =>
    cases t with
    | leaf => exact False.elim h
    | cell p z c =>
      obtain ⟨x,y,u,v,hp,hz,hcost,h0,h1,h2,h3,h4,h5⟩ := h
      obtain ⟨r0,t0⟩ := ih _ _ _ h0
      obtain ⟨r1,t1⟩ := ih _ _ _ h1
      obtain ⟨r2,t2⟩ := ih _ _ _ h2
      obtain ⟨r3,t3⟩ := ih _ _ _ h3
      obtain ⟨r4,t4⟩ := ih _ _ _ h4
      obtain ⟨r5,t5⟩ := ih _ _ _ h5
      refine ⟨hp, ?_, by grind, ?_⟩
      · have d := laakso_cell C a b x y u v
        unfold sides at d
        change 0 ≤ 4*root (c 0)+(4*root (c 1)+(2*root (c 2)+(2*root (c 3)+
          (2*root (c 4)+(2*root (c 5)+0))))) - p - z
        grind
      · intro i
        have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem laakso_CAT0_lower (k : Nat) (x y u v : X) (t : Fin 4 → History R 6)
    (long : 4*16^k ≤ C.sq x y) (trans : 4*16^k ≤ C.sq u v)
    (h0 : laaksoMap C T k u x (t 0)) (h1 : laaksoMap C T k u y (t 1))
    (h2 : laaksoMap C T k v x (t 2)) (h3 : laaksoMap C T k v y (t 3)) :
    4+(k:R) ≤ 2*T := by
  obtain ⟨r0,t0⟩ := laakso_valid C T _ _ _ _ h0
  obtain ⟨r1,t1⟩ := laakso_valid C T _ _ _ _ h1
  obtain ⟨r2,t2⟩ := laakso_valid C T _ _ _ _ h2
  obtain ⟨r3,t3⟩ := laakso_valid C T _ _ _ _ h3
  apply laakso_lower t T k
  · intro i
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  · have d := diamond_cell C x y u v
    unfold sides at d
    change 8*16^k ≤ root (t 0)+(root (t 1)+(root (t 2)+(root (t 3)+0)))
    grind_linarith
end Maps

/-! Mean energy on the second diamond. H denotes the average mixed term.
The polynomial disjunction is the cleared form of E ≥ 17/2 - 2√7. -/
theorem D2_hilbert_gt_3 (A B V H E : R)
    (corners : 4 ≤ A) (forks : 1 ≤ V) (across : 16 ≤ 4*B + 2*V)
    (cs : H^2 ≤ 2*A*B) (energy : A+B+V-H ≤ E) :
    (17 ≤ 2*E ∨ (17-2*E)^2 ≤ 112) ∧ 3 < E := by
  let x := A-4
  let w := V-1
  let z := B-7/2+w/2
  let y := 17/2-E
  have hx : 0 ≤ x := by unfold x; grind
  have hw : 0 ≤ w := by unfold w; grind
  have hz : 0 ≤ z := by unfold z w; grind
  have h : 17 ≤ 2*E ∨ (17-2*E)^2 ≤ 112 := by
    by_cases he : 17 ≤ 2*E
    · exact Or.inl he
    right
    by_cases small : 4 ≤ y
    · have hl : y+x+z+w/2 ≤ H := by unfold x z w y; grind
      have hs := mul_nonneg (show 0 ≤ H-(y+x+z+w/2) by grind)
        (show 0 ≤ H+(y+x+z+w/2) by grind)
      have h1 := mul_nonneg (show 0 ≤ y-4 by grind) (show 0 ≤ x+z+w/2 by grind)
      have h2 := mul_nonneg hw (show 0 ≤ 2*x+z+w/4 by grind)
      have h3 := sq_nonneg (a := x)
      have h4 := sq_nonneg (a := z)
      have eq : 2*A*B = 28+7*x+8*z-4*w+2*x*z-x*w := by unfold x z w; grind
      have le : y^2 ≤ 28 := by grind
      unfold y at le
      grind
    · unfold y at small
      have := mul_nonneg (show 0 ≤ 17-2*E by grind) (show 0 ≤ 8-(17-2*E) by grind)
      grind
  refine ⟨h, ?_⟩
  by_cases lo : E ≤ 3
  · have := mul_nonneg (show 0 ≤ (17-2*E)-11 by grind) (show 0 ≤ (17-2*E)+11 by grind)
    grind
  · grind

theorem D2_radical (y E : R) (hy : 0 < y) (hy2 : y^2 = 7)
    (h : 17 ≤ 2*E ∨ (17-2*E)^2 ≤ 112) : 17 - 4*y ≤ 2*E ∧ 6 < 17 - 4*y := by
  have hupper : 4*y < 11 := by
    by_cases e : 11 ≤ 4*y
    · have := mul_nonneg (show 0 ≤ 4*y-11 by grind) (show 0 ≤ 4*y+11 by grind)
      grind
    · grind
  constructor
  · by_cases e : 4*y < 17-2*E
    · have := mul_pos (show 0 < 17-2*E-4*y by grind) (show 0 < 17-2*E+4*y by grind)
      grind
    · grind
  · grind

/-! Coordinate proof of the moment hypotheses. Sum over the four cyclic
sides first, then over an arbitrary number of orthogonal coordinates. -/
namespace Mean
abbrev Four (R : Type) := Fin 4 → R

def norm (x : Four R) := sumF fun i => x i ^ 2
def opp (x : Four R) := sumF fun i => (x i - x (i+2))^2
def mixed (x m : Four R) := sumF fun i => m i * (x i + x (i+1))
def edges (x m h : Four R) := sumF fun i =>
  (x i - m i)^2 + (x (i+1) - m i)^2 + 2*h i^2

private theorem opposite (x : Four R) : opp x ≤ 4*norm x := by
  have := sq_nonneg (a := x 0+x 2)
  have := sq_nonneg (a := x 1+x 3)
  change (x 0-x 2)^2 + ((x 1-x 3)^2 + ((x 2-x 0)^2 + ((x 3-x 1)^2 + 0))) ≤
    4*(x 0^2+(x 1^2+(x 2^2+(x 3^2+0))))
  grind

private theorem young (x m : Four R) (u v : R) (centered : x 0+x 1+x 2+x 3 = 0) :
    2*u^2*norm x + v^2*norm m ≥ 2*u*v*mixed x m := by
  have sq (i : Fin 4) := sq_nonneg (a := v*m i-u*(x i + x (i+1)))
  have total : 0 ≤ sumF (fun i => (v*m i-u*(x i + x (i+1)))^2) := by
    have h := sum_mono (fun _ => 0) _ sq
    rw [sum_zero] at h
    exact h
  have rest := sq_nonneg (a := u*(x 0+x 2))
  have id : 2*u^2*norm x + v^2*norm m - 2*u*v*mixed x m =
      (sumF fun i => (v*m i-u*(x i + x (i+1)))^2) + 2*(u*(x 0+x 2))^2 := by
    simp only [norm, mixed, sumF]
    grobner
  grind_linarith

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem expand (x m h : Four R) :
    edges x m h = 2*(norm x + norm m + norm h - mixed x m) := by
  simp only [edges, norm, mixed, sumF]
  grobner

/-- The old corners have mean zero. The three lower bounds are sums over
four opposite corners, four forks, and the four averaged opposite sides.
The edge sum counts both signs at each end through the parallelogram identity. -/
theorem D2_coordinates (x m h : Fin n → Four R) (T : R)
    (centered : ∀ j, x j 0+x j 1+x j 2+x j 3 = 0)
    (old : 64 ≤ sumF (fun j => opp (x j)))
    (fork : 4 ≤ sumF (fun j => norm (h j)))
    (cross : 64 ≤ sumF (fun j => opp (m j) + 2*norm (h j)))
    (edge : sumF (fun j => 2*edges (x j) (m j) (h j)) ≤ 16*T) :
    (17 ≤ 2*T ∨ (17-2*T)^2 ≤ 112) ∧ 3 < T := by
  let A := sumF (fun j => norm (x j))
  let B := sumF (fun j => norm (m j))
  let V := sumF (fun j => norm (h j))
  let H := sumF (fun j => mixed (x j) (m j))
  have ax := sum_mono _ _ (fun j => opposite (x j))
  have bm := sum_mono _ _ (fun j => opposite (m j))
  rw [sum_mul] at ax bm
  rw [sum_add, sum_mul] at cross
  simp only [expand, sum_mul, sum_add, sum_sub] at edge
  change _ ≤ 4*A at ax
  change _ ≤ 4*B at bm
  change 4 ≤ V at fork
  change 64 ≤ _ + 2*V at cross
  change 2*(2*(A+B+V-H)) ≤ 16*T at edge
  have cs : H^2 ≤ 2*A*B := by
    have hq := sum_mono _ _ (fun j => young (x j) (m j) H (2*A) (centered j))
    rw [sum_mul, sum_add, sum_mul, sum_mul] at hq
    change 2*H*(2*A)*H ≤ 2*H^2*A + (2*A)^2*B at hq
    rw [← mul_le_mul_iff_of_pos_left (show 0 < A by grind_linarith)]
    grind
  apply D2_hilbert_gt_3 (A/4) (B/4) (V/4) (H/4) T <;> grind
end Mean

/-- The eight nonzero sites are indexed in pairs in cyclic side order. -/
def signD2 (i : Mark) : Int := if i.val / 2 % 2 = 0 then 1 else -1
def forkDist (i j : Mark) : Int :=
  if i = j then 0 else if i.val / 2 ≠ j.val / 2 ∧ signD2 i = signD2 j then 4 else 2

theorem D2_fails_1negtype :
    sumF signD2 = 0 ∧ quad forkDist signD2 = 16 ∧ 0 < quad forkDist signD2 := by
  decide +kernel

/-! K3's elimination, with the normalization 16 F = A + y B. -/
def quartic (u y : R) : R :=
  let d := (1+(2-y)*u)/2
  (3*u^2-79-d^2)^2 - 4*d^2*(55-2*u^2)

def polyA (x m : Int) := 465*x^4 + 232*x^3*m - 10238*x^2*m^2 - 984*x*m^3 + 99609*m^4
def polyB (x m : Int) := -120*x^4 - 92*x^3*m + 968*x^2*m^2 + 492*x*m^3

theorem quartic_reduce (x m : Int) (u y : R) (hu : u*(m:R) = (x:R)) (hy : y^2 = 7) :
    16*(m:R)^4*quartic u y = (polyA x m : R) + y*(polyB x m : R) := by
  simp only [polyA, polyB, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul,
    Ring.intCast_pow, Ring.intCast_neg, ← hu, quartic]
  grind

def center : Int := 501252381051369138023244683330049
def den : Int := 10^32

theorem D3_endpoint_integers :
    let l := center-2
    let r := center+2
    0 < polyA l den ∧ polyB l den < 0 ∧ 7*(polyB l den)^2 < (polyA l den)^2 ∧
    0 < polyA r den ∧ polyB r den < 0 ∧ (polyA r den)^2 < 7*(polyB r den)^2 := by
  decide +kernel

/-- The eight primal rows in graph group order, after substitution of the
fixed coordinates 4, 2, 1. The other eight rows are linear in the dual weights. -/
def primalRows (a y b c T : R) :=
  (4:R)*4^2 = 64 ∧ (4-a)^2 + b^2 + c^2 + 1 = T ∧
  (a-y)^2 + (b-y)^2 + (c-2)^2 + 1 = T ∧ (4:R)*2^2 = 16 ∧
  8*y^2+2*2^2 = 64 ∧ (4:R)*1^2 = 4 ∧
  2*(a-b)^2+4*c^2+2 = 16 ∧ 4*a^2+4*b^2+2*c^2+2 = 64

/-- Forward elimination. Subtract the two edge equations before using the
last two distance constraints. No choice of square-root sign is needed. -/
theorem D3_eliminate (a y b c T : R) (hp : primalRows a y b c T) :
    y^2 = 7 ∧ 2*(c-(a-b)) = 1+(2-y)*(a+b) ∧ quartic (a+b) y = 0 := by
  obtain ⟨_,e1,e2,_,e4,_,e6,e7⟩ := hp
  have hy : y^2 = 7 := by grind
  have hd : 2*(c-(a-b)) = 1+(2-y)*(a+b) := by grobner
  refine ⟨hy, hd, ?_⟩
  have ed : (1+(2-y)*(a+b))/2 = c-(a-b) := by grind
  simp only [quartic, ed]
  clear e1 e2 e4 hy hd ed
  grobner

theorem D3_quartic_identity (u y d v a b c T : R)
    (hy : y^2 = 7) (hd : 2*d = 1+(2-y)*u) (hn : d ≠ 0)
    (hv : 2*d*v = 3*u^2-79-d^2) (ha : 2*a = u+v) (hb : 2*b = u-v)
    (hc : c = v+d) (ht : T = a^2-8*a+b^2+c^2+17) (hf : quartic u y = 0) :
    primalRows a y b c T := by
  have ed : (1+(2-y)*u)/2 = d := by grind
  simp only [quartic, ed, ← hv] at hf
  have ev : v^2 = 55-2*u^2 := by
    clear hy hd hv ha hb hc ht ed
    grind
  have ec : c^2 = u^2-24 := by
    clear hy hd ha hb ht ed hf hn
    grind
  clear ed hf hn hv
  refine ⟨by grobner, by grobner, ?_, by grobner, by grobner, by grobner, ?_, ?_⟩
  · clear ev ec
    grobner
  · clear hy hd ht hc
    grobner
  · clear hy hd ht hc
    grobner

private theorem cast_strict (a b : Int) (h : a < b) : (a:R) < (b:R) := by
  have hc := pos_intCast_of_pos (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at hc
  grind_linarith

private theorem endpoint_sign (x : Int) (u y : R) (hy : y^2 = 7) (hp : 0 < y)
    (hu : u*(den:R) = (x:R)) (ha : 0 < polyA x den) (hb : polyB x den < 0) :
    (7*(polyB x den)^2 < (polyA x den)^2 → 0 < quartic u y) ∧
    ((polyA x den)^2 < 7*(polyB x den)^2 → quartic u y < 0) := by
  have h := quartic_reduce x den u y hu hy
  have hden := pos_intCast_of_pos (R := R) den (by decide +kernel)
  have hs := mul_pos (show (0:R) < 16 by grind) (pow_positive _ hden 4)
  have a := pos_intCast_of_pos (R := R) _ ha
  have b := cast_strict (R := R) _ _ hb
  rw [Ring.intCast_zero] at b
  have ab := mul_pos hp (show 0 < -(polyB x den:R) by grind)
  have fact : ((polyA x den:R) - y*(polyB x den:R)) * (16*(den:R)^4 * quartic u y) =
      (polyA x den:R)^2 - 7*(polyB x den:R)^2 := by rw [h]; grobner
  have fac := mul_pos (show 0 < (polyA x den:R) - y*(polyB x den:R) by grind) hs
  constructor <;> intro e
  · have t := cast_strict (R := R) _ _ e
    simp only [Ring.intCast_mul, Ring.intCast_pow] at t
    rw [← mul_lt_mul_iff_of_pos_left fac]
    grind
  · have t := cast_strict (R := R) _ _ e
    simp only [Ring.intCast_mul, Ring.intCast_pow] at t
    rw [← mul_lt_mul_iff_of_pos_left fac]
    grind

theorem D3_exact_bracket (y : R) (hy : y^2 = 7) (hp : 0 < y) :
    0 < quartic (((center-2:Int):R)/(den:R)) y ∧
    quartic (((center+2:Int):R)/(den:R)) y < 0 := by
  have hd := pos_intCast_of_pos (R := R) den (by decide +kernel)
  obtain ⟨a,b,c,d,e,f⟩ := D3_endpoint_integers
  exact ⟨(endpoint_sign _ _ _ hy hp (Field.div_mul_cancel (Preorder.ne_of_gt hd)) a b).1 c,
    (endpoint_sign _ _ _ hy hp (Field.div_mul_cancel (Preorder.ne_of_gt hd)) d e).2 f⟩

/-- K4's level basis and deletion of the constant, plane and fork profiles. -/
theorem D4_block_counts :
    32+4*7+16*3+64*1 = 172 ∧ 3+4+16+64 = 87 ∧ 29+4*6+16*2 = 85 := by decide

end ATG.Geometry.DiamondPotentialCAT0
