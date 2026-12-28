import ATG.Core.StrassenExistence
import ATG.Spectral.SupportFunctional

/-! Three-leg support certificates and a two-valued evaluation on a Strassen semiring. -/
namespace ATG.Spectral.EdgeSpectrumRigidity
open ATG.Core.RealBridge ATG.Spectral.SupportFunctional Lean.Grind
noncomputable section

set_option maxHeartbeats 1000000

abbrev Weight := Fin 3 → CReal
def weights (a b c : CReal) : Weight := fun j => if j = 0 then a else if j = 1 then b else c

theorem simplex {a b c : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : Simplex (weights a b c) := by
  constructor
  · intro j
    unfold weights
    split <;> try split
    all_goals assumption
  · rw [total3]
    change a + (b + (c + 0)) = 1
    grind

private theorem twoPos : 0 < ofRat 2 := ofRat_lt_iff.mpr (by decide)
private theorem logHalf : rlog (ofRat (1/2)) = -rlog (ofRat 2) := by
  rw [log_fraction (by decide) (by decide),ofRat_one,rlog_one]
  grind

private theorem halfPair {x y : Tuple 3} {S : Supp 3} (hx : x ∈ S) (hy : y ∈ S) :
    On S (liftTable [(x,1/2),(y,1/2)]) := by
  constructor
  · simp [liftTable,hx,hy]
  · have p : 0 < ofRat (1/2) := ofRat_lt_iff.mpr (by decide +kernel)
    simp [Pos,liftTable,p]
  · rw [lift_mass]
    exact congrArg ofRat (show (1/2:Rat)+(1/2+0) = 1 by decide +kernel)

private theorem binary (x) (hx : x ∈ suppW) (j : Fin 3) : x j = 0 ∨ x j = 1 := by
  have h : suppW.all (fun y => (List.finRange 3).all (fun i =>
      decide (y i = 0 ∨ y i = 1))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x hx) j
    (List.mem_finRange j))

private theorem boundsW {P : Law 3} (hp : On suppW P) (j : Fin 3) :
    0 ≤ entropy P (leg j) ∧ entropy P (leg j) ≤ rlog (ofRat 2) := by
  let u := leg (A := Nat) j
  have bins (a) (ha : a ∈ P) : u a.1 ∈ [0,1] := by
    simpa [u,leg] using binary _ (hp.mem a ha) j
  constructor
  · have n := (prob_sum P u (by decide : [0,1].Nodup) bins).trans hp.norm
    rw [total_cons,total_cons,total_nil] at n
    have h : E P (fun x => rlog (prob P u (u x))) ≤ E P (fun _ => 0) := by
      apply total_mono
      intro a ha
      have := prob_nonneg hp.pos u 0
      have := prob_nonneg hp.pos u 1
      have e := bins a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      have t := rlog_le_sub_one (prob_pos hp.pos u ha)
      have l : rlog (prob P u (u a.1)) ≤ 0 := by
        rcases e with e|e <;> rw [e] at t ⊢ <;> grind
      simpa only [mul_comm] using scale l (show 0 ≤ a.2 by have := hp.pos a ha; grind)
    rw [E_const] at h
    change 0 ≤ entropy P u
    rw [entropy_eq]
    grind
  · let t : Table := [(fun _ => 0,1/2),(fun _ => 1,1/2)]
    have hq : On (diag 3 2) (liftTable t) :=
      halfPair (by exact List.Mem.head _) (by exact List.Mem.tail _ (.head _))
    have eq (a) (ha : a ∈ P) : prob (liftTable t) (leg j) (leg j a.1) = ofRat (1/2) := by
      rw [freq_eq]
      rcases binary _ (hp.mem a ha) j with h|h <;> unfold leg <;> rw [h] <;> simp [freq,t,Rat.zero_add,Rat.add_zero]
    have h := cross_bound hp hq (leg j) (fun a ha => by
      rw [eq a ha]; exact ofRat_lt_iff.mpr (by decide +kernel))
    rw [E_congr (g := fun _ => -rlog (ofRat 2)) (fun a ha => by rw [eq a ha,logHalf]),
        E_const,hp.norm] at h
    grind

theorem ceilingW {θ : Weight} (h : Simplex θ) {P : Law 3} (hp : On suppW P) :
    margEntropy θ P ≤ rlog (ofRat 2) :=
  (avg_const h (rlog (ofRat 2))) ▸
    (avg_mono h (f := fun j => entropy P (leg j)) (g := fun _ => rlog (ofRat 2))
      fun j => (boundsW hp j).2)

def Boundary (θ : Weight) := ∃ j, θ j = 0

theorem edge_log {θ : Weight} (h : Simplex θ) (b : Boundary θ) :
    IsLogZeta θ suppW (rlog (ofRat 2)) := by
  refine ⟨fun _ hp => ceilingW h hp,?_⟩
  obtain ⟨j,hj⟩ := b
  have pairs : ∃ x ∈ suppW, ∃ y ∈ suppW, ∀ i, i ≠ j → x i ≠ y i := by
    have c : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases c with rfl|rfl|rfl
    · refine ⟨triple 0 1 0, .tail _ (.head _), triple 0 0 1, .tail _ (.tail _ (.head _)), ?_⟩
      decide +kernel
    · refine ⟨triple 1 0 0, .head _, triple 0 0 1, .tail _ (.tail _ (.head _)), ?_⟩
      decide +kernel
    · refine ⟨triple 1 0 0, .head _, triple 0 1 0, .tail _ (.head _), ?_⟩
      decide +kernel
  obtain ⟨x,hx,y,hy,d⟩ := pairs
  let t : Table := [(x,1/2),(y,1/2)]
  have hp := halfPair hx hy
  refine ⟨liftTable t,hp,?_⟩
  apply Eq.trans _ (avg_const h (rlog (ofRat 2)))
  apply total_congr
  intro i _
  by_cases e : i = j
  · subst i; rw [hj]; grind
  have f (a) (ha : a ∈ liftTable t) : freq t i (leg i a.1) = 1/2 := by
    simp only [liftTable,t,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [freq,t,leg,d i e,Ne.symm (d i e),Rat.zero_add,Rat.add_zero]
  have eq : entropy (liftTable t) (leg i) = rlog (ofRat 2) := by
    rw [entropy_eq,E_congr (g := fun _ => -rlog (ofRat 2))
      (fun a ha => by rw [freq_eq,f a ha,logHalf]),E_const,hp.norm]
    grind
  exact congrArg (θ i * ·) eq

theorem edge_values {θ : Weight} (h : Simplex θ) (b : Boundary θ) :
    zeta θ suppW = 2 ∧ zeta θ (diag 3 2) = 2 :=
  ⟨IsZeta.value h ⟨_,edge_log h b,rexp_rlog twoPos⟩, zeta_normalized h 2⟩

theorem all_edges (ρ : CReal) (a : 0 ≤ ρ) (b : ρ ≤ 1) :
    ∀ θ ∈ [weights (1-ρ) ρ 0,weights (1-ρ) 0 ρ,weights 0 (1-ρ) ρ],
      zeta θ suppW = 2 ∧ zeta θ (diag 3 2) = 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl)
  · exact edge_values (simplex (by grind) a (le_refl _) (by grind)) ⟨2,rfl⟩
  · exact edge_values (simplex (by grind) (le_refl _) a (by grind)) ⟨1,rfl⟩
  · exact edge_values (simplex (le_refl _) (by grind) a (by grind)) ⟨0,rfl⟩

theorem m2_all {θ : Weight} (hθ : Simplex θ) : zeta θ suppM2 = 4 := by
  refine IsZeta.value hθ ⟨rlog (ofRat 4),?_,rexp_rlog (ofRat_lt_iff.mpr (by decide))⟩
  apply table_cert (t := m2Table) hθ (by decide +kernel)
  intro x hx
  have check : (support m2Table).all (fun y => (List.finRange 3).all (fun j =>
      decide (freq m2Table j (y j) = 1/4))) = true := by decide +kernel
  have h (j : Fin 3) : freq m2Table j (x j) = 1/4 :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp check x hx) j (List.mem_finRange j))
  simp only [h,avg_const hθ,log_fraction (a := 1) (b := 4)
    (by decide) (by decide),ofRat_one,rlog_one]
  grind


theorem strike_all {θ : Weight} (h : Simplex θ) :
    zeta θ strikeFull = rexp ((1-θ 1)*rlog (ofRat 3) + θ 1*rlog (ofRat 8)) := by
  refine IsZeta.value h ⟨_,?_,rfl⟩
  apply table_cert (t := fullTable) h (by decide +kernel)
  intro y hy
  have check : strikeFull.all (fun a => decide
      (freq fullTable 0 (a 0) = 1/3 ∧ freq fullTable 1 (a 1) = 1/8 ∧
       freq fullTable 2 (a 2) = 1/3)) = true := by decide +kernel
  obtain ⟨a,b,c⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp check y hy)
  have n := h.norm
  rw [total3] at n
  rw [avg,total3,a,b,c,log_fraction (by decide) (by decide),
    log_fraction (by decide) (by decide),ofRat_one,rlog_one]
  have := congrArg (· * rlog (ofRat 3)) n
  grind

theorem square_edges {θ : Weight} (h : Simplex θ) (b : Boundary θ) :
    zeta θ (tensor suppW suppW) = 4 ∧ zeta θ suppM2 = 4 ∧ zeta θ (diag 3 4) = 4 := by
  refine ⟨?_,m2_all h,zeta_normalized h 4⟩
  rw [zeta_mul h,(edge_values h b).1]
  grind

theorem square_gap :
    zeta uniform3 (tensor suppW suppW) ^ 3 = ofRat (729/16) ∧
    zeta uniform3 (tensor suppW suppW) < zeta uniform3 suppM2 := by
  rw [zeta_mul uniform3_simplex,IsZeta.value uniform3_simplex zeta_W,m2_all uniform3_simplex]
  constructor
  · rw [show ofRat (729/16) = ofRat (27/4)*ofRat (27/4) by
      rw [← ofRat_mul]; exact congrArg ofRat (by decide +kernel),← zeta_W_cube]
    grind
  · have h : rexp logZeta_W < 2 := zeta_W_strict_between.2
    have := mul_pos (show 0 < 2 - rexp logZeta_W by grind)
      (show 0 < 2 + rexp logZeta_W by have := rexp_pos logZeta_W; grind)
    grind

/-! Interpolation. The supremum need not be attained to transfer a uniform modulus. -/
def segment (v : Weight) (t : CReal) : Weight := fun i => (1-t)*uniform3 i + t*v i
def vertex := weights 1 0 0
def path (t : CReal) := segment vertex t

private theorem hv : Simplex vertex := simplex (by grind) (le_refl _) (le_refl _) (by grind)
private theorem neW : suppW ≠ [] := by intro h; cases h

theorem segment_simplex {v : Weight} (h : Simplex v) {t : CReal} (a : 0 ≤ t) (b : t ≤ 1) :
    Simplex (segment v t) := by
  constructor
  · intro i
    have := mul_nonneg (show 0 ≤ 1-t by grind) (uniform3_simplex.nn i)
    have := mul_nonneg a (h.nn i)
    unfold segment
    grind
  · unfold segment
    rw [total_add,total_mul,total_mul,uniform3_simplex.norm,h.norm]
    grind

theorem segment_entropy (v : Weight) (t : CReal) (P : Law 3) :
    margEntropy (segment v t) P =
      (1-t)*margEntropy uniform3 P + t*margEntropy v P := by
  unfold margEntropy avg segment
  rw [← total_mul,← total_mul,← total_add]
  apply total_congr
  intros
  grind

private theorem rangeW {θ : Weight} (h : Simplex θ) {P : Law 3} (hp : On suppW P) :
    0 ≤ margEntropy θ P ∧ margEntropy θ P ≤ rlog (ofRat 2) := by
  refine ⟨?_,ceilingW h hp⟩
  exact (avg_const h 0) ▸ (avg_mono h (f := fun _ => 0) (g := fun j => entropy P (leg j))
    fun j => (boundsW hp j).1)

private theorem log_step {v : Weight} (h : Simplex v) {s t d : CReal}
    (hs : Simplex (segment v s)) (ht : Simplex (segment v t))
    (l : s-t ≤ d) (r : t-s ≤ d) :
    logZeta (segment v s) suppW - logZeta (segment v t) suppW ≤ d := by
  have est : logZeta (segment v s) suppW ≤ logZeta (segment v t) suppW + d := by
    apply (logZeta_spec hs neW).least
    intro P hp
    obtain ⟨a,b⟩ := rangeW h hp
    obtain ⟨c,e⟩ := rangeW uniform3_simplex hp
    have f : rlog (ofRat 2) ≤ 2-1 := rlog_le_sub_one twoPos
    have g := (logZeta_spec ht neW).upper P hp
    rw [segment_entropy] at g ⊢
    rcases le_total t s with k|k
    · have := scale (show margEntropy v P - margEntropy uniform3 P ≤ 1 by grind)
        (show 0 ≤ s-t by grind)
      grind
    · have := scale (show margEntropy uniform3 P - margEntropy v P ≤ 1 by grind)
        (show 0 ≤ t-s by grind)
      grind
  grind

theorem segment_step {v : Weight} (h : Simplex v) {s t d : CReal}
    (hs : Simplex (segment v s)) (ht : Simplex (segment v t))
    (l : s-t ≤ d) (r : t-s ≤ d) :
    zeta (segment v s) suppW - zeta (segment v t) suppW ≤ 2*d := by
  rw [zeta_eq neW,zeta_eq neW]
  rcases le_total (logZeta (segment v t) suppW) (logZeta (segment v s) suppW) with k|k
  · have cap := (logZeta_spec hs neW).least _ (fun _ hp => ceilingW hs hp)
    have g := rexp_lipschitz k cap
    rw [rexp_rlog twoPos] at g
    change _ ≤ 2 * _ at g
    have := scale (log_step h hs ht l r) (show (0:CReal) ≤ 2 by grind)
    grind
  · have := rexp_mono k
    grind

theorem path_lipschitz {s t d : CReal} (a : 0 ≤ s) (b : s ≤ 1) (c : 0 ≤ t) (e : t ≤ 1)
    (l : s-t ≤ d) (r : t-s ≤ d) :
    zeta (path s) suppW - zeta (path t) suppW ≤ 2*d ∧
    zeta (path t) suppW - zeta (path s) suppW ≤ 2*d :=
  ⟨segment_step hv (segment_simplex hv a b) (segment_simplex hv c e) l r,
   segment_step hv (segment_simplex hv c e) (segment_simplex hv a b) r l⟩

theorem path_continuous (ε : CReal) (p : 0 < ε) :
    ∃ δ : CReal, 0 < δ ∧ ∀ s t : CReal, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      s-t ≤ δ → t-s ≤ δ →
      zeta (path s) suppW - zeta (path t) suppW < ε ∧
      zeta (path t) suppW - zeta (path s) suppW < ε := by
  have q : 0 < (4:CReal) := by grind
  refine ⟨ε/4,div_pos p q,?_⟩
  intro s t a b c e l r
  have := path_lipschitz a b c e l r
  have := div_cancel q ε
  grind

theorem path_endpoints :
    zeta (path 0) suppW = rexp logZeta_W ∧
    zeta (path 0) suppW ^ 3 = ofRat (27/4) ∧ zeta (path 1) suppW = 2 := by
  have a : path 0 = uniform3 := by funext i; unfold path segment; grind
  have b : path 1 = vertex := by funext i; unfold path segment; grind
  rw [a,b,IsZeta.value uniform3_simplex zeta_W]
  exact ⟨rfl,zeta_W_cube,(edge_values hv ⟨1,rfl⟩).1⟩

theorem path_formula (t : CReal) :
    path t = weights ((1-t)*ofRat (1/3)+t) ((1-t)*ofRat (1/3)) ((1-t)*ofRat (1/3)) := by
  funext j
  unfold path segment vertex weights uniform3
  split <;> try split
  all_goals grind

theorem path_start :
    zeta (path 0) suppW = ofRat 3 / rexp (ofRat (2/3) * rlog (ofRat 2)) := by
  rw [path_endpoints.1]
  apply mul_cancel (rexp_pos _)
  rw [div_cancel (rexp_pos _),← rexp_add,logZeta_W,
    show rlog (ofRat 3) - ofRat (2/3)*rlog (ofRat 2) + ofRat (2/3)*rlog (ofRat 2) =
      rlog (ofRat 3) by grind,rexp_rlog (ofRat_lt_iff.mpr (by decide))]

/-- Quantitative deficit for any uniform component of the weight vector. -/
theorem deficit {θ : Weight} (h : Simplex θ) {d : CReal} (p : 0 ≤ d)
    (m : ∀ i, d*uniform3 i ≤ θ i) :
    logZeta θ suppW ≤ d*logZeta_W + (1-d)*rlog (ofRat 2) := by
  apply (logZeta_spec h neW).least
  intro P hp
  let L := rlog (ofRat 2)
  have k : margEntropy θ P + d*avg uniform3 (fun _ => L) ≤
      d*margEntropy uniform3 P + avg θ (fun _ => L) := by
    unfold margEntropy avg
    rw [← total_mul,← total_mul,← total_add,← total_add]
    apply total_mono
    intro i _
    have := mul_nonneg (show 0 ≤ θ i - d*uniform3 i by have := m i; grind)
      (show 0 ≤ L-entropy P (leg i) by have : entropy P (leg i) ≤ L := (boundsW hp i).2; grind)
    grind
  rw [avg_const h,avg_const uniform3_simplex] at k
  have := scale (show margEntropy uniform3 P ≤ logZeta_W from zeta_W_exact.upper P hp) p
  unfold L at k
  grind

private theorem strict_of_component {θ : Weight} (h : Simplex θ) {d : CReal} (p : 0 < d)
    (m : ∀ i, d*uniform3 i ≤ θ i) : zeta θ suppW < 2 := by
  have z : logZeta_W < rlog (ofRat 2) := by
    intro no
    have := rexp_mono no
    rw [rexp_rlog twoPos] at this
    exact zeta_W_strict_between.2 this
  have := deficit h (show 0 ≤ d by grind) m
  have := mul_pos p (show 0 < rlog (ofRat 2) - logZeta_W by grind)
  have g := rexp_strictMono (show logZeta θ suppW < rlog (ofRat 2) by grind)
  rw [rexp_rlog twoPos] at g
  rw [zeta_eq neW]
  exact g

theorem interior_strict {θ : Weight} (h : Simplex θ) (p : ∀ i, 0 < θ i) :
    zeta θ suppW < 2 := by
  have least : ∃ j, ∀ i, θ j ≤ θ i := by
    have cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases le_total (θ 0) (θ 1) with a|a
    · rcases le_total (θ 0) (θ 2) with b|b
      · exact ⟨0,fun i => by rcases cases3 i with rfl|rfl|rfl <;> grind⟩
      · exact ⟨2,fun i => by rcases cases3 i with rfl|rfl|rfl <;> grind⟩
    · rcases le_total (θ 1) (θ 2) with b|b
      · exact ⟨1,fun i => by rcases cases3 i with rfl|rfl|rfl <;> grind⟩
      · exact ⟨2,fun i => by rcases cases3 i with rfl|rfl|rfl <;> grind⟩
  obtain ⟨j,m⟩ := least
  apply strict_of_component h (mul_pos (show 0 < ofRat 3 from ofRat_lt_iff.mpr (by decide)) (p j))
  intro i
  have e : ofRat 3 * uniform3 i = 1 := by
    unfold uniform3
    rw [← ofRat_mul]
    exact congrArg ofRat (by decide +kernel)
  have := congrArg (θ j * ·) e
  have := m i
  grind

theorem sharp_boundary {θ : Weight} (h : Simplex θ) :
    zeta θ suppW = 2 ↔ Boundary θ := by
  refine ⟨fun e => ?_,fun b => (edge_values h b).1⟩
  apply Classical.byContradiction
  intro n
  have p (i) : 0 < θ i := by
    have := h.nn i
    have : θ i ≠ 0 := fun k => n ⟨i,k⟩
    grind
  have := interior_strict h p
  grind

theorem segment_strict {v : Weight} (h : Simplex v) {t : CReal} (a : 0 ≤ t) (b : t < 1) :
    zeta (segment v t) suppW < 2 := by
  apply strict_of_component (segment_simplex h a (by grind)) (show 0 < 1-t by grind)
  intro i
  have := mul_nonneg a (h.nn i)
  unfold segment
  grind

/-! Swapping two summands gives opposite interior inequalities. -/
def wireTable (i : Fin 3) : Table :=
  [(fun _ => 0,1/2),(fun j => if j = i then 0 else 1,1/2)]
def wire (i : Fin 3) := support (wireTable i)

theorem wire_value {θ : Weight} (h : Simplex θ) (i : Fin 3) :
    zeta θ (wire i) = rexp ((1-θ i)*rlog (ofRat 2)) := by
  refine IsZeta.value h ⟨_,?_,rfl⟩
  apply table_cert (t := wireTable i) h
  · exact (show ∀ j, valid (wireTable j) = true by decide +kernel) i
  intro x hx
  have test : ∀ a, (wire a).all (fun y => (List.finRange 3).all (fun j =>
      decide (freq (wireTable a) j (y j) = if a = j then 1 else 1/2))) = true := by
    decide +kernel
  have f (j : Fin 3) := _root_.of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (test i) x hx) j (List.mem_finRange j))
  have eq : avg θ (fun j => rlog (ofRat (freq (wireTable i) j (x j)))) =
      avg θ (fun _ => -rlog (ofRat 2)) +
      total (List.finRange 3) (fun j => (if i = j then 1 else 0) * (θ j*rlog (ofRat 2))) := by
    unfold avg
    rw [← total_add]
    apply total_congr
    intro j _
    simp only [f]
    split
    · rw [ofRat_one,rlog_one]; grind
    · rw [logHalf]; grind
  rw [eq,avg_const h,total_point (by decide) (List.mem_finRange i)]
  grind

def switched (i j : Fin 3) :=
  direct (tensor suppW (wire i)) (tensor (diag 3 2) (wire j))

theorem switched_difference {θ : Weight} (h : Simplex θ) (i j : Fin 3) :
    zeta θ (switched i j) - zeta θ (switched j i) =
      (2-zeta θ suppW)*(zeta θ (wire j)-zeta θ (wire i)) := by
  unfold switched
  simp only [zeta_sum h,zeta_mul h,zeta_normalized h]
  change _ + 2 * _ - (_ + 2 * _) = _
  grind

theorem switched_boundary {θ : Weight} (h : Simplex θ) (b : Boundary θ) (i j : Fin 3) :
    zeta θ (switched i j) = zeta θ (switched j i) := by
  have d := switched_difference h i j
  rw [(edge_values h b).1] at d
  grind

private theorem switched_gt {θ : Weight} (h : Simplex θ) (g : zeta θ suppW < 2)
    {i j : Fin 3} (e : θ j < θ i) :
    zeta θ (switched j i) < zeta θ (switched i j) := by
  have pos : 0 < rlog (ofRat 2) := by
    intro no
    have k := rexp_mono no
    rw [rexp_zero,rexp_rlog twoPos] at k
    change (2:CReal) ≤ 1 at k
    grind
  have l : zeta θ (wire i) < zeta θ (wire j) := by
    rw [wire_value h,wire_value h]
    have := mul_pos (show 0 < θ i-θ j by grind) pos
    apply rexp_strictMono
    grind
  have := mul_pos (show 0 < 2-zeta θ suppW by grind)
    (show 0 < zeta θ (wire j)-zeta θ (wire i) by grind)
  have := switched_difference h i j
  grind

def witness (v : Weight) := segment v (ofRat (1/2))

theorem opposite_interiors :
    ∃ θ ψ : Weight, Simplex θ ∧ Simplex ψ ∧ (∀ i, 0 < θ i ∧ 0 < ψ i) ∧
      zeta θ (switched 1 0) < zeta θ (switched 0 1) ∧
      zeta ψ (switched 0 1) < zeta ψ (switched 1 0) := by
  let v := weights 0 1 0
  have g : Simplex v := simplex (le_refl _) (by grind) (le_refl _) (by grind)
  have p : 0 < ofRat (1/2) := ofRat_lt_iff.mpr (by decide +kernel)
  have q : ofRat (1/2) < 1 := ofRat_lt_iff.mpr (by decide +kernel)
  have a : 0 ≤ ofRat (1/2) := by grind
  have b : ofRat (1/2) ≤ 1 := by grind
  have hi := segment_simplex hv a b
  have hj := segment_simplex g a b
  refine ⟨witness vertex,witness v,hi,hj,?_,switched_gt hi (segment_strict hv a q) ?_,
    switched_gt hj (segment_strict g a q) ?_⟩
  · intro i
    have := mul_pos (show 0 < 1-ofRat (1/2) by grind)
      (show 0 < uniform3 i from ofRat_lt_iff.mpr (by decide +kernel))
    have := mul_nonneg a (g.nn i)
    have := mul_nonneg a (hv.nn i)
    unfold witness segment
    grind
  · change (1-ofRat (1/2))*ofRat (1/3) + ofRat (1/2)*0 <
      (1-ofRat (1/2))*ofRat (1/3) + ofRat (1/2)*1
    grind
  · change (1-ofRat (1/2))*ofRat (1/3) + ofRat (1/2)*0 <
      (1-ofRat (1/2))*ofRat (1/3) + ofRat (1/2)*1
    grind
end

/-! A componentwise ordered semiring. The second projection may grow arbitrarily
fast relative to the first, but vanishes whenever the first does. -/
open ATG.Core.StrassenExistence

structure SplitSemiring where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  live : lo = 0 → hi = 0

private theorem split_ext {a b : SplitSemiring} (l : a.lo = b.lo) (u : a.hi = b.hi) :
    a = b := by cases a; cases b; congr

instance split_strassen_semiring : StrassenSemiring SplitSemiring where
  zero := ⟨0,0,Nat.le_refl _,id⟩
  one := ⟨1,1,Nat.le_refl _,id⟩
  add a b := ⟨a.lo+b.lo,a.hi+b.hi,Nat.add_le_add a.ordered b.ordered,by
    intro h
    rw [a.live (by omega),b.live (by omega)]⟩
  mul a b := ⟨a.lo*b.lo,a.hi*b.hi,Nat.mul_le_mul a.ordered b.ordered,by
    intro h
    exact (Nat.mul_eq_zero.mp h).elim (fun e => by rw [a.live e,Nat.zero_mul])
      (fun e => by rw [b.live e,Nat.mul_zero])⟩
  add_assoc _ _ _ := split_ext (Nat.add_assoc ..) (Nat.add_assoc ..)
  add_comm _ _ := split_ext (Nat.add_comm ..) (Nat.add_comm ..)
  add_zero _ := split_ext (Nat.add_zero _) (Nat.add_zero _)
  mul_assoc _ _ _ := split_ext (Nat.mul_assoc ..) (Nat.mul_assoc ..)
  mul_comm _ _ := split_ext (Nat.mul_comm ..) (Nat.mul_comm ..)
  mul_one _ := split_ext (Nat.mul_one _) (Nat.mul_one _)
  mul_zero _ := split_ext (Nat.mul_zero _) (Nat.mul_zero _)
  distrib _ _ _ := split_ext (Nat.mul_add ..) (Nat.mul_add ..)

def splitLe (a b : SplitSemiring) := a.lo ≤ b.lo ∧ a.hi ≤ b.hi
local notation "ι" => natCast (S := SplitSemiring)

theorem split_cast (n : Nat) : (ι n).lo = n ∧ (ι n).hi = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem split_strassen_preorder : StrassenPreorder splitLe where
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans h g := ⟨Nat.le_trans h.1 g.1,Nat.le_trans h.2 g.2⟩
  add h z := ⟨Nat.add_le_add_right h.1 z.lo,Nat.add_le_add_right h.2 z.hi⟩
  mul h z := ⟨Nat.mul_le_mul_right z.lo h.1,Nat.mul_le_mul_right z.hi h.2⟩
  nat := by
    intro m n
    unfold splitLe
    rw [(split_cast m).1,(split_cast m).2,(split_cast n).1,(split_cast n).2]
    simp
  bot _ := ⟨Nat.zero_le _,Nat.zero_le _⟩
  arch a ha := by
    have p : 0 < a.lo := Nat.pos_of_ne_zero fun e => ha (split_ext e (a.live e))
    have q := Nat.lt_of_lt_of_le p a.ordered
    refine ⟨a.hi,?_,?_⟩
    · change 1 ≤ (ι a.hi).lo*a.lo ∧ 1 ≤ (ι a.hi).hi*a.hi
      rw [(split_cast _).1,(split_cast _).2]
      exact ⟨Nat.mul_pos q p,Nat.mul_pos q q⟩
    · unfold splitLe
      rw [(split_cast _).1,(split_cast _).2]
      exact ⟨a.ordered,Nat.le_refl _⟩

def x : SplitSemiring := ⟨1,2,by decide,by decide⟩
theorem split_polynomial : x*x + ι 2 = ι 3*x := rfl

def coord (b : Bool) (a : SplitSemiring) := if b then a.hi else a.lo
private def cmp (b : Bool) (a c : SplitSemiring) := coord b a ≤ coord b c
private theorem inc (b : Bool) : Incl splitLe (cmp b) := by
  intro a c h
  cases b
  · exact h.1
  · exact h.2

private theorem coord_cast (b : Bool) (n : Nat) : coord b (ι n) = n := by
  cases b
  · exact (split_cast n).1
  · exact (split_cast n).2

private theorem cmp_order (b : Bool) : StrassenPreorder (cmp b) where
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  add h a := by cases b <;> exact Nat.add_le_add_right h _
  mul h a := by cases b <;> exact Nat.mul_le_mul_right _ h
  nat := by intros; unfold cmp; rw [coord_cast,coord_cast]
  bot a := inc b (split_strassen_preorder.bot a)
  arch a h := by
    obtain ⟨n,l,u⟩ := split_strassen_preorder.arch a h
    exact ⟨n,inc b l,inc b u⟩

def projection (b : Bool) : SpectralPoint splitLe :=
  ofTotal (cmp_order b) (fun _ _ => Nat.le_total ..) (inc b)

theorem projection_val (b : Bool) (a : SplitSemiring) :
    (projection b).val a = integerCut (coord b a) := by
  rw [← (projection b).nat]
  have l := (cmp_order b).refl a
  have m := coord_cast b (coord b a)
  apply funext
  intro r
  apply propext
  exact ⟨fun h => cut_mono (cmp_order b) (show cmp b (ι (coord b a)) a by unfold cmp; rw [m]; exact l) h,
    fun h => cut_mono (cmp_order b) (show cmp b a (ι (coord b a)) by unfold cmp; rw [m]; exact l) h⟩

theorem split_two_points : ∃ φ₁ φ₂ : SpectralPoint splitLe,
    φ₁.val x = integerCut 1 ∧ φ₂.val x = integerCut 2 :=
  ⟨projection false,projection true,projection_val false x,projection_val true x⟩

/-- A rational cut strictly between the roots would be closed under a
fixed positive decrement, contradicting its lower bound. -/
theorem split_disconnected (φ : SpectralPoint splitLe) :
    φ.val x = integerCut 1 ∨ φ.val x = integerCut 2 := by
  obtain ⟨lo,hi⟩ := φ.sandwich (x := x) (a := 1) (b := 2)
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
  by_cases lower : ∀ r : Rat, 1 < r → φ.val x r
  · exact Or.inl (funext fun r => propext ⟨fun h => lo h,lower r⟩)
  right
  have gap : ∃ r : Rat, 1 < r ∧ ¬ φ.val x r := by
    apply Classical.byContradiction
    exact fun no => lower fun r hr => Classical.byContradiction fun e => no ⟨r,hr,e⟩
  obtain ⟨r,hr,out⟩ := gap
  have lb (v : Rat) (h : φ.val x v) : r ≤ v := by
    have t : ¬ v < r := by
      exact fun lt => out (((φ.rounded x).2.2 r).mpr ⟨v,h,lt⟩)
    grind
  funext q
  apply propext
  refine ⟨fun hq => ?_,fun h => hi h⟩
  change (2:Rat) < q
  obtain ⟨u,hu,uq⟩ := ((φ.rounded x).2.2 q).mp hq
  apply Classical.byContradiction
  intro no
  let d := (r-1)*(2-u)/6
  have pos : 0 < d := by
    have := Rat.mul_pos (show 0 < r-1 by grind) (show 0 < 2-u by grind)
    unfold d
    grind
  have step (v : Rat) (hv : φ.val x v) (vu : v ≤ u) : φ.val x (v-d) := by
    have rv := lb v hv
    have gap1 := Rat.mul_le_mul_of_nonneg_right (show r-1 ≤ v-1 by grind)
      (show 0 ≤ 2-u by grind)
    have gap2 := Rat.mul_le_mul_of_nonneg_left (show 2-u ≤ 2-v by grind)
      (show 0 ≤ v-1 by grind)
    have eq : 6*d = (r-1)*(2-u) := by unfold d; grind
    have h : φ.val (ι 3*x) (3*(v-d)) := by
      rw [← split_polynomial,φ.add,φ.mul,φ.nat]
      exact ⟨v*v+d,2+d,⟨v,v,hv,hv,by grind⟩,show (2:Rat) < 2+d by grind,by grind⟩
    rw [φ.mul,φ.nat] at h
    obtain ⟨c,w,hc,hw,t⟩ := h
    have := Rat.mul_lt_mul_of_pos_right (show (3:Rat) < c from hc) ((φ.rounded x).2.1 w hw)
    exact ((φ.rounded x).2.2 _).mpr ⟨w,hw,by grind⟩
  have descend (n : Nat) : φ.val x (u-n*d) := by
    induction n with
    | zero => rw [show u-↑(0:Nat)*d = u by grind]; exact hu
    | succ n ih =>
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (show 0 ≤ d by grind)
      rw [Rat.natCast_add,show u-((n:Rat)+↑(1:Nat))*d = u-n*d-d by grind]
      exact step _ ih (by grind)
  obtain ⟨n,hn⟩ := ratArch (u/d)
  have e := Rat.mul_le_mul_of_nonneg_right hn (show 0 ≤ d by grind)
  rw [Rat.div_mul_cancel (by grind)] at e
  have := lb _ (descend n)
  grind

theorem split_range (a : UpperSet) :
    (∃ φ : SpectralPoint splitLe, φ.val x = a) ↔ a = integerCut 1 ∨ a = integerCut 2 := by
  obtain ⟨l,u,hl,hu⟩ := split_two_points
  constructor
  · rintro ⟨φ,rfl⟩
    exact split_disconnected φ
  · rintro (rfl|rfl)
    · exact ⟨l,hl⟩
    · exact ⟨u,hu⟩

theorem split_distinct : integerCut 1 ≠ integerCut 2 := by
  intro e
  have h : integerCut 1 2 := by change (1:Rat) < 2; decide
  rw [e] at h
  exact Rat.lt_irrefl h


private theorem shift_iff {A : UpperSet} (h : Rounded A) (n : Nat) (q : Rat) :
    sumCut A (integerCut n) (q+n) ↔ A q := by
  constructor
  · rintro ⟨r,s,hr,hs,t⟩
    change (n:Rat) < s at hs
    exact (h.2.2 q).mpr ⟨r,hr,by grind⟩
  · intro hq
    obtain ⟨r,hr,t⟩ := (h.2.2 q).mp hq
    exact ⟨r,n+(q-r)/2,hr,show (n:Rat) < n+(q-r)/2 by grind,by grind⟩

theorem split_determined {φ ψ : SpectralPoint splitLe} (h : φ.val x = ψ.val x) :
    φ = ψ := by
  have values : φ.val = ψ.val := by
    funext a q
    have e : a + ι a.hi = ι (2*a.lo) + ι (a.hi-a.lo)*x := by
      have := a.ordered
      apply split_ext
      · change a.lo + (ι a.hi).lo = (ι (2*a.lo)).lo + (ι (a.hi-a.lo)).lo*1
        rw [(split_cast _).1,(split_cast _).1,(split_cast _).1]
        omega
      · change a.hi + (ι a.hi).hi = (ι (2*a.lo)).hi + (ι (a.hi-a.lo)).hi*2
        rw [(split_cast _).2,(split_cast _).2,(split_cast _).2]
        omega
    have eq : φ.val (a + ι a.hi) = ψ.val (a + ι a.hi) := by
      rw [e,φ.add,ψ.add,φ.mul,ψ.mul,φ.nat,ψ.nat,φ.nat,ψ.nat,h]
    rw [φ.add,ψ.add,φ.nat,ψ.nat] at eq
    exact propext (by rw [← shift_iff (φ.rounded a) a.hi,eq,shift_iff (ψ.rounded a)])
  cases φ
  cases ψ
  congr

theorem split_classification (φ : SpectralPoint splitLe) :
    φ = projection false ∨ φ = projection true := by
  rcases split_disconnected φ with e|e
  · exact .inl (split_determined (e.trans (projection_val false x).symm))
  · exact .inr (split_determined (e.trans (projection_val true x).symm))

/-- Both normalized costs in this cover are exactly 2^(-n), written
without division. Use the low projection on s and the high one on t. -/
theorem split_cover (n : Nat) :
    ∃ s t : SplitSemiring, splitLe (power (ι 2*x) n) (s+t) ∧
      2^n*s.lo = (power (ι 2*x) n).lo ∧ 2^n*t.hi = (power (ι 2*x) n).hi := by
  have p : (power (ι 2*x) n).lo = 2^n ∧ (power (ι 2*x) n).hi = 2^n*2^n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      change (power (ι 2*x) n).lo*2 = _ ∧ (power (ι 2*x) n).hi*4 = _
      rw [ih.1,ih.2,Nat.pow_succ]
      grind
  have u : 0 < 2^n*2^n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨⟨1,2^n*2^n,u,by simp⟩,ι (2^n),?_,?_,?_⟩
  · change (power (ι 2*x) n).lo ≤ 1+(ι (2^n)).lo ∧
      (power (ι 2*x) n).hi ≤ 2^n*2^n+(ι (2^n)).hi
    rw [p.1,p.2,(split_cast _).1]
    omega
  · exact (Nat.mul_one _).trans p.1.symm
  · rw [(split_cast _).2,p.2]

end ATG.Spectral.EdgeSpectrumRigidity
