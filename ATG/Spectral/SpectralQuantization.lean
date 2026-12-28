import ATG.Spectral.SupportFunctional
import ATG.Core.SliceRankSeparation

/-! Uniform fixed-coordinate support values. All logarithms are natural. -/
namespace ATG.Spectral.SpectralQuantization
open ATG.Core.RealBridge ATG.Spectral.SupportFunctional Lean.Grind
noncomputable section
variable {A : Type} [DecidableEq A]

def price (q : Fin 3 → A → CReal) (x : Tuple 3 A) :=
  q 0 (x 0) * q 1 (x 1) * q 2 (x 2)

def height (c : CReal) := -rlog c / 3

private theorem threeHeight (c : CReal) : height c * 3 = -rlog c :=
  div_cancel (by grind) _

private theorem third : ofRat (1/3) * 3 = 1 := by
  change ofRat (1/3) * ofRat 3 = ofRat 1
  rw [← ofRat_mul]
  exact congrArg ofRat (by decide +kernel)

theorem height_cube {c : CReal} (hc : 0 < c) : rexp (height c)^3 * c = 1 := by
  have e : height c + height c + height c = -rlog c := by
    have := threeHeight c
    grind
  have h := congrArg rexp e
  rw [rexp_add,rexp_add] at h
  have g := rexp_neg (rlog c)
  rw [rexp_rlog hc] at g
  grind

omit [DecidableEq A] in
private theorem avg_log (q : Fin 3 → A → CReal) (x : Tuple 3 A)
    (h : ∀ j, 0 < q j (x j)) :
    avg uniform3 (fun j => rlog (q j (x j))) = -height (price q x) := by
  apply mul_cancel (show (0:CReal) < 3 by grind)
  rw [neg_mul,threeHeight,price,rlog_mul (mul_pos (h 0) (h 1)) (h 2),
    rlog_mul (h 0) (h 1),avg,total3]
  unfold uniform3
  have g (j) := congrArg (· * rlog (q j (x j))) third
  have := g 0
  have := g 1
  have := g 2
  grind

private theorem cross {S : Supp 3 A} {P : Law 3 A} (h : On S P)
    (j : Fin 3) (l : List A) (nd : l.Nodup) (cov : ∀ x ∈ S, x j ∈ l)
    (q : A → CReal) (pos : ∀ i ∈ l, 0 < q i) (norm : ATG.Spectral.SupportFunctional.total l q = 1) :
    entropy P (leg j) ≤ -E P (fun x => rlog (q (x j))) := by
  have mem (a) (ha : a ∈ P) : leg j a.1 ∈ l := cov _ (h.mem a ha)
  have d := kl_with_zeros l (prob P (leg j)) q (fun b _ => prob_nonneg h.pos _ b)
    pos ((prob_sum P _ nd mem).trans h.norm) norm
  rw [regroup P _ nd mem (fun b => rlog (prob P (leg j) b) - rlog (q b))] at d
  have e (x y : CReal) : x-y = x + (-1)*y := by grind
  simp only [e,E_add,E_mul,leg] at d
  rw [entropy_eq]
  unfold leg at *
  grind

/-- Independent dual distributions on arbitrary finite alphabets covering S. -/
theorem kl_dual_certificate {S : Supp 3 A} (l : Fin 3 → List A)
    (nd : ∀ j, (l j).Nodup) (cov : ∀ x ∈ S, ∀ j, x j ∈ l j)
    (q : Fin 3 → A → CReal) (pos : ∀ j, ∀ i ∈ l j, 0 < q j i)
    (norm : ∀ j, ATG.Spectral.SupportFunctional.total (l j) (q j) = 1) {c : CReal} (hc : 0 < c)
    (dom : ∀ x ∈ S, c ≤ price q x) :
    ∀ P, On S P → margEntropy uniform3 P ≤ -rlog c / 3 := by
  intro P hp
  apply le_trans (avg_mono uniform3_simplex
    (fun j => cross hp j (l j) (nd j) (fun x h => cov x h j) (q j) (pos j) (norm j)))
  let f := fun x : Tuple 3 A => avg uniform3 fun j => rlog (q j (x j))
  have b : E P (fun _ => -height c) ≤ E P f := by
    apply total_mono
    intro a ha
    have m := hp.mem a ha
    have h := rlog_mono hc (dom _ m)
    have u : -height c ≤ f a.1 := by
      unfold f
      rw [avg_log q _ (fun j => pos j _ (cov _ m j))]
      have := threeHeight c
      have := threeHeight (price q a.1)
      grind
    have p := hp.pos a ha
    exact OrderedRing.mul_le_mul_of_nonneg_left u (by grind)
  rw [E_const,hp.norm,one_mul] at b
  have e : avg uniform3 (fun j => -E P (fun x => rlog (q j (x j)))) = -E P f := by
    unfold f avg
    rw [E_total]
    simp only [E_mul]
    have t (x : CReal) : -x = (-1)*x := by grind
    rw [t (ATG.Spectral.SupportFunctional.total _ _),← total_mul]
    apply total_congr
    intros
    grind
  rw [e]
  change _ ≤ height c
  grind

def rates (P : Law 3 A) (j : Fin 3) := prob P (leg j)

theorem flat_prices {S : Supp 3 A} {P : Law 3 A} {c : CReal}
    (hp : On S P) (cover : ∀ x ∈ S, ∃ a ∈ P, a.1 = x)
    (eq : ∀ x ∈ S, price (rates P) x = c) : IsLogZeta uniform3 S (height c) := by
  apply certify uniform3_simplex hp cover
  intro x hx
  rw [← eq x hx]
  apply avg_log
  obtain ⟨a,ha,rfl⟩ := cover x hx
  exact fun j => prob_pos hp.pos (leg j) ha


private theorem cube_mono {a b : CReal} (ha : 0 ≤ a) (hab : a ≤ b) : a^3 ≤ b^3 := by
  have hb := le_trans ha hab
  have := prod_le (prod_le hab hab ha hb) hab (mul_nonneg ha ha) hb
  grind

def radical := root 17
def small := (5 - radical) / 4
def large := (radical - 3) / 4
def splitCost := small * (large + small + small) * (large + small + small)

private theorem sq : radical * radical = 17 := root_sq (by grind)

private theorem splitFacts :
    0 < small ∧ 0 < large ∧ small + small + large + large = 1 ∧
    large * (large + large) * (large + small + small) = splitCost ∧
    8 * splitCost = 71 - 17 * radical ∧ 0 < splitCost ∧
    8 * splitCost < 1 ∧ 1 < 9 * splitCost := by
  have hr : 0 < radical := rexp_pos _
  have r := sq
  have lo : 70 < 17 * radical := by
    intro h
    have := prod_le h h (show 0 ≤ 17 * radical by grind) (by grind)
    grind
  have hi : 153 * radical < 631 := by
    intro h
    have := prod_le h h (by grind) (show 0 ≤ 153 * radical by grind)
    grind
  have sa : small * 4 = 5 - radical := div_cancel (by grind) _
  have sb : large * 4 = radical - 3 := div_cancel (by grind) _
  have f : (large + small + small) * 4 = 7 - radical := by grind
  have l : (large + large) * 4 = 2 * (radical - 3) := by grind
  have eq : splitCost * 64 = (5-radical)*(7-radical)*(7-radical) := by
    rw [← sa,← f]
    unfold splitCost
    grind
  have r3 := congrArg (· * radical) r
  have e : 8 * splitCost = 71 - 17 * radical := by
    grind
  refine ⟨by grind,by grind,by grind,?_,e,by grind,by grind,by grind⟩
  apply mul_cancel (show (0:CReal) < 64 by grind)
  rw [eq]
  have aux : large * (large+large) * (large+small+small) * 64 =
      (radical-3)*(2*(radical-3))*(7-radical) := by
    rw [← l,← f,← sb]
    grind
  rw [aux]
  grind

def splitLog := height splitCost
def wireLog := height (ofRat (1/4))

theorem split_cube : rexp splitLog ^ 3 * (71 - 17 * radical) = 8 := by
  obtain ⟨_,_,_,_,e,p,_⟩ := splitFacts
  have h : rexp splitLog ^ 3 * splitCost = 1 := height_cube p
  rw [← e]
  grind

theorem wire_cube : rexp wireLog ^ 3 = 4 := by
  have h : rexp wireLog ^ 3 * ofRat (1/4) = 1 :=
    height_cube (ofRat_lt_iff.mpr (by decide +kernel))
  have g : ofRat (1/4) * 4 = 1 := by
    change _ * ofRat 4 = ofRat 1
    rw [← ofRat_mul]
    exact congrArg ofRat (by decide +kernel)
  have := congrArg (· * 4) h
  rw [ATG.Core.RealBridge.mul_assoc,g] at this
  grind

def wire : Supp 3 := [triple 0 0 0,triple 1 1 0]

theorem wire_exact : IsLogZeta uniform3 wire wireLog := by
  let t : Table := [(triple 0 0 0,1/2),(triple 1 1 0,1/2)]
  apply table_cert (t := t) uniform3_simplex (by decide +kernel)
  intro x hx
  have b : (support t).all (fun y => decide (freq t 0 (y 0) = 1/2 ∧
      freq t 1 (y 1) = 1/2 ∧ freq t 2 (y 2) = 1)) = true := by decide +kernel
  obtain ⟨a,d,e⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp b x hx)
  have h (j : Fin 3) : 0 < ofRat (freq t j (x j)) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp only [a,d,e] <;> apply ofRat_lt_iff.mpr <;> decide +kernel
  rw [avg_log (fun j i => ofRat (freq t j i)) x h,price,a,d,e,← ofRat_mul,← ofRat_mul]
  rw [show (1/2:Rat)*(1/2)*1 = 1/4 by decide +kernel]
  rfl

omit [DecidableEq A] in
/-- Reordering the three factors in a price. -/
private theorem reorder (q : Fin 3 → A → CReal) (x : Tuple 3 A)
    (i j k : Fin 3) (h : (i,j,k) ∈ [(0,1,2),(1,0,2),(2,0,1)]) :
    price q x = q i (x i) * q j (x j) * q k (x k) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  unfold price
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind


private theorem four (a b c d : Tuple 3) (u v t : CReal)
    (pu : 0 < u) (pv : 0 < v) (norm : u+u+v+v = 1)
    (eq : ∀ x ∈ [a,b,c,d], price (rates [(a,u),(b,u),(c,v),(d,v)]) x = t) :
    IsLogZeta uniform3 [a,b,c,d] (height t) := by
  refine flat_prices ?_ ?_ eq
  · constructor
    · simp
    · simp [Pos,pu,pv]
    · simp only [mass,E,SupportFunctional.total_cons,SupportFunctional.total_nil]
      grind
  · simp

set_option maxHeartbeats 1200000 in
theorem fork_exact (a b c d : Tuple 3) (i j k : Fin 3)
    (perm : (i,j,k) ∈ [(0,1,2),(1,0,2),(2,0,1)])
    (fi : a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i ∧ d i = c i)
    (fj : a j ≠ c j ∧ b j = a j ∧ d j = a j)
    (fk : a k ≠ d k ∧ b k = a k ∧ c k = a k) :
    IsLogZeta uniform3 [a,b,c,d] splitLog := by
  obtain ⟨pu,pv,norm,e,_⟩ := splitFacts
  apply four a b c d small large _ pu pv norm
  intro x hx
  rw [reorder _ x i j k perm]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
    simp only [rates,prob,E,SupportFunctional.total_cons,SupportFunctional.total_nil,leg,fi.2.2.2,fj.2.1,fj.2.2,fk.2.1,fk.2.2,
      fi.1,fi.2.1,fi.2.2.1,fj.1,fk.1,Ne.symm fi.1,Ne.symm fi.2.1,Ne.symm fi.2.2.1,
      Ne.symm fj.1,Ne.symm fk.1,ite_true,ite_false] <;>
    unfold splitCost at * <;> grind

def splitW : Supp 3 := [triple 1 0 0,triple 2 0 0,triple 0 1 0,triple 0 0 1]

theorem split_exact : IsLogZeta uniform3 splitW splitLog :=
  fork_exact _ _ _ _ 0 1 2 (by decide) (by decide) (by decide) (by decide)

theorem exact_level_evaluations :
    (IsLogZeta uniform3 wire wireLog ∧ rexp wireLog ^ 3 = 4) ∧
    (IsLogZeta uniform3 suppW logZeta_W ∧ rexp logZeta_W ^ 3 = ofRat (27/4)) ∧
    (IsLogZeta uniform3 (diag 3 2) (rlog 2) ∧ rexp (rlog 2) ^ 3 = 8) ∧
    (IsLogZeta uniform3 splitW splitLog ∧ radical * radical = 17 ∧
      rexp splitLog ^ 3 * (71 - 17 * radical) = 8) := by
  refine ⟨⟨wire_exact,wire_cube⟩,⟨zeta_W_exact,zeta_W_cube⟩,
    ⟨logZeta_diag uniform3_simplex (m := 2) (by decide),?_⟩,split_exact,sq,split_cube⟩
  rw [rexp_rlog (by grind)]
  grind

private theorem noNat {v : CReal} (n : Nat) (l : ofRat n < v) (r : v < ofRat (n+1 : Nat)) :
    ∀ m : Nat, v ≠ ofRat m := by
  intro m eq
  rw [eq] at l r
  have := Rat.natCast_lt_natCast.mp (ofRat_lt_iff.mp l)
  have := Rat.natCast_lt_natCast.mp (ofRat_lt_iff.mp r)
  omega

theorem strict_spectral_ladder :
    1 < rexp wireLog ∧ rexp wireLog < rexp logZeta_W ∧ rexp logZeta_W < 2 ∧
    2 < rexp splitLog ∧ rexp splitLog < 3 ∧
    ∀ m : Nat, rexp wireLog ≠ ofRat m ∧ rexp logZeta_W ≠ ofRat m ∧
      rexp splitLog ≠ ofRat m := by
  have a : 1 < rexp wireLog := by
    intro e
    have := cube_mono (show 0 ≤ rexp wireLog by have := rexp_pos wireLog; grind) e
    have := wire_cube
    grind
  have b : rexp wireLog < rexp logZeta_W := by
    intro e
    have h := cube_mono (show 0 ≤ rexp logZeta_W by have := rexp_pos logZeta_W; grind) e
    rw [wire_cube,zeta_W_cube] at h
    exact (show ofRat 4 < ofRat (27/4) from ofRat_lt_iff.mpr (by decide +kernel)) h
  have c : rexp logZeta_W < 2 := zeta_W_strict_between.2
  obtain ⟨_,_,_,_,_,p,l,r⟩ := splitFacts
  have eq : rexp splitLog ^ 3 * splitCost = 1 := height_cube p
  have d : 2 < rexp splitLog := by
    intro e
    have h := cube_mono (show 0 ≤ rexp splitLog by have := rexp_pos splitLog; grind) e
    have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ splitCost by grind)
    grind
  have f : rexp splitLog < 3 := by
    intro e
    have h := cube_mono (show (0:CReal) ≤ 3 by grind) e
    have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ splitCost by grind)
    grind
  exact ⟨a,b,c,d,f,fun m => ⟨noNat 1 a (show rexp wireLog < 2 by grind) m,
    zeta_W_not_cut_rank m,noNat 2 d f m⟩⟩


/-- All legs use at least two letters. -/
def Concise (S : Supp 3) := ∀ j, ∃ x ∈ S, ∃ y ∈ S, x j ≠ y j

def Meets (S : Supp 3) := ∀ x ∈ S, ∀ y ∈ S, x 0 = y 0 ∨ x 1 = y 1 ∨ x 2 = y 2

structure Fan (a b c : Tuple 3) : Prop where
  x : a 0 ≠ b 0
  y : b 1 ≠ a 1
  z : c 2 ≠ a 2
  u : c 0 = b 0
  v : c 1 = a 1
  w : b 2 = a 2

variable {S : Supp 3} {a b c d : Tuple 3}

private theorem other (h : Concise S) (x : Tuple 3) (j : Fin 3) :
    ∃ y ∈ S, x j ≠ y j := by
  obtain ⟨a,ha,b,hb,ne⟩ := h j
  by_cases e : x j = a j
  · exact ⟨b,hb,by grind⟩
  · exact ⟨a,ha,e⟩

theorem fan_of_meets (h : Concise S) (m : Meets S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Fan a b c := by
  have pair : ∃ a ∈ S, ∃ b ∈ S, a 0 ≠ b 0 ∧ a 1 ≠ b 1 := by
    obtain ⟨a,ha,b,hb,ne⟩ := h 0
    by_cases y : a 1 = b 1
    · obtain ⟨c,hc,g⟩ := other h a 1
      by_cases x : a 0 = c 0
      · exact ⟨b,hb,c,hc,by grind⟩
      · exact ⟨a,ha,c,hc,x,g⟩
    · exact ⟨a,ha,b,hb,ne,y⟩
  obtain ⟨a,ha,b,hb,x,y⟩ := pair
  obtain ⟨c,hc,z⟩ := other h a 2
  have ab := m a ha b hb
  have ac := m a ha c hc
  have bc := m b hb c hc
  by_cases e : c 0 = b 0
  · exact ⟨a,ha,b,hb,c,hc,by constructor <;> grind⟩
  · exact ⟨b,hb,a,ha,c,hc,by constructor <;> grind⟩

private theorem lower {T : Supp 3} {v : CReal}
    (sub : T ⊆ S) (h : IsLogZeta uniform3 T v) : rexp v ≤ zeta uniform3 S := by
  have g : IsZeta uniform3 T (rexp v) := ⟨_,h,rfl⟩
  rw [← g.value uniform3_simplex]
  exact zeta_mono uniform3_simplex sub

private theorem pair_raw (x : a 0 ≠ b 0) (y : a 1 ≠ b 1) (z : a 2 ≠ b 2) :
    IsLogZeta uniform3 [a,b] (height (half*half*half)) := by
  have p : 0 < half := ofRat_lt_iff.mpr (by decide +kernel)
  refine flat_prices (P := [(a,half),(b,half)]) ?_ (by simp) ?_
  · constructor
    · simp
    · simp [Pos,p]
    · simp only [mass,E,SupportFunctional.total_cons,SupportFunctional.total_nil]
      have := half_twice
      grind
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;>
      simp only [price,rates,prob,E,SupportFunctional.total_cons,SupportFunctional.total_nil,leg] <;>
      grind

theorem pair_exact (x : a 0 ≠ b 0) (y : a 1 ≠ b 1) (z : a 2 ≠ b 2) :
    IsLogZeta uniform3 [a,b] (rlog 2) := by
  have g : IsLogZeta uniform3 (diag 3 2) (height (half*half*half)) :=
    pair_raw (a := fun _ => 0) (b := fun _ => 1) (by decide) (by decide) (by decide)
  change IsLogZeta uniform3 [a,b] (rlog (ofRat (2 : Nat)))
  rw [← g.unique (logZeta_diag uniform3_simplex (by decide))]
  exact pair_raw x y z

private def t := ofRat (1/3)
private def wc := t * (t+t) * (t+t)

private theorem tp : 0 < t := ofRat_lt_iff.mpr (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem fan_raw (f : Fan a b c) :
    IsLogZeta uniform3 [a,b,c] (height wc) := by
  refine flat_prices (P := [(a,t),(b,t),(c,t)]) ?_ (by simp) ?_
  · constructor
    · simp
    · simp [Pos,tp]
    · simp only [mass,E,SupportFunctional.total_cons,SupportFunctional.total_nil]
      have : t * 3 = 1 := third
      grind
  · intro u hu
    obtain ⟨x,y,z,l,m,n⟩ := f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;>
      simp only [wc,price,rates,prob,E,SupportFunctional.total_cons,SupportFunctional.total_nil,
        leg,l,m,n] <;> grind

private theorem wc_eq : height wc = logZeta_W :=
  (fan_raw (a := triple 1 0 0) (b := triple 0 1 0) (c := triple 0 0 1)
    (by constructor <;> decide)).unique zeta_W_exact

theorem fan_exact (f : Fan a b c) : IsLogZeta uniform3 [a,b,c] logZeta_W :=
  wc_eq ▸ fan_raw f

private theorem pair_or_meets (h : ¬ Meets S) : 2 ≤ zeta uniform3 S := by
  unfold Meets at h
  simp only [not_forall,_root_.not_or] at h
  obtain ⟨a,ha,b,hb,x,y,z⟩ := h
  have l := lower (S := S) (by simp [ha,hb] : [a,b] ⊆ S) (pair_exact x y z)
  rwa [rexp_rlog (by grind)] at l

theorem concise_three_lower_bound (h : Concise S) :
    rexp logZeta_W ≤ zeta uniform3 S := by
  by_cases m : Meets S
  · obtain ⟨a,ha,b,hb,c,hc,f⟩ := fan_of_meets h m
    exact lower (by simp [ha,hb,hc]) (fan_exact f)
  · have g := pair_or_meets m
    have := strict_spectral_ladder.2.2.1
    grind


set_option maxHeartbeats 900000 in
private theorem parity (f : Fan a b c) (e : d 0 = a 0 ∧ d 1 = b 1 ∧ d 2 = c 2) :
    IsLogZeta uniform3 [a,b,c,d] (rlog 2) := by
  have g : IsLogZeta uniform3 (diag 3 2) (height (half*half*half)) :=
    pair_raw (a := fun _ => 0) (b := fun _ => 1) (by decide) (by decide) (by decide)
  have eq : height (half*half*half) = rlog 2 :=
    g.unique (logZeta_diag uniform3_simplex (by decide))
  rw [← eq]
  let v := ofRat (1/4)
  have h : v + v = half := by
    unfold v half
    rw [← ofRat_add]
    exact congrArg ofRat (by decide +kernel)
  have p : 0 < v := ofRat_lt_iff.mpr (by decide +kernel)
  have := half_twice
  apply four a b c d v v _ p p (by grind)
  intro u hu
  obtain ⟨x,y,z,l,m,n⟩ := f
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rw [← h]
  rcases hu with rfl|rfl|rfl|rfl <;>
    simp only [price,rates,prob,E,SupportFunctional.total_cons,SupportFunctional.total_nil,leg,
      e.1,e.2.1,e.2.2,l,m,n] <;> grind

private def Inside (a b c d : Tuple 3) :=
  d = a ∨ d = b ∨ d = c ∨ (d 0 = b 0 ∧ d 1 = a 1 ∧ d 2 = a 2)

private theorem tuple_ext (x y : Tuple 3) (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) :
    x = y := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  grind

private theorem inside_of_low (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (f : Fan a b c)
    (m : Meets S) (low : zeta uniform3 S < 2) (hd : d ∈ S) : Inside a b c d := by
  have ma := m d hd a ha
  have mb := m d hd b hb
  have mc := m d hd c hc
  have x := f.x
  have y := f.y
  have z := f.z
  have u := f.u
  have v := f.v
  have w := f.w
  have big := strict_spectral_ladder.2.2.2.1
  by_cases e : d 0 = a 0 ∧ d 1 = b 1 ∧ d 2 = c 2
  · have p := lower (S := S) (by simp [ha,hb,hc,hd]) (parity f e)
    rw [rexp_rlog (by grind)] at p
    exact False.elim (low p)
  unfold Inside
  by_cases l : d 0 = b 0
  · by_cases r : d 1 = a 1
    · by_cases s : d 2 = a 2
      · exact .inr (.inr (.inr ⟨l,r,s⟩))
      by_cases t : d 2 = c 2
      · exact .inr (.inr (.inl (tuple_ext _ _ (by grind) (by grind) t)))
      have g := fork_exact c d a b 2 0 1 (by decide) (by grind) (by grind) (by grind)
      have := lower (S := S) (by simp [ha,hb,hc,hd]) g
      grind
    by_cases t : d 1 = b 1
    · exact .inr (.inl (tuple_ext _ _ l t (by grind)))
    have g := fork_exact b d a c 1 0 2 (by decide) (by grind) (by grind) (by grind)
    have := lower (S := S) (by simp [ha,hb,hc,hd]) g
    grind
  by_cases t : d 0 = a 0
  · exact .inl (tuple_ext _ _ t (by grind) (by grind))
  have g := fork_exact a d b c 0 1 2 (by decide) (by grind) (by grind) (by grind)
  have := lower (S := S) (by simp [ha,hb,hc,hd]) g
  grind

private theorem upper_of_fan (f : Fan a b c) (cov : ∀ d ∈ S, Inside a b c d) (ne : S ≠ []) :
    zeta uniform3 S ≤ rexp logZeta_W := by
  let tip := triple (a 0) (b 1) (c 2)
  let center := triple (b 0) (a 1) (a 2)
  let L := fun j => [tip j,center j]
  let q := fun j i => if i = tip j then t else t+t
  obtain ⟨x,y,z,u,v,w⟩ := f
  have sep (j) : tip j ≠ center j := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact x
    · exact y
    · exact z
  have nd (j) : (L j).Nodup := by simp [L,sep]
  have mem (d) (hd : d ∈ S) (j) : d j ∈ L j := by
    have h := cov d hd
    unfold Inside at h
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    simp only [L,List.mem_cons,List.not_mem_nil,or_false]
    rcases this with rfl|rfl|rfl
    · change d 0 = a 0 ∨ d 0 = b 0
      grind
    · change d 1 = b 1 ∨ d 1 = a 1
      grind
    · change d 2 = c 2 ∨ d 2 = a 2
      grind
  have pos (j i) (_ : i ∈ L j) : 0 < q j i := by
    unfold q
    have := tp
    grind
  have norm (j) : SupportFunctional.total (L j) (q j) = 1 := by
    simp only [L,q,SupportFunctional.total_cons,SupportFunctional.total_nil,Ne.symm (sep j),
      ite_true,ite_false]
    have : t * 3 = 1 := third
    grind
  have p : 0 < t + t := by have := tp; grind
  have dom (d) (hd : d ∈ S) : wc ≤ price q d := by
    have h := cov d hd
    unfold Inside at h
    change _ ≤ (if d 0 = a 0 then t else t+t) * (if d 1 = b 1 then t else t+t) *
        (if d 2 = c 2 then t else t+t)
    unfold wc
    have hh : t*(t+t)*(t+t) ≤ (t+t)*(t+t)*(t+t) := by
      have g := mul_pos (mul_pos tp p) p
      have e : (t+t)*(t+t)*(t+t) = t*(t+t)*(t+t) + t*(t+t)*(t+t) := by grind
      rw [e]
      grind
    rcases h with rfl|rfl|rfl|⟨e₀,e₁,e₂⟩
    · simp only [Ne.symm y,Ne.symm z,ite_true,ite_false]
      exact le_refl _
    · simp only [w,Ne.symm x,Ne.symm z,ite_true,ite_false]
      rw [ATG.Core.RealBridge.mul_comm t (t+t)]
      exact le_refl _
    · simp only [u,v,Ne.symm x,Ne.symm y,ite_true,ite_false]
      rw [show t*(t+t)*(t+t) = (t+t)*(t+t)*t by grind]
      exact le_refl _
    · simp only [e₀,e₁,e₂,Ne.symm x,Ne.symm y,Ne.symm z,ite_false]
      exact hh
  rw [zeta_eq ne,← wc_eq]
  exact rexp_mono ((logZeta_spec uniform3_simplex ne).least _
    (kl_dual_certificate L nd mem q pos norm (mul_pos (mul_pos tp p) p) dom))

/-- No alphabet bound is needed. -/
theorem concise_gap (h : Concise S) :
    zeta uniform3 S = rexp logZeta_W ∨ 2 ≤ zeta uniform3 S := by
  by_cases l : 2 ≤ zeta uniform3 S
  · exact .inr l
  have m : Meets S := Classical.byContradiction fun g => l (pair_or_meets g)
  obtain ⟨a,ha,b,hb,c,hc,f⟩ := fan_of_meets h m
  have ne : S ≠ [] := by intro e; simp [e] at ha
  exact .inl (le_antisymm (upper_of_fan f (fun _ hd => inside_of_low ha hb hc f m l hd) ne)
    (concise_three_lower_bound h))


/-- Includes every subset of the binary cube, with missing letters allowed. -/
theorem box223_gap (box : ∀ x ∈ S, x 0 < 2 ∧ x 1 < 2 ∧ x 2 < 3) :
    zeta uniform3 S ≤ rexp logZeta_W ∨ 2 ≤ zeta uniform3 S := by
  by_cases h : Concise S
  · rcases concise_gap h with g|g
    · exact .inl (by rw [g]; exact le_refl _)
    · exact .inr g
  left
  by_cases ne : S = []
  · rw [ne]
    change 0 ≤ _
    have := rexp_pos logZeta_W
    grind
  unfold Concise at h
  simp only [not_forall,_root_.not_exists,_root_.not_and,Ne,not_not] at h
  obtain ⟨i,hi⟩ := h
  let a := S.head ne
  let L : Fin 3 → List Nat := fun j =>
    if j = i then [a j] else if j = 2 then [0,1,2] else [0,1]
  let q : Fin 3 → Nat → CReal := fun j _ =>
    if j = i then 1 else if j = 2 then t else half
  have nd (j) : (L j).Nodup := by
    unfold L
    split
    · simp
    · split <;> decide
  have cov (x) (hx : x ∈ S) (j) : x j ∈ L j := by
    have eq := hi x hx a (List.head_mem ne)
    have b := box _ hx
    unfold L
    split
    · grind
    · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      split <;> simp <;> grind
  have pos (j y) (_ : y ∈ L j) : 0 < q j y := by
    have ph : 0 < half := ofRat_lt_iff.mpr (by decide +kernel)
    have := tp
    unfold q
    grind
  have norm (j) : SupportFunctional.total (L j) (q j) = 1 := by
    have : t * 3 = 1 := third
    have := half_twice
    unfold L q
    split
    · simp only [SupportFunctional.total_cons,SupportFunctional.total_nil]
      grind
    · split <;> simp only [SupportFunctional.total_cons,SupportFunctional.total_nil] <;> grind
  have dom (x : Tuple 3) (_ : x ∈ S) : wc ≤ price q x := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have mul1 (a : CReal) : a * 1 = a := by grind
    rcases this with rfl|rfl|rfl <;>
      simp [mul1,price,q,wc,t,half,← ofRat_add,← ofRat_mul,ATG.Core.RealBridge.one_mul] <;>
      apply ofRat_le_iff.mpr <;> decide +kernel
  have p : 0 < t+t := by have := tp; grind
  rw [zeta_eq ne,← wc_eq]
  exact rexp_mono ((logZeta_spec uniform3_simplex ne).least _
    (kl_dual_certificate L nd cov q pos norm (mul_pos (mul_pos tp p) p) dom))

/-- Without conciseness even a single varying coordinate has a spectrum. -/
def line3 (n : Nat) : Supp 3 := (List.range n).map fun i => triple i 0 0

theorem line_exact (n : Nat) (hn : 1 ≤ n) :
    IsLogZeta uniform3 (line3 n) (height (recip (ofRat n))) ∧
    rexp (height (recip (ofRat n))) ^ 3 = ofRat n := by
  have p : 0 < ofRat n := nat_pos (by omega)
  have g := cancel p
  let u := recip (ofRat n)
  have pu : 0 < u := recip_pos p
  have norm : ofRat n * u = 1 := g
  constructor
  · refine flat_prices (uniform_on (line3 n) pu (by simpa [line3] using norm)) ?_ ?_
    · exact fun x hx => ⟨(x,u),List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    let P := uniform (line3 n) u
    have a : rates P 0 i = u := by
      unfold rates P
      rw [prob,E,uniform,SupportFunctional.total_map,line3,SupportFunctional.total_map]
      apply Eq.trans _ (total_point List.nodup_range hi (fun _ => u))
      apply total_congr
      intro j _
      change u * (if j = i then 1 else 0) = (if i = j then 1 else 0) * u
      grind
    have b (j : Fin 3) (hj : j ≠ 0) : rates P j 0 = 1 := by
      unfold rates P
      rw [prob,E,uniform,SupportFunctional.total_map,line3,SupportFunctional.total_map]
      simp only [leg,triple,hj,ite_false,ite_self,ite_true,SupportFunctional.total_const,
        List.length_range]
      grind
    change rates P 0 i * rates P 1 0 * rates P 2 0 = u
    rw [a,b 1 (by decide),b 2 (by decide)]
    grind
  · exact mul_cancel pu ((height_cube pu).trans norm.symm)

theorem seven_between :
    rexp logZeta_W < zeta uniform3 (line3 7) ∧ zeta uniform3 (line3 7) < 2 := by
  obtain ⟨g,e⟩ := line_exact 7 (by decide)
  have v : IsZeta uniform3 (line3 7) (rexp (height (recip (ofRat (7:Nat))))) := ⟨_,g,rfl⟩
  rw [v.value uniform3_simplex]
  constructor
  · intro h
    have u := cube_mono (show 0 ≤ rexp (height (recip (ofRat (7:Nat)))) by
      have := rexp_pos (height (recip (ofRat (7:Nat))))
      grind) h
    rw [e,zeta_W_cube] at u
    exact (show ofRat (27/4) < ofRat (7:Nat) from ofRat_lt_iff.mpr (by decide +kernel)) u
  · intro h
    have u := cube_mono (show (0:CReal) ≤ 2 by grind) h
    rw [e] at u
    change (2:CReal)^3 ≤ 7 at u
    grind

private def pairRate (x y : Tuple 3) (j : Fin 3) : CReal :=
  if x j = y j then 1 else half

private theorem pair_product (a b : Tuple 3) :
    IsLogZeta uniform3 [a,b] (height (pairRate a b 0 * pairRate a b 1 * pairRate a b 2)) := by
  have p : 0 < half := ofRat_lt_iff.mpr (by decide +kernel)
  have h := half_twice
  let P : Law 3 := [(a,half),(b,half)]
  refine flat_prices (P := P) ?_ (by simp [P]) ?_
  · constructor
    · simp [P]
    · simp [Pos,P,p]
    · simp only [mass,E,P,SupportFunctional.total_cons,SupportFunctional.total_nil]
      grind
  · intro x hx
    have r (j) : rates P j (x j) = pairRate a b j := by
      simp only [P,rates,prob,E,leg,SupportFunctional.total_cons,SupportFunctional.total_nil,
        pairRate]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      grind
    rw [price,r,r,r]

theorem two_leg_wire_lower_bound (ha : a ∈ S) (hb : b ∈ S)
    (h : (a 0 ≠ b 0 ∧ a 1 ≠ b 1) ∨ (a 0 ≠ b 0 ∧ a 2 ≠ b 2) ∨
      (a 1 ≠ b 1 ∧ a 2 ≠ b 2)) : rexp wireLog ≤ zeta uniform3 S := by
  by_cases u : a 0 ≠ b 0 ∧ a 1 ≠ b 1 ∧ a 2 ≠ b 2
  · have v := lower (S := S) (by simp [ha,hb]) (pair_exact u.1 u.2.1 u.2.2)
    rw [rexp_rlog (by grind)] at v
    have := strict_spectral_ladder.2.1
    have := strict_spectral_ladder.2.2.1
    grind
  have eq : pairRate a b 0 * pairRate a b 1 * pairRate a b 2 = half * half := by
    unfold pairRate
    grind
  have w : half * half = ofRat (1/4) := by
    unfold half
    rw [← ofRat_mul]
    exact congrArg ofRat (by decide +kernel)
  have g := pair_product a b
  rw [eq,w] at g
  exact lower (by simp [ha,hb]) g

theorem above_one_iff : 1 < zeta uniform3 S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  constructor
  · intro l
    by_cases ne : S = []
    · rw [ne] at l
      change (1:CReal) < 0 at l
      grind
    let x := S.head ne
    have hx : x ∈ S := List.head_mem ne
    refine Classical.byContradiction fun h => ?_
    have sub : S ⊆ [x,x] := by
      intro y hy
      have e : x = y := Classical.byContradiction fun n => h ⟨x,hx,y,hy,n⟩
      simp [e]
    have g := pair_product x x
    have h1 : height 1 = 0 := by
      have u := threeHeight 1
      rw [rlog_one] at u
      grind
    have e : pairRate x x 0 * pairRate x x 1 * pairRate x x 2 = 1 := by
      simp only [pairRate,ite_true,ATG.Core.RealBridge.one_mul]
    rw [e,h1] at g
    have t : IsZeta uniform3 [x,x] 1 := ⟨_,g,rexp_zero⟩
    have b := zeta_mono uniform3_simplex sub
    rw [t.value uniform3_simplex] at b
    exact l b
  · rintro ⟨x,hx,y,hy,ne⟩
    by_cases h : (x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∨ (x 0 ≠ y 0 ∧ x 2 ≠ y 2) ∨
      (x 1 ≠ y 1 ∧ x 2 ≠ y 2)
    · have := two_leg_wire_lower_bound hx hy h
      have := strict_spectral_ladder.1
      grind
    have g := pair_product x y
    have e : pairRate x y 0 * pairRate x y 1 * pairRate x y 2 = half := by
      have := tuple_ext x y
      unfold pairRate
      grind
    rw [e] at g
    have u := lower (S := S) (by simp [hx,hy]) g
    have p : 0 < half := ofRat_lt_iff.mpr (by decide +kernel)
    have t : 1 < rexp (height half) := by
      intro q
      have b := cube_mono (show 0 ≤ rexp (height half) by have := rexp_pos (height half); grind) q
      have := OrderedRing.mul_le_mul_of_nonneg_right b (show 0 ≤ half by grind)
      have := height_cube p
      have := half_twice
      grind
    grind

end
end ATG.Spectral.SpectralQuantization
