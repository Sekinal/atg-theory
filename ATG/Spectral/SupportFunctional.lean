import ATG.Core.RealBridge

/-! Entropy certificates for finite supports in fixed coordinates. -/
namespace ATG.Spectral.SupportFunctional
open ATG.Core.RealBridge Lean.Grind
noncomputable section

variable {A B C : Type} {k : Nat}

def total (s : List A) (f : A → CReal) := (s.map f).sum

@[simp] theorem total_nil (f : A → CReal) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : A) (s : List A) (f : A → CReal) :
    total (x::s) f = f x + total s f := List.sum_cons

theorem total_congr {s : List A} {f g : A → CReal}
    (h : ∀ x ∈ s, f x = g x) : total s f = total s g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_add (s : List A) (f g : A → CReal) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s <;> simp only [total_nil,total_cons] <;> grind

theorem total_mul (s : List A) (a : CReal) (f : A → CReal) :
    total s (fun x => a * f x) = a * total s f := by
  induction s <;> simp only [total_nil,total_cons] <;> grind

theorem total_right (s : List A) (f : A → CReal) (a : CReal) :
    total s (fun x => f x * a) = total s f * a := by
  induction s <;> simp only [total_nil,total_cons] <;> grind

theorem total_const (s : List A) (a : CReal) :
    total s (fun _ => a) = ofRat s.length * a := by
  induction s with
  | nil => rw [total_nil, List.length_nil]; change 0 = (0:CReal)*a; grind
  | cons x s ih =>
    rw [total_cons,ih,List.length_cons,Rat.natCast_add,ofRat_add]
    change _ = (_ + (1:CReal)) * a
    grind

theorem total_mono {s : List A} {f g : A → CReal}
    (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact le_refl _
  | cons x s ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    rw [total_cons,total_cons]
    grind

theorem total_append (s t : List A) (f : A → CReal) :
    total (s ++ t) f = total s f + total t f := by
  induction s <;> simp only [List.nil_append,List.cons_append,total_cons,total_nil] <;> grind

theorem total_map (s : List A) (u : A → B) (f : B → CReal) :
    total (s.map u) f = total s (fun x => f (u x)) := by simp [total, Function.comp_def]

theorem interchange (s : List A) (t : List B) (f : A → B → CReal) :
    total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => simp only [total_nil,total_const]; grind
  | cons x s ih => simp only [total_cons,ih,total_add]

def keys [DecidableEq A] : List A → List A
  | [] => []
  | x::s => if x ∈ s then keys s else x :: keys s

@[simp] theorem mem_keys [DecidableEq A] (x : A) (s : List A) : x ∈ keys s ↔ x ∈ s := by
  induction s with
  | nil => simp [keys]
  | cons y s ih => rw [keys]; split <;> simp [ih] <;> grind

theorem nodup_keys [DecidableEq A] (s : List A) : (keys s).Nodup := by
  induction s with
  | nil => simp [keys]
  | cons x s ih => rw [keys]; split <;> simp_all

theorem total_point [DecidableEq A] {s : List A} (hs : s.Nodup) {x : A} (hx : x ∈ s)
    (f : A → CReal) : total s (fun y => (if x = y then 1 else 0) * f y) = f x := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
    rw [total_cons]
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, total_congr (g := fun _ => 0) (by
        intro z hz
        rw [ite_eq_right (show x ≠ z by grind)]
        grind),total_const]
      grind
    · rw [ite_eq_right h, ih hs (by grind)]
      grind

/-- Positive atoms. A missing tuple has mass zero. Repetition is harmless. -/
abbrev Measure (A : Type) := List (A × CReal)
def E (p : Measure A) (f : A → CReal) := total p fun a => a.2 * f a.1
def mass (p : Measure A) := E p (fun _ => 1)
def Pos (p : Measure A) := ∀ a ∈ p, 0 < a.2
structure On (s : List A) (p : Measure A) : Prop where
  mem : ∀ a ∈ p, a.1 ∈ s
  pos : Pos p
  norm : mass p = 1

variable {s t : List A} {p q : Measure A}

theorem E_congr {f g : A → CReal} (h : ∀ a ∈ p, f a.1 = g a.1) : E p f = E p g :=
  total_congr fun a ha => congrArg (a.2 * ·) (h a ha)

theorem E_const (p : Measure A) (c : CReal) : E p (fun _ => c) = mass p * c := by
  unfold mass E
  rw [← total_right]
  apply total_congr
  intros
  grind

theorem E_add (p : Measure A) (f g : A → CReal) :
    E p (fun x => f x + g x) = E p f + E p g := by
  simp only [E,left_distrib,total_add]

theorem E_mul (p : Measure A) (c : CReal) (f : A → CReal) :
    E p (fun x => c * f x) = c * E p f := by
  unfold E
  rw [← total_mul]
  apply total_congr
  intros
  grind

theorem E_total (p : Measure A) (l : List B) (f : A → B → CReal) :
    E p (fun x => total l (f x)) = total l (fun y => E p (fun x => f x y)) := by
  unfold E
  simp only [← total_mul]
  rw [interchange]

def prob [DecidableEq B] (p : Measure A) (u : A → B) (b : B) :=
  E p fun x => if u x = b then 1 else 0

theorem regroup [DecidableEq B] (p : Measure A) (u : A → B) {l : List B}
    (hl : l.Nodup) (hu : ∀ a ∈ p, u a.1 ∈ l) (f : B → CReal) :
    total l (fun b => prob p u b * f b) = E p (fun x => f (u x)) := by
  calc
    _ = total l (fun b => E p (fun x => (if u x = b then 1 else 0) * f b)) := by
      apply total_congr
      intro b _
      unfold prob E
      rw [← total_right]
      apply total_congr
      intros
      grind
    _ = _ := by
      rw [← E_total]
      exact E_congr fun a ha => total_point hl (hu a ha) f

def marginal [DecidableEq B] (u : A → B) (p : Measure A) :=
  (keys (p.map fun a => u a.1)).map (prob p u)
def entropy [DecidableEq B] (p : Measure A) (u : A → B) := shannonH (marginal u p)

theorem entropy_eq [DecidableEq B] (p : Measure A) (u : A → B) :
    entropy p u = -E p (fun x => rlog (prob p u (u x))) := by
  have h := regroup p u (nodup_keys (p.map fun a => u a.1))
    (fun a ha => (mem_keys ..).mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)) (fun b => rlog (prob p u b))
  simp only [entropy,shannonH,marginal,List.map_map,Function.comp_def,total] at *
  rw [h]

theorem prob_nonneg [DecidableEq B] (hp : Pos p) (u : A → B) (b : B) :
    0 ≤ prob p u b := by
  induction p with
  | nil => exact le_refl _
  | cons x p ih =>
    have := ih fun a ha => hp a (by simp [ha])
    have := hp x (by simp)
    simp only [prob,E,total_cons] at *
    split <;> grind

theorem prob_pos [DecidableEq B] (hp : Pos p) (u : A → B) {a} (ha : a ∈ p) :
    0 < prob p u (u a.1) := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    have ht : Pos p := fun y hy => hp y (by simp [hy])
    have := prob_nonneg ht u (u a.1)
    have := hp x (by simp)
    have e := List.mem_cons.mp ha
    have he : a = x ∨ 0 < prob p u (u a.1) := e.imp_right (ih ht)
    simp only [prob,E,total_cons] at *
    split <;> grind


/-! KL on the boundary. Zero cells cost nothing on the right of the
pointwise tangent inequality and contribute minus the reference mass on the left. -/
private theorem kl_boundary (l : List B) (f g : B → CReal)
    (hf : ∀ b ∈ l, 0 ≤ f b) (hg : ∀ b ∈ l, 0 < g b) :
    total l f - total l g ≤ total l (fun b => f b * (rlog (f b) - rlog (g b))) := by
  induction l with
  | nil => simp only [total_nil]; grind
  | cons b l ih =>
    have t := ih (fun x hx => hf x (by simp [hx])) (fun x hx => hg x (by simp [hx]))
    have a := hf b (by simp)
    have d := hg b (by simp)
    simp only [total_cons]
    by_cases h : 0 < f b
    · have := kl_point h d
      grind
    · have : f b = 0 := by grind
      rw [this]; grind

theorem kl_with_zeros (l : List B) (f g : B → CReal)
    (hf : ∀ b ∈ l, 0 ≤ f b) (hg : ∀ b ∈ l, 0 < g b)
    (nf : total l f = 1) (ng : total l g = 1) :
    0 ≤ total l (fun b => f b * (rlog (f b) - rlog (g b))) := by
  by_cases h : ∀ b ∈ l, 0 < f b
  · have pf : Probability (l.map f) := ⟨by simpa [Positive] using h, nf⟩
    have pg : Probability (l.map g) := ⟨by simpa [Positive] using hg, ng⟩
    simpa only [KL,List.zipWith_map,List.zipWith_self,total] using
      kl_nonneg pf pg (by simp)
  · have := kl_boundary l f g hf hg
    grind

theorem prob_sum [DecidableEq B] (p : Measure A) (u : A → B) {l : List B}
    (hl : l.Nodup) (hu : ∀ a ∈ p, u a.1 ∈ l) : total l (prob p u) = mass p := by
  have h := regroup p u hl hu (fun _ => 1)
  rw [total_right] at h
  unfold mass
  grind

theorem cross_bound [DecidableEq B] {s t : List A} (hp : On s p) (hq : On t q)
    (u : A → B) (h : ∀ a ∈ p, 0 < prob q u (u a.1)) :
    entropy p u ≤ -E p (fun x => rlog (prob q u (u x))) := by
  let l := keys ((p ++ q).map fun a => u a.1)
  have nd : l.Nodup := nodup_keys _
  have cov (a) (ha : a ∈ p ++ q) : u a.1 ∈ l :=
    (mem_keys ..).mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have cp (a) (ha : a ∈ p) := cov a (by simp [ha])
  have cq (a) (ha : a ∈ q) := cov a (by simp [ha])
  have pos : ∀ b ∈ l, 0 < prob q u b := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((mem_keys ..).mp hb)
    exact (List.mem_append.mp ha).elim (h a) (fun e => prob_pos hq.pos u e)
  have d := kl_with_zeros l (prob p u) (prob q u) (fun b _ => prob_nonneg hp.pos u b)
    pos ((prob_sum p u nd cp).trans hp.norm) ((prob_sum q u nd cq).trans hq.norm)
  rw [regroup p u nd cp (fun b => rlog (prob p u b) - rlog (prob q u b))] at d
  have e (x y : CReal) : x-y = x + (-1)*y := by grind
  simp only [e,E_add,E_mul] at d
  rw [entropy_eq]
  grind

/-! The support semiring. Products use pairs of letters on each leg. -/
abbrev Tuple (k : Nat) (A : Type := Nat) := Fin k → A
abbrev Supp (k : Nat) (A : Type := Nat) := List (Tuple k A)
abbrev Law (k : Nat) (A : Type := Nat) := Measure (Tuple k A)

def avg (θ f : Fin k → CReal) := total (List.finRange k) fun j => θ j * f j
structure Simplex (θ : Fin k → CReal) : Prop where
  nn : ∀ j, 0 ≤ θ j
  norm : total (List.finRange k) θ = 1

variable {θ : Fin k → CReal}

theorem avg_const (h : Simplex θ) (c : CReal) : avg θ (fun _ => c) = c := by
  rw [avg,total_right,h.norm,one_mul]

theorem avg_add (θ f g : Fin k → CReal) :
    avg θ (fun j => f j + g j) = avg θ f + avg θ g := by
  simp only [avg,left_distrib,total_add]

theorem avg_mul (θ : Fin k → CReal) (a : CReal) (f : Fin k → CReal) :
    avg θ (fun j => a * f j) = a * avg θ f := by
  unfold avg
  rw [← total_mul]
  apply total_congr
  intros
  grind

theorem avg_mono (h : Simplex θ) {f g : Fin k → CReal} (t : ∀ j, f j ≤ g j) :
    avg θ f ≤ avg θ g := total_mono fun j _ => scale (t j) (h.nn j)

def leg (j : Fin k) (x : Tuple k A) := x j
def margEntropy [DecidableEq A] (θ : Fin k → CReal) (P : Law k A) :=
  avg θ (fun j => entropy P (leg j))

structure IsLogZeta [DecidableEq A] (θ : Fin k → CReal) (S : Supp k A) (z : CReal) : Prop where
  upper : ∀ P, On S P → margEntropy θ P ≤ z
  attained : ∃ P, On S P ∧ margEntropy θ P = z

def IsZeta [DecidableEq A] (θ : Fin k → CReal) (S : Supp k A) (v : CReal) :=
  ∃ z, IsLogZeta θ S z ∧ rexp z = v

variable {S T : Supp k A} {U : Supp k B} {P Q : Law k A} {R : Law k B}
  {z w : CReal}

theorem log_mono [DecidableEq A] (i : S ⊆ T) (h : IsLogZeta θ S z)
    (g : IsLogZeta θ T w) : z ≤ w := by
  obtain ⟨P,hP,rfl⟩ := h.attained
  exact g.upper P { hP with mem := fun a ha => i (hP.mem a ha) }

theorem IsLogZeta.unique [DecidableEq A] (h : IsLogZeta θ S z) (g : IsLogZeta θ S w) :
    z = w := le_antisymm (log_mono (fun _ a => a) h g) (log_mono (fun _ a => a) g h)

theorem supp_monotone [DecidableEq A] (i : S ⊆ T) (h : IsZeta θ S z)
    (g : IsZeta θ T w) : z ≤ w := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := g
  exact rexp_mono (log_mono i a b)

theorem IsZeta.unique [DecidableEq A] (h : IsZeta θ S z) (g : IsZeta θ S w) :
    z = w := le_antisymm (supp_monotone (fun _ a => a) h g)
      (supp_monotone (fun _ a => a) g h)

def push (f : A → B) (p : Measure A) : Measure B := p.map fun a => (f a.1,a.2)

theorem E_push (f : A → B) (p : Measure A) (g : B → CReal) :
    E (push f p) g = E p (fun x => g (f x)) := by rw [push,E,total_map]; rfl

theorem On.push {t : List B} (hp : On s p) (f : A → B) (i : ∀ x ∈ s, f x ∈ t) :
    On t (push f p) := by
  constructor
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact i _ (hp.mem a ha)
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact hp.pos a ha
  · rw [mass,E_push]; exact hp.norm

theorem entropy_push [DecidableEq C] (f : A → B) (p : Measure A) (g : B → C) :
    entropy (push f p) g = entropy p (fun x => g (f x)) := by
  simp only [entropy_eq,prob,E_push]

def pair (x : Tuple k A) (y : Tuple k B) : Tuple k (A × B) := fun j => (x j,y j)
def tensor (S : Supp k A) (U : Supp k B) : Supp k (A × B) :=
  S.flatMap fun x => U.map (pair x)
def independent (P : Law k A) (R : Law k B) : Law k (A × B) :=
  P.flatMap fun a => R.map fun b => (pair a.1 b.1,a.2*b.2)

theorem E_independent (P : Law k A) (R : Law k B) (f : Tuple k (A × B) → CReal) :
    E (independent P R) f = E P (fun x => E R (fun y => f (pair x y))) := by
  unfold E independent
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.flatMap_cons,total_append,total_map,ih,total_cons,← total_mul]
    congr 1
    apply total_congr
    intros
    exact mul_assoc ..

theorem On.independent (hp : On S P) (hr : On U R) :
    On (tensor S U) (independent P R) := by
  constructor
  · intro c hc
    obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact List.mem_flatMap.mpr ⟨_,hp.mem a ha,List.mem_map.mpr ⟨_,hr.mem b hb,rfl⟩⟩
  · intro c hc
    obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact mul_pos (hp.pos a ha) (hr.pos b hb)
  · rw [mass,E_independent,E_const,E_const,hr.norm,hp.norm,one_mul,one_mul]


theorem marginal_product [DecidableEq A] [DecidableEq B] (P : Law k A) (R : Law k B)
    (j : Fin k) (a : A) (b : B) :
    prob (independent P R) (leg j) (a,b) = prob P (leg j) a * prob R (leg j) b := by
  rw [prob,E_independent,mul_comm,prob,prob,← E_mul]
  apply E_congr
  intro x _
  rw [mul_comm,← E_mul]
  apply E_congr
  intro y _
  simp only [leg,pair,Prod.mk.injEq]
  grind
theorem entropy_independent [DecidableEq A] [DecidableEq B] (hp : On S P) (hr : On U R)
    (j : Fin k) :
    entropy (independent P R) (leg j) = entropy P (leg j) + entropy R (leg j) := by
  rw [entropy_eq,E_independent,entropy_eq,entropy_eq]
  have e : E P (fun x => E R (fun y =>
      rlog (prob (independent P R) (leg j) (leg j (pair x y))))) =
      E P (fun x => rlog (prob P (leg j) (x j)) +
        E R (fun y => rlog (prob R (leg j) (y j)))) := by
    apply E_congr
    intro x hx
    rw [← one_mul (rlog _),← hr.norm,← E_const,← E_add]
    apply E_congr
    intro y hy
    rw [show leg j (pair x.1 y.1) = (x.1 j,y.1 j) from rfl,marginal_product]
    exact rlog_mul (prob_pos hp.pos (leg j) hx) (prob_pos hr.pos (leg j) hy)
  rw [e,E_add,E_const,hp.norm,one_mul]
  unfold leg
  grind

def fst (x : Tuple k (A × B)) : Tuple k A := fun j => (x j).1
def snd (x : Tuple k (A × B)) : Tuple k B := fun j => (x j).2

variable {J : Law k (A × B)}

theorem projections (h : On (tensor S U) J) : On S (push fst J) ∧ On U (push snd J) := by
  constructor
  · apply h.push
    intro x hx
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact ha
  · apply h.push
    intro x hx
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact hb

theorem shannon_subadditive [DecidableEq A] [DecidableEq B] (h : On (tensor S U) J)
    (j : Fin k) : entropy J (leg j) ≤
      entropy (push fst J) (leg j) + entropy (push snd J) (leg j) := by
  obtain ⟨l,r⟩ := projections h
  have a (x) (hx : x ∈ J) : 0 < prob (push fst J) (leg j) (fst x.1 j) :=
    prob_pos l.pos (leg j) (a := (fst x.1,x.2)) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have b (x) (hx : x ∈ J) : 0 < prob (push snd J) (leg j) (snd x.1 j) :=
    prob_pos r.pos (leg j) (a := (snd x.1,x.2)) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  apply le_trans (cross_bound h (l.independent r) (leg j) (by
    intro x hx
    rw [← Prod.eta (leg j x.1),marginal_product]
    exact mul_pos (a x hx) (b x hx)))
  rw [entropy_eq,entropy_eq,E_push,E_push]
  have e := E_congr (p := J)
    (f := fun x => rlog (prob (independent (push fst J) (push snd J)) (leg j) (leg j x)))
    (g := fun x => rlog (prob (push fst J) (leg j) (leg j (fst x))) +
                   rlog (prob (push snd J) (leg j) (leg j (snd x)))) (by
      intro x hx
      rw [← Prod.eta (leg j x.1),marginal_product]
      exact rlog_mul (a x hx) (b x hx))
  rw [e,E_add]
  grind

theorem margEntropy_product [DecidableEq A] [DecidableEq B] (θ : Fin k → CReal)
    (hp : On S P) (hr : On U R) : margEntropy θ (independent P R) =
      margEntropy θ P + margEntropy θ R := by
  simp only [margEntropy,entropy_independent hp hr,avg_add]

theorem product_upper [DecidableEq A] [DecidableEq B] (hθ : Simplex θ)
    (h : ∀ P, On S P → margEntropy θ P ≤ z)
    (g : ∀ R, On U R → margEntropy θ R ≤ w) :
    ∀ J, On (tensor S U) J → margEntropy θ J ≤ z+w := by
  intro J hJ
  obtain ⟨a,b⟩ := projections hJ
  have t := avg_mono hθ (shannon_subadditive hJ)
  rw [avg_add] at t
  have l := h _ a
  have r := g _ b
  unfold margEntropy at *
  exact le_trans t (by grind)

theorem logZeta_product [DecidableEq A] [DecidableEq B] (hθ : Simplex θ)
    (h : IsLogZeta θ S z) (g : IsLogZeta θ U w) : IsLogZeta θ (tensor S U) (z+w) := by
  constructor
  · exact product_upper hθ h.upper g.upper
  · obtain ⟨P,hp,rfl⟩ := h.attained
    obtain ⟨R,hr,rfl⟩ := g.attained
    exact ⟨_,hp.independent hr,margEntropy_product θ hp hr⟩

theorem zeta_product [DecidableEq A] [DecidableEq B] (hθ : Simplex θ)
    (h : IsZeta θ S z) (g : IsZeta θ U w) : IsZeta θ (tensor S U) (z*w) := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := g
  exact ⟨_,logZeta_product hθ a b,rexp_add ..⟩


/-! Direct sums. Work with unnormalised restrictions until the Gibbs step. -/
structure Part (s : List A) (p : Measure A) : Prop where
  mem : ∀ a ∈ p, a.1 ∈ s
  pos : Pos p

def IsBlock (S T : Supp k A) := ∀ x ∈ S, ∀ y ∈ T, ∀ j, x j ≠ y j

/-- Zero-price legs require no separation. -/
def ActiveBlock (θ : Fin k → CReal) (S T : Supp k A) :=
  ∀ j, θ j ≠ 0 → ∀ x ∈ S, ∀ y ∈ T, x j ≠ y j

theorem IsBlock.active (h : IsBlock S T) (θ : Fin k → CReal) : ActiveBlock θ S T :=
  fun j _ x hx y hy => h x hx y hy j

theorem Part.split (hp : Part (s ++ t) p) :
    ∃ l r, Part s l ∧ Part t r ∧ ∀ f, E p f = E l f + E r f := by
  induction p with
  | nil =>
    refine ⟨[],[],⟨by simp,by simp [Pos]⟩,⟨by simp,by simp [Pos]⟩,?_⟩
    intro f
    exact (zero_add _).symm
  | cons a p ih =>
    obtain ⟨l,r,hl,hr,e⟩ := ih ⟨fun x hx => hp.mem x (by simp [hx]),
      fun x hx => hp.pos x (by simp [hx])⟩
    have ha := hp.pos a (by simp)
    rcases List.mem_append.mp (hp.mem a (by simp)) with h|h
    · refine ⟨a::l,r,⟨?_,?_⟩,hr,?_⟩
      · exact fun x hx => (List.mem_cons.mp hx).elim (fun g => g ▸ h) (hl.mem x)
      · exact fun x hx => (List.mem_cons.mp hx).elim (fun g => g ▸ ha) (hl.pos x)
      · intro f
        specialize e f
        simp only [E,total_cons] at *
        grind
    · refine ⟨l,a::r,hl,⟨?_,?_⟩,?_⟩
      · exact fun x hx => (List.mem_cons.mp hx).elim (fun g => g ▸ h) (hr.mem x)
      · exact fun x hx => (List.mem_cons.mp hx).elim (fun g => g ▸ ha) (hr.pos x)
      · intro f
        specialize e f
        simp only [E,total_cons] at *
        grind

theorem prob_absent [DecidableEq B] (u : A → B) (b : B)
    (h : ∀ a ∈ p, u a.1 ≠ b) : prob p u b = 0 := by
  rw [prob,E_congr (g := fun _ => 0) (fun a ha => ite_eq_right (h a ha)),E_const]
  grind

theorem entropy_blocks [DecidableEq A] {L : Law k A} (j : Fin k)
    (d : ∀ x ∈ S, ∀ y ∈ T, x j ≠ y j)
    (hp : Part S P) (hq : Part T Q) (e : ∀ f, E L f = E P f + E Q f) :
    entropy L (leg j) = entropy P (leg j) + entropy Q (leg j) := by
  have ep (b) : prob L (leg j) b = prob P (leg j) b + prob Q (leg j) b := e _
  rw [entropy_eq,entropy_eq,entropy_eq,e]
  have l : E P (fun x => rlog (prob L (leg j) (leg j x))) =
      E P (fun x => rlog (prob P (leg j) (leg j x))) := by
    apply E_congr
    intro x hx
    rw [ep,prob_absent (p := Q) _ _ (fun y hy => Ne.symm
      (d _ (hp.mem x hx) _ (hq.mem y hy))),add_comm,zero_add]
  have r : E Q (fun x => rlog (prob L (leg j) (leg j x))) =
      E Q (fun x => rlog (prob Q (leg j) (leg j x))) := by
    apply E_congr
    intro y hy
    rw [ep,prob_absent (p := P) _ _ (fun x hx =>
      d _ (hp.mem x hx) _ (hq.mem y hy)),zero_add]
  rw [l,r]
  grind

theorem margEntropy_blocks [DecidableEq A] {L : Law k A} (d : ActiveBlock θ S T)
    (hp : Part S P) (hq : Part T Q) (e : ∀ f, E L f = E P f + E Q f) :
    margEntropy θ L = margEntropy θ P + margEntropy θ Q := by
  unfold margEntropy avg
  rw [← total_add]
  apply total_congr
  intro j _
  by_cases h : θ j = 0
  · rw [h]; grind
  · simp only [entropy_blocks j (d j h) hp hq e,left_distrib]

def weigh (a : CReal) (p : Measure A) : Measure A := p.map fun x => (x.1,a*x.2)

theorem E_weigh (a : CReal) (p : Measure A) (f : A → CReal) :
    E (weigh a p) f = a * E p f := by
  rw [weigh,E,total_map,E,← total_mul]
  exact total_congr fun _ _ => mul_assoc ..

theorem Part.weigh {a : CReal} (hp : Part s p) (ha : 0 < a) : Part s (weigh a p) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hp.mem y hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact mul_pos ha (hp.pos y hy)

theorem margEntropy_weigh [DecidableEq A] (hθ : Simplex θ) (hp : Pos P)
    {a : CReal} (ha : 0 < a) : margEntropy θ (weigh a P) =
      a * margEntropy θ P - a * mass P * rlog a := by
  have e (j : Fin k) : entropy (weigh a P) (leg j) =
      a * entropy P (leg j) + (-(a * mass P * rlog a)) := by
    rw [entropy_eq,entropy_eq,E_weigh]
    have eq := E_congr (p := P)
      (f := fun x => rlog (prob (weigh a P) (leg j) (leg j x)))
      (g := fun x => rlog a + rlog (prob P (leg j) (leg j x))) (by
        intro x hx
        rw [prob,E_weigh]
        exact rlog_mul ha (prob_pos hp (leg j) hx))
    rw [eq,E_add,E_const]
    grind
  simp only [margEntropy,e,avg_add,avg_mul,avg_const hθ]
  grind

theorem mass_pos (hp : Pos p) (ne : p ≠ []) : 0 < mass p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    have h := hp a (by simp)
    have t : 0 ≤ mass p := by
      by_cases e : p = []
      · subst p; exact le_refl _
      · have := ih (fun x hx => hp x (by simp [hx])) e
        grind
    simp only [mass,E,total_cons] at *
    grind

theorem restricted_upper [DecidableEq A] (hθ : Simplex θ) (hp : Part S P)
    (h : ∀ P, On S P → margEntropy θ P ≤ z) :
    0 ≤ mass P ∧ margEntropy θ P ≤ mass P * z - mass P * rlog (mass P) := by
  by_cases e : P = []
  · subst P
    have m : mass ([] : Law k A) = 0 := rfl
    have a (j : Fin k) : entropy ([] : Law k A) (leg j) = -0 := by rw [entropy_eq]; rfl
    simp only [m,margEntropy,a,avg_const hθ]
    grind
  have t := mass_pos hp.pos e
  have c := cancel t
  have r := recip_pos t
  have n := hp.weigh r
  have onP : On S (weigh (recip (mass P)) P) :=
    ⟨n.mem,n.pos,by rw [mass,E_weigh,mul_comm]; exact c⟩
  have u := scale (h _ onP) (show 0 ≤ mass P by grind)
  rw [margEntropy_weigh hθ hp.pos r] at u
  have v := rlog_mul t r
  rw [c,rlog_one] at v
  constructor
  · grind
  · rw [show recip (mass P) * mass P = 1 by rw [mul_comm,c],one_mul] at u
    have e' : mass P * (recip (mass P) * margEntropy θ P) = margEntropy θ P := by
      rw [← mul_assoc,c,one_mul]
    rw [show ∀ a b c : CReal, a*(b-c) = a*b-a*c by intros; grind,e'] at u
    have ve : rlog (recip (mass P)) = -rlog (mass P) := by grind
    rw [ve] at u
    grind

def logSum (z w : CReal) := rlog (rexp z + rexp w)

theorem div_one (x : CReal) : x/1 = x := by
  have := div_cancel zero_lt_one x
  grind

theorem gibbs_two (z w : CReal) : gibbsF 1 [z,w] = logSum z w := by
  simp only [gibbsF,partition,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    div_one,one_mul,logSum]
  rw [show rexp w + 0 = rexp w by grind]

theorem binary_upper {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : a+b = 1) (z w : CReal) :
    a*z - a*rlog a + (b*w - b*rlog b) ≤ logSum z w := by
  have p := rexp_pos z
  have q := rexp_pos w
  by_cases u : 0 < a
  · by_cases v : 0 < b
    · have ab : Probability [a,b] := ⟨by simp [Positive,u,v],by simp; grind⟩
      have g := gibbs_variational (cs := [z,w]) zero_lt_one ab rfl
      rw [gibbs_two] at g
      simp only [meanCost,shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.zipWith_cons_cons,List.zipWith_nil_left] at g
      grind
    · have g := rlog_mono p (show rexp z ≤ rexp z + rexp w by grind)
      rw [rlog_rexp] at g
      rw [show b = 0 by grind,show a = 1 by grind,rlog_one,logSum]
      grind
  · have g := rlog_mono q (show rexp w ≤ rexp z + rexp w by grind)
    rw [rlog_rexp] at g
    rw [show a = 0 by grind,show b = 1 by grind,rlog_one,logSum]
    grind

theorem binary_attained (z w : CReal) :
    let a := rexp z / (rexp z + rexp w)
    let b := rexp w / (rexp z + rexp w)
    0 < a ∧ 0 < b ∧ a+b = 1 ∧ a*z - a*rlog a + (b*w - b*rlog b) = logSum z w := by
  have e : gibbsWeights 1 [z,w] = [rexp z / (rexp z + rexp w),rexp w / (rexp z + rexp w)] := by
    simp only [gibbsWeights,weights,partition,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,div_one]
    rw [show rexp w + 0 = rexp w by grind]
  have ab := gibbs_probability 1 (cs := [z,w]) (by simp)
  have g := gibbs_attained zero_lt_one (cs := [z,w]) (by simp)
  rw [e] at ab
  rw [e,gibbs_two] at g
  have n := ab.2
  simp only [meanCost,shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.zipWith_cons_cons,List.zipWith_nil_left] at g n
  exact ⟨ab.1.head,ab.1.tail.head,by grind,by grind⟩

theorem mix_blocks [DecidableEq A] (hθ : Simplex θ) (d : ActiveBlock θ S T)
    (hp : On S P) (hq : On T Q) {a b : CReal} (ha : 0 < a) (hb : 0 < b) (n : a+b = 1) :
    On (S ++ T) (weigh a P ++ weigh b Q) ∧
    margEntropy θ (weigh a P ++ weigh b Q) =
      a*margEntropy θ P + b*margEntropy θ Q + shannonH [a,b] := by
  have l := Part.weigh (show Part S P from ⟨hp.mem,hp.pos⟩) ha
  have r := Part.weigh (show Part T Q from ⟨hq.mem,hq.pos⟩) hb
  have e (f) : E (weigh a P ++ weigh b Q) f = E (weigh a P) f + E (weigh b Q) f :=
    total_append ..
  constructor
  · constructor
    · intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp (l.mem x) (r.mem x))
    · intro x hx
      exact (List.mem_append.mp hx).elim (l.pos x) (r.pos x)
    · rw [mass,e,E_weigh,E_weigh]
      change a * mass P + b * mass Q = 1
      rw [hp.norm,hq.norm]
      grind
  · have m : margEntropy θ (weigh a P ++ weigh b Q) =
        margEntropy θ (weigh a P) + margEntropy θ (weigh b Q) := by
      exact margEntropy_blocks d l r e
    rw [m,margEntropy_weigh hθ hp.pos ha,margEntropy_weigh hθ hq.pos hb,hp.norm,hq.norm]
    simp only [shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

theorem direct_upper [DecidableEq A] (hθ : Simplex θ) (d : ActiveBlock θ S T)
    (h : ∀ P, On S P → margEntropy θ P ≤ z)
    (g : ∀ Q, On T Q → margEntropy θ Q ≤ w) :
    ∀ L, On (S ++ T) L → margEntropy θ L ≤ logSum z w := by
  intro L hL
  obtain ⟨l,r,hl,hr,e⟩ := Part.split (show Part (S ++ T) L from ⟨hL.mem,hL.pos⟩)
  have n : mass l + mass r = 1 := (e _).symm.trans hL.norm
  obtain ⟨a,u⟩ := restricted_upper hθ hl h
  obtain ⟨b,v⟩ := restricted_upper hθ hr g
  rw [margEntropy_blocks d hl hr e]
  exact le_trans (by grind) (binary_upper a b n z w)

theorem logZeta_direct [DecidableEq A] (hθ : Simplex θ) (d : ActiveBlock θ S T)
    (h : IsLogZeta θ S z) (g : IsLogZeta θ T w) : IsLogZeta θ (S ++ T) (logSum z w) := by
  constructor
  · exact direct_upper hθ d h.upper g.upper
  · obtain ⟨P,hp,hz⟩ := h.attained
    obtain ⟨Q,hq,hw⟩ := g.attained
    obtain ⟨ha,hb,n,v⟩ := binary_attained z w
    obtain ⟨onM,m⟩ := mix_blocks hθ d hp hq ha hb n
    refine ⟨_,onM,?_⟩
    rw [m,hz,hw]
    simp only [shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind

theorem zeta_direct_active [DecidableEq A] (hθ : Simplex θ) (d : ActiveBlock θ S T)
    (h : IsZeta θ S z) (g : IsZeta θ T w) : IsZeta θ (S ++ T) (z+w) := by
  obtain ⟨z,a,rfl⟩ := h
  obtain ⟨w,b,rfl⟩ := g
  have := rexp_pos z
  have := rexp_pos w
  exact ⟨_,logZeta_direct hθ d a b,rexp_rlog (by grind)⟩


theorem zeta_direct [DecidableEq A] (hθ : Simplex θ) (d : IsBlock S T)
    (h : IsZeta θ S z) (g : IsZeta θ T w) : IsZeta θ (S ++ T) (z+w) :=
  zeta_direct_active hθ (d.active θ) h g

/-! A dual certificate. Compare all legs against the proposed optimizer.
When its weighted log likelihood is constant on the support the bound is sharp. -/
def score [DecidableEq A] (θ : Fin k → CReal) (Q : Law k A) (x : Tuple k A) :=
  avg θ (fun j => rlog (prob Q (leg j) (x j)))

theorem score_mean [DecidableEq A] (θ : Fin k → CReal) (P Q : Law k A) :
    avg θ (fun j => -E P (fun x => rlog (prob Q (leg j) (x j)))) =
      -E P (score θ Q) := by
  unfold score avg
  rw [E_total]
  simp only [E_mul]
  have e (x : CReal) : -x = (-1)*x := by grind
  rw [e (total _ _),← total_mul]
  apply total_congr
  intros
  grind

theorem certify [DecidableEq A] (hθ : Simplex θ) (hq : On S Q)
    (cov : ∀ x ∈ S, ∃ a ∈ Q, a.1 = x)
    (flat : ∀ x ∈ S, score θ Q x = -z) : IsLogZeta θ S z := by
  have e (P) (hp : On S P) : -E P (score θ Q) = z := by
    rw [E_congr (g := fun _ => -z) (fun a ha => flat _ (hp.mem a ha)),E_const,hp.norm]
    grind
  constructor
  · intro P hp
    rw [← e P hp,← score_mean]
    apply avg_mono hθ
    intro j
    apply cross_bound hp hq (leg j)
    intro a ha
    obtain ⟨b,hb,eq⟩ := cov _ (hp.mem a ha)
    rw [← eq]
    exact prob_pos hq.pos (leg j) hb
  · refine ⟨Q,hq,?_⟩
    rw [← e Q hq,← score_mean]
    simp only [margEntropy,entropy_eq,leg]

def diag (k m : Nat) : Supp k := (List.range m).map fun i _ => i
def uniform (s : List A) (a : CReal) : Measure A := s.map fun x => (x,a)

theorem uniform_on (s : List A) {a : CReal} (ha : 0 < a) (n : ofRat s.length * a = 1) :
    On s (uniform s a) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hy
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact ha
  · rw [mass,E,uniform,total_map]
    change total s (fun _ => a * 1) = 1
    rw [total_const]
    change ofRat s.length * (a * 1) = 1
    grind

theorem logZeta_diag (hθ : Simplex θ) {m : Nat} (hm : 1 ≤ m) :
    IsLogZeta θ (diag k m) (rlog (ofRat m)) := by
  have mp := nat_pos (n := m) (by omega)
  let a := recip (ofRat m)
  have pa : 0 < a := recip_pos mp
  have n : ofRat m * a = 1 := cancel mp
  have l := rlog_mul mp pa
  rw [n,rlog_one] at l
  apply certify hθ (uniform_on (diag k m) pa (by simpa [diag] using n))
  · exact fun x hx => ⟨(x,a),List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have e (j : Fin k) : prob (uniform (diag k m) a) (leg j) i = a := by
    rw [prob,E,uniform,total_map,diag,total_map]
    apply Eq.trans _ (total_point List.nodup_range hi (fun _ => a))
    apply total_congr
    intro b _
    change a * (if b = i then 1 else 0) = (if i = b then 1 else 0) * a
    grind
  simp only [score,e,avg_const hθ]
  grind

theorem zeta_diag (hθ : Simplex θ) {m : Nat} (hm : 1 ≤ m) :
    IsZeta θ (diag k m) (ofRat m) :=
  ⟨_,logZeta_diag hθ hm,rexp_rlog (nat_pos (by omega))⟩

/-! Rational tables. All the finite checks below reduce in the kernel. -/
abbrev Table := List (Tuple 3 × Rat)
def liftTable (t : Table) : Law 3 := t.map fun a => (a.1,ofRat a.2)
def support (t : Table) : Supp 3 := t.map Prod.fst
def freq (t : Table) (j : Fin 3) (i : Nat) : Rat :=
  (t.map fun a => if a.1 j = i then a.2 else 0).sum

theorem freq_eq (t : Table) (j : Fin 3) (i : Nat) :
    prob (liftTable t) (leg j) i = ofRat (freq t j i) := by
  unfold prob E liftTable freq
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,total_cons,ih,List.map_cons,List.sum_cons,ofRat_add]
    congr 1
    change ofRat a.2 * (if a.1 j = i then 1 else 0) = ofRat (if a.1 j = i then a.2 else 0)
    split <;> grind [ofRat_zero]

theorem lift_mass (t : Table) : mass (liftTable t) = ofRat (t.map Prod.snd).sum := by
  unfold mass E liftTable
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,total_cons,List.sum_cons,ih,ofRat_add]
    grind

def valid (t : Table) := t.all (fun a => decide (0 < a.2)) && decide ((t.map Prod.snd).sum = 1)

theorem table_cert {t : Table} {θ : Fin 3 → CReal} (hθ : Simplex θ) (v : valid t = true)
    (flat : ∀ x ∈ support t, avg θ (fun j => rlog (ofRat (freq t j (x j)))) = -z) :
    IsLogZeta θ (support t) z := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  have onT : On (support t) (liftTable t) := by
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨b,hb,rfl⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ofRat_lt_iff.mpr (v.1 b hb)
    · rw [lift_mass,v.2,ofRat_one]
  apply certify hθ onT
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩
  · simpa only [score,freq_eq] using flat

def triple (i j l : Nat) : Tuple 3 := fun a => if a = 0 then i else if a = 1 then j else l
def uniform3 : Fin 3 → CReal := fun _ => ofRat (1/3)

theorem total3 (f : Fin 3 → CReal) :
    total (List.finRange 3) f = f 0 + (f 1 + (f 2 + 0)) := by
  change total [0,1,2] f = _
  rw [total_cons,total_cons,total_cons,total_nil]

theorem uniform3_simplex : Simplex uniform3 := by
  constructor
  · exact fun _ => ofRat_le_iff.mpr (show (0:Rat) ≤ 1/3 by decide +kernel)
  · unfold uniform3
    rw [total_const,List.length_finRange,← ofRat_mul]
    exact congrArg ofRat (show ((3:Nat):Rat) * (1/3) = 1 by decide +kernel)

theorem log_fraction {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    rlog (ofRat (a/b)) = rlog (ofRat a) - rlog (ofRat b) := by
  have pb : 0 < ofRat b := ofRat_lt_iff.mpr hb
  have e : ofRat (a/b) = ofRat a / ofRat b := by
    apply mul_cancel pb
    rw [div_cancel pb,← ofRat_mul,Rat.div_mul_cancel (by grind)]
  rw [e,rlog_div (ofRat_lt_iff.mpr ha) pb]


def wTable : Table := [(triple 1 0 0,1/3),(triple 0 1 0,1/3),(triple 0 0 1,1/3)]
def suppW := support wTable
def logZeta_W := rlog (ofRat 3) - ofRat (2/3) * rlog (ofRat 2)

private theorem third_id : 3 * ofRat (1/3) = 1 := by
  change ofRat 3 * ofRat (1/3) = ofRat 1
  rw [← ofRat_mul]
  exact congrArg ofRat (by decide +kernel)

private theorem third_twice : 2 * ofRat (1/3) = ofRat (2/3) := by
  change ofRat 2 * _ = _
  rw [← ofRat_mul]
  exact congrArg ofRat (by decide +kernel)

private theorem w_score :
    ofRat (1/3) * rlog (ofRat (1/3)) + 2 * (ofRat (1/3) * rlog (ofRat (2/3))) =
      -logZeta_W := by
  rw [log_fraction (by decide) (by decide),ofRat_one,rlog_one,
    log_fraction (by decide) (by decide),logZeta_W,← third_twice]
  have e := congrArg (· * rlog (ofRat 3)) third_id
  grind

theorem zeta_W_exact : IsLogZeta uniform3 suppW
    (rlog (ofRat 3) - ofRat (2/3) * rlog (ofRat 2)) := by
  apply table_cert (t := wTable) uniform3_simplex (by decide +kernel)
  intro x hx
  have f : (support wTable).all (fun y =>
      decide ((freq wTable 0 (y 0),freq wTable 1 (y 1),freq wTable 2 (y 2)) ∈
        [((1/3:Rat),2/3,2/3),(2/3,1/3,2/3),(2/3,2/3,1/3)])) = true := by decide +kernel
  have cases := _root_.of_decide_eq_true (List.all_eq_true.mp f x hx)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cases
  change _ = -logZeta_W
  rw [avg,total3]
  unfold uniform3
  have h := w_score
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> rw [a,b,c] <;> grind

theorem zeta_W_cube : rexp logZeta_W ^ 3 = ofRat (27/4) := by
  have e : logZeta_W + logZeta_W + logZeta_W =
      rlog (ofRat 3) + rlog (ofRat 3) + rlog (ofRat 3) -
        (rlog (ofRat 2) + rlog (ofRat 2)) := by
    unfold logZeta_W
    rw [← third_twice]
    have := congrArg (· * rlog (ofRat 2)) third_id
    grind
  have p : 0 < ofRat 3 := ofRat_lt_iff.mpr (by decide)
  have q : 0 < ofRat 2 := ofRat_lt_iff.mpr (by decide)
  have h : rexp (logZeta_W + logZeta_W + logZeta_W) = ofRat (27/4) := by
    rw [e,← rlog_mul p p,← rlog_mul (mul_pos p p) p,← rlog_mul q q,
      ← ofRat_mul,← ofRat_mul,← ofRat_mul,← log_fraction (by decide +kernel) (by decide +kernel),
      rexp_rlog (ofRat_lt_iff.mpr (by decide +kernel))]
    exact congrArg ofRat (by decide +kernel)
  rw [rexp_add,rexp_add] at h
  grind

private theorem cube_mono {a b : CReal} (ha : 0 ≤ a) (hab : a ≤ b) : a^3 ≤ b^3 := by
  have hb := le_trans ha hab
  have h := prod_le (prod_le hab hab ha hb) hab (mul_nonneg ha ha) hb
  grind

theorem zeta_W_strict_between : (1 : CReal) < rexp logZeta_W ∧ rexp logZeta_W < ofRat 2 := by
  have h := rexp_pos logZeta_W
  have a : (1:CReal) < ofRat (27/4) := ofRat_lt_iff.mpr (by decide +kernel)
  have b : ofRat (27/4) < (2:CReal)^3 := by
    rw [show (2:CReal)^3 = ofRat 8 by change (2:CReal)^3 = 8; grind]
    exact ofRat_lt_iff.mpr (by decide +kernel)
  rw [← zeta_W_cube] at a b
  constructor
  · intro e
    have := cube_mono (show 0 ≤ rexp logZeta_W by grind) e
    grind
  · change rexp logZeta_W < 2
    intro e
    have := cube_mono (show (0:CReal) ≤ 2 by grind) e
    grind

theorem zeta_W_not_cut_rank (n : Nat) : rexp logZeta_W ≠ ofRat n := by
  intro e
  obtain ⟨a,b⟩ := zeta_W_strict_between
  rw [e] at a b
  have l := Rat.natCast_lt_natCast.mp (ofRat_lt_iff.mp (show ofRat (1:Nat) < ofRat n from a))
  have r := Rat.natCast_lt_natCast.mp (ofRat_lt_iff.mp (show ofRat n < ofRat (2:Nat) from b))
  omega


theorem zeta_GHZ2 : IsZeta uniform3 (diag 3 2) (ofRat 2) :=
  zeta_diag uniform3_simplex (by decide)

theorem zeta_W : IsZeta uniform3 suppW (rexp logZeta_W) := ⟨_,zeta_W_exact,rfl⟩

/-- Pair (i,j) has letter 2i+j. -/
def m2Table : Table :=
  [0,1].flatMap fun i => [0,1].flatMap fun j => [0,1].map fun l =>
    (triple (2*i+j) (2*j+l) (2*l+i),1/8)

def suppM2 := support m2Table

theorem zeta_M2_exact : IsLogZeta uniform3 suppM2 (rlog (ofRat 4)) := by
  apply table_cert (t := m2Table) uniform3_simplex (by decide +kernel)
  intro x hx
  have check : (support m2Table).all (fun y => (List.finRange 3).all (fun j =>
      decide (freq m2Table j (y j) = 1/4))) = true := by decide +kernel
  have h (j : Fin 3) : freq m2Table j (x j) = 1/4 :=
    _root_.of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp check x hx) j (List.mem_finRange j))
  simp only [h,avg_const uniform3_simplex,log_fraction (a := 1) (b := 4)
    (by decide) (by decide),ofRat_one,rlog_one]
  grind

theorem zeta_M2 : IsZeta uniform3 suppM2 (ofRat 4) :=
  ⟨_,zeta_M2_exact,rexp_rlog (ofRat_lt_iff.mpr (by decide))⟩


/-! Strike 1, equation (5), with its original one-based labels. -/
def half := ofRat (1/2)
def midpointEdge : Fin 3 → CReal := fun j => if j = 2 then 0 else half

theorem half_twice : half + half = 1 := by
  unfold half
  rw [← ofRat_add]
  exact congrArg ofRat (show (1:Rat)/2 + 1/2 = 1 by decide +kernel)

theorem midpoint_simplex : Simplex midpointEdge := by
  constructor
  · intro j
    unfold midpointEdge
    split
    · exact le_refl _
    · exact ofRat_le_iff.mpr (show (0:Rat) ≤ 1/2 by decide +kernel)
  · rw [total3]
    change half + (half + (0 + 0)) = 1
    have := half_twice
    grind

def root (a : CReal) := rexp (half * rlog a)

theorem root_sq {a : CReal} (ha : 0 < a) : root a * root a = a := by
  unfold root
  rw [← rexp_add,show half*rlog a + half*rlog a = (half+half)*rlog a by grind,
    half_twice,one_mul,rexp_rlog ha]

/-- Uniform row and column marginals give the geometric mean of the dimensions. -/
def balanced (t : Table) (m n : Rat) :=
  (support t).all fun x => decide (freq t 0 (x 0) = 1/m ∧ freq t 1 (x 1) = 1/n)

theorem edge_value {t : Table} (v : valid t = true) {m n : Rat}
    (hm : 0 < m) (hn : 0 < n) (h : balanced t m n = true) :
    IsZeta midpointEdge (support t) (root (ofRat (m*n))) := by
  refine ⟨_,?_,(rfl : rexp (half * rlog (ofRat (m*n))) = _)⟩
  apply table_cert midpoint_simplex v
  intro x hx
  obtain ⟨a,b⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp h x hx)
  rw [avg,total3]
  change half * rlog (ofRat (freq t 0 (x 0))) +
    (half * rlog (ofRat (freq t 1 (x 1))) + (0 * _ + 0)) = _
  rw [a,b,log_fraction (by decide) hm,log_fraction (by decide) hn,ofRat_one,rlog_one,
    ofRat_mul,rlog_mul (ofRat_lt_iff.mpr hm) (ofRat_lt_iff.mpr hn)]
  grind

def fullTable : Table := [
  (triple 1 8 1,3/24),(triple 1 7 2,3/24),(triple 1 4 3,2/24),
  (triple 2 6 1,3/24),(triple 2 5 2,2/24),(triple 2 3 3,3/24),
  (triple 3 4 1,1/24),(triple 3 5 1,1/24),(triple 3 2 2,3/24),(triple 3 1 3,3/24)]

def twoRows : Table := [
  (triple 2 6 1,1/5),(triple 2 5 2,1/10),(triple 2 3 3,1/5),
  (triple 3 5 1,1/10),(triple 3 2 2,1/5),(triple 3 1 3,1/5)]

def oneRow : Table := [(triple 1 8 1,1/3),(triple 1 7 2,1/3),(triple 1 4 3,1/3)]

def strikeMax := support twoRows ++ support oneRow
def strikeFull := support fullTable

theorem strike_full : IsZeta midpointEdge strikeFull (root 24) := by
  have h := edge_value (t := fullTable) (by decide +kernel) (m := 3) (n := 8)
    (by decide) (by decide) (by decide +kernel)
  rw [show (3:Rat)*8 = 24 by decide +kernel] at h
  exact h

theorem strike_max : IsZeta midpointEdge strikeMax (root 10 + root 3) := by
  have l := edge_value (t := twoRows) (by decide +kernel) (m := 2) (n := 5)
    (by decide) (by decide) (by decide +kernel)
  have r := edge_value (t := oneRow) (by decide +kernel) (m := 1) (n := 3)
    (by decide) (by decide) (by decide +kernel)
  rw [show (2:Rat)*5 = 10 by decide +kernel] at l
  rw [show (1:Rat)*3 = 3 by decide +kernel] at r
  apply zeta_direct_active midpoint_simplex _ l r
  intro j hj x hx y hy
  have e : j ≠ 2 := fun eq => hj (by rw [eq]; rfl)
  have check : (List.finRange 3).all (fun i => (support twoRows).all (fun a =>
      (support oneRow).all (fun b => decide (i ≠ 2 → a i ≠ b i)))) = true := by decide
  exact _root_.of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check j (List.mem_finRange j)) x hx) y hy) e

theorem strike_gap : root 10 + root 3 < root 24 := by
  have a := root_sq (a := 10) (by grind)
  have b := root_sq (a := 3) (by grind)
  have c := root_sq (a := 24) (by grind)
  have d : 0 < root 24 := rexp_pos _
  have e : (2 * root 10 * root 3) * (2 * root 10 * root 3) = 120 := by
    rw [show ∀ x y : CReal, (2*x*y)*(2*x*y) = 4*(x*x)*(y*y) by intros; grind,a,b]
    grind
  have u : 2 * root 10 * root 3 < 11 := by
    intro h
    have := prod_le h h (show (0:CReal) ≤ 11 by grind) (by grind)
    grind
  intro h
  have := prod_le h h (show 0 ≤ root 24 by grind) (by grind)
  grind


def maximal (S : Supp k) : Supp k :=
  S.filter fun x => S.all fun y =>
    !((List.finRange k).all (fun j => decide (x j ≤ y j)) &&
      (List.finRange k).any (fun j => decide (x j < y j)))

theorem strike_maximal : (maximal strikeFull).Perm strikeMax := by
  change (support oneRow ++ support twoRows).Perm (support twoRows ++ support oneRow)
  exact List.perm_append_comm

/-! Least upper bounds on arbitrary nonempty supports. No choice of optimizer
is needed for the spectral identities. -/
structure IsSup [DecidableEq A] (θ : Fin k → CReal) (S : Supp k A) (z : CReal) : Prop where
  upper : ∀ P, On S P → margEntropy θ P ≤ z
  least : ∀ y, (∀ P, On S P → margEntropy θ P ≤ y) → z ≤ y

theorem IsLogZeta.sup [DecidableEq A] (h : IsLogZeta θ S z) : IsSup θ S z := by
  obtain ⟨P,hp,e⟩ := h.attained
  exact ⟨h.upper,fun y hy => e ▸ hy P hp⟩

theorem IsSup.unique [DecidableEq A] (h : IsSup θ S z) (g : IsSup θ S w) : z = w :=
  le_antisymm (h.least _ g.upper) (g.least _ h.upper)

private theorem entropy_cap [DecidableEq A] (hp : On S P) (j : Fin k) :
    entropy P (leg j) ≤ ofRat (keys (S.map (leg j))).length := by
  let l := keys (S.map (leg j))
  have c (a) (ha : a ∈ P) : leg j a.1 ∈ l :=
    (mem_keys ..).mpr (List.mem_map.mpr ⟨_,hp.mem a ha,rfl⟩)
  rw [entropy_eq,← regroup P (leg j) (nodup_keys _) c (fun b => rlog (prob P (leg j) b))]
  have h : total l (fun _ => -1) ≤
      total l (fun b => prob P (leg j) b * rlog (prob P (leg j) b)) := by
    apply total_mono
    intro b _
    have n := prob_nonneg hp.pos (leg j) b
    by_cases e : 0 < prob P (leg j) b
    · have := kl_point e zero_lt_one
      rw [rlog_one] at this
      grind
    · rw [show prob P (leg j) b = 0 by grind]
      grind
  rw [total_const] at h
  unfold l at h
  grind

theorem sup_exists [DecidableEq A] (hθ : Simplex θ) (ne : S ≠ []) : ∃ z, IsSup θ S z := by
  let cap := avg θ (fun j => ofRat (keys (S.map (leg j))).length)
  have up (P) (hp : On S P) : margEntropy θ P ≤ cap := avg_mono hθ (entropy_cap hp)
  let x := S.head ne
  have ox : On S [(x,1)] := by
    constructor
    · simp [x]
    · simp [Pos,zero_lt_one]
    · simp only [mass,E,total_cons,total_nil]; grind
  let v := margEntropy θ [(x,1)]
  obtain ⟨a,ha⟩ := archimedean (-v)
  obtain ⟨b,hb⟩ := archimedean cap
  let test (r : Rat) := ∃ P, On S P ∧ ofRat r < margEntropy θ P
  have ab : -(a:Rat)-1 ≤ (b:Rat) := by
    have := Rat.natCast_nonneg (a := a)
    have := Rat.natCast_nonneg (a := b)
    grind
  have l : test (-(a:Rat)-1) := by
    refine ⟨_,ox,?_⟩
    change _ < v
    rw [ofRat_sub,ofRat_neg,ofRat_one]
    grind
  have u : ¬ test b := by
    rintro ⟨P,hp,lt⟩
    exact lt (le_trans (up P hp) hb)
  obtain ⟨z,hz⟩ := bisect test ab l u
  refine ⟨z,?_,?_⟩
  · intro P hp
    apply closed (K := (b:Rat)-(-(a:Rat)-1))
    intro i
    obtain ⟨l,r,_,hr,lo,_,e⟩ := hz i
    have t : margEntropy θ P ≤ ofRat r := by
      by_cases h : margEntropy θ P ≤ ofRat r
      · exact h
      · exact False.elim (hr ⟨P,hp,h⟩)
    rw [← e,ofRat_sub]
    grind
  · intro y hy
    apply closed (K := (b:Rat)-(-(a:Rat)-1))
    intro i
    obtain ⟨l,r,⟨P,hp,h⟩,_,_,hi,e⟩ := hz i
    have := hy P hp
    rw [← e,ofRat_sub]
    grind


theorem IsSup.product [DecidableEq A] [DecidableEq B] (hθ : Simplex θ)
    (h : IsSup θ S z) (g : IsSup θ U w) : IsSup θ (tensor S U) (z+w) := by
  refine ⟨product_upper hθ h.upper g.upper,?_⟩
  intro y hy
  have t := h.least (y-w) (by
    intro P hp
    have := g.least (y-margEntropy θ P) (by
      intro R hr
      have a := hy _ (hp.independent hr)
      rw [margEntropy_product θ hp hr] at a
      grind)
    grind)
  grind

private theorem IsSup.affine [DecidableEq A] (h : IsSup θ S z) {a b y : CReal}
    (ha : 0 < a) (t : ∀ P, On S P → a * margEntropy θ P + b ≤ y) : a*z+b ≤ y := by
  have e : a*((y-b)/a) = y-b := by rw [mul_comm,div_cancel ha]
  have l := h.least ((y-b)/a) (by
    intro P hp
    have := t P hp
    by_cases u : margEntropy θ P ≤ (y-b)/a
    · exact u
    · have := mul_strict (show (y-b)/a < margEntropy θ P from u) ha
      grind)
  have := scale l (show 0 ≤ a by grind)
  grind

theorem IsSup.direct [DecidableEq A] (hθ : Simplex θ) (d : ActiveBlock θ S T)
    (h : IsSup θ S z) (g : IsSup θ T w) : IsSup θ (S ++ T) (logSum z w) := by
  refine ⟨direct_upper hθ d h.upper g.upper,?_⟩
  intro y hy
  let a := rexp z / (rexp z + rexp w)
  let b := rexp w / (rexp z + rexp w)
  obtain ⟨ha,hb,n,e⟩ := binary_attained z w
  have v : a*z + (b*w + shannonH [a,b]) = logSum z w := by
    simp only [shannonH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    unfold a b
    grind
  rw [← v]
  apply h.affine ha
  intro P hp
  have t := g.affine (b := a*margEntropy θ P + shannonH [a,b]) (y := y) hb (by
    intro Q hq
    obtain ⟨onM,m⟩ := mix_blocks hθ d hp hq ha hb n
    have u := hy _ onM
    rw [m] at u
    unfold a b
    grind)
  change b*w + _ ≤ y at t
  grind

def logZeta [DecidableEq A] (θ : Fin k → CReal) (S : Supp k A) : CReal :=
  open Classical in if h : ∃ z, IsSup θ S z then h.choose else 0

def zeta [DecidableEq A] (θ : Fin k → CReal) (S : Supp k A) : CReal :=
  if S.isEmpty then 0 else rexp (logZeta θ S)

theorem logZeta_spec [DecidableEq A] (hθ : Simplex θ) (ne : S ≠ []) :
    IsSup θ S (logZeta θ S) := by
  rw [logZeta,dite_eq_left (sup_exists hθ ne)]
  exact (sup_exists hθ ne).choose_spec

theorem zeta_eq [DecidableEq A] (ne : S ≠ []) : zeta θ S = rexp (logZeta θ S) := by
  simp [zeta,ne]

theorem IsZeta.value [DecidableEq A] (hθ : Simplex θ) (h : IsZeta θ S z) : zeta θ S = z := by
  obtain ⟨z,g,rfl⟩ := h
  have ne : S ≠ [] := by
    intro eq
    obtain ⟨P,hp,_⟩ := g.attained
    cases P with
    | nil =>
      have a : (0:CReal) = 1 := hp.norm
      grind
    | cons a P =>
      have := hp.mem a (by simp)
      simp [eq] at this
  rw [zeta_eq ne,(logZeta_spec hθ ne).unique g.sup]

theorem zeta_mono [DecidableEq A] (hθ : Simplex θ) (i : S ⊆ T) : zeta θ S ≤ zeta θ T := by
  by_cases e : S = []
  · subst S
    change 0 ≤ zeta θ T
    by_cases f : T = []
    · subst T; exact le_refl _
    rw [zeta_eq f]
    have := rexp_pos (logZeta θ T)
    grind
  have ne : T ≠ [] := fun f => by
    have := i (List.head_mem e)
    simp [f] at this
  rw [zeta_eq e,zeta_eq ne]
  apply rexp_mono
  exact (logZeta_spec hθ e).least _ fun P hp =>
    (logZeta_spec hθ ne).upper P { hp with mem := fun a ha => i (hp.mem a ha) }

theorem zeta_mul [DecidableEq A] [DecidableEq B] (hθ : Simplex θ) (S : Supp k A)
    (U : Supp k B) : zeta θ (tensor S U) = zeta θ S * zeta θ U := by
  by_cases e : S = []
  · subst S
    change 0 = (0:CReal) * _
    grind
  by_cases f : U = []
  · subst U
    rw [show tensor S ([] : Supp k B) = [] by simp [tensor]]
    change 0 = _ * (0:CReal)
    grind
  have ne : tensor S U ≠ [] := by
    have h : pair (S.head e) (U.head f) ∈ tensor S U :=
      List.mem_flatMap.mpr ⟨_,List.head_mem e,List.mem_map.mpr ⟨_,List.head_mem f,rfl⟩⟩
    intro eq
    simp [eq] at h
  have t := IsSup.product hθ (logZeta_spec hθ e) (logZeta_spec hθ f)
  rw [zeta_eq ne,zeta_eq e,zeta_eq f,(logZeta_spec hθ ne).unique t,rexp_add]

theorem zeta_add [DecidableEq A] (hθ : Simplex θ) (d : ActiveBlock θ S T) :
    zeta θ (S ++ T) = zeta θ S + zeta θ T := by
  by_cases e : S = []
  · subst S
    rw [List.nil_append]
    exact (zero_add _).symm
  by_cases f : T = []
  · subst T
    rw [List.append_nil,add_comm]
    exact (zero_add _).symm
  have ne : S ++ T ≠ [] := by simp [e]
  have t := IsSup.direct hθ d (logZeta_spec hθ e) (logZeta_spec hθ f)
  rw [zeta_eq ne,zeta_eq e,zeta_eq f,(logZeta_spec hθ ne).unique t,logSum,rexp_rlog]
  have := rexp_pos (logZeta θ S)
  have := rexp_pos (logZeta θ T)
  grind

theorem zeta_normalized (hθ : Simplex θ) (m : Nat) : zeta θ (diag k m) = ofRat m := by
  cases m with
  | zero => rfl
  | succ m => exact IsZeta.value hθ (zeta_diag hθ (by omega))

theorem non_cut :
    1 < zeta uniform3 suppW ∧ zeta uniform3 suppW < zeta uniform3 (diag 3 2) ∧
    zeta uniform3 (diag 3 2) = 2 ∧ zeta uniform3 suppW ^ 3 = ofRat (27/4) ∧
    ∀ n : Nat, zeta uniform3 suppW ≠ ofRat n := by
  rw [IsZeta.value uniform3_simplex zeta_W,IsZeta.value uniform3_simplex zeta_GHZ2]
  exact ⟨zeta_W_strict_between.1,zeta_W_strict_between.2,rfl,zeta_W_cube,zeta_W_not_cut_rank⟩

theorem strike_midpoint :
    zeta midpointEdge (maximal strikeFull) = root 10 + root 3 ∧
    zeta midpointEdge strikeFull = root 24 ∧
    zeta midpointEdge (maximal strikeFull) < zeta midpointEdge strikeFull := by
  have h : zeta midpointEdge (maximal strikeFull) = zeta midpointEdge strikeMax :=
    le_antisymm (zeta_mono midpoint_simplex (fun _ => strike_maximal.mem_iff.mp))
      (zeta_mono midpoint_simplex (fun _ => strike_maximal.mem_iff.mpr))
  rw [h,IsZeta.value midpoint_simplex strike_max,IsZeta.value midpoint_simplex strike_full]
  exact ⟨rfl,rfl,strike_gap⟩


/-! Independent injections of the leg alphabets and the tagged coproduct. -/
def relabel (f : Fin k → A → B) (x : Tuple k A) : Tuple k B := fun j => f j (x j)

theorem entropy_injection [DecidableEq A] [DecidableEq B] {f : Fin k → A → B}
    (inj : ∀ j x y, f j x = f j y → x = y) (P : Law k A) (j : Fin k) :
    entropy (push (relabel f) P) (leg j) = entropy P (leg j) := by
  rw [entropy_push,entropy_eq,entropy_eq]
  congr 1
  apply E_congr
  intro a _
  apply congrArg rlog
  unfold prob
  apply E_congr
  intro b _
  change (if f j (b.1 j) = f j (a.1 j) then (1:CReal) else 0) =
    (if b.1 j = a.1 j then 1 else 0)
  have := inj j (b.1 j) (a.1 j)
  grind

theorem push_back {f : Fin k → A → B} (ne : S ≠ [])
    (h : On (S.map (relabel f)) R) :
    ∃ P, On S P ∧ push (relabel f) P = R := by
  classical
  let g (y : Tuple k B) := if e : ∃ x ∈ S, relabel f x = y then e.choose else S.head ne
  have l (y) (hy : y ∈ S.map (relabel f)) : g y ∈ S ∧ relabel f (g y) = y := by
    have e := List.mem_map.mp hy
    unfold g
    rw [dite_eq_left e]
    exact e.choose_spec
  refine ⟨_,h.push g (fun y hy => (l y hy).1),?_⟩
  unfold push
  rw [List.map_map]
  apply Eq.trans _ (List.map_id R)
  apply List.map_congr_left
  intro a ha
  exact Prod.ext (l _ (h.mem a ha)).2 rfl

theorem zeta_relabel [DecidableEq A] [DecidableEq B] (hθ : Simplex θ)
    (S : Supp k A) {f : Fin k → A → B} (inj : ∀ j x y, f j x = f j y → x = y) :
    zeta θ (S.map (relabel f)) = zeta θ S := by
  by_cases e : S = []
  · subst S; rfl
  have ne : S.map (relabel f) ≠ [] := by simp [e]
  have a := logZeta_spec hθ e
  have b := logZeta_spec hθ ne
  have eq (P : Law k A) : margEntropy θ (push (relabel f) P) = margEntropy θ P := by
    simp only [margEntropy,entropy_injection inj]
  rw [zeta_eq ne,zeta_eq e]
  apply congrArg rexp
  apply le_antisymm
  · apply b.least
    intro R hR
    obtain ⟨P,hP,rfl⟩ := push_back e hR
    rw [eq]
    exact a.upper P hP
  · apply a.least
    intro P hP
    rw [← eq P]
    exact b.upper _ (hP.push _ (fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩))

def direct (S : Supp k A) (U : Supp k B) : Supp k (Sum A B) :=
  S.map (relabel fun _ => Sum.inl) ++ U.map (relabel fun _ => Sum.inr)

theorem zeta_sum [DecidableEq A] [DecidableEq B] (hθ : Simplex θ) (S : Supp k A)
    (U : Supp k B) : zeta θ (direct S U) = zeta θ S + zeta θ U := by
  have d : IsBlock (S.map (relabel fun _ => @Sum.inl A B))
      (U.map (relabel fun _ => @Sum.inr A B)) := by
    intro x hx y hy j
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp [relabel]
  rw [direct,zeta_add hθ (d.active θ),zeta_relabel hθ S (fun _ _ _ h => Sum.inl.inj h),
    zeta_relabel hθ U (fun _ _ _ h => Sum.inr.inj h)]

end
end ATG.Spectral.SupportFunctional
