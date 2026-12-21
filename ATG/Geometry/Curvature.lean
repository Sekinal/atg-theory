import Std

namespace ATG.Geometry

/-- Two blocks with ranks (r,u,v) and (r,v,u) have equal products.
Exponentiating the width-three soft law gives eight times that product. -/
def cutProduct (r u v : Int) := (r+r)*(u+v)*(v+u)
def softProduct (r u v : Int) := 2^3*(r*u*v)

theorem tripod_gap (r u v : Int) :
    cutProduct r u v - softProduct r u v = 2*r*(u-v)^2 := by
  unfold cutProduct softProduct
  grind

theorem tripod_strict {r u v : Int} (hr : 0 < r) (hne : u ≠ v) :
    softProduct r u v < cutProduct r u v := by
  have hp : 0 < (u-v)^2 := by
    rw [Int.pow_succ, Int.pow_one]
    rcases Int.lt_or_gt_of_ne hne with h | h
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact Int.mul_pos (by omega) (by omega)
  have := Int.mul_pos (show 0 < 2*r by omega) hp
  rw [← tripod_gap] at this
  omega

theorem tripod_obstruction :
    softProduct 2 2 1 = 32 ∧ cutProduct 2 2 1 = 36 ∧ (32 : Int) < 36 := by decide

namespace Circle
abbrev Point := Fin 4

/-- Shortest arc in quarter turns. -/
def d (i j : Point) : Nat :=
  let gap := (i.val - j.val) + (j.val - i.val)
  min gap (4 - gap)

theorem metric : (∀ i j, d i j = 0 ↔ i = j) ∧ (∀ i j, d i j = d j i) ∧
    (∀ i j k, d i k ≤ d i j + d j k) := by decide

theorem ptolemy_defect :
    d 0 2 * d 1 3 > d 0 1 * d 2 3 + d 1 2 * d 3 0 := by decide

/-- The CN inequality multiplied by four, with the negative term moved left. -/
theorem midpoint_defect :
    2*d 0 1 = d 0 2 ∧ 2*d 1 2 = d 0 2 ∧
    4*d 3 1^2 + d 0 2^2 > 2*(d 3 0^2 + d 3 2^2) := by decide

theorem arc_defect (a b c d' : Int) :
    (a+b)*(b+c) - (a*c + b*d') = b*(a+b+c-d') := by grind
end Circle

/-! Widths are defined even on infinite subsets. Finiteness is required only
of the weighted family of cuts. -/
variable {S : Type}
abbrev Region (S : Type) := S → Prop
def union (A B : Region S) : Region S := fun x => A x ∨ B x
def inter (A B : Region S) : Region S := fun x => A x ∧ B x
def Overlap (A B : Region S) := ∃ x, A x ∧ B x

structure Cut (S : Type) where
  side : S → Bool
  weight : Rat
  nonneg : 0 ≤ weight

namespace Cut
open scoped Classical

def Splits (c : Cut S) (A : Region S) :=
  ∃ x y, A x ∧ A y ∧ c.side x ≠ c.side y

noncomputable def cost (c : Cut S) (A : Region S) := if c.Splits A then c.weight else 0

/-- The common part stays intact, and both exclusive parts reach across the cut. -/
def Cross (c : Cut S) (A B : Region S) :=
  c.Splits A ∧ c.Splits B ∧ ¬c.Splits (inter A B)

/-- The opposite defect, possible only for disjoint sets. -/
def Bridge (c : Cut S) (A B : Region S) :=
  c.Splits (union A B) ∧ ¬c.Splits A ∧ ¬c.Splits B

theorem splits_mono {c : Cut S} {A B : Region S} (h : ∀ x, A x → B x)
    (s : c.Splits A) : c.Splits B := by
  obtain ⟨x,y,hx,hy,e⟩ := s
  exact ⟨x,y,h x hx,h y hy,e⟩

theorem cost_mono (c : Cut S) {A B : Region S} (h : ∀ x, A x → B x) :
    c.cost A ≤ c.cost B := by
  have := c.nonneg
  have := splits_mono (c := c) h
  unfold cost
  split <;> split <;> grind

theorem no_bridge (c : Cut S) {A B : Region S} (h : Overlap A B) : ¬c.Bridge A B := by
  obtain ⟨z,za,zb⟩ := h
  rintro ⟨⟨x,y,hx,hy,e⟩,ha,hb⟩
  have same (u) (hu : union A B u) : c.side u = c.side z := by
    apply Classical.byContradiction
    intro ne
    exact hu.elim (fun a => ha ⟨u,z,a,za,ne⟩) (fun b => hb ⟨u,z,b,zb,ne⟩)
  exact e ((same x hx).trans (same y hy).symm)

theorem cross_iff (c : Cut S) {A B : Region S} {z : S} (ha : A z) (hb : B z) :
    c.Cross A B ↔ (∀ w, A w → B w → c.side w = c.side z) ∧
      (∃ x, A x ∧ ¬B x ∧ c.side x ≠ c.side z) ∧
      (∃ y, B y ∧ ¬A y ∧ c.side y ≠ c.side z) := by
  have witness (D : Region S) (h : c.Splits D) : ∃ x, D x ∧ c.side x ≠ c.side z := by
    obtain ⟨x,y,hx,hy,e⟩ := h
    by_cases he : c.side x = c.side z
    · exact ⟨y,hy,by grind⟩
    exact ⟨x,hx,he⟩
  constructor
  · rintro ⟨p,q,r⟩
    have same (w) (a : A w) (b : B w) : c.side w = c.side z :=
      Classical.byContradiction fun ne => r ⟨w,z,⟨a,b⟩,⟨ha,hb⟩,ne⟩
    obtain ⟨x,hx,ex⟩ := witness A p
    obtain ⟨y,hy,ey⟩ := witness B q
    exact ⟨same,⟨x,hx,fun h => ex (same x hx h),ex⟩,⟨y,hy,fun h => ey (same y h hy),ey⟩⟩
  · rintro ⟨same,⟨x,hx,_,ex⟩,⟨y,hy,_,ey⟩⟩
    refine ⟨⟨x,z,hx,ha,ex⟩,⟨y,z,hy,hb,ey⟩,?_⟩
    rintro ⟨u,v,hu,hv,e⟩
    exact e ((same u hu.1 hu.2).trans (same v hv.1 hv.2).symm)

noncomputable def charge (c : Cut S) (p : Cut S → Prop) := if p c then c.weight else 0

theorem balance (c : Cut S) (A B : Region S) :
    c.cost (union A B) + c.cost (inter A B) + c.charge (Cross · A B) =
      c.cost A + c.cost B + c.charge (Bridge · A B) := by
  have h₁ := splits_mono (c := c) (A := inter A B) (B := A) fun _ h => h.1
  have h₂ := splits_mono (c := c) (A := inter A B) (B := B) fun _ h => h.2
  have h₃ := splits_mono (c := c) (A := A) (B := union A B) fun _ h => Or.inl h
  have h₄ := splits_mono (c := c) (A := B) (B := union A B) fun _ h => Or.inr h
  unfold cost charge Cross Bridge
  grind
end Cut

noncomputable def W (cs : List (Cut S)) (A : Region S) := (cs.map (·.cost A)).sum
noncomputable def mass (cs : List (Cut S)) (p : Cut S → Prop) := (cs.map (·.charge p)).sum

theorem W_mono (cs : List (Cut S)) {A B : Region S} (h : ∀ x, A x → B x) :
    W cs A ≤ W cs B := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    have := c.cost_mono h
    simp only [W, List.map_cons, List.sum_cons] at *
    grind

theorem W_balance (cs : List (Cut S)) (A B : Region S) :
    W cs (union A B) + W cs (inter A B) + mass cs (Cut.Cross · A B) =
      W cs A + W cs B + mass cs (Cut.Bridge · A B) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have := c.balance A B
    simp only [W,mass,List.map_cons,List.sum_cons] at *
    grind

theorem mass_nonneg (cs : List (Cut S)) (p : Cut S → Prop) : 0 ≤ mass cs p := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    have := c.nonneg
    simp only [mass,List.map_cons,List.sum_cons,Cut.charge] at *
    split <;> grind

theorem mass_zero (cs : List (Cut S)) (p : Cut S → Prop) :
    mass cs p = 0 ↔ ∀ c ∈ cs, 0 < c.weight → ¬p c := by
  induction cs with
  | nil => simp [mass]
  | cons c cs ih =>
    have h := mass_nonneg cs p
    have := c.nonneg
    change c.charge p + mass cs p = 0 ↔ _
    rw [List.forall_mem_cons, ← ih]
    unfold Cut.charge
    split <;> grind

theorem W_intersecting (cs : List (Cut S)) {A B : Region S} (h : Overlap A B) :
    W cs (union A B) + W cs (inter A B) + mass cs (Cut.Cross · A B) = W cs A + W cs B := by
  have e := W_balance cs A B
  rw [(mass_zero _ _).mpr (fun c _ _ => c.no_bridge h), Rat.add_zero] at e
  exact e

theorem W_submodular (cs : List (Cut S)) {A B : Region S} (h : Overlap A B) :
    W cs (union A B) + W cs (inter A B) ≤ W cs A + W cs B := by
  have := W_intersecting cs h
  have := mass_nonneg cs (Cut.Cross · A B)
  grind

theorem W_equality_iff (cs : List (Cut S)) {A B : Region S} (h : Overlap A B) :
    W cs (union A B) + W cs (inter A B) = W cs A + W cs B ↔
      ∀ c ∈ cs, 0 < c.weight → ¬c.Cross A B := by
  have := W_intersecting cs h
  rw [← mass_zero cs (Cut.Cross · A B)]
  grind

theorem W_equality_general (cs : List (Cut S)) (A B : Region S) :
    W cs (union A B) + W cs (inter A B) = W cs A + W cs B ↔
      mass cs (Cut.Cross · A B) = mass cs (Cut.Bridge · A B) := by
  have := W_balance cs A B
  grind

/-- Opposite singletons disprove unrestricted submodularity. -/
theorem disjoint_counterexample :
    ∃ (cs : List (Cut Bool)) (A B : Region Bool), ¬Overlap A B ∧
      W cs A + W cs B < W cs (union A B) + W cs (inter A B) := by
  let c : Cut Bool := ⟨id, 1, by decide⟩
  let A : Region Bool := fun x => x = false
  let B : Region Bool := fun x => x = true
  have h : c.Splits (union A B) :=
    ⟨false,true,Or.inl rfl,Or.inr rfl,by decide⟩
  have ha : ¬c.Splits A := by simp [Cut.Splits,A]
  have hb : ¬c.Splits B := by simp [Cut.Splits,B]
  have hi : ¬c.Splits (inter A B) :=
    fun e => ha (Cut.splits_mono (fun _ r => r.1) e)
  refine ⟨[c],A,B,by simp [Overlap,A,B],?_⟩
  simp only [W,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Cut.cost,
    h,ha,hb,hi,ite_true,ite_false,Rat.add_zero]
  change (0 : Rat) < 1; decide

end ATG.Geometry
