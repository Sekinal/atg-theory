import Std

/-! Chapter XXVII. Integer slopes, intersection on finite graphs and a
four-site test in an apartment. Edges are listed once, in either order. -/
namespace ATG.Arithmetic.BerkovichSkeleton

abbrev Potential := Nat → Int
abbrev Edges := List (Nat × Nat)

/-- Sum of outgoing differences, including repeated neighbors. -/
def lap (f : Potential) (x : Nat) : List Nat → Int
  | [] => 0
  | y :: ys => (f y - f x) + lap f x ys

theorem lap_mono_at (f g : Potential) (x : Nat) (ys : List Nat)
    (hx : f x = g x) (hy : ∀ y ∈ ys, f y ≤ g y) :
    lap f x ys ≤ lap g x ys := by
  induction ys with
  | nil => simp [lap]
  | cons y ys ih =>
    have ht := ih (fun z hz => hy z (List.mem_cons_of_mem y hz))
    have hh := hy y (by simp)
    simp only [lap]
    omega

/-- Equality at a contact point forces equality on the entire star. -/
theorem lap_contact (f g : Potential) (x : Nat) (ys : List Nat)
    (hx : f x = g x) (hy : ∀ y ∈ ys, f y ≤ g y) :
    lap f x ys = lap g x ys ↔ ∀ y ∈ ys, f y = g y := by
  induction ys with
  | nil => simp [lap]
  | cons y ys ih =>
    have tail := fun z (hz : z ∈ ys) => hy z (List.mem_cons_of_mem y hz)
    have ht := lap_mono_at f g x ys hx tail
    have hh := hy y (by simp)
    rw [List.forall_mem_cons, ← ih tail, lap, lap]
    omega

theorem max_subharmonic (f g : Potential) (x : Nat) (ys : List Nat)
    (hf : 0 ≤ lap f x ys) (hg : 0 ≤ lap g x ys) :
    0 ≤ lap (fun y => max (f y) (g y)) x ys := by
  by_cases h : f x ≤ g x
  · exact Int.le_trans hg (lap_mono_at g (fun y => max (f y) (g y)) x ys (by omega)
      (fun _ _ => by omega))
  · exact Int.le_trans hf (lap_mono_at f (fun y => max (f y) (g y)) x ys (by omega)
      (fun _ _ => by omega))

/-- The parent slope is minus the number in the whole disc. -/
theorem root_harmonic (parent : Nat) (children : List Nat)
    (partition : parent = children.sum) :
    (children.map (fun n : Nat => (n : Int))).sum - (parent : Int) = 0 := by
  subst parent
  induction children with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

def thermal (φ ψ : Potential) (x : Nat) : Int := 2 * φ x - ψ x

/-- Both products in ad - bc have order at least twice the entry minimum. -/
theorem thermal_nonnegative (φ ψ : Potential) (x : Nat) (a b c d : Int)
    (ha : -φ x ≤ a) (hb : -φ x ≤ b) (hc : -φ x ≤ c) (hd : -φ x ≤ d)
    (det : min (a + d) (b + c) ≤ -ψ x) : 0 ≤ thermal φ ψ x := by
  unfold thermal
  omega

theorem thermal_lap (φ ψ : Potential) (x : Nat) (ys : List Nat) :
    lap (thermal φ ψ) x ys = 2 * lap φ x ys - lap ψ x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [lap, ih, thermal]
    omega

theorem thermal_subharmonic (φ ψ : Potential) (x : Nat) (ys : List Nat)
    (hφ : 0 ≤ lap φ x ys) (hψ : lap ψ x ys = 0) :
    lap (thermal φ ψ) x ys = 2 * lap φ x ys ∧ 0 ≤ lap (thermal φ ψ) x ys := by
  rw [thermal_lap, hψ]
  omega

/-- Each endpoint contributes once. A loop gives two zero slopes. -/
def neighbors (x : Nat) : Edges → List Nat
  | [] => []
  | (u,v) :: es =>
    (if x = u then [v] else []) ++ (if x = v then [u] else []) ++ neighbors x es

def delta (E : Edges) (g : Potential) (x : Nat) := lap g x (neighbors x E)

private def point (u : Nat) (a : Int) (x : Nat) := if x = u then a else 0

private theorem delta_cons (u v : Nat) (es : Edges) (g : Potential) :
    delta ((u,v) :: es) g = fun x =>
      point u (g v - g u) x + point v (g u - g v) x + delta es g x := by
  funext x
  simp only [delta, neighbors, point]
  split <;> split <;> simp_all [lap]

/-- The vertex sum ∑ x ∈ V, f(x) g(x). -/
def dot (V : List Nat) (f g : Potential) := (V.map (fun x => f x * g x)).sum

private theorem dot_add (V : List Nat) (f g h : Potential) :
    dot V f (fun x => g x + h x) = dot V f g + dot V f h := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
    unfold dot at *
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.mul_add]
    omega

private theorem dot_point (V : List Nat) (nd : V.Nodup) (f : Potential) (u : Nat) (a : Int) :
    dot V f (point u a) = if u ∈ V then f u * a else 0 := by
  induction V with
  | nil => simp [dot]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
    change f x * point u a x + dot xs f (point u a) = _
    rw [ih ht]
    by_cases h : x = u
    · subst x
      simp [point, hx]
    · simp [point, h, Ne.symm h]

/-- A finite integration region V may cut any of the edges in E. -/
def edgeFlux (V : List Nat) (f g : Potential) (e : Nat × Nat) : Int :=
  (if e.1 ∈ V then f e.1 * (g e.2 - g e.1) else 0) +
  (if e.2 ∈ V then f e.2 * (g e.1 - g e.2) else 0)

theorem sum_by_edges (E : Edges) (V : List Nat) (nd : V.Nodup) (f g : Potential) :
    dot V f (delta E g) = (E.map (edgeFlux V f g)).sum := by
  induction E with
  | nil =>
    induction V with
    | nil => rfl
    | cons x xs ih =>
      change f x * 0 + dot xs f (delta [] g) = _
      rw [ih (List.nodup_cons.mp nd).2, Int.mul_zero, Int.zero_add]
      rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [delta_cons, dot_add, dot_add, dot_point V nd, dot_point V nd, ih]
    rfl

/-- Exactly one endpoint inside V, with the slope read from inside. -/
def outward (V : List Nat) (g : Potential) (e : Nat × Nat) : Int :=
  if e.1 ∈ V then (if e.2 ∈ V then 0 else g e.2 - g e.1)
  else (if e.2 ∈ V then g e.1 - g e.2 else 0)

/-- For an infinite tree take E to contain all edges incident to V. -/
theorem outward_flux (E : Edges) (V : List Nat) (nd : V.Nodup) (g : Potential) :
    (V.map (delta E g)).sum = (E.map (outward V g)).sum := by
  have he : edgeFlux V (fun _ => 1) g = outward V g := by
    funext e
    unfold edgeFlux outward
    split <;> split <;> simp <;> omega
  simpa [he, dot] using sum_by_edges E V nd (fun _ => 1) g

def energy (E : Edges) (f g : Potential) :=
  (E.map (fun e => (f e.1 - f e.2) * (g e.1 - g e.2))).sum

/-- V lists the vertices once and may include any isolated vertices. -/
theorem dirichlet_identity (E : Edges) (V : List Nat) (nd : V.Nodup)
    (covers : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (f g : Potential) :
    energy E f g = dot V f (fun x => -delta E g x) := by
  have neg (V : List Nat) (h : Potential) : dot V f (fun x => -h x) = -dot V f h := by
    unfold dot
    induction V with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Int.mul_neg]
      omega
  rw [neg, sum_by_edges E V nd]
  induction E with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hu,hv⟩ := covers e (by simp)
    have ht := ih (fun a ha => covers a (List.mem_cons_of_mem e ha))
    change (f e.1 - f e.2) * (g e.1 - g e.2) + energy es f g =
      -(edgeFlux V f g e + (es.map (edgeFlux V f g)).sum)
    rw [ht]
    simp only [edgeFlux, hu, hv, ↓reduceIte]
    grind

theorem green_symmetry (E : Edges) (V : List Nat) (nd : V.Nodup)
    (covers : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (f g : Potential) :
    dot V f (delta E g) = dot V g (delta E f) := by
  rw [sum_by_edges E V nd, sum_by_edges E V nd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨hu,hv⟩ := covers e he
  simp only [edgeFlux, hu, hv, ↓reduceIte]
  grind

/-- Exponents relative to the third coordinate, fixed at zero. -/
abbrev Site := Int × Int

def hexDist (a b : Site) : Int :=
  let u := a.1 - b.1
  let v := a.2 - b.2
  max (max u v) 0 - min (min u v) 0

theorem apartment_four_point :
    let a : Site := (0,0)
    let b : Site := (1,0)
    let c : Site := (1,1)
    let d : Site := (0,1)
    hexDist b d + hexDist a c >
      max (hexDist a b + hexDist c d) (hexDist a d + hexDist b c) := by
  decide

end ATG.Arithmetic.BerkovichSkeleton
