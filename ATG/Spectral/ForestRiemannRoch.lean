import Std

namespace ATG.Spectral.ForestRiemannRoch
abbrev Edge := Nat → Nat → Int

-- User supplies entries for i < j.
def sym (b : Edge) (i j : Nat) := b (min i j) (max i j)

def walk (a : Edge) (root : Nat) : Nat → List Nat → Int
  | i, [] => a i root
  | i, j :: js => -(a i j * walk a root j js)

def Forest (a : Edge) : Prop :=
  ∀ i j k js, (i :: j :: k :: js).Nodup →
    walk a i i (j :: k :: js) = 0

def routes : Nat → List Nat → List (List Nat × List Nat)
  | 0, s => [([], s)]
  | n+1, s => ([], s) :: s.flatMap fun j =>
      (routes n (s.erase j)).map fun p => (j :: p.1, p.2)

def long (a : Edge) (i : Nat) : List Nat → Int
  | j :: k :: js =>
    if (i :: j :: k :: js).Nodup then walk a i i (j :: k :: js) else 0
  | _ => 0

def det (w : Nat → Int) (a : Edge) : Nat → List Nat → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, i :: s =>
    w i * det w a n s -
    (s.map fun j => a i j * a j i * det w a n (s.erase j)).sum +
    ((routes n s).map fun p => long a i p.1 * det w a n p.2).sum

def matching (w : Nat → Int) (E : Edge) : Nat → List Nat → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, i :: s =>
    w i * matching w E n s -
    (s.map fun j => E i j * matching w E n (s.erase j)).sum

def energy (a : Edge) : Edge := fun i j => a i j * a i j

theorem forest_det (w : Nat → Int) (a : Edge)
    (hs : ∀ i j, a j i = a i j) (hf : Forest a) (n : Nat) (s : List Nat) :
    det w a n s = matching w (energy a) n s := by
  have hz (i : Nat) (l : List Nat) : long a i l = 0 := by
    match l with
    | [] | [_] => rfl
    | j :: k :: js => simp only [long]; split <;> first | exact hf _ _ _ _ ‹_› | rfl
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons i s =>
      have pair (j : Nat) : a i j * a j i = energy a i j := by
        unfold energy
        rw [hs i j]
      have zs (l : List (List Nat × List Nat)) :
          (l.map fun _ => (0 : Int)).sum = 0 := by
        induction l <;> simp_all only [List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons, Int.zero_add]
      simp [det, matching, ih, pair, hz, zs]

def tri (x y z : Int) : Edge
  | 0, 1 => x
  | 1, 2 => y
  | 0, 2 => z
  | _, _ => 0

def sq (x y z u : Int) : Edge
  | 0, 1 => x
  | 1, 2 => y
  | 2, 3 => z
  | 0, 3 => u
  | _, _ => 0

def defect (w : Nat → Int) (b : Edge) (s : List Nat) :=
  det w (sym b) s.length s - matching w (energy (sym b)) s.length s

set_option maxHeartbeats 2000000 in
theorem triangle (w : Nat → Int) (x y z : Int) :
    defect w (tri x y z) [0,1,2] = 2*x*y*z := by
  simp [defect, det, matching, energy, routes, long, walk, sym, tri, List.erase,
    List.Nodup, Nat.min_def]
  grind

set_option maxHeartbeats 2000000 in
theorem square (w : Nat → Int) (x y z u : Int) :
    defect w (sq x y z u) [0,1,2,3] = -2*x*y*z*u := by
  simp [defect, det, matching, energy, routes, long, walk, sym, sq, List.erase,
    List.Nodup, Nat.min_def]
  grind
theorem signed (w : Nat → Int) (a b : Edge)
    (sa : ∀ i j, a j i = a i j) (sb : ∀ i j, b j i = b i j)
    (ha : Forest a) (hb : Forest b) (h : energy a = energy b)
    (s : List Nat) : det w a s.length s = det w b s.length s := by
  rw [forest_det w a sa ha, forest_det w b sb hb, h]

namespace Prices
abbrev Label (w : Nat) := Fin (2^w)
structure Term (w : Nat) where
  u : Nat
  v : Nat
  cap : u + v ≤ w
  t : Fin 4 → Label w → Label u → Label v → Int
  small : ∀ r x i j, (t r x i j).natAbs ≤ 2^w

def total (n : Nat) (f : Fin n → Int) := (List.ofFn f).sum

def contract {w} (q : Term w) (x y z t : Label w) : Int :=
  total _ fun i => total _ fun j => total _ fun a => total _ fun b =>
    q.t 0 x i b * q.t 1 y i a * q.t 2 z j a * q.t 3 t j b

def Resolution (m : Nat) : Prop :=
  ∀ D : Nat, 0 < D → ∃ W : Nat, ∀ w ≥ W, ∃ l : List (Term w),
    l.length ≤ 2^(w/D) ∧ ∀ x y z t : Label w,
      ((l.map fun q => contract q x y z t).sum -
        (if x = z ∧ y = t then 1 else 0)) % (m : Int) = 0

def NonTree {R : Type} [Add R] [Max R] [LT R] (d : Fin 4 → Fin 4 → R) :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

-- One residue flavor. The analytic and combinatorial inputs are fields.
structure Inputs (m : Nat) (P R : Type) [Add R] [Max R] [LT R] where
  d : P → Fin 4 → Fin 4 → R
  span : Prop
  patch : Prop
  compress : Prop
  phase : Prop
  recut : Prop
  buy : (∀ p, ¬ NonTree (d p)) → span
  table : span → Resolution m
  straighten : Resolution m → patch
  expand : patch → compress
  first : compress → phase
  second : compress → recut
  diagonal : phase → recut → False

variable {m : Nat} {P R : Type} [Add R] [Max R] [LT R] (h : Inputs m P R)

theorem no_patch : ¬ h.patch := fun hp =>
  h.diagonal (h.first (h.expand hp)) (h.second (h.expand hp))

theorem impossible (r : Resolution m) (data : Inputs m P R) : False :=
  no_patch data (data.straighten r)

theorem non_tree : ∃ p, NonTree (h.d p) := by
  apply Classical.byContradiction
  intro no
  exact impossible (h.table (h.buy (fun p hp => no ⟨p, hp⟩))) h

end Prices
end ATG.Spectral.ForestRiemannRoch
