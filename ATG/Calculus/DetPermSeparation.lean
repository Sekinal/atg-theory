import ATG.Core.SliceRankSeparation

/-! Signed permutation tensors. A single alternating block flattening tests
both diagonal restrictions. The entropy certificate uses the same six words. -/
namespace ATG.Calculus.DetPermSeparation

open ATG.Core TensorSemiring ConstructivePrice SliceRankSeparation
set_option maxHeartbeats 2000000

abbrev I := Fin 3
abbrev Cube := I → I → I → Rat

def perm (i j k : I) : Rat := if i ≠ j ∧ j ≠ k ∧ k ≠ i then 1 else 0

def det (i j k : I) : Rat :=
  if (i.val + 1) % 3 = j.val then perm i j k else -perm i j k

def cubeTen (T : Cube) : Ten 3 := ⟨fun _ => 3, fun x => T (x 0) (x 1) (x 2)⟩

def tenPerm3 := cubeTen perm
def tenDet3 := cubeTen det

/-- Reduction of the integral entries to their representatives in {0,1}. -/
theorem char2_collapse : ∀ i j k : I,
    (at3 tenDet3 i j k).den = 1 ∧ (at3 tenPerm3 i j k).den = 1 ∧
    (at3 tenDet3 i j k).num % 2 = (at3 tenPerm3 i j k).num % 2 := by decide +kernel

private theorem swap {X Y : Type} (l : List X) (s : List Y) (f : X → Y → Rat) :
    (total l fun x => total s (f x)) = total s (fun y => total l fun x => f x y) := by
  induction l with
  | nil => exact (total_zero (by intros; rfl)).symm
  | cons a l ih => simp only [total_cons, ih, total_add]

private theorem right {X : Type} (l : List X) (f : X → Rat) (c : Rat) :
    total l f * c = total l (fun z => f z * c) := by
  rw [Rat.mul_comm, ← total_scale]
  congr 1; funext; apply Rat.mul_comm

private theorem diagEval {r : Nat} (f : Coord (natTen (k := 3) r).dim → Rat) :
    mass (natTen r) f = total (List.finRange r) (fun j => f (fun _ => j)) := by
  unfold mass natTen
  dsimp only
  simp only [right]
  rw [swap]
  change total (List.finRange r) _ = _
  congr 1
  funext j
  rw [total_single Indices.nodup (Indices.complete (fun _ : I => j))
    (by intro y _ h; simp [delta,h])]
  simp [delta]

private def cp {r : Nat} (A : I → I → Fin r → Rat) (l : List (Fin r)) : Cube :=
  fun i j k => total l fun t => A 0 i t * (A 1 j t * A 2 k t)

private theorem cp_iff (T : Cube) (r : Nat) :
    Restr (cubeTen T) (natTen r) ↔
      ∃ A : I → I → Fin r → Rat, ∀ i j k, T i j k = cp A (List.finRange r) i j k := by
  have eq (A : I → I → Fin r → Rat) (x : I → I) :
      mass (natTen r) (action (d := fun _ : I => 3) A x) =
      cp A (List.finRange r) (x 0) (x 1) (x 2) := by
    rw [diagEval]
    congr 1
    funext t
    change A 0 (x 0) t * (A 1 (x 1) t * (A 2 (x 2) t * 1)) = _
    rw [Rat.mul_one]
  constructor
  · rintro ⟨A,h⟩
    exact ⟨A, fun i j k => (h (triple i j k)).trans (eq A _)⟩
  · rintro ⟨A,h⟩
    exact ⟨A, fun x => (h _ _ _).trans (eq A x).symm⟩

private def vec (a b c : Rat) : I → Rat
  | 0 => a
  | 1 => b
  | 2 => c

private def glynn (s i : I) (t : Fin 4) : Rat :=
  let a : Rat := if t.val < 2 then 1 else -1
  let b : Rat := if t.val % 2 = 0 then 1 else -1
  (if s = 0 then a*b/4 else 1) * vec 1 a b i

theorem perm3_rank_le_4 : Restr tenPerm3 (natTen 4) :=
  (cp_iff perm 4).mpr ⟨glynn, by decide +kernel⟩

/-- Columns indexed by U, Uᵀ, V, Vᵀ, Z of VII, Theorem 2. -/
private def five (s i : I) (t : Fin 5) : Rat :=
  let a := vec 1 0 0
  let b := vec 0 1 0
  let c := vec 0 0 1
  let d := vec 1 1 1
  match t with
  | 0 => vec (d i) (a i) (b i) s
  | 1 => vec (-c i) (b i) (a i) s
  | 2 => vec (b i) (c i) (d i) s
  | 3 => vec (a i) (d i) (c i) s
  | 4 => vec (vec (-1) (-1) 0 i) (vec 1 0 1 i) (vec 0 1 1 i) s

theorem det3_rank_le_5 : Restr tenDet3 (natTen 5) :=
  (cp_iff det 5).mpr ⟨five, by decide +kernel⟩

/- Strassen's 3-slice block matrix. Each simple tensor contributes a
decomposable two-form tensored with an outer product. -/
private abbrev Grid := I × I
private def skew (a : I → Rat) : Mat I I
  | 0 => vec 0 (a 2) (-a 1)
  | 1 => vec (-a 2) 0 (a 0)
  | 2 => vec (a 1) (-a 0) 0

private def block (T : Cube) : Mat Grid Grid :=
  fun x y => skew (fun i => T i x.2 y.2) x.1 y.1

private theorem wedge (a : I → Rat) :
    ∃ u v : I → Rat, ∀ i j, skew a i j = u i * v j - v i * u j := by
  by_cases h : a 2 = 0
  · refine ⟨vec (-a 1) (a 0) 0, vec 0 0 1, ?_⟩
    intro i j
    match i, j with
    | 0,0 | 0,1 | 0,2 | 1,0 | 1,1 | 1,2 | 2,0 | 2,1 | 2,2 =>
      simp [skew, vec, h] <;> grind
  · refine ⟨vec (a 2) 0 (-a 0), vec 0 1 (-(a 1 / a 2)), ?_⟩
    have e : a 1 / a 2 * a 2 = a 1 := Rat.div_mul_cancel h
    intro i j
    match i, j with
    | 0,0 | 0,1 | 0,2 | 1,0 | 1,1 | 1,2 | 2,0 | 2,1 | 2,2 =>
      simp [skew, vec] <;> grind

private theorem skew_add (a b : I → Rat) (c : Rat) (i j : I) :
    skew (fun k => a k * c + b k) i j = skew a i j * c + skew b i j := by
  match i, j with
  | 0,0 | 0,1 | 0,2 | 1,0 | 1,1 | 1,2 | 2,0 | 2,1 | 2,2 =>
    simp [skew, vec] <;> grind

private theorem block_cp {r : Nat} (A : I → I → Fin r → Rat) (l : List (Fin r)) :
    HasFactorization (block (cp A l)) (l.length * 2) := by
  induction l with
  | nil =>
    apply HasFactorization.zero
    have hz : ∀ i j, skew (fun _ => 0) i j = 0 := by decide
    exact fun x y => hz x.1 y.1
  | cons t l ih =>
    obtain ⟨u,v,h⟩ := wedge (fun i => A 0 i t)
    rw [List.length_cons, Nat.succ_mul]
    let L (w : I → Rat) (x : Grid) := w x.1 * A 1 x.2 t
    let R (w : I → Rat) (y : Grid) := w y.1 * A 2 y.2 t
    refine .add (L u) (R v) ?_ (.add (fun x => -L v x) (R u) (fun _ _ => rfl) ih)
    intro x y
    simp only [block, cp, total_cons, skew_add, h, L, R]
    grind

private theorem block_bound {T : Cube} {r : Nat} (h : Restr (cubeTen T) (natTen r)) :
    HasFactorization (block T) (r*2) := by
  obtain ⟨A,e⟩ := (cp_iff T r).mp h
  rw [show T = cp A (List.finRange r) from funext fun i => funext fun j => funext (e i j)]
  simpa only [List.length_finRange] using block_cp A (List.finRange r)

/-- A left inverse on selected columns certifies the lower bound. -/
private theorem minor {n r : Nat} {B : Mat Grid Grid}
    (f : HasFactorization B r) (col : Fin n → Grid)
    (row : Fin n → (Grid → Rat) → Rat)
    (lin : ∀ i u v c, row i (fun x => u x * c + v x) = row i u * c + row i v)
    (unit : ∀ i j, row i (fun x => B x (col j)) = delta i j) : n ≤ r := by
  suffices aux : HasFactorization (fun i j => row i (fun x => B x (col j))) r by
    have e := identity_minor (fun i j => row i (fun x => B x (col j))) id unit
    exact e ▸ (pivots _).lower aux
  clear unit
  induction f with
  | zero h =>
    apply HasFactorization.zero
    intro i j
    simp only [h]
    have e := lin i (fun _ => 0) (fun _ => 0) 1
    simp only [Rat.mul_one, Rat.add_zero] at e
    grind
  | add u v e _ ih =>
    exact .add (fun i => row i u) (fun j => v (col j))
      (fun i j => by simp only [e,lin]) ih

private def idx {n : Nat} (t : Fin n) : Grid :=
  (Fin.ofNat 3 (t.val / 3), Fin.ofNat 3 (t.val % 3))

/-- Remove (2,2). The remaining permanent block is a signed permutation. -/
private def pCol (j : Fin 8) : Grid :=
  if j = 0 then (1,1) else if j = 4 then (0,0) else (idx j).swap

private def pRow (i : Fin 8) (u : Grid → Rat) :=
  block perm (idx i) (pCol i) * u (idx i)

theorem perm3_not_rank_3 : ¬ Restr tenPerm3 (natTen 3) := by
  intro h
  have b := minor (block_bound (T := perm) h) pCol pRow
    (by intros; unfold pRow; grind) (by decide +kernel)
  omega

/-- On diagonal positions invert J-I by J/2-I. Off diagonal use negative transpose. -/
private def dRow (i : Fin 9) (u : Grid → Rat) :=
  if (idx i).1 = (idx i).2 then
    (1/2 : Rat) * (u (0,0) + u (1,1) + u (2,2)) - u (idx i)
  else -u (idx i).swap

theorem det3_not_rank_4 : ¬ Restr tenDet3 (natTen 4) := by
  intro h
  have b := minor (block_bound (T := det) h) idx dRow
    (by intros; unfold dRow; split <;> grind) (by decide +kernel)
  omega

theorem perm3_rank_eq_4 : Restr tenPerm3 (natTen 4) ∧ ¬ Restr tenPerm3 (natTen 3) :=
  ⟨perm3_rank_le_4, perm3_not_rank_3⟩

theorem det3_rank_eq_5 : Restr tenDet3 (natTen 5) ∧ ¬ Restr tenDet3 (natTen 4) :=
  ⟨det3_rank_le_5, det3_not_rank_4⟩

private theorem slices {T : Cube}
    (tight : ∀ i j k, T i j k ≠ 0 → i.val + j.val + k.val + 1 = 4)
    (h0 : T 0 1 2 ≠ 0) (h1 : T 1 2 0 ≠ 0) (h2 : T 2 0 1 ≠ 0) :
    HasSliceDecomp (cubeTen T) 3 ∧ ¬ HasSliceDecomp (cubeTen T) 2 := by
  constructor
  · exact sliceDecomp_cover (T := cubeTen T) (fun _ => true) (fun _ => false)
      (fun _ => false) (fun _ _ => Or.inl rfl)
  intro d
  obtain ⟨p,q,s,cover,b⟩ := tight_cover (n := 4) d (fun x => tight (x 0) (x 1) (x 2))
  let Q := fun j : Nat => (j+2)%3
  let S := fun j : Nat => (j+1)%3
  have c (i j k : I) (nz : T i j k ≠ 0) (e : Q j = i.val) (f : S k = i.val) :
      i.val ∈ p ++ q.map Q ++ s.map S := by
    rw [List.mem_append,List.mem_append]
    rcases cover (triple i j k) nz with a|a|a
    · exact Or.inl (Or.inl a)
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨_,a,e⟩))
    · exact Or.inr (List.mem_map.mpr ⟨_,a,f⟩)
  have sub : [0,1,2] ⊆ p ++ q.map Q ++ s.map S := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact c _ _ _ h0 rfl rfl
    · exact c _ _ _ h1 rfl rfl
    · exact c _ _ _ h2 rfl rfl
  have lb := List.Nodup.length_le_of_subset (by decide) sub
  simp only [List.length_cons,List.length_nil,List.length_append,List.length_map] at lb
  omega

theorem perm3_slice_rank_3 :
    HasSliceDecomp tenPerm3 3 ∧ ¬ HasSliceDecomp tenPerm3 2 :=
  slices (T := perm) (by decide +kernel) (by decide) (by decide) (by decide)

theorem det3_slice_rank_3 :
    HasSliceDecomp tenDet3 3 ∧ ¬ HasSliceDecomp tenDet3 2 :=
  slices (T := det) (by decide +kernel) (by decide) (by decide) (by decide)

theorem det3_perm3_exact_slice_rank_3 :
    (HasSliceDecomp tenDet3 3 ∧ ¬ HasSliceDecomp tenDet3 2) ∧
    (HasSliceDecomp tenPerm3 3 ∧ ¬ HasSliceDecomp tenPerm3 2) :=
  ⟨det3_slice_rank_3, perm3_slice_rank_3⟩

/- A full outgoing diagonal would give three invertible coordinate changes.
Here the columns are vectors in the output alphabet. -/
private abbrev V := I → Rat
private def dot (u v : V) := total elems fun i => u i * v i
private def cross (u v : V) : V :=
  vec (u 1*v 2-u 2*v 1) (u 2*v 0-u 0*v 2) (u 0*v 1-u 1*v 0)

private theorem dots (u v : V) :
    dot u v = u 0*v 0 + (u 1*v 1 + (u 2*v 2 + 0)) := rfl

private theorem cyclic (u v w : V) : dot (cross u v) w = dot (cross v w) u := by
  simp [dots,cross,vec]
  grind

private theorem perp (u v : V) : dot (cross u v) u = 0 ∧ dot (cross u v) v = 0 := by
  simp [dots,cross,vec]
  grind

/-- A nonzero common annihilator would contradict the full diagonal.
If the scalar triple product vanished, each pairwise cross product would
annihilate all three columns. Applying this argument again to arbitrary
vectors forces the columns to lie in a coordinate plane. -/
private theorem dual (x y z : V)
    (inj : ∀ u, dot u x = 0 → dot u y = 0 → dot u z = 0 → ∀ i, u i = 0) :
    ∃ u, dot u x = 1 ∧ dot u y = 0 ∧ dot u z = 0 := by
  have d : dot (cross y z) x ≠ 0 := by
    intro e
    have a := inj _ e (perp y z).1 (perp y z).2
    have b := inj (cross z x) (perp z x).2 (by rw [← cyclic,e]) (perp z x).1
    have c := inj (cross x y) (perp x y).1 (perp x y).2 (by rw [cyclic,e])
    have f (u : V) : ∀ i, cross u x i = 0 := by
      apply inj _ (perp u x).2
      · rw [cyclic]; simp [dots,Rat.add_zero,c]
      · have rev : dot (cross u x) z = -dot (cross z x) u := by
          simp [dots,cross,vec]
          grind
        rw [rev]; simp [dots,b,Rat.add_zero]
    have sub0 (r : Rat) : r - 0 = r := by grind
    have x0 : x 0 = 0 := by simpa [cross,vec,sub0] using f (vec 0 0 1) 1
    have x1 : x 1 = 0 := by simpa [cross,vec,sub0] using f (vec 1 0 0) 2
    have x2 : x 2 = 0 := by simpa [cross,vec,sub0] using f (vec 0 1 0) 0
    have g (u : V) : ∀ i, cross u y i = 0 := by
      apply inj
      · simp [dots,Rat.add_zero,x0,x1,x2]
      · exact (perp u y).2
      · rw [cyclic]; simp [dots,Rat.add_zero,a]
    have y0 : y 0 = 0 := by simpa [cross,vec,sub0] using g (vec 0 0 1) 1
    have y1 : y 1 = 0 := by simpa [cross,vec,sub0] using g (vec 1 0 0) 2
    have y2 : y 2 = 0 := by simpa [cross,vec,sub0] using g (vec 0 1 0) 0
    have l (u : V) : ∀ i, cross u z i = 0 :=
      inj _ (by simp [dots,Rat.add_zero,x0,x1,x2]) (by simp [dots,Rat.add_zero,y0,y1,y2]) (perp u z).2
    have z0 : z 0 = 0 := by simpa [cross,vec,sub0] using l (vec 0 0 1) 1
    have j := inj (vec 1 0 0) (by simp [dots,Rat.add_zero,vec,x0]) (by simp [dots,Rat.add_zero,vec,y0])
      (by simp [dots,Rat.add_zero,vec,z0]) 0
    exact absurd j (by decide)
  let t := 1 / dot (cross y z) x
  have scale (w : V) : dot (fun i => t * cross y z i) w = t * dot (cross y z) w := by
    simp only [dot,Rat.mul_assoc,total_scale]
  exact ⟨_, (scale x).trans (Rat.div_mul_cancel d),
    by rw [scale,(perp y z).1,Rat.mul_zero], by rw [scale,(perp y z).2,Rat.mul_zero]⟩

private def pull (A : Mat I I) (u : V) : V := fun j => dot u (fun i => A i j)

private theorem onto (A : Mat I I) (h : ∀ u, (∀ j, pull A u j = 0) → ∀ i, u i = 0)
    (a : I) : ∃ u, pull A u = delta a := by
  let f := fun j i => A i j
  match a with
  | 0 =>
    obtain ⟨u,p,q,r⟩ := dual (f 0) (f 1) (f 2) fun u p q r =>
      h u (fun j => match j with | 0 => p | 1 => q | 2 => r)
    exact ⟨u, funext fun j => match j with | 0 => p | 1 => q | 2 => r⟩
  | 1 =>
    obtain ⟨u,p,q,r⟩ := dual (f 1) (f 2) (f 0) fun u p q r =>
      h u (fun j => match j with | 0 => r | 1 => p | 2 => q)
    exact ⟨u, funext fun j => match j with | 0 => r | 1 => p | 2 => q⟩
  | 2 =>
    obtain ⟨u,p,q,r⟩ := dual (f 2) (f 0) (f 1) fun u p q r =>
      h u (fun j => match j with | 0 => q | 1 => r | 2 => p)
    exact ⟨u, funext fun j => match j with | 0 => q | 1 => r | 2 => p⟩

private def tri (T : Cube) (u v w : V) :=
  total (elems (X := Coord (fun _ : I => 3))) fun x => T (x 0) (x 1) (x 2) * (u (x 0) * (v (x 1) * w (x 2)))

private theorem tri_entry (T : Cube) (a b c : I) :
    tri T (delta a) (delta b) (delta c) = T a b c := by
  unfold tri
  rw [total_single Indices.nodup (Indices.complete (triple (d := fun _ : I => 3) a b c)) (by
    intro y _ h
    by_cases p : a = y 0
    · by_cases q : b = y 1
      · have r : c ≠ y 2 := fun r => h (by rw [p,q,r,eta3])
        simp [delta,r]
      · simp [delta,q]
    · simp [delta,p])]
  change T a b c * (delta a a * (delta b b * delta c c)) = _
  simp [delta]

private theorem expand (A : Mat I I) (u : V) (j : I) :
    pull A u j = total elems fun i => u i * A i j := rfl

private theorem transport (T : Cube) (A B C : Mat I I)
    (h : ∀ i j k, tri T (A i) (B j) (C k) = if i = j ∧ j = k then 1 else 0)
    (u v w : V) :
    tri T (pull A u) (pull B v) (pull C w) = total elems fun i => u i * (v i * w i) := by
  have f (j k : I) : tri T (pull A u) (B j) (C k) = u j * (if j = k then 1 else 0) := by
    have g : (total elems fun i => u i * tri T (A i) (B j) (C k)) =
        u j * (if j = k then 1 else 0) := by
      rw [total_single Indices.nodup (Indices.complete j)
        (by intro i _ e; simp [h,e])]
      simp [h]
    rw [← g]
    unfold tri
    simp only [← total_scale]
    rw [swap]
    congr 1; funext x
    simp only [pull,dot,right,← total_scale]
    congr 1; funext; grind
  have g (k : I) : tri T (pull A u) (pull B v) (C k) = v k * u k := by
    have e : (total elems fun j => v j * tri T (pull A u) (B j) (C k)) = v k * u k := by
      rw [total_single Indices.nodup (Indices.complete k)
        (by intro j _ e; simp [f,e])]
      simp [f]
    rw [← e]
    unfold tri
    simp only [← total_scale]
    rw [swap]
    congr 1; funext x
    simp only [expand B v,right,← total_scale]
    congr 1; funext; grind
  have e : (total elems fun k => w k * tri T (pull A u) (pull B v) (C k)) =
      total elems fun i => u i * (v i * w i) := by
    congr 1; funext; rw [g]; grind
  rw [← e]
  unfold tri
  simp only [← total_scale]
  rw [swap]
  congr 1; funext x
  simp only [expand C w,← total_scale]
  congr 1; funext; grind

private theorem full_diag {T : Cube} (h : Restr (natTen 3) (cubeTen T)) :
    Restr (cubeTen T) (natTen 3) := by
  obtain ⟨A,h⟩ := h
  have eq (i j k : I) :
      tri T (A 0 i) (A 1 j) (A 2 k) = if i = j ∧ j = k then 1 else 0 := by
    have g : ∀ a b c : I, at3 (natTen 3) a b c = if a = b ∧ b = c then 1 else 0 := by
      decide +kernel
    rw [← g]
    unfold at3
    rw [h]
    unfold tri mass
    congr 1; funext x
    change _ = T (x 0) (x 1) (x 2) * (A 0 i (x 0) * (A 1 j (x 1) * (A 2 k (x 2) * 1)))
    rw [Rat.mul_one]
  have e := transport T (A 0) (A 1) (A 2) eq
  let one : V := fun _ => 1
  have inj (s : I) (u : V) (z : ∀ j, pull (A s) u j = 0) (i : I) : u i = 0 := by
    match s with
    | 0 =>
      have g := e u (delta i) one
      rw [total_single Indices.nodup (Indices.complete i)
        (by intro j _ hj; simp [delta,Ne.symm hj])] at g
      simpa [tri,z,one,delta,eq_comm,total_zero] using g
    | 1 =>
      have g := e (delta i) u one
      rw [total_single Indices.nodup (Indices.complete i)
        (by intro j _ hj; simp [delta,Ne.symm hj])] at g
      simpa [tri,z,one,delta,eq_comm,total_zero] using g
    | 2 =>
      have g := e (delta i) one u
      rw [total_single Indices.nodup (Indices.complete i)
        (by intro j _ hj; simp [delta,Ne.symm hj])] at g
      simpa [tri,z,one,delta,eq_comm,total_zero] using g
  have ex (s i : I) := onto (A s) (inj s) i
  let B (s i : I) := Classical.choose (ex s i)
  have inv (s i : I) : pull (A s) (B s i) = delta i := Classical.choose_spec (ex s i)
  apply (cp_iff T 3).mpr
  refine ⟨B,fun i j k => ?_⟩
  have g := e (B 0 i) (B 1 j) (B 2 k)
  rw [inv,inv,inv,tri_entry] at g
  exact g

private def rotate (s : I) (i : Fin 2) : I := Fin.ofNat 3 (s.val + i.val)

private theorem two {T : Cube}
    (h : ∀ i j k : Fin 2, T (rotate 0 i) (rotate 1 j) (rotate 2 k) =
      at3 (natTen 2) i j k) : Restr (natTen 2) (cubeTen T) := by
  refine ⟨fun s i => delta (rotate s i), fun x => ?_⟩
  have e := tri_entry T (rotate 0 (x 0)) (rotate 1 (x 1)) (rotate 2 (x 2))
  rw [h,at3,eta3] at e
  rw [← e]
  unfold tri mass
  congr 1; funext y
  let d (s : I) := delta (rotate s (x s)) (y s)
  change _ = T (y 0) (y 1) (y 2) * (d 0 * (d 1 * (d 2 * 1)))
  rw [Rat.mul_one]

theorem perm3_subrank_2 : Restr (natTen 2) tenPerm3 ∧ ¬ Restr (natTen 3) tenPerm3 :=
  ⟨two (T := perm) (by decide +kernel), fun h => perm3_not_rank_3 (full_diag h)⟩

theorem det3_subrank_2 : Restr (natTen 2) tenDet3 ∧ ¬ Restr (natTen 3) tenDet3 :=
  ⟨two (T := det) (by decide +kernel),
   fun h => det3_not_rank_4 ((full_diag h).trans (diagonal_mono (by decide)))⟩

private def mm (A B : Mat I I) : Mat I I := fun i j => total elems fun k => A i k * B k j
private def twiceInverse : Mat I I := fun i j => if i = j then -1 else 1

theorem perm3_commutator :
    let M := fun i => mm twiceInverse (perm i)
    (∀ i j, mm twiceInverse (fun a b => perm 0 a b + perm 1 a b + perm 2 a b) i j =
      2 * delta i j) ∧ mm (M 0) (M 1) 0 2 = 2 ∧ mm (M 1) (M 0) 0 2 = 0 := by
  decide +kernel

/- The path 012,021,120,102,201,210 realizes every even change of signs.
A switch on its next edge fixes the current word and toggles the next. -/
private def sg (b : Bool) : Rat := if b then -1 else 1

def signed3 (a b c d e f : Bool) : Cube :=
  fun i j k => perm i j k * vec (if j = 1 then sg a else sg b)
    (if j = 2 then sg c else sg d) (if j = 0 then sg e else sg f) i

def oddSigns (a b c d e f : Bool) := a ^^ b ^^ c ^^ d ^^ e ^^ f

private def switches (a b c d e f : Bool) : Mat I I :=
  let t := oddSigns a b c d e f
  let p := a ^^ b ^^ t
  let q := p ^^ c ^^ d ^^ t
  fun s i => if s = 0 then vec (sg a) (sg (p ^^ c)) (sg (q ^^ e)) i
    else if s = 1 then vec (sg q) 1 (sg p) i else 1

private theorem switching {T U : Cube} (g : Mat I I)
    (h : ∀ i j k, T i j k = U i j k * (g 0 i * (g 1 j * g 2 k))) :
    Restr (cubeTen T) (cubeTen U) := by
  refine ⟨fun s i j : I => if i = j then g s i else 0, fun x => ?_⟩
  unfold mass
  unfold cubeTen at x ⊢
  dsimp only at x ⊢
  rw [total_single Indices.nodup (Indices.complete x) (by
    intro y _ hy
    change _ * ((if x 0 = y 0 then g 0 (x 0) else 0) *
      ((if x 1 = y 1 then g 1 (x 1) else 0) * ((if x 2 = y 2 then g 2 (x 2) else 0) * 1))) = 0
    have ne : ¬ (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) := by
      rintro ⟨a,b,c⟩
      exact hy (by funext i; match i with | 0 => exact a.symm | 1 => exact b.symm | 2 => exact c.symm)
    split <;> split <;> split <;> grind)]
  change T (x 0) (x 1) (x 2) = U (x 0) (x 1) (x 2) *
    ((if x 0 = x 0 then g 0 (x 0) else 0) *
      ((if x 1 = x 1 then g 1 (x 1) else 0) * ((if x 2 = x 2 then g 2 (x 2) else 0) * 1)))
  simp [h]

private theorem path_check : ∀ a b c d e f : Bool, ∀ i j k : I,
    let g := switches a b c d e f
    let t := signed3 a b c d e f i j k
    let u := (if oddSigns a b c d e f then det else perm) i j k
    let w := g 0 i * (g 1 j * g 2 k)
    t = u * w ∧ u = t * w := by decide +kernel

theorem signed3_equiv (a b c d e f : Bool) :
    TensorSemiring.Equiv (cubeTen (signed3 a b c d e f))
      (cubeTen (if oddSigns a b c d e f then det else perm)) :=
  ⟨switching (switches a b c d e f) fun i j k => (path_check a b c d e f i j k).1,
   switching (switches a b c d e f) fun i j k => (path_check a b c d e f i j k).2⟩

theorem signed3_rank_le_four_iff (a b c d e f : Bool) :
    Restr (cubeTen (signed3 a b c d e f)) (natTen 4) ↔ oddSigns a b c d e f = false := by
  have h := signed3_equiv a b c d e f
  cases he : oddSigns a b c d e f <;> simp [he] at h
  · exact ⟨fun _ => rfl, fun _ => h.1.trans perm3_rank_le_4⟩
  · exact ⟨fun g => False.elim (det3_not_rank_4 (h.2.trans g)), fun e => by contradiction⟩

open ATG.Spectral.SupportFunctional RealBridge Lean.Grind
noncomputable section

private def distribution : Table :=
  [(Spectral.SupportFunctional.triple 0 1 2,1/6),
   (Spectral.SupportFunctional.triple 0 2 1,1/6),
   (Spectral.SupportFunctional.triple 1 0 2,1/6),
   (Spectral.SupportFunctional.triple 1 2 0,1/6),
   (Spectral.SupportFunctional.triple 2 0 1,1/6),
   (Spectral.SupportFunctional.triple 2 1 0,1/6)]

def suppS3 := support distribution

private theorem support_eq {T : Cube}
    (h : ∀ i j k, T i j k ≠ 0 ↔ perm i j k ≠ 0) : supp (cubeTen T) = suppS3 := by
  have eq : supp (cubeTen T) = supp tenPerm3 := by
    unfold supp tenPerm3 cubeTen
    dsimp only
    congr 2
    funext x
    simp only [h]
  rw [eq]
  apply List.ext_getElem
  · rfl
  intro i _ g
  change i < 6 at g
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> funext j <;> match j with
    | 0 | 1 | 2 => rfl

theorem det3_perm3_same_support_and_zeta (θ : I → CReal) (hθ : Simplex θ) :
    supp tenDet3 = suppS3 ∧ supp tenPerm3 = suppS3 ∧ suppS3.length = 6 ∧
    zeta θ suppS3 = ofRat 3 ∧
    (Restr tenPerm3 (natTen 4) ∧ ¬ Restr tenPerm3 (natTen 3)) ∧
    (Restr tenDet3 (natTen 5) ∧ ¬ Restr tenDet3 (natTen 4)) := by
  refine ⟨support_eq (T := det) (by decide +kernel), support_eq (T := perm)
    (fun _ _ _ => Iff.rfl), rfl, ?_, perm3_rank_eq_4, det3_rank_eq_5⟩
  apply IsZeta.value hθ
  refine ⟨rlog (ofRat 3), ?_, rexp_rlog (ofRat_lt_iff.mpr (by decide))⟩
  apply table_cert (t := distribution) hθ (by decide +kernel)
  intro x hx
  have check : suppS3.all (fun y => (List.finRange 3).all (fun j =>
      decide (freq distribution j (y j) = 1/3))) = true := by decide +kernel
  have h (j : I) : freq distribution j (x j) = 1/3 :=
    _root_.of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp check x hx) j (List.mem_finRange j))
  simp only [h,avg_const hθ,log_fraction (a := 1) (b := 3)
    (by decide) (by decide),ofRat_one,rlog_one]
  grind

theorem det3_perm3_identical_support_functional (θ : I → CReal) (hθ : Simplex θ) :
    supp tenDet3 = supp tenPerm3 ∧ zeta θ (supp tenDet3) = ofRat 3 ∧
    zeta θ (supp tenPerm3) = ofRat 3 := by
  obtain ⟨d,p,_,z,_⟩ := det3_perm3_same_support_and_zeta θ hθ
  rw [d,p]
  exact ⟨rfl,z,z⟩

end
end ATG.Calculus.DetPermSeparation
