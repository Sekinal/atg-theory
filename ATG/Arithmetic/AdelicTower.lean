namespace ATG.Arithmetic.AdelicTower

-- Each row is (local height contribution, expected local price minus cold).
def total (f : Rat × Rat → Rat) (xs : List (Rat × Rat)) : Rat :=
  (xs.map f).sum

theorem expectedGap (lam : Rat) (xs : List (Rat × Rat))
    (product : 0 ≤ total Prod.snd xs) :
    total (fun x => lam * x.1 - x.2) xs ≤ lam * total Prod.fst xs := by
  have identity : ∀ ys : List (Rat × Rat),
      total (fun x => lam * x.1 - x.2) ys =
        lam * total Prod.fst ys - total Prod.snd ys := by
    intro ys
    induction ys with
    | nil => simp [total] <;> grind
    | cons a ys ih =>
      simp only [total, List.map_cons, List.sum_cons] at *
      rw [ih, Rat.mul_add]
      grind
  rw [identity]
  grind

-- Logarithmic heights in units of log 2, with common denominator D.
theorem spaced (j k l D x y : Nat)
    (sep : j + (l+1) ≤ k) (hx : x < 2^(j+1) * D) (hy : 2^k * D ≤ y) :
    2^l * x < y := by
  have hs : l + (j+1) ≤ k := by omega
  have h := Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide : 0 < 2) (n := l))
  rw [← Nat.mul_assoc, ← Nat.pow_add] at h
  exact Nat.lt_of_lt_of_le h (Nat.le_trans
    (Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hs)) hy)

theorem classCount (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem occupied (initial j₀ L M : Nat) (counts : List Nat)
    (h₀ : initial ≤ j₀) (hlen : counts.length = L)
    (short : ∀ x ∈ counts, x < M) :
    initial + counts.sum ≤ j₀ + L * (M - 1) := by
  have h := classCount counts (M-1) (fun x hx => by
    have := short x hx
    omega)
  rw [hlen] at h
  omega

theorem degreeSaving (w mu nu cost xi overlap : Rat)
    (lower : (w - mu) * nu ≤ cost)
    (upper : cost ≤ w * nu + xi - overlap) :
    overlap - mu * nu ≤ xi := by
  grind

theorem signedTrace (A B C M : Rat) (scalar : -M ≤ A)
    (plus : A + B ≤ C) (minus : A - B ≤ C) :
    -(C + M) ≤ B ∧ B ≤ C + M := by
  grind

end ATG.Arithmetic.AdelicTower
