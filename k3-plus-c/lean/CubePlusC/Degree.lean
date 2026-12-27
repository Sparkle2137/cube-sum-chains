import CubePlusC.Lower
/-!
# The test for "too few possible neighbours", written for the kernel

The recursions are written with `Nat.rec` directly, because the kernel evaluates them several times faster in this form.
-/
namespace CubePlusC

/-- 1 if `k` gives a possible neighbour `k^3 + c - x` of `x`, else 0 -/
def nbAt (c n x k : Nat) : Nat :=
  match Nat.ble (x + 1) (k ^ 3 + c) with
  | false => 0
  | true => match Nat.ble (k ^ 3 + c) (x + n) with
    | false => 0
    | true => match Nat.beq (k ^ 3 + c) (x + x) with
      | true => 0
      | false => 1

/-- the number of possible neighbours with k < K -/
noncomputable def deg (c n x K : Nat) : Nat := Nat.rec 0 (fun k r => Nat.add r (nbAt c n x k)) K

theorem deg_succ (c n x K : Nat) : deg c n x (K + 1) = deg c n x K + nbAt c n x K := rfl

theorem nbAt_eq {c n x k y : Nat} (h : 1 ≤ y ∧ y ≤ n ∧ y ≠ x) (e : x + y = k ^ 3 + c) : nbAt c n x k = 1 := by
  have h1 : Nat.ble (x + 1) (k ^ 3 + c) = true := Nat.ble_eq_true_of_le (by omega)
  have h2 : Nat.ble (k ^ 3 + c) (x + n) = true := Nat.ble_eq_true_of_le (by omega)
  have h3 : Nat.beq (k ^ 3 + c) (x + x) = false := by
    cases h' : Nat.beq (k ^ 3 + c) (x + x) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h'; omega
  simp only [nbAt, h1, h2, h3]

theorem deg_mono {c n x K L : Nat} (h : K ≤ L) : deg c n x K ≤ deg c n x L := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [deg_succ]; omega

theorem deg_pos {c n x K k : Nat} (h : k < K) (hk : nbAt c n x k = 1) : 1 ≤ deg c n x K := by
  have := deg_mono (c := c) (n := n) (x := x) h
  rw [deg_succ] at this; omega

theorem deg_two {c n x K k k' : Nat} (h : k < k') (h' : k' < K) (hk : nbAt c n x k = 1) (hk' : nbAt c n x k' = 1) :
    2 ≤ deg c n x K := by
  have := deg_mono (c := c) (n := n) (x := x) h'
  have := deg_pos h hk
  rw [deg_succ] at *; omega

theorem root_lt {c n x y k K : Nat} (hx : x ≤ n) (hy : y ≤ n) (e : x + y = k ^ 3 + c) (hK : 2 * n < K ^ 3) : k < K := by
  rcases Nat.lt_or_ge k K with h | h
  · exact h
  · have := Nat.pow_le_pow_left h 3; omega

theorem no_nb_of_deg {c n x K : Nat} (hx : x ≤ n) (hK : 2 * n < K ^ 3) (h : deg c n x K = 0) (y : Nat) :
    ¬ Nb c n x y := by
  rintro ⟨h1, h2, h3, k, e⟩
  have := deg_pos (root_lt hx h2 e hK) (nbAt_eq ⟨h1, h2, h3⟩ e)
  omega

theorem one_nb_of_deg {c n x K : Nat} (hx : x ≤ n) (hK : 2 * n < K ^ 3) (h : deg c n x K ≤ 1) :
    ∀ y z, Nb c n x y → Nb c n x z → y = z := by
  rintro y z ⟨h1, h2, h3, k, e⟩ ⟨h1', h2', h3', k', e'⟩
  have a := nbAt_eq ⟨h1, h2, h3⟩ e
  have a' := nbAt_eq ⟨h1', h2', h3'⟩ e'
  rcases Nat.lt_trichotomy k k' with g | g | g
  · have := deg_two g (root_lt hx h2' e' hK) a a'; omega
  · subst g; omega
  · have := deg_two g (root_lt hx h2 e hK) a' a; omega

/-- `&&` that does not look at the second argument if the first is false -/
def and' (a b : Bool) : Bool := match a with | false => false | true => b

theorem and'_eq {a b : Bool} : and' a b = true ↔ a = true ∧ b = true := by cases a <;> simp [and']

/-- `w = x + 512 y + 512^2 z`: `x < y < z` have at most one possible neighbour each, or `y = 0` and `x` has none -/
noncomputable def noRowW (c n w : Nat) : Bool :=
  and' (Nat.ble 2 n) <| and' (Nat.ble (2 * n + 1) 1000) <|
  and' (Nat.ble 1 (w % 512)) <|
  match Nat.beq (w / 512) 0 with
  | true => and' (Nat.ble (w % 512) n) (Nat.beq (deg c n (w % 512) 10) 0)
  | false =>
    and' (Nat.ble (w % 512 + 1) (w / 512 % 512)) <| and' (Nat.ble (w / 512 % 512 + 1) (w / 262144)) <|
    and' (Nat.ble (w / 262144) n) <| and' (Nat.ble (deg c n (w % 512) 10) 1) <|
    and' (Nat.ble (deg c n (w / 512 % 512) 10) 1) (Nat.ble (deg c n (w / 262144) 10) 1)

theorem noRowW_sound {c n w : Nat} (h : noRowW c n w = true) : ¬ HasRow c n := by
  rw [hasRow_iff]
  rintro ⟨l, hl⟩
  unfold noRowW at h
  simp only [and'_eq, Nat.ble_eq] at h
  obtain ⟨hn, hK, hx, h⟩ := h
  have hK' : 2 * n < 10 ^ 3 := by omega
  split at h
  · simp only [and'_eq, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨y, hy⟩ := hl.exists_nb hn hx h.1
    exact no_nb_of_deg h.1 hK' h.2 y hy
  · simp only [and'_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, d1, d2, d3⟩ := h
    exact hl.false_of_three hx h1 h2 h3 (one_nb_of_deg (by omega) hK' d1) (one_nb_of_deg (by omega) hK' d2)
      (one_nb_of_deg h3 hK' d3)

/-- the sizes n, n + 1, ..., n + m - 1, with one witness of 27 bits for each -/
noncomputable def noRun (c : Nat) (m : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih n W => and' (noRowW c n (W % 134217728)) (ih (Nat.succ n) (Nat.shiftRight W 27))) m

theorem noRun_sound {c : Nat} : ∀ {m n W : Nat}, noRun c m n W = true → ∀ i, n ≤ i → i < n + m → ¬ HasRow c i
  | 0, n, W, _, i, h1, h2 => by omega
  | m + 1, n, W, h, i, h1, h2 => by
    have h : noRowW c n (W % 134217728) = true ∧ noRun c m (n + 1) (W >>> 27) = true := and'_eq.1 h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact noRowW_sound h.1
    · exact noRun_sound h.2 i e (by omega)

end CubePlusC
