import CubeRow.CircleRow
/-!
# Checking an explicit circle

A circle of 1, ..., n is stored as one number: its hexadecimal digits are the cube roots of the neighbour sums.
`allChk a l = true` means that `l` holds circles for the sizes a, a + 1, ...
-/
namespace CubeRow

/-- the numbers met on the circle: start at `x`, next is `r^3 - x`, where `r` is the last hexadecimal digit of `D` -/
def walk : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, D, x => x :: walk k (D / 16) ((D % 16) ^ 3 - x)

/-- `M` is the set (bit mask) of the numbers already used -/
def chk (n : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, x, M => Nat.beq x 1 && Nat.beq M (2 ^ (n + 1) - 2)
  | k + 1, D, x, M => Nat.beq ((M >>> x) % 2) 0 && Nat.ble x ((D % 16) ^ 3) &&
      chk n k (D / 16) ((D % 16) ^ 3 - x) (M ||| 2 ^ x)

theorem testBit_of_mod {M x : Nat} (h : (M >>> x) % 2 = 0) : M.testBit x = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h]; rfl

theorem chk_sound {n : Nat} : ∀ (k D x M : Nat), chk n k D x M = true →
    (walk k D x).Nodup ∧ (∀ y ∈ walk k D x, M.testBit y = false) ∧
    (∀ y, (y ∈ walk k D x ∨ M.testBit y = true) ↔ (2 ^ (n + 1) - 2).testBit y = true) ∧
    Linked CS (walk k D x) ∧ (k = 0 → x = 1) ∧
    (0 < k → (walk k D x).head? = some x ∧ ∃ b, (walk k D x).getLast? = some b ∧ CS b 1)
  | 0, D, x, M, h => by
    simp only [chk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by simp [walk], by simp [walk], ?_, by simp [walk, Linked], fun _ => h1, by omega⟩
    intro y; simp [walk, h2]
  | k + 1, D, x, M, h => by
    simp only [chk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := chk_sound k _ _ _ h3
    have hx := testBit_of_mod h1
    have key : ∀ y ∈ walk k (D / 16) ((D % 16) ^ 3 - x), M.testBit y = false ∧ x ≠ y := by
      intro y hy
      have := a2 y hy
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
      exact ⟨this.1, by simpa using this.2⟩
    have cs : CS x ((D % 16) ^ 3 - x) := ⟨D % 16, by omega⟩
    refine ⟨?_, ?_, ?_, ?_, by omega, fun _ => ⟨rfl, ?_⟩⟩
    · exact List.nodup_cons.2 ⟨fun hm => (key x hm).2 rfl, a1⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact (key y hy).1
    · intro y
      rw [← a3 y, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
      simp only [walk, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h.symm)
    · cases k with
      | zero => simp [walk, Linked]
      | succ k => exact ⟨cs, a4⟩
    · cases k with
      | zero => exact ⟨x, rfl, by rw [← a5 rfl]; exact cs⟩
      | succ k =>
        obtain ⟨_, b, hb, hc⟩ := a6 (by omega)
        exact ⟨b, by simpa [walk] using hb, hc⟩

theorem mask_bit (n y : Nat) : (2 ^ (n + 1) - 2).testBit y = true ↔ 1 ≤ y ∧ y ≤ n := by
  have e : 2 ^ (n + 1) - 2 = 2 * (2 ^ n - 1) := by rw [Nat.pow_succ]; omega
  rw [e]
  cases y with
  | zero => simp [Nat.testBit_zero]
  | succ y =>
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega), Nat.testBit_two_pow_sub_one]
    simp; omega

theorem circ_of_chk {n D : Nat} (hn : 0 < n) (h : chk n n D 1 0 = true) : Circ n := by
  obtain ⟨a1, _, a3, a4, _, a6⟩ := chk_sound n D 1 0 h
  obtain ⟨hh, b, hb, hc⟩ := a6 hn
  refine ⟨walk n D 1, ?_, a4, 1, b, hh, hb, hc⟩
  refine (List.perm_ext_iff_of_nodup a1 List.nodup_range').2 fun y => ?_
  have := a3 y
  rw [mask_bit] at this
  simp only [Nat.zero_testBit, Bool.false_eq_true, or_false] at this
  rw [this, List.mem_range'_1]; omega

def allChk : Nat → List Nat → Bool
  | _, [] => true
  | n, D :: l => chk n n D 1 0 && allChk (n + 1) l

theorem allChk_sound : ∀ {l : List Nat} {a : Nat}, allChk a l = true → ∀ n, a ≤ n ∧ 0 < n → n < a + l.length → Circ n
  | [], a, _, n, h1, h2 => by simp at h2; omega
  | D :: l, a, h, n, h1, h2 => by
    simp only [allChk, Bool.and_eq_true] at h
    by_cases e : n = a
    · subst e; exact circ_of_chk h1.2 h.1
    · exact allChk_sound h.2 n ⟨by omega, h1.2⟩ (by simp only [List.length_cons] at h2; omega)

end CubeRow
