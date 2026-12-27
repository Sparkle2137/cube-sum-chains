import CubeRow.SmallCheck
/-!
# Checking an explicit row

A row of 1, ..., n is stored as a pair: its first number, and one number whose hexadecimal digits are the cube roots of
the neighbour sums (as for the circles in `SmallCheck`; the last digit `a` is not used).
-/
namespace CubeRow

/-- `1, ..., n` in a row with cube neighbour sums -/
def RowL (n : Nat) (l : List Nat) : Prop := l.Perm (List.range' 1 n) ∧ Linked CS l

/-- `M` is the set (bit mask) of the numbers already used; unlike in `chk`, the last number is free -/
def rchk (n : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, M => Nat.beq M (2 ^ (n + 1) - 2)
  | k + 1, D, x, M => Nat.beq ((M >>> x) % 2) 0 && Nat.ble x ((D % 16) ^ 3) &&
      rchk n k (D / 16) ((D % 16) ^ 3 - x) (M ||| 2 ^ x)

theorem rchk_sound {n : Nat} : ∀ (k D x M : Nat), rchk n k D x M = true →
    (walk k D x).Nodup ∧ (∀ y ∈ walk k D x, M.testBit y = false) ∧
    (∀ y, (y ∈ walk k D x ∨ M.testBit y = true) ↔ (2 ^ (n + 1) - 2).testBit y = true) ∧
    Linked CS (walk k D x)
  | 0, D, x, M, h => by
    simp only [rchk, Nat.beq_eq] at h
    refine ⟨by simp [walk], by simp [walk], ?_, by simp [walk, Linked]⟩
    intro y; simp [walk, h]
  | k + 1, D, x, M, h => by
    simp only [rchk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := rchk_sound k _ _ _ h3
    have hx := testBit_of_mod h1
    have key : ∀ y ∈ walk k (D / 16) ((D % 16) ^ 3 - x), M.testBit y = false ∧ x ≠ y := by
      intro y hy
      have := a2 y hy
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
      exact ⟨this.1, by simpa using this.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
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
      | succ k => exact ⟨⟨D % 16, by omega⟩, a4⟩

theorem row_of_rchk {n D x : Nat} (h : rchk n n D x 0 = true) : ∃ l, RowL n l := by
  obtain ⟨a1, _, a3, a4⟩ := rchk_sound n D x 0 h
  refine ⟨walk n D x, ?_, a4⟩
  refine (List.perm_ext_iff_of_nodup a1 List.nodup_range').2 fun y => ?_
  have := a3 y
  rw [mask_bit] at this
  simp only [Nat.zero_testBit, Bool.false_eq_true, or_false] at this
  rw [this, List.mem_range'_1]; omega

/-- rows for the sizes a, a + 1, ... -/
def allRchk : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | n, p :: l => rchk n n p.2 p.1 0 && allRchk (n + 1) l

theorem allRchk_sound : ∀ {l : List (Nat × Nat)} {a : Nat}, allRchk a l = true →
    ∀ n, a ≤ n → n < a + l.length → ∃ l, RowL n l
  | [], a, _, n, h1, h2 => by simp at h2; omega
  | p :: l, a, h, n, h1, h2 => by
    simp only [allRchk, Bool.and_eq_true] at h
    by_cases e : n = a
    · subst e; exact row_of_rchk h.1
    · exact allRchk_sound h.2 n (by omega) (by simp only [List.length_cons] at h2; omega)

end CubeRow
