import CubeRow.Rows
/-!
# The induction, and the main theorem with the base range as an explicit hypothesis
-/
namespace CubeRow

/-- every member of the family has a path of size `n` -/
def P (n : Nat) : Prop := ∀ i, i < 45 → Has i n

/-- the finite base range -/
def Base : Prop := ∀ n, 1000 ≤ n → n ≤ 8003 → P n

/-- Theorem 8 -/
theorem P_all (base : Base) (n : Nat) (hn : 1000 ≤ n) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 8003
    · exact base n hn h
    · intro i hi
      have hr := row_ok hi (Nat.mod_lt n (by omega : 8 > 0))
      have e : 8 * (n / 8) + n % 8 = n := by omega
      rw [← e]
      refine row_sound (by omega) hr ?_
      intro p hp
      cases p with
      | sing v s => trivial
      | lft f dl q sd rv =>
        have hr' := hr
        simp only [rowOK, Bool.and_eq_true, List.all_eq_true] at hr'
        have h1 := hr'.1.1.1 _ hp
        simp only [Piece.ok, Piece.sizeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
        exact ih (n / 8 + dl - 1) (by omega) (by omega) f h1.1.1.1

/-! ### Back to the elementary statement -/

theorem count_range' (a n x : Nat) :
    (List.range' a n).count x = if a ≤ x ∧ x < a + n then 1 else 0 := by
  induction n generalizing a with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [List.range'_succ, List.count_cons, ih]
    by_cases h : a = x
    · subst h; simp; omega
    · simp only [beq_iff_eq, h, if_false, Nat.add_zero]
      by_cases h2 : a + 1 ≤ x ∧ x < a + 1 + n
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem linked_get {α : Type} {R : α → α → Prop} {l : List α} (h : Linked R l) (i : Nat)
    (hi : i + 1 < l.length) : R l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases l with
    | nil => simp at hi
    | cons b l =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem elementary {n : Nat} (h : Has 43 n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      (∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ∧
      l.head? = some 10 ∧ l.getLast? = some 80 := by
  obtain ⟨l, hl⟩ := h
  have e1 : (mem 43).1 = .A := rfl
  have e2 : (mem 43).2.1 = (20, false) := rfl
  have e3 : (mem 43).2.2 = (160, false) := rfl
  rw [e1, e2, e3] at hl
  have hG : ∀ x ∈ l, x.2 = false ∧ x.1 % 2 = 0 := by
    intro x hx
    have := hl.mem hx
    obtain ⟨v, s⟩ := x
    rw [inG_iff] at this
    simp [Kind.sided] at this
    refine ⟨this.1, ?_⟩
    have h2 := this.2.1
    simp [Kind.lo] at h2; simpa using h2
  refine ⟨l.map fun x => x.1 / 2, ?_, ?_, ?_, ?_⟩
  · rw [List.perm_iff_count]
    intro v
    rw [count_range']
    have : ∀ l' : List El, (∀ x ∈ l', x.2 = false ∧ x.1 % 2 = 0) →
        (l'.map fun x => x.1 / 2).count v = l'.count (2 * v, false) := by
      intro l' h'
      induction l' with
      | nil => rfl
      | cons x l' ih =>
        rw [List.map_cons, List.count_cons, List.count_cons,
          ih fun y hy => h' y (List.mem_cons_of_mem _ hy)]
        have hx := h' x List.mem_cons_self
        obtain ⟨u, s⟩ := x
        simp only at hx
        obtain ⟨rfl, hx⟩ := hx
        congr 1
        apply ite_congr'
        simp only [beq_iff_eq, Prod.mk.injEq, and_true]
        omega
    rw [this l hG, hl.count]
    apply ite_congr'
    rw [inG_iff]
    simp [Kind.lo, Kind.hi]
    omega
  · intro i hi
    have hi' : i + 1 < l.length := by simpa using hi
    obtain ⟨_, k, hk⟩ := linked_get hl.linked i hi'
    refine ⟨k, ?_⟩
    have h1 := hG _ (List.getElem_mem (Nat.lt_of_succ_lt hi'))
    have h2 := hG _ (List.getElem_mem hi')
    simp only [List.getElem_map]
    omega
  · rw [List.head?_map, hl.first]; rfl
  · rw [List.getLast?_map, hl.last]; rfl

/-- Theorem 1, with the finite base range `Base` as an explicit hypothesis. -/
theorem cube_row_of_base (base : Base) (n : Nat) (hn : 1000 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      (∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ∧
      l.head? = some 10 ∧ l.getLast? = some 80 :=
  elementary (P_all base n hn 43 (by omega))

end CubeRow
#print axioms CubeRow.cube_row_of_base
