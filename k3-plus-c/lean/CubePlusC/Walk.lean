import CubePlusC.Linked
import CubePlusC.Degree
/-!
# Checking an explicit row

A row is stored as one number: its first element (10 bits), then one hexadecimal digit k for every pair of neighbours x, y,
where x + y = k^3 + c.
-/
namespace CubePlusC

/-- the list that starts with x and follows the digits of D -/
def walk (C : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, D, x => x :: walk C k (D >>> 4) ((D % 16) ^ 3 + C - x)

/-- walks along the digits; `M` is the set (bit mask) of the numbers already used, `T` the whole set -/
noncomputable def go (C T : Nat) (k : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ M => Nat.beq M T)
    (fun _ ih D x M => Bool.rec false
      (ih (Nat.shiftRight D 4) (Nat.sub (Nat.add (Nat.pow (Nat.mod D 16) 3) C) x) (Nat.lor M (Nat.shiftLeft 1 x)))
      (Nat.beq (Nat.land M (Nat.shiftLeft 1 x)) 0)) k

theorem brec_eq {a b : Bool} : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by
  cases b <;> simp

theorem go_succ {C T k D x M : Nat} : go C T (k + 1) D x M = true ↔
    M &&& (1 <<< x) = 0 ∧ go C T k (D >>> 4) ((D % 16) ^ 3 + C - x) (M ||| (1 <<< x)) = true := by
  show (Bool.rec false _ (Nat.beq (M &&& (1 <<< x)) 0) : Bool) = true ↔ _
  rw [brec_eq, Nat.beq_eq]; rfl

theorem testBit_of_land {M x : Nat} (h : M &&& (1 <<< x) = 0) : M.testBit x = false := by
  have h : (M &&& (1 <<< x)).testBit x = (0 : Nat).testBit x := by rw [h]
  rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at h
  exact h

theorem testBit_ins (M x y : Nat) : (M ||| (1 <<< x)).testBit y = true ↔ (M.testBit y = true ∨ y = x) := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  exact or_congr Iff.rfl eq_comm

theorem go_sound {C T : Nat} : ∀ (k D x M : Nat), go C T k D x M = true →
    (walk C k D x).Nodup ∧ (∀ y ∈ walk C k D x, M.testBit y = false) ∧
    (∀ y, (y ∈ walk C k D x ∨ M.testBit y = true) ↔ T.testBit y = true) ∧
    ((∀ y ∈ walk C k D x, y ≠ 0) → Linked (CS C) (walk C k D x))
  | 0, D, x, M, h => by
    have h : M = T := Nat.eq_of_beq_eq_true h
    refine ⟨by simp [walk], by simp [walk], ?_, fun _ => trivial⟩
    intro y; simp [walk, h]
  | k + 1, D, x, M, h => by
    rw [go_succ] at h
    obtain ⟨h1, h3⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := go_sound k _ _ _ h3
    have hx := testBit_of_land h1
    have key : ∀ y ∈ walk C k (D >>> 4) ((D % 16) ^ 3 + C - x), M.testBit y = false ∧ y ≠ x := by
      intro y hy
      have := a2 y hy
      rw [← Bool.not_eq_true, testBit_ins] at this
      exact ⟨by simpa using fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨fun hm => (key x hm).2 rfl, a1⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact (key y hy).1
    · intro y
      rw [← a3 y, testBit_ins]
      simp only [walk, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
    · intro h0
      have a4 := a4 fun y hy => h0 y (List.mem_cons_of_mem _ hy)
      cases k with
      | zero => trivial
      | succ k =>
        refine ⟨⟨D % 16, ?_⟩, a4⟩
        have := h0 ((D % 16) ^ 3 + C - x) (by simp [walk])
        show x + ((D % 16) ^ 3 + C - x) = _
        omega

/-- the bits 1, ..., n -/
theorem testBit_full (n y : Nat) : ((2 <<< n) - 2).testBit y = true ↔ 1 ≤ y ∧ y ≤ n := by
  have e : (2 <<< n) - 2 = 2 * (2 ^ n - 1) := by rw [Nat.shiftLeft_eq]; omega
  rw [e]
  cases y with
  | zero => simp [Nat.testBit_zero]
  | succ y => rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega), Nat.testBit_two_pow_sub_one]; simp; omega

/-- the row W of 1, ..., n is right -/
noncomputable def rowOk (c n W : Nat) : Bool := go c ((2 <<< n) - 2) n (W >>> 10) (W % 1024) 0

theorem rowOk_sound {c n W : Nat} (h : rowOk c n W = true) : HasRow c n := by
  obtain ⟨a1, _, a3, a4⟩ := go_sound _ _ _ _ h
  have hm : ∀ y, y ∈ walk c n (W >>> 10) (W % 1024) ↔ 1 ≤ y ∧ y ≤ n := by
    intro y; rw [← testBit_full, ← a3 y]; simp
  exact hasRow_iff.2 ⟨_, rowL_of a1 hm (a4 fun y hy => by have := (hm y).1 hy; omega)⟩

/-- the pairs of the runs (c, first n, number of n) -/
def expand (R : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  R.flatMap fun r => (List.range' r.2.1 r.2.2).map fun n => (r.1, n)

/-- all the rows (c, n, W) of a list are right -/
noncomputable def allRows (d : List (Nat × Nat × Nat)) : Bool :=
  List.rec true (fun r _ ih => Bool.rec false ih (rowOk r.1 r.2.1 r.2.2)) d

theorem allRows_sound : ∀ {d : List (Nat × Nat × Nat)}, allRows d = true →
    ∀ x ∈ d.map (fun r => (r.1, r.2.1)), HasRow x.1 x.2
  | [], _, x, hx => by simp at hx
  | r :: d, h, x, hx => by
    have h : rowOk r.1 r.2.1 r.2.2 = true ∧ allRows d = true := brec_eq.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact rowOk_sound h.1
    · exact allRows_sound h.2 x hx

theorem rows_of {d R : List (Nat × Nat × Nat)} (h : allRows d = true)
    (e : (d.map (fun r => (r.1, r.2.1)) == expand R) = true) : ∀ x ∈ expand R, HasRow x.1 x.2 :=
  eq_of_beq e ▸ allRows_sound h

end CubePlusC
