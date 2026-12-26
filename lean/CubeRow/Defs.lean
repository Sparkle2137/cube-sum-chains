/-!
# Definitions: the seven kinds of paths

All values are DOUBLED, so that half-integers become odd numbers.
An element is a pair (doubled value, side); side `false` is L, side `true` is R.
`x + y = k^3` becomes `u + v = 2 * k^3` for the doubled values.
-/
namespace CubeRow

abbrev El := Nat × Bool

inductive Kind | A | H | D | C | Z | B | U
deriving DecidableEq, Repr

open Kind

/-- kinds in which neighbours must lie on different sides -/
def Kind.sided : Kind → Bool
  | A | H => false
  | _ => true

/-- smallest doubled value on a side -/
def Kind.lo : Kind → Bool → Nat
  | A, _ => 2 | H, _ => 1 | D, _ => 2 | C, false => 0 | C, true => 2
  | Z, false => 0 | Z, true => 2 | B, _ => 1 | U, _ => 1

/-- the largest doubled value on a side is `2 * n + hi - 1` -/
def Kind.hi : Kind → Bool → Nat
  | A, _ => 1 | H, _ => 0 | D, _ => 1 | C, false => 1 | C, true => 3
  | Z, _ => 1 | B, _ => 0 | U, false => 2 | U, true => 0

/-- the ground set of a kind and a size -/
def inG (K : Kind) (n : Nat) (x : El) : Bool :=
  (!x.2 || K.sided) && decide (x.1 % 2 = K.lo x.2 % 2) && decide (K.lo x.2 ≤ x.1)
    && decide (x.1 + 1 ≤ 2 * n + K.hi x.2)

/-- legal neighbours -/
def Adj (sd : Bool) (x y : El) : Prop :=
  (sd = true → x.2 ≠ y.2) ∧ ∃ k, x.1 + y.1 = 2 * k ^ 3

/-- every two consecutive elements are related -/
def Linked {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ Linked R (b :: l)

/-- `l` is a path of kind `K` and size `n` from `a` to `b` -/
structure IsPath (K : Kind) (n : Nat) (a b : El) (l : List El) : Prop where
  count : ∀ x, l.count x = if inG K n x then 1 else 0
  linked : Linked (Adj K.sided) l
  first : l.head? = some a
  last : l.getLast? = some b

def Obj (K : Kind) (n : Nat) (a b : El) : Prop := ∃ l, IsPath K n a b l

/-! ### Generalities on `Linked` -/

section
variable {α β : Type} {R : α → α → Prop}

theorem Linked.tail {a : α} {l : List α} (h : Linked R (a :: l)) : Linked R l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

theorem linked_append {l₁ l₂ : List α} (h₁ : Linked R l₁) (h₂ : Linked R l₂)
    (h : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) : Linked R (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b l₂ => exact ⟨h a b rfl rfl, h₂⟩
    | cons b l =>
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro x y hx hy
      exact h x y (by simpa [List.getLast?_cons_cons] using hx) hy

theorem Linked.left {l₁ l₂ : List α} (h : Linked R (l₁ ++ l₂)) : Linked R l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l => exact ⟨h.1, ih h.2⟩

theorem Linked.right {l₁ l₂ : List α} (h : Linked R (l₁ ++ l₂)) : Linked R l₂ := by
  induction l₁ with
  | nil => simpa using h
  | cons a l ih => exact ih (Linked.tail h)

theorem Linked.reverse (hs : ∀ a b, R a b → R b a) {l : List α} (h : Linked R l) :
    Linked R l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.reverse_cons]
    refine linked_append (ih h.tail) trivial ?_
    intro x y hx hy
    cases l with
    | nil => simp at hx
    | cons b l =>
      simp at hx hy
      subst hx; subst hy
      exact hs _ _ h.1

theorem Linked.map {S : β → β → Prop} (f : α → β) {l : List α}
    (hf : ∀ a b, a ∈ l → b ∈ l → R a b → S (f a) (f b)) (h : Linked R l) : Linked S (l.map f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      refine ⟨hf a b (by simp) (by simp) h.1, ih ?_ h.2⟩
      intro x y hx hy
      exact hf x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)

end

theorem Adj.symm {sd : Bool} {x y : El} (h : Adj sd x y) : Adj sd y x := by
  refine ⟨fun e => (h.1 e).symm, ?_⟩
  obtain ⟨k, hk⟩ := h.2
  exact ⟨k, by omega⟩

theorem IsPath.reverse {K n a b l} (h : IsPath K n a b l) : IsPath K n b a l.reverse where
  count x := by rw [List.count_reverse]; exact h.count x
  linked := h.linked.reverse fun _ _ => Adj.symm
  first := by rw [List.head?_reverse]; exact h.last
  last := by rw [List.getLast?_reverse]; exact h.first

theorem Obj.reverse {K n a b} (h : Obj K n a b) : Obj K n b a :=
  h.elim fun _ hl => ⟨_, hl.reverse⟩

theorem IsPath.mem {K n a b l} (h : IsPath K n a b l) {x : El} (hx : x ∈ l) : inG K n x = true := by
  have := List.count_pos_iff.2 hx
  rw [h.count] at this
  by_cases h' : inG K n x = true
  · exact h'
  · simp [h'] at this

end CubeRow
