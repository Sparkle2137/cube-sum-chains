import CubePlusC.Defs
/-! # Lists in which every two consecutive elements are related -/
namespace CubePlusC

/-- every two consecutive elements are related -/
def Linked {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ Linked R (b :: l)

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

theorem Linked.join {l₁ l₂ : List α} (h : Linked R (l₁ ++ l₂)) :
    ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b := by
  induction l₁ with
  | nil => intro a b h1; simp at h1
  | cons x l ih =>
    intro a b h1 h2
    cases l with
    | nil =>
      cases l₂ with
      | nil => simp at h2
      | cons y l₂ => simp at h1 h2; subst h1; subst h2; exact h.1
    | cons y l => exact ih h.2 a b (by simpa [List.getLast?_cons_cons] using h1) h2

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

theorem Linked.imp {S : α → α → Prop} {l : List α} (hf : ∀ a b, R a b → S a b) (h : Linked R l) :
    Linked S l := by
  simpa using h.map (S := S) id fun a b _ _ => hf a b

theorem linked_and {S : α → α → Prop} : ∀ {l : List α}, Linked R l → Linked S l →
    Linked (fun x y => R x y ∧ S x y) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, h, h' => ⟨⟨h.1, h'.1⟩, linked_and h.2 h'.2⟩

theorem linked_ne : ∀ {l : List α}, l.Nodup → Linked (fun x y => x ≠ y) l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    rw [List.nodup_cons] at h
    exact ⟨fun e => h.1 (by simp [e]), linked_ne h.2⟩

theorem linked_iff_get : ∀ {l : List α},
    (∀ (i : Nat) (h : i + 1 < l.length), R l[i] l[i + 1]) ↔ Linked R l
  | [] => ⟨fun _ => trivial, fun _ i h => by simp at h⟩
  | [_] => ⟨fun _ => trivial, fun _ i h => by simp at h⟩
  | a :: b :: l => by
    constructor
    · intro h
      exact ⟨h 0 (by simp), linked_iff_get.1 fun i hi => h (i + 1) (by simpa using hi)⟩
    · intro h i hi
      cases i with
      | zero => exact h.1
      | succ i => exact linked_iff_get.2 h.2 i (by simpa using hi)

end

/-- neighbours of a `c`-row -/
def CS (c : Nat) (x y : Nat) : Prop := ∃ k : Nat, x + y = k ^ 3 + c

/-- `l` is a `c`-row of 1, ..., n -/
def RowL (c n : Nat) (l : List Nat) : Prop := l.Perm (List.range' 1 n) ∧ Linked (CS c) l

theorem hasRow_iff {c n : Nat} : HasRow c n ↔ ∃ l, RowL c n l :=
  exists_congr fun _ => and_congr Iff.rfl (linked_iff_get (R := CS c))

section
variable {c n : Nat} {l : List Nat}

theorem RowL.mem (h : RowL c n l) {x : Nat} : x ∈ l ↔ 1 ≤ x ∧ x ≤ n := by
  rw [h.1.mem_iff, List.mem_range'_1]; omega

theorem RowL.nodup (h : RowL c n l) : l.Nodup := h.1.nodup_iff.2 List.nodup_range'

theorem rowL_of {l : List Nat} (h1 : l.Nodup) (h2 : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) (h3 : Linked (CS c) l) :
    RowL c n l :=
  ⟨(List.perm_ext_iff_of_nodup h1 List.nodup_range').2 fun x => by
    rw [h2, List.mem_range'_1]; omega, h3⟩

end

theorem head_append {α : Type} {l l' : List α} (h : l ≠ []) : (l ++ l').head? = l.head? := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

theorem last_append {α : Type} {l l' : List α} (h : l' ≠ []) : (l ++ l').getLast? = l'.getLast? := by
  cases h' : l'.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h') h
  | some a => rw [List.getLast?_append, h']; rfl

end CubePlusC
