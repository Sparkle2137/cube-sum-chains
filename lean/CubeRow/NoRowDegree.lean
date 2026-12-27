import CubeRow.SmallRowCheck
import CubeRow.CircleSmall
/-!
# No row because of the numbers of possible neighbours

In a row of 1, ..., n with n ≥ 2 every number has a neighbour, and a number with at most one possible neighbour stands at
an end. So there is no row if some number has no possible neighbour, or if three numbers have at most one each.
This settles 2 ≤ n ≤ 294 and 344 ≤ n ≤ 384.
-/
namespace CubeRow

theorem linked_and {α : Type} {R S : α → α → Prop} : ∀ {l : List α}, Linked R l → Linked S l →
    Linked (fun x y => R x y ∧ S x y) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, h, h' => ⟨⟨h.1, h'.1⟩, linked_and h.2 h'.2⟩

theorem linked_ne {α : Type} : ∀ {l : List α}, l.Nodup → Linked (fun x y => x ≠ y) l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    rw [List.nodup_cons] at h
    exact ⟨fun e => h.1 (by simp [e]), linked_ne h.2⟩

theorem linked_of_get {α : Type} {R : α → α → Prop} : ∀ {l : List α},
    (∀ (i : Nat) (h : i + 1 < l.length), R l[i] l[i + 1]) → Linked R l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => ⟨h 0 (by simp), linked_of_get fun i hi => h (i + 1) (by simpa using hi)⟩

/-- where the possible ends are: a number that is neither first nor last has two different neighbours -/
theorem two_neighbours {R : Nat → Nat → Prop} {p q : List Nat} {x : Nat} (hl : Linked R (p ++ x :: q))
    (hd : (p ++ x :: q).Nodup) (hp : p ≠ []) (hq : q ≠ []) :
    ∃ a b, a ∈ p ∧ b ∈ q ∧ a ≠ b ∧ R a x ∧ R x b := by
  obtain ⟨b, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  have e : p ++ x :: b :: q' = p.dropLast ++ (p.getLast hp :: x :: b :: q') := by
    conv => lhs; rw [← List.dropLast_concat_getLast hp]
    simp
  have h2 : Linked R (p.getLast hp :: x :: b :: q') := by rw [e] at hl; exact hl.right
  refine ⟨p.getLast hp, b, List.getLast_mem hp, by simp, ?_, h2.1, h2.2.1⟩
  have := (List.nodup_append.1 hd).2.2 _ (List.getLast_mem hp) b (by simp)
  exact this

/-- the witnesses: one number without a possible neighbour, or three numbers with at most one -/
def wits (n : Nat) : List Nat :=
  if n ≤ 6 then [1] else
  if n ≤ 24 then [1, 2, 4] else
  if n ≤ 54 then [4, 8, 9] else
  if n ≤ 96 then [27, 28, 32] else
  if n ≤ 150 then [32, 64, 65] else
  if n ≤ 216 then [108, 125, 126] else
  if n ≤ 234 then [108, 216, 217] else
  if n ≤ 293 then [216, 217, 218] else
  if n ≤ 294 then [216, 217, 256] else [256, 343, 344]

/-- the test for one size -/
def noRowD (n : Nat) : Bool :=
  match wits n with
  | [x] => decide (1 ≤ x ∧ x ≤ n ∧ (roots n x).length = 0)
  | [x, y, z] => decide (1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ n) &&
      decide ((roots n x).length ≤ 1 ∧ (roots n y).length ≤ 1 ∧ (roots n z).length ≤ 1)
  | _ => false

theorem noRowD_all : ((List.range' 2 293).all noRowD && (List.range' 344 41).all noRowD) = true := by decide +kernel

section
variable {n : Nat} {l : List Nat}

theorem RowL.mem (h : RowL n l) {x : Nat} : x ∈ l ↔ 1 ≤ x ∧ x ≤ n := by
  rw [h.1.mem_iff, List.mem_range'_1]; omega

theorem RowL.nodup (h : RowL n l) : l.Nodup := h.1.nodup_iff.2 List.nodup_range'

/-- every number of a row with n ≥ 2 has a possible neighbour -/
theorem RowL.root_ne (h : RowL n l) (hn : 2 ≤ n) (hn' : n ≤ 472) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    (roots n x).length ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem (h.mem.2 ⟨h1, h2⟩)
  have hs := linked_and h.2 (linked_ne h.nodup)
  have hlen := h.1.length_eq
  rw [List.length_range'] at hlen
  have use : ∀ y k, y ∈ p ++ x :: q → y ≠ x → x + y = k ^ 3 → (roots n x).length ≠ 0 := by
    intro y k hy hne hk h0
    have hm := h.mem.1 hy
    have := mem_roots h2 hn' hm.1 hm.2 hne hk
    rw [List.length_eq_zero_iff.1 h0] at this; simp at this
  cases q with
  | cons b q =>
    obtain ⟨⟨⟨k, hk⟩, hne⟩, _⟩ := Linked.right hs
    exact use b k (by simp) (Ne.symm hne) hk
  | nil =>
    have hp : p ≠ [] := by rintro rfl; simp at hlen; omega
    have e : p ++ [x] = p.dropLast ++ [p.getLast hp, x] := by
      conv => lhs; rw [← List.dropLast_concat_getLast hp]
      simp
    rw [e] at hs
    obtain ⟨⟨⟨k, hk⟩, hne⟩, _⟩ := Linked.right hs
    exact use _ k (List.mem_append_left _ (List.getLast_mem hp)) hne (by rw [Nat.add_comm]; exact hk)

/-- a number with at most one possible neighbour is the first or the last one -/
theorem RowL.end_of_short (h : RowL n l) (hn' : n ≤ 472) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ n)
    (hr : (roots n x).length ≤ 1) : l.head? = some x ∨ l.getLast? = some x := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem (h.mem.2 ⟨h1, h2⟩)
  by_cases hp : p = []
  · subst hp; exact Or.inl rfl
  by_cases hq : q = []
  · subst hq; exact Or.inr (by simp)
  exfalso
  have nd := h.nodup
  obtain ⟨a, b, ha, hb, hab, ⟨k, hk⟩, ⟨k', hk'⟩⟩ := two_neighbours h.2 nd hp hq
  obtain ⟨-, n2, n3⟩ := List.nodup_append.1 nd
  have ma := h.mem.1 (List.mem_append_left (x :: q) ha)
  have mb := h.mem.1 (List.mem_append_right p (List.mem_cons_of_mem x hb))
  have r1 := mem_roots h2 hn' ma.1 ma.2 (n3 a ha x (by simp)) (by rw [Nat.add_comm]; exact hk)
  have r2 := mem_roots h2 hn' mb.1 mb.2 (fun e => (List.nodup_cons.1 n2).1 (e ▸ hb)) hk'
  have := eq_of_mem_short hr r1 r2
  subst this; omega

theorem noRowD_sound (h : noRowD n = true) (hn : 2 ≤ n) (hn' : n ≤ 472) : ¬ RowL n l := by
  intro hl
  unfold noRowD at h
  split at h
  · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    exact hl.root_ne hn hn' h1 h2 h3
  · rename_i x y z _
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h.1
    obtain ⟨r1, r2, r3⟩ := of_decide_eq_true h.2
    have e1 := hl.end_of_short hn' h1 (by omega) r1
    have e2 := hl.end_of_short hn' (by omega) (by omega) r2
    have e3 := hl.end_of_short hn' (by omega) h4 r3
    have no : ∀ {o : Option Nat} {u v : Nat}, u < v → o = some u → o = some v → False := by
      intro o u v huv a b; rw [a] at b; injection b; omega
    have xz : x < z := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact no h2 e1 e2
    · rcases e3 with e3 | e3
      · exact no xz e1 e3
      · exact no h3 e2 e3
    · rcases e3 with e3 | e3
      · exact no h3 e2 e3
      · exact no xz e1 e3
    · exact no h2 e1 e2
  · exact absurd h (by simp)

end

theorem no_row_degree {n : Nat} (h : (2 ≤ n ∧ n ≤ 294) ∨ (344 ≤ n ∧ n ≤ 384)) (l : List Nat) : ¬ RowL n l := by
  have := noRowD_all
  rw [Bool.and_eq_true] at this
  rcases h with h | h
  · exact noRowD_sound (List.all_eq_true.1 this.1 n (by rw [List.mem_range'_1]; omega)) h.1 (by omega)
  · exact noRowD_sound (List.all_eq_true.1 this.2 n (by rw [List.mem_range'_1]; omega)) (by omega) (by omega)

end CubeRow
