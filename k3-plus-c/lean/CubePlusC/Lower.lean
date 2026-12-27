import CubePlusC.Linked
/-!
# Lemma 2 (lower bound), and numbers with few possible neighbours

In a row of 1, ..., n with n ≥ 2 every number has a neighbour, and a number with at most one possible neighbour stands at
an end. So there is no row if some number has no possible neighbour, or if three numbers have at most one each.
-/
namespace CubePlusC

/-- a number that is neither first nor last has two different neighbours -/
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

section
variable {c n : Nat} {l : List Nat}

/-- `y` is a possible neighbour of `x` -/
def Nb (c n x y : Nat) : Prop := 1 ≤ y ∧ y ≤ n ∧ y ≠ x ∧ ∃ k : Nat, x + y = k ^ 3 + c

/-- every number of a row with n ≥ 2 has a possible neighbour -/
theorem RowL.exists_nb (h : RowL c n l) (hn : 2 ≤ n) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    ∃ y, Nb c n x y := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem (h.mem.2 ⟨h1, h2⟩)
  have hs := linked_and h.2 (linked_ne h.nodup)
  have hlen := h.1.length_eq
  rw [List.length_range'] at hlen
  cases q with
  | cons b q =>
    obtain ⟨⟨⟨k, hk⟩, hne⟩, _⟩ := Linked.right hs
    have hm := h.mem.1 (show b ∈ p ++ x :: b :: q by simp)
    exact ⟨b, hm.1, hm.2, Ne.symm hne, k, hk⟩
  | nil =>
    have hp : p ≠ [] := by rintro rfl; simp at hlen; omega
    have e : p ++ [x] = p.dropLast ++ [p.getLast hp, x] := by
      conv => lhs; rw [← List.dropLast_concat_getLast hp]
      simp
    rw [e] at hs
    obtain ⟨⟨⟨k, hk⟩, hne⟩, _⟩ := Linked.right hs
    have hm := h.mem.1 (List.mem_append_left [x] (List.getLast_mem hp))
    exact ⟨_, hm.1, hm.2, hne, k, by rw [Nat.add_comm]; exact hk⟩

/-- a number with at most one possible neighbour is the first or the last one -/
theorem RowL.end_of_short (h : RowL c n l) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ n)
    (hr : ∀ y z, Nb c n x y → Nb c n x z → y = z) : l.head? = some x ∨ l.getLast? = some x := by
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
  exact hab (hr a b ⟨ma.1, ma.2, n3 a ha x (by simp), k, by rw [Nat.add_comm]; exact hk⟩
    ⟨mb.1, mb.2, fun e => (List.nodup_cons.1 n2).1 (e ▸ hb), k', hk'⟩)

theorem RowL.false_of_three (h : RowL c n l) {x y z : Nat} (h1 : 1 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z ≤ n)
    (hx : ∀ u v, Nb c n x u → Nb c n x v → u = v) (hy : ∀ u v, Nb c n y u → Nb c n y v → u = v)
    (hz : ∀ u v, Nb c n z u → Nb c n z v → u = v) : False := by
  have e1 := h.end_of_short h1 (by omega) hx
  have e2 := h.end_of_short (by omega) (by omega) hy
  have e3 := h.end_of_short (by omega) h4 hz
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

end

/-- Lemma 2, first claim: 1 has no possible neighbour -/
theorem no_row_of_lt (c n : Nat) (hn : 2 ≤ n) (h : n + 1 < c) : ¬ HasRow c n := by
  rw [hasRow_iff]
  rintro ⟨l, hl⟩
  obtain ⟨y, hy1, hy2, -, k, hk⟩ := hl.exists_nb hn (Nat.le_refl 1) (by omega)
  have := Nat.zero_le (k ^ 3)
  omega

end CubePlusC
