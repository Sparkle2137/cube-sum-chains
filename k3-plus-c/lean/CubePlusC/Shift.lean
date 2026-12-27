import CubePlusC.StripFam
/-!
# The shift (Section 1) and the zigzag rows (Lemma 2)

A path on the one-sided set with h and a, b is a `c`-row of 1, ..., n for c = 2a + 2 + h and n = a + b + h + 1.
-/
namespace CubePlusC

/-- the one-sided uncored kind -/
def I1 (h : Nat) : Kind := ⟨h, false, 0, 0, false⟩

theorem row_of_path {h : Nat} (hh : h ≤ 1) {a b : Int} {c n : Nat} (hc : (c : Int) = 2 * a + 2 + h) (hn : (n : Int) = a + b + h + 1)
    (P : HasPath (I1 h) a b) : HasRow c n := by
  obtain ⟨l, h1, h2⟩ := P
  rw [exact_iff] at h1
  obtain ⟨nd, mem⟩ := h1
  have mem' : ∀ e, e ∈ l ↔ e.1 % 2 = h ∧ e.2 = false ∧ -(2 * a + h) ≤ e.1 ∧ e.1 ≤ 2 * b + h := by
    intro e
    rw [mem]; unfold InSet I1
    obtain ⟨v, s⟩ := e
    cases s <;> simp <;> omega
  -- the doubled value v becomes the number (v + c) / 2
  let f : Elem → Nat := fun e => ((e.1 + c) / 2).toNat
  rw [hasRow_iff]
  refine ⟨l.map f, rowL_of ?_ ?_ ?_⟩
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ nd)
    intro x y hx hy hxy e
    have a1 := (mem' x).1 hx; have a2 := (mem' y).1 hy
    refine hxy (Prod.ext ?_ (by rw [a1.2.1, a2.2.1]))
    simp only [f] at e; omega
  · intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      have a1 := (mem' e).1 he
      simp only [f]; omega
    · intro hy
      refine ⟨(2 * (y : Int) - c, false), (mem' _).2 ⟨?_, rfl, ?_, ?_⟩, ?_⟩ <;> simp only [f] <;> omega
  · refine h2.map f fun x y hx hy hxy => ?_
    obtain ⟨⟨k, hk⟩, -⟩ := hxy
    have a1 := (mem' x).1 hx; have a2 := (mem' y).1 hy
    refine ⟨k, ?_⟩
    have : ((k ^ 3 : Nat) : Int) = (k : Int) ^ 3 := Int.natCast_pow k 3
    simp only [f]; omega

/-- 0 can be put next to an end 1 (doubled value 2) of a cored path -/
theorem path_add_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) {q : Elem} (P : HasObject ⟨0, false, 0, 0, true⟩ a b (2, false) q) :
    HasPath (I1 0) a b := by
  rw [hasObject_iff] at P
  obtain ⟨l, h1, h2, h3, -⟩ := P
  rw [exact_iff] at h1
  refine ⟨(0, false) :: l, exact_iff.2 ⟨List.nodup_cons.2 ⟨fun h => ?_, h1.1⟩, fun e => ?_⟩, ?_⟩
  · have := (h1.2 _).1 h; exact this.2.2.1 rfl rfl
  · rw [List.mem_cons, h1.2]
    unfold InSet I1
    obtain ⟨v, s⟩ := e
    cases s <;> simp <;> omega
  · cases l with
    | nil => trivial
    | cons x l =>
      simp only [List.head?_cons, Option.some.injEq] at h3
      subst h3
      exact ⟨⟨⟨1, by simp⟩, by simp [I1]⟩, h2⟩

/-- the zigzag 1, m, 2, m - 1, ... on the numbers i, ..., j; `up`: starts with i -/
def zig : Nat → Bool → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | k + 1, true, i, j => i :: zig k false (i + 1) j
  | k + 1, false, i, j => j :: zig k true i (j - 1)

theorem zig_mem : ∀ (k : Nat) (up : Bool) (i j : Nat), 1 ≤ i → j + 1 = i + k →
    (∀ x, x ∈ zig k up i j ↔ i ≤ x ∧ x ≤ j) ∧ (zig k up i j).Nodup
  | 0, up, i, j, h1, h2 => by simp [zig]; omega
  | k + 1, true, i, j, h1, h2 => by
    obtain ⟨a, b⟩ := zig_mem k false (i + 1) j (by omega) (by omega)
    refine ⟨fun x => ?_, List.nodup_cons.2 ⟨fun h => ?_, b⟩⟩
    · show x ∈ i :: _ ↔ _
      rw [List.mem_cons, a]; omega
    · have := (a i).1 h; omega
  | k + 1, false, i, j, h1, h2 => by
    obtain ⟨a, b⟩ := zig_mem k true i (j - 1) h1 (by omega)
    refine ⟨fun x => ?_, List.nodup_cons.2 ⟨fun h => ?_, b⟩⟩
    · show x ∈ j :: _ ↔ _
      rw [List.mem_cons, a]; omega
    · have := (a j).1 h; omega

theorem zig_link {c : Nat} : ∀ (k : Nat) (up : Bool) (i j : Nat), 1 ≤ i → j + 1 = i + k →
    i + j = (match up with | true => c | false => c + 1) → Linked (CS c) (zig k up i j)
  | 0, _, _, _, _, _, _ => trivial
  | 1, true, _, _, _, _, _ => trivial
  | 1, false, _, _, _, _, _ => trivial
  | k + 2, true, i, j, h1, h2, h3 =>
    ⟨⟨0, by simpa using h3⟩, zig_link (k + 1) false (i + 1) j (by omega) (by omega) (by simp only at h3 ⊢; omega)⟩
  | k + 2, false, i, j, h1, h2, h3 =>
    ⟨⟨1, by simp only at h3; omega⟩, zig_link (k + 1) true i (j - 1) h1 (by omega) (by simp only at h3 ⊢; omega)⟩

/-- Lemma 2, second claim -/
theorem row_zigzag {c n : Nat} (hn : 1 ≤ n) (h : n + 1 = c ∨ n = c) : HasRow c n := by
  rw [hasRow_iff]
  rcases h with h | h
  · have a := zig_mem n true 1 n (by omega) (by omega)
    exact ⟨_, rowL_of a.2 a.1 (zig_link n true 1 n (by omega) (by omega) (by simp only; omega))⟩
  · have a := zig_mem n false 1 n (by omega) (by omega)
    exact ⟨_, rowL_of a.2 a.1 (zig_link n false 1 n (by omega) (by omega) (by simp only; omega))⟩

end CubePlusC
