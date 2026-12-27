import CubePlusC.Split
/-! # Gluing (Lemmas 5 and 6) -/
namespace CubePlusC

/-- the kind and the parameter a' + 1 of the smaller set without its zeros (Lemma 5) -/
def coK (K : Kind) (i a1 t : Nat) : Kind :=
  match Nat.beq (cA K i a1) 1 with
  | true => ⟨0, tO K i, 0, cB2 K i t - cB K i t, false⟩
  | false => ⟨0, tO K i, cA K i a1 - cA2 K i a1, cB2 K i t - cB K i t, true⟩
def coA (K : Kind) (i a1 : Nat) : Nat := match Nat.beq (cA K i a1) 1 with | true => 0 | false => cA K i a1

section
variable {K : Kind}

theorem ch_le (hK : K.Std) {i : Nat} (hi : valid K i = true) (a1 t : Nat) :
    cA2 K i a1 ≤ cA K i a1 ∧ cA K i a1 ≤ cA2 K i a1 + 1 ∧ cB K i t ≤ cB2 K i t ∧ cB2 K i t ≤ cB K i t + 1 := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, k2, k3, k4, -⟩ := hK
  simp only at k1 k2 k3 k4
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hi, hv⟩ := hi
  unfold cA cA2 cB cB2
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;>
    simp [qO, sO, hO] at hv k4 ⊢ <;> omega

/-- the smaller set of class i for a = a1 - 1 and b, in a short form -/
def InCh (K : Kind) (i a1 : Nat) (b : Int) (t : Nat) (e : Elem) : Prop :=
  InSet (chK K i a1 t) ((cA K i a1 : Int) - 1) (b / 8 + cB K i t - 1) e

theorem inCh_iff (i a1 t : Nat) (b : Int) (e : Elem) : InCh K i a1 b t e ↔ e.1 % 2 = hO K.h i ∧ (e.2 = true → tO K i = true) ∧
    (if e.2 then -(2 * ((cA K i a1 : Int) - 1) + hO K.h i) + 2 * ((cA K i a1 - cA2 K i a1 : Nat) : Int) ≤ e.1 ∧
        e.1 ≤ 2 * (b / 8 + cB K i t - 1) + hO K.h i + 2 * ((cB2 K i t - cB K i t : Nat) : Int)
      else -(2 * ((cA K i a1 : Int) - 1) + hO K.h i) ≤ e.1 ∧ e.1 ≤ 2 * (b / 8 + cB K i t - 1) + hO K.h i) := by
  unfold InCh InSet chK
  obtain ⟨v, s⟩ := e
  cases s <;> simp

/-- Lemma 5 -/
theorem core_iff (hK : K.Std) {i a1 t : Nat} (hi : valid K i = true) (h0 : hO K.h i = 0) (h1 : 1 ≤ cA K i a1) {b : Int} (e : Elem) :
    InSet (coK K i a1 t) ((coA K i a1 : Int) - 1) (b / 8 + cB K i t - 1) e ↔ InCh K i a1 b t e ∧ e.1 ≠ 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := ch_le hK hi a1 t
  rw [inCh_iff, h0]
  unfold coK coA
  obtain ⟨v, s⟩ := e
  cases hb : Nat.beq (cA K i a1) 1 with
  | true =>
    have hb := Nat.eq_of_beq_eq_true hb
    unfold InSet
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true, false_implies, true_and, true_implies]
    · exact ⟨fun ⟨g1, g4, g5⟩ => ⟨⟨by omega, by omega, by omega⟩, by omega⟩, fun ⟨⟨g1, g4, g5⟩, g6⟩ => ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨fun ⟨g1, g2, g4, g5⟩ => ⟨⟨by omega, g2, by omega, by omega⟩, by omega⟩,
        fun ⟨⟨g1, g2, g4, g5⟩, g6⟩ => ⟨by omega, g2, by omega, by omega⟩⟩
  | false =>
    have hb : cA K i a1 ≠ 1 := fun e => by rw [e] at hb; cases hb
    unfold InSet
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true, false_implies, true_and, true_implies]
    · exact ⟨fun ⟨g1, g3, g4, g5⟩ => ⟨⟨by omega, by omega, by omega⟩, g3⟩, fun ⟨⟨g1, g4, g5⟩, g6⟩ => ⟨by omega, g6, by omega, by omega⟩⟩
    · exact ⟨fun ⟨g1, g2, g3, g4, g5⟩ => ⟨⟨by omega, g2, by omega, by omega⟩, g3⟩,
        fun ⟨⟨g1, g2, g4, g5⟩, g6⟩ => ⟨by omega, g2, g6, by omega, by omega⟩⟩

/-- one piece: its class, the way it is used (0: the whole class, 1: the class without zeros, 2: 0 on side L, 3: 0 on side R),
    and its elements in the smaller set -/
structure Piece where
  i : Nat
  m : Nat
  l : List Elem

/-- the elements of a piece are the right ones -/
def Piece.Ok (K : Kind) (a1 : Nat) (b : Int) (t : Nat) (P : Piece) : Prop :=
  P.l.Nodup ∧ ((P.m = 0 ∧ ∀ e, e ∈ P.l ↔ InCh K P.i a1 b t e) ∨ (P.m = 1 ∧ ∀ e, e ∈ P.l ↔ InCh K P.i a1 b t e ∧ e.1 ≠ 0) ∨
    (P.m = 2 ∧ P.l = [(0, false)]) ∨ (P.m = 3 ∧ P.l = [(0, true)]))

/-- how the class i is covered by the pieces with the keys `S` (4i + m) -/
def Cov (K : Kind) (a1 : Nat) (S : List Nat) (i : Nat) : Prop :=
  (valid K i = false ∧ ∀ m, m < 4 → 4 * i + m ∉ S) ∨
  (valid K i = true ∧ ¬ (K.cored = true ∧ i = 0) ∧ 4 * i ∈ S ∧ 4 * i + 1 ∉ S ∧ 4 * i + 2 ∉ S ∧ 4 * i + 3 ∉ S) ∨
  (valid K i = true ∧ hO K.h i = 0 ∧ 1 ≤ cA K i a1 ∧ 4 * i ∉ S ∧ 4 * i + 1 ∈ S ∧
    (4 * i + 2 ∈ S ↔ ¬ (K.cored = true ∧ i = 0)) ∧
    (4 * i + 3 ∈ S ↔ ¬ (K.cored = true ∧ i = 0) ∧ tO K i = true ∧ 1 ≤ cA2 K i a1))

theorem lift_zero {i : Nat} (hi : valid K i = true) (hK : K.Std) {e : Elem} (he : Fits K i e) (h : (lift K i e).1 = 0) :
    i = 0 ∧ e.1 = 0 := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, -, -, -, -⟩ := hK
  simp only at k1
  obtain ⟨v, s⟩ := e
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hi, hv⟩ := hi
  obtain ⟨g1, g2⟩ := he
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;>
    simp [lift, qO, sO, hO] at h g1 ⊢ <;> omega

/-- the pieces, one after another -/
def glued (K : Kind) (Ps : List Piece) : List Elem := Ps.flatMap fun P => P.l.map (lift K P.i)

/-- **Lemma 6, sets.** -/
theorem glued_exact (hK : K.Std) {a1 t : Nat} {b : Int} (ht : (t : Int) = b % 8) (hb : 8 ≤ b) {Ps : List Piece}
    (hP : ∀ P ∈ Ps, P.i < 8 ∧ P.Ok K a1 b t) (hn : (Ps.map fun P => 4 * P.i + P.m).Nodup)
    (hc : ∀ i, i < 8 → Cov K a1 (Ps.map fun P => 4 * P.i + P.m) i) : Exact K ((a1 : Int) - 1) b (glued K Ps) := by
  have mlt : ∀ P ∈ Ps, P.m < 4 := by
    intro P hp; rcases (hP P hp).2.2 with h | h | h | h <;> omega
  have key : ∀ P ∈ Ps, 4 * P.i + P.m ∈ Ps.map fun P => 4 * P.i + P.m := fun P hp => List.mem_map.2 ⟨P, hp, rfl⟩
  -- every class that is used exists, and the elements belong to the smaller set
  have val : ∀ P ∈ Ps, valid K P.i = true := by
    intro P hp
    rcases hc P.i (hP P hp).1 with h | h | h
    · exact absurd (key P hp) (h.2 _ (mlt P hp))
    · exact h.1
    · exact h.1
  have bz : 1 ≤ b / 8 := by omega
  have zin : ∀ i, 1 ≤ cA K i a1 → hO K.h i = 0 → InCh K i a1 b t (0, false) := by
    intro i h1 h0; rw [inCh_iff, h0]; simp; omega
  have zin' : ∀ i, valid K i = true → 1 ≤ cA2 K i a1 → hO K.h i = 0 → tO K i = true → InCh K i a1 b t (0, true) := by
    intro i hi h1 h0 ht'
    obtain ⟨c1, c2, c3, c4⟩ := ch_le hK hi a1 t
    rw [inCh_iff, h0]; simp [ht']; omega
  have zout : ∀ i, valid K i = true → hO K.h i = 0 → InCh K i a1 b t (0, true) → tO K i = true ∧ 1 ≤ cA2 K i a1 := by
    intro i hi h0 h
    obtain ⟨c1, c2, c3, c4⟩ := ch_le hK hi a1 t
    rw [inCh_iff, h0] at h; simp at h; exact ⟨h.1, by omega⟩
  have inch : ∀ P ∈ Ps, ∀ e ∈ P.l, InCh K P.i a1 b t e ∧ (P.i = 0 → K.cored = true → e.1 ≠ 0) := by
    intro P hp e he
    have hk := key P hp
    rcases (hP P hp).2.2 with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩
    · refine ⟨(h e).1 he, fun h0 hc' => ?_⟩
      rw [m] at hk
      rcases hc P.i (hP P hp).1 with c | c | c
      · exact absurd hk (c.2 0 (by omega))
      · exact absurd ⟨hc', h0⟩ c.2.1
      · exact absurd hk c.2.2.2.1
    · exact ⟨((h e).1 he).1, fun _ _ => ((h e).1 he).2⟩
    · rw [m] at hk
      rcases hc P.i (hP P hp).1 with c | c | c
      · exact absurd hk (c.2 2 (by omega))
      · exact absurd hk c.2.2.2.2.1
      · rw [h, List.mem_singleton] at he
        subst he
        exact ⟨zin _ c.2.2.1 c.2.1, fun h0 hc' => absurd ⟨hc', h0⟩ (c.2.2.2.2.2.1.1 hk)⟩
    · rw [m] at hk
      rcases hc P.i (hP P hp).1 with c | c | c
      · exact absurd hk (c.2 3 (by omega))
      · exact absurd hk c.2.2.2.2.2
      · rw [h, List.mem_singleton] at he
        subst he
        obtain ⟨c1, c2, c3⟩ := c.2.2.2.2.2.2.1 hk
        exact ⟨zin' _ c.1 c3 c.2.1 c2, fun h0 hc' => absurd ⟨hc', h0⟩ c1⟩
  have fits : ∀ P ∈ Ps, ∀ e ∈ P.l, Fits K P.i e := fun P hp e he => ((inSet_lift hK (val P hp) ht e).1 (inch P hp e he).1).1
  rw [exact_iff]
  constructor
  · -- no element occurs twice
    unfold glued
    rw [List.flatMap_def]; refine List.pairwise_flatten.2 ?_
    constructor
    · intro l hl
      obtain ⟨P, hp, rfl⟩ := List.mem_map.1 hl
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (hP P hp).2.1)
      intro x y hx hy hxy e
      have a := clsOf_lift hK (val P hp) (fits P hp x hx)
      have b := clsOf_lift hK (val P hp) (fits P hp y hy)
      rw [e] at a; exact hxy (a.2.symm.trans b.2)
    · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (List.pairwise_map.1 hn))
      intro P Q hp hq hne x hx y hy e
      obtain ⟨x1, h1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨x2, h2, rfl⟩ := List.mem_map.1 hy
      have a := clsOf_lift hK (val P hp) (fits P hp x1 h1)
      have b := clsOf_lift hK (val Q hq) (fits Q hq x2 h2)
      rw [← e] at b
      have ei : P.i = Q.i := a.1.symm.trans b.1
      have ex : x1 = x2 := a.2.symm.trans b.2
      subst ex
      have kp := key P hp; have kq := key Q hq
      have cv := hc P.i (hP P hp).1
      rw [← ei] at kq hne
      have np : ∀ m, m < 4 → 4 * P.i + m = 4 * P.i + m := fun _ _ => rfl
      rcases (hP P hp).2.2 with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ <;> rcases (hP Q hq).2.2 with ⟨m', h'⟩ | ⟨m', h'⟩ | ⟨m', h'⟩ | ⟨m', h'⟩ <;>
        rw [m] at kp hne <;> rw [m'] at kq hne
      all_goals first
        | exact hne rfl
        | (rcases cv with c | c | c
           · exact absurd kp (c.2 _ (by omega))
           · first | exact absurd kp c.2.2.2.1 | exact absurd kp c.2.2.2.2.1 | exact absurd kp c.2.2.2.2.2 |
               exact absurd kq c.2.2.2.1 | exact absurd kq c.2.2.2.2.1 | exact absurd kq c.2.2.2.2.2
           · first | exact absurd kp c.2.2.2.1 | exact absurd kq c.2.2.2.1 |
               (rw [h] at h1; rw [h'] at h2; simp at h1 h2; rw [h1] at h2; simp at h2) |
               (rw [h, List.mem_singleton] at h1; rw [h1] at h2; exact ((h' _).1 h2).2 rfl) |
               (rw [h', List.mem_singleton] at h2; rw [h2] at h1; exact ((h _).1 h1).2 rfl))
  · intro e
    unfold glued
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨P, hp, he⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      have h1 := inch P hp x hx
      have h2 := (inSet_lift hK (val P hp) ht x).1 h1.1
      refine ⟨h2.2.1, h2.2.2.1, fun hc' h0 => ?_, h2.2.2.2.2⟩
      have := lift_zero (val P hp) hK h2.1 h0
      exact h1.2 this.1 hc' this.2
    · intro he
      obtain ⟨c1, c2, c3⟩ := lift_cls hK he.1 he.2.1
      have hu : InSet K.unc ((a1 : Int) - 1) b (lift K (clsOf K e) (chOf K e)) := by
        rw [c3]; exact ⟨he.1, he.2.1, by simp [Kind.unc], he.2.2.2⟩
      have hin : InCh K (clsOf K e) a1 b t (chOf K e) := (inSet_lift hK c1 ht _).2 ⟨c2, hu⟩
      have hi8 : clsOf K e < 8 := by simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at c1; exact c1.1
      have get : ∀ m, m < 4 → 4 * clsOf K e + m ∈ (Ps.map fun P => 4 * P.i + P.m) → ∃ P ∈ Ps, P.i = clsOf K e ∧ P.m = m := by
        intro m hm h
        obtain ⟨P, hp, e'⟩ := List.mem_map.1 h
        have := mlt P hp
        exact ⟨P, hp, by omega, by omega⟩
      have fin : ∀ P ∈ Ps, P.i = clsOf K e → chOf K e ∈ P.l → ∃ P ∈ Ps, e ∈ P.l.map (lift K P.i) :=
        fun P hp hi h => ⟨P, hp, List.mem_map.2 ⟨_, h, by rw [hi, c3]⟩⟩
      rcases hc _ hi8 with c | c | c
      · rw [c1] at c; exact absurd c.1 (by simp)
      · obtain ⟨P, hp, h1, h2⟩ := get 0 (by omega) c.2.2.1
        refine fin P hp h1 ?_
        rcases (hP P hp).2.2 with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ <;> first | omega | skip
        exact (h _).2 (by rw [h1]; exact hin)
      · obtain ⟨-, d0, d1, -, d2, d3, d4⟩ := c
        by_cases hz : (chOf K e).1 = 0
        · have nc : ¬ (K.cored = true ∧ clsOf K e = 0) := by
            rintro ⟨h1, h2⟩
            refine he.2.2.1 h1 ?_
            rw [← c3, h2]; unfold lift
            rw [if_pos (by rw [hK.cored h1]; rfl)]
            simp only; omega
          cases hs : (chOf K e).2 with
          | false =>
            obtain ⟨P, hp, h1, h2⟩ := get 2 (by omega) (d3.2 nc)
            refine fin P hp h1 ?_
            rcases (hP P hp).2.2 with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ <;> first | omega | skip
            rw [h, List.mem_singleton]; exact Prod.ext hz hs
          | true =>
            have e0 : chOf K e = (0, true) := Prod.ext hz hs
            rw [e0] at hin
            obtain ⟨P, hp, h1, h2⟩ := get 3 (by omega) (d4.2 ⟨nc, zout _ c1 d0 hin⟩)
            refine fin P hp h1 ?_
            rcases (hP P hp).2.2 with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ <;> first | omega | skip
            rw [h, List.mem_singleton]; exact e0
        · obtain ⟨P, hp, h1, h2⟩ := get 1 (by omega) d2
          refine fin P hp h1 ?_
          rcases (hP P hp).2.2 with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ <;> first | omega | skip
          exact (h _).2 ⟨by rw [h1]; exact hin, hz⟩

end

end CubePlusC
