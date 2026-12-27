import CubePlusC.Induct
import CubePlusC.StripRow
import CubePlusC.FreeRows
import CubePlusC.NoRowDegree
/-!
# Section 7: the two theorems that depend on the base

`BaseHolds` (Base.lean) is a hypothesis of both theorems.  It has not been checked in Lean.
-/
set_option maxRecDepth 100000
namespace CubePlusC

/-! ## The number 0 is put back -/

/-- a path on a set without 0, with an end 1 or 8 (doubled 2, 16), gives a path on the set with 0 -/
theorem put_zero {K : Kind} {a b a' b' : Int} {v : Int} {q : Elem} (hv : v = 2 ∨ v = 16)
    (hs : ∀ e, InSet (I1 0) a' b' e ↔ e = (0, false) ∨ InSet K a b e) (h0 : ¬ InSet K a b (0, false)) (ho : K.twoSided = false)
    (P : HasObject K a b (v, false) q) : HasPath (I1 0) a' b' := by
  rw [hasObject_iff] at P
  obtain ⟨l, h1, h2, h3, -⟩ := P
  rw [exact_iff] at h1
  refine ⟨(0, false) :: l, exact_iff.2 ⟨List.nodup_cons.2 ⟨fun h => h0 ((h1.2 _).1 h), h1.1⟩, fun e => ?_⟩, ?_⟩
  · rw [List.mem_cons, h1.2, hs]
  · rw [ho] at h2
    cases l with
    | nil => trivial
    | cons x l =>
      simp only [List.head?_cons, Option.some.injEq] at h3
      subst h3
      refine ⟨⟨?_, by simp [I1]⟩, h2⟩
      rcases hv with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩

/-- an end 1 or 8 -/
def endZ (c : Nat) : Bool := Nat.beq c 65 || Nat.beq c 72

theorem endZ_ok {c : Nat} (h : endZ c = true) (K : Kind) (hh : K.h = 0) : ∃ v, (v = 2 ∨ v = 16) ∧ en K c = (v, false) := by
  unfold endZ at h
  rw [Bool.or_eq_true] at h
  unfold en; rw [hh]
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]; exact ⟨2, Or.inl rfl, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h]; exact ⟨16, Or.inr rfl, rfl⟩

theorem put_zero' {K : Kind} {a b a' b' : Int} (hh : K.h = 0) (hs : ∀ e, InSet (I1 0) a' b' e ↔ e = (0, false) ∨ InSet K a b e)
    (h0 : ¬ InSet K a b (0, false)) (ho : K.twoSided = false) {e : Nat × Nat} (he : (endZ e.1 || endZ e.2) = true)
    (P : HasObject K a b (en K e.1) (en K e.2)) : HasPath (I1 0) a' b' := by
  rw [Bool.or_eq_true] at he
  rcases he with h | h
  · obtain ⟨v, hv, e1⟩ := endZ_ok h K hh
    rw [e1] at P; exact put_zero hv hs h0 ho P
  · obtain ⟨v, hv, e1⟩ := endZ_ok h K hh
    rw [e1] at P; exact put_zero hv hs h0 ho (rev_object P)

/-! ## From the pair (c, n) to a kind, a and b -/

/-- kind number: 2 for odd c, 0 for c = 0 and c = 2, 1 for even c ≥ 4 -/
def kOf (c : Nat) : Nat := if c % 2 = 1 then 2 else if c ≤ 2 then 0 else 1
/-- a + 1 -/
def aOf (c : Nat) : Nat := if c ≤ 2 then 0 else c / 2

theorem kOf_le (c : Nat) : kOf c ≤ 2 := by unfold kOf; split <;> (try split) <;> omega

/-- there is a member whose ends can be used -/
def endsOk (c : Nat) : Bool :=
  if c % 2 = 1 then !(mem 2 (aOf c)).isEmpty else if c = 0 then !(mem 0 0).isEmpty
  else (mem (kOf c) (aOf c)).any (fun e => endZ e.1 || endZ e.2) || topT.any fun x => Nat.beq x.1 (kOf c) && Nat.beq x.2 (aOf c)

theorem ends_small : ((List.range 92).all endsOk) = true := by decide +kernel

theorem ends_ok (c : Nat) : endsOk c = true := by
  by_cases h : c < 92
  · exact List.all_eq_true.1 ends_small c (List.mem_range.2 h)
  · have h1 := List.all_eq_true.1 ends_small 90 (by decide)
    have h2 := List.all_eq_true.1 ends_small 91 (by decide)
    have m1 : (mem 1 45).any (fun e => endZ e.1 || endZ e.2) = true := by decide +kernel
    have m2 : (!(mem 2 45).isEmpty) = true := by decide +kernel
    unfold endsOk kOf aOf
    rw [if_neg (show ¬ c ≤ 2 by omega)]
    split
    · rw [mem_45 (by omega)]; exact m2
    · rw [if_neg (by omega), if_neg (by omega), mem_45 (by omega), m1]; rfl

theorem kd0 : kd 0 = I1 0 := rfl
theorem kd1 : kd 1 = ⟨0, false, 0, 0, true⟩ := rfl
theorem kd2 : kd 2 = I1 1 := rfl

theorem mm_ne {k a1 : Nat} (h : k ≠ 10) : mm k a1 = mem k a1 := by
  unfold mm; rw [beq_false h, Bool.and_false]

theorem obj_path {h : Nat} {a b : Int} {p q : Elem} (P : HasObject (I1 h) a b p q) : HasPath (I1 h) a b := by
  rw [hasObject_iff] at P
  obtain ⟨l, h1, h2, -⟩ := P
  exact ⟨l, h1, h2⟩

/-- the main case of Section 7 -/
theorem row_main (H : BaseHolds) {c n b : Nat} (hn : n = b + (c + 1) / 2) (hd : DomB (kOf c) (aOf c) b) : HasRow c n := by
  have he := ends_ok c
  have T := theorem_10 H _ (kOf c) (aOf c) b rfl hd
  have hk2 := kOf_le c
  have hk : kOf c < 15 := by omega
  have hb := dom_b hk hd
  rw [mm_ne (by omega)] at T
  by_cases h1 : c % 2 = 1
  · have k2 : kOf c = 2 := by unfold kOf; rw [if_pos h1]
    have a2 : aOf c = c / 2 := by unfold aOf; split <;> omega
    unfold endsOk at he
    rw [if_pos h1] at he
    rw [k2] at T
    cases hm : mem 2 (aOf c) with
    | nil => rw [hm] at he; cases he
    | cons e L =>
      have := T e (by rw [hm]; exact List.mem_cons_self)
      rw [kd2, a2] at this
      exact row_of_path (h := 1) (by omega) (by omega) (by omega) (obj_path this)
  by_cases h0 : c = 0
  · subst h0
    unfold endsOk at he
    rw [if_neg (by omega), if_pos rfl] at he
    cases hm : mem 0 0 with
    | nil => rw [hm] at he; cases he
    | cons e L =>
      have : HasObject (kd 0) ((0 : Nat) - 1 : Int) b _ _ := T e (by show e ∈ mem 0 0; rw [hm]; exact List.mem_cons_self)
      rw [kd0] at this
      exact row_of_path (h := 0) (by omega) (by omega) (by omega) (obj_path this)
  -- even c ≥ 2: a member with an end 1 or 8
  obtain ⟨e, hz, P⟩ : ∃ e : Nat × Nat, (endZ e.1 || endZ e.2) = true ∧
      HasObject (kd (kOf c)) ((aOf c : Int) - 1) b (en (kd (kOf c)) e.1) (en (kd (kOf c)) e.2) := by
    unfold endsOk at he
    rw [if_neg h1, if_neg h0, Bool.or_eq_true] at he
    rcases he with he | he
    · obtain ⟨e, he, hz⟩ := List.any_eq_true.1 he
      exact ⟨e, hz, T e he⟩
    · obtain ⟨x, hx, he⟩ := List.any_eq_true.1 he
      rw [Bool.and_eq_true] at he
      have e1 := Nat.eq_of_beq_eq_true he.1
      have e2 := Nat.eq_of_beq_eq_true he.2
      refine ⟨(65, 66), rfl, top_pairs H ?_ hd⟩
      rw [← e1, ← e2]; exact hx
  by_cases h2 : c = 2
  · subst h2
    have P : HasObject (I1 0) (((0 : Nat) : Int) - 1) b (en (I1 0) e.1) (en (I1 0) e.2) := P
    refine row_of_path (h := 0) (a := 0) (b := b) (by omega) (by omega) (by omega) (put_zero' (K := I1 0) rfl ?_ ?_ rfl hz P)
    · intro e
      obtain ⟨v, s⟩ := e
      unfold InSet I1
      cases s <;> simp <;> omega
    · unfold InSet I1; simp
  · have k1 : kOf c = 1 := by unfold kOf; rw [if_neg h1, if_neg (by omega)]
    have a1 : aOf c = c / 2 := by unfold aOf; rw [if_neg (by omega)]
    rw [k1, a1, kd1] at P
    refine row_of_path (h := 0) (a := ((c / 2 : Nat) : Int) - 1) (b := b) (by omega) (by omega) (by omega) (put_zero' (K := ⟨0, false, 0, 0, true⟩) rfl ?_ ?_ rfl hz P)
    · intro e
      obtain ⟨v, s⟩ := e
      unfold InSet I1
      cases s <;> simp <;> omega
    · unfold InSet; simp

/-! ## The pairs with c ≤ 273 -/

theorem dM_ok' {k a1 b : Nat} (h : (dM k a1).testBit b = true) : DomB k a1 b := by
  unfold dM at h
  cases hb : Nat.ble a1 131 with
  | true =>
    rw [hb] at h
    obtain ⟨w, hw, h⟩ := (testBit_orM _ _ _).1 h
    have h := (testBit_rg _ _ _).1 h
    rw [mn_eq] at h
    have h2 : b < min (w / 65536 + 1) 5400 := h.2
    exact Or.inl ⟨Nat.le_of_ble_eq_true hb, w, hw, h.1, Or.inl (by omega)⟩
  | false =>
    rw [hb] at h
    have h := (testBit_rg _ _ _).1 h
    have h1 : a1 + 5 - mb (kd k) ≤ b := h.1
    refine Or.inr ⟨?_, by omega⟩
    rcases Nat.lt_or_ge 131 a1 with h | h
    · exact h
    · rw [Nat.ble_eq_true_of_le h] at hb; cases hb

/-- one mask for all listed rows: the bit 2048 c + n for the pair (c, n) -/
noncomputable def freeM (Y : List (List (Nat × Nat × Nat))) : Nat := List.rec 0 (fun l _ r => List.rec r
  (fun x _ r' => Nat.lor r' (rg (Nat.add (Nat.mul 2048 x.1) x.2.1) (Nat.add (Nat.mul 2048 x.1) (Nat.add x.2.1 x.2.2)))) l) Y

theorem freeM_ok {i : Nat} : ∀ {Y : List (List (Nat × Nat × Nat))}, (freeM Y).testBit i = true →
    ∃ l ∈ Y, ∃ x ∈ l, 2048 * x.1 + x.2.1 ≤ i ∧ i < 2048 * x.1 + (x.2.1 + x.2.2)
  | [], h => by simp [freeM] at h
  | l0 :: Y, h => by
    have key : ∀ (l : List (Nat × Nat × Nat)) (r : Nat), (List.rec r (fun x _ r' => Nat.lor r' (rg (Nat.add (Nat.mul 2048 x.1) x.2.1)
        (Nat.add (Nat.mul 2048 x.1) (Nat.add x.2.1 x.2.2)))) l : Nat).testBit i = true →
        r.testBit i = true ∨ ∃ x ∈ l, 2048 * x.1 + x.2.1 ≤ i ∧ i < 2048 * x.1 + (x.2.1 + x.2.2) := by
      intro l r
      induction l with
      | nil => exact fun h => Or.inl h
      | cons x l ih =>
        intro h
        have h : ((_ : Nat) ||| rg (2048 * x.1 + x.2.1) (2048 * x.1 + (x.2.1 + x.2.2))).testBit i = true := h
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_rg] at h
        rcases h with h | h
        · rcases ih h with h | ⟨y, hy, e⟩
          · exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
        · exact Or.inr ⟨x, List.mem_cons_self, h⟩
    rcases key l0 (freeM Y) h with h | ⟨y, hy, e⟩
    · obtain ⟨l, hl, h⟩ := freeM_ok h
      exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
    · exact ⟨l0, List.mem_cons_self, y, hy, e⟩

theorem runs_small : (freeRuns.all fun l => l.all fun x => Nat.ble (x.2.1 + x.2.2) 2048) = true := by decide +kernel

theorem free_row {c n : Nat} (hn : n < 2048) (h : (freeM freeRuns).testBit (2048 * c + n) = true) : HasRow c n := by
  obtain ⟨l, hl, x, hx, h1, h2⟩ := freeM_ok h
  have := Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 runs_small l hl) x hx)
  refine free_rows_ok (c, n) (List.mem_flatMap.2 ⟨l, hl, List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨n, ?_, ?_⟩⟩⟩)
  · rw [List.mem_range'_1]; omega
  · rw [show x.1 = c by omega]

/-- the smallest n that is claimed -/
def lowN (c : Nat) : Nat := if c ≤ 89 then N c else c + 1

noncomputable def covC (F c : Nat) : Bool := frc (fun T => Nat.beq (Nat.land T (Nat.lor (Nat.shiftRight F (Nat.mul 2048 c))
  (Nat.shiftLeft (dM (kOf c) (aOf c)) ((c + 1) / 2)))) T) (rg (lowN c) 1100)

theorem cov_all : frc (fun F => (List.range 274).all (covC F)) (freeM freeRuns) = true := by decide +kernel

theorem low_ge {c : Nat} : c + 1 ≤ lowN c := by unfold lowN N; repeat' split <;> try omega

theorem row_small_c (H : BaseHolds) {c n : Nat} (hc : c ≤ 273) (h : lowN c ≤ n) : HasRow c n := by
  have low := low_ge (c := c)
  by_cases hn : n < 1100
  · have cv := cov_all
    rw [frc_eq] at cv
    have cv := List.all_eq_true.1 cv c (List.mem_range.2 (by omega))
    unfold covC at cv
    rw [frc_eq] at cv
    have cv : rg (lowN c) 1100 &&& ((freeM freeRuns >>> (2048 * c)) ||| (dM (kOf c) (aOf c) <<< ((c + 1) / 2))) = rg (lowN c) 1100 :=
      Nat.eq_of_beq_eq_true cv
    have t := (testBit_rg (lowN c) 1100 n).2 ⟨h, hn⟩
    rw [← cv, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at t
    rcases t.2 with t | t
    · exact free_row (by omega) t
    · exact row_main H (by omega) (dM_ok' t.2)
  · -- n ≥ 1100
    have ha : aOf c ≤ c / 2 := by unfold aOf; split <;> omega
    refine row_main H (b := n - (c + 1) / 2) (by omega) ?_
    by_cases h1 : aOf c ≤ 131
    · have dl : ((List.range 274).all fun c => (Nat.ble 132 (aOf c)) || (domR (kOf c) (aOf c)).any fun w => Nat.beq (w / 65536) 65535 && Nat.ble (w % 65536) 660)
          = true := by decide +kernel
      have dl := List.all_eq_true.1 dl c (List.mem_range.2 (by omega))
      rw [Bool.or_eq_true] at dl
      rcases dl with dl | dl
      · have := Nat.le_of_ble_eq_true dl; omega
      · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 dl
        rw [Bool.and_eq_true] at h
        have h2 := Nat.eq_of_beq_eq_true h.1
        have h3 := Nat.le_of_ble_eq_true h.2
        exact Or.inl ⟨h1, w, hw, by omega, Or.inr h2⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- c ≥ 274 -/
theorem row_large_c (H : BaseHolds) {c n : Nat} (hc : 274 ≤ c) (h : c + 1 ≤ n) : HasRow c n := by
  have a1 : aOf c = c / 2 := by unfold aOf; rw [if_neg (by omega)]
  by_cases hs : n ≤ c + 4
  · obtain ⟨m, rfl⟩ : ∃ m, n = c + m := ⟨n - c, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one c with e | e
    · refine row_of_path (h := 0) (a := (c / 2 - 1 : Nat)) (b := ((c / 2 - 1 : Nat) : Int) + (m + 1 : Nat)) (by omega) (by omega) (by omega) ?_
      exact strip_free (by omega) (by omega) (by omega) (by omega)
    · refine row_of_path (h := 1) (a := (c / 2 - 1 : Nat)) (b := ((c / 2 - 1 : Nat) : Int) + (m + 1 : Nat)) (by omega) (by omega) (by omega) ?_
      exact strip_free (by omega) (by omega) (by omega) (by omega)
  · refine row_main H (b := n - (c + 1) / 2) (by omega) (Or.inr ⟨by omega, by omega⟩)

/-! ## The theorems -/

/-- Everything here except the hypothesis `BaseHolds` is checked in Lean. -/
theorem row_iff_of_base (base : BaseHolds) : ∀ c n : Nat, 90 ≤ c → 2 ≤ n → (HasRow c n ↔ c ≤ n + 1) := by
  intro c n hc hn
  constructor
  · intro hr
    rcases Nat.lt_or_ge (n + 1) c with h | h
    · exact absurd hr (no_row_of_lt c n hn h)
    · exact h
  · intro h
    by_cases h0 : n + 1 = c ∨ n = c
    · exact row_zigzag (by omega) h0
    by_cases h1 : c ≤ 273
    · exact row_small_c base h1 (by unfold lowN; rw [if_neg (by omega)]; omega)
    · exact row_large_c base (by omega) (by omega)

theorem below_N : ((List.range 90).all fun c => degreeRuns.any fun r => Nat.beq r.1 c && (Nat.ble r.2.1 (N c - 1) && Nat.ble (N c) (r.2.1 + r.2.2.1)))
    = true := by decide +kernel

/-- Everything here except the hypothesis `BaseHolds` is checked in Lean. -/
theorem small_c_of_base (base : BaseHolds) : ∀ c : Nat, c ≤ 89 → (∀ n, N c ≤ n → HasRow c n) ∧ ¬ HasRow c (N c - 1) := by
  intro c hc
  refine ⟨fun n hn => row_small_c base (by omega) (by unfold lowN; rw [if_pos hc]; exact hn), ?_⟩
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 below_N c (List.mem_range.2 (by omega)))
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 := Nat.le_of_ble_eq_true h.2.1
  have h3 := Nat.le_of_ble_eq_true h.2.2
  have h4 : 1 ≤ N c := by unfold N; repeat' split <;> try omega
  refine no_row_degree (c, N c - 1) (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨N c - 1, ?_, by rw [h1]⟩⟩)
  rw [List.mem_range'_1]; omega

end CubePlusC
