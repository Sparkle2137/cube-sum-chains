import CubeRow.Data
/-!
# Gluing rows: a checker and its soundness, for all sizes at once
-/
namespace CubeRow

def mem (i : Nat) : Kind × El × El := fam.getD i (.A, (20, false), (160, false))

/-- member `i` of the family has a path of size `n` -/
def Has (i n : Nat) : Prop := Obj (mem i).1 n (mem i).2.1 (mem i).2.2

/-- first and last element of a piece -/
def Piece.ends (kt : Bool) : Piece → El × El
  | .sing v s => ((v, s), (v, s))
  | .lft f _ q sd rv =>
    if rv then (lift kt sd q (mem f).2.2, lift kt sd q (mem f).2.1)
    else (lift kt sd q (mem f).2.1, lift kt sd q (mem f).2.2)

def Piece.descs (kt : Bool) : Piece → List Desc
  | .sing _ _ => []
  | .lft f dl q sd _ => CubeRow.descs (mem f).1 kt sd dl q

def Piece.sings : Piece → List El
  | .sing v s => [(v, s)]
  | .lft .. => []

def Piece.ok (kt : Bool) : Piece → Bool
  | .sing _ _ => true
  | .lft f _ q _ _ => decide (f < 45) && decide (q ≤ 7) && ((mem f).1.sided || (!kt && q == 0))

/-- the size needed for a piece is available -/
def Piece.Avail (m : Nat) : Piece → Prop
  | .sing _ _ => True
  | .lft f dl _ _ _ => Has f (m + dl - 1)

def adjB (sd : Bool) (x y : El) : Bool :=
  (!sd || x.2 != y.2) && (List.range 16).any fun k => x.1 + y.1 == 2 * k ^ 3

theorem adjB_sound {sd : Bool} {x y : El} (h : adjB sd x y = true) : Adj sd x y := by
  simp only [adjB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨h1, k, _, hk⟩ := h
  refine ⟨?_, k, hk⟩
  intro hs; subst hs; simpa using h1

def jointsOK (kt : Bool) : List Piece → Bool
  | [] => true
  | [_] => true
  | p :: q :: l => adjB kt (p.ends kt).2 (q.ends kt).1 && jointsOK kt (q :: l)

def lastEnd (kt : Bool) : List Piece → Option El
  | [] => none
  | [p] => some (p.ends kt).2
  | _ :: q :: l => lastEnd kt (q :: l)

def one (x y : El) : Nat := if x = y then 1 else 0

def Piece.cnt (kt : Bool) (m : Nat) (y : El) (p : Piece) : Nat :=
  sumN ((p.descs kt).map fun d => ind m d y) + sumN (p.sings.map fun x => one x y)

/-- one piece -/
theorem piece_path {kt : Bool} {m : Nat} (hm : 1 ≤ m) (p : Piece) (hok : p.ok kt = true)
    (hav : p.Avail m) : ∃ l : List El, (∀ y, l.count y = p.cnt kt m y) ∧ Linked (Adj kt) l ∧
      l.head? = some (p.ends kt).1 ∧ l.getLast? = some (p.ends kt).2 := by
  cases p with
  | sing v s =>
    refine ⟨[(v, s)], ?_, trivial, rfl, rfl⟩
    intro y
    simp [Piece.cnt, Piece.descs, Piece.sings, sumN, one, List.count_cons]
  | lft f dl q sd rv =>
    obtain ⟨l, hl⟩ := hav
    simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hok
    obtain ⟨⟨_, hq⟩, hs⟩ := hok
    have hc := count_lift (kt := kt) (sd := sd) hm hq hl
    have hk := linked_lift (kt := kt) (sd := sd) hq
      (by intro h; rcases hs with h' | h'
          · rw [h] at h'; cases h'
          · exact h') hl
    have h1 : (l.map (lift kt sd q)).head? = some (lift kt sd q (mem f).2.1) := by
      rw [List.head?_map, hl.first]; rfl
    have h2 : (l.map (lift kt sd q)).getLast? = some (lift kt sd q (mem f).2.2) := by
      rw [List.getLast?_map, hl.last]; rfl
    cases rv with
    | false =>
      refine ⟨l.map (lift kt sd q), ?_, hk, h1, h2⟩
      intro y; rw [hc]; simp [Piece.cnt, Piece.descs, Piece.sings, sumN]
    | true =>
      refine ⟨(l.map (lift kt sd q)).reverse, ?_, hk.reverse fun _ _ => Adj.symm, ?_, ?_⟩
      · intro y; rw [List.count_reverse, hc]; simp [Piece.cnt, Piece.descs, Piece.sings, sumN]
      · rw [List.head?_reverse]; exact h2
      · rw [List.getLast?_reverse]; exact h1

/-- Lemma 5: writing the pieces one after another -/
theorem glue {kt : Bool} {m : Nat} (hm : 1 ≤ m) : ∀ (p : Piece) (ps : List Piece),
    (∀ q ∈ p :: ps, q.ok kt = true) → (∀ q ∈ p :: ps, q.Avail m) → jointsOK kt (p :: ps) = true →
    ∃ l : List El, (∀ y, l.count y = sumN ((p :: ps).map (Piece.cnt kt m y))) ∧ Linked (Adj kt) l ∧
      l.head? = some (p.ends kt).1 ∧ l.getLast? = lastEnd kt (p :: ps) := by
  intro p ps
  induction ps generalizing p with
  | nil =>
    intro hok hav _
    obtain ⟨l, h1, h2, h3, h4⟩ := piece_path hm p (hok p (by simp)) (hav p (by simp))
    exact ⟨l, by intro y; simp [h1, sumN], h2, h3, h4⟩
  | cons p' ps ih =>
    intro hok hav hj
    simp only [jointsOK, Bool.and_eq_true] at hj
    obtain ⟨l, h1, h2, h3, h4⟩ := piece_path hm p (hok p (by simp)) (hav p (by simp))
    obtain ⟨l', h1', h2', h3', h4'⟩ := ih p' (fun q hq => hok q (List.mem_cons_of_mem _ hq))
      (fun q hq => hav q (List.mem_cons_of_mem _ hq)) hj.2
    refine ⟨l ++ l', ?_, ?_, ?_, ?_⟩
    · intro y; rw [List.count_append, h1, h1']; simp [sumN]
    · refine linked_append h2 h2' ?_
      intro a b ha hb
      rw [h4] at ha; rw [h3'] at hb
      cases ha; cases hb
      exact adjB_sound hj.1
    · simp [h3]
    · rw [List.getLast?_append, h4', lastEnd]
      cases hl : lastEnd kt (p' :: ps) with
      | some x => rfl
      | none =>
        rw [hl] at h4'
        rw [List.getLast?_eq_none_iff] at h4'
        rw [h4'] at h3'; cases h3'

/-! ### The covering check -/

def keyD (s : Bool) (r : Nat) (d : Desc) : Bool := d.s == s && d.lo % 16 == r
def keyS (s : Bool) (r : Nat) (x : El) : Bool := x.2 == s && x.1 % 16 == r

/-- smallest number `≥ lo` that is `≡ r (mod 16)`, for `lo ≤ 16`, `r < 16` -/
def firstEl (lo r : Nat) : Nat := if lo ≤ r then r else r + 16

def classOK (K : Kind) (t : Nat) (D : List Desc) (S : List El) (s : Bool) (r : Nat) : Bool :=
  let T := 2 * t + K.hi s + 31
  if (!s || K.sided) && decide (r % 2 = K.lo s % 2) then
    match D, S with
    | [d], [] => decide (d.lo = firstEl (K.lo s) r) && decide (r ≤ d.H)
        && decide ((d.H - r) / 16 = (T - r) / 16)
    | [d], [x] => decide (x.1 = firstEl (K.lo s) r) && decide (d.lo = firstEl (K.lo s) r + 16)
        && decide (r ≤ d.H) && decide ((d.H - r) / 16 = (T - r) / 16)
    | _, _ => false
  else D.isEmpty && S.isEmpty

def coverOK (K : Kind) (t : Nat) (ps : List Piece) : Bool :=
  let D := ps.flatMap (Piece.descs K.sided)
  let S := ps.flatMap Piece.sings
  [false, true].all fun s => (List.range 16).all fun r =>
    classOK K t (D.filter (keyD s r)) (S.filter (keyS s r)) s r

theorem sum_cnt (kt : Bool) (m : Nat) (y : El) (ps : List Piece) :
    sumN (ps.map (Piece.cnt kt m y)) = sumN ((ps.flatMap (Piece.descs kt)).map fun d => ind m d y)
      + sumN ((ps.flatMap Piece.sings).map fun x => one x y) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, sumN_append, sumN, ih, Piece.cnt]
    omega

theorem sum_filter {α : Type} (f : α → Nat) (p : α → Bool) (h : ∀ a, p a = false → f a = 0)
    (l : List α) : sumN (l.map f) = sumN ((l.filter p).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a with
    | true => simp [hp, sumN, ih]
    | false => simp [hp, sumN, ih, h a hp]

theorem lo_le (K : Kind) (s : Bool) : K.lo s ≤ 2 := by cases K <;> cases s <;> decide

theorem class_sound {K : Kind} {t m : Nat} {D : List Desc} {S : List El} {v : Nat} {s : Bool}
    (hm : 4 ≤ m) (hD : ∀ d ∈ D, keyD s (v % 16) d = true) (hS : ∀ x ∈ S, keyS s (v % 16) x = true)
    (h : classOK K t D S s (v % 16) = true) :
    sumN (D.map fun d => ind m d (v, s)) + sumN (S.map fun x => one x (v, s))
      = if inG K (8 * m + t) (v, s) then 1 else 0 := by
  unfold classOK at h
  have hlo := lo_le K s
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    split at h
    · rename_i d
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hd := hD d (by simp)
      simp only [keyD, Bool.and_eq_true, beq_iff_eq] at hd
      simp only [List.map_cons, List.map_nil, sumN, Nat.add_zero, ind]
      apply ite_congr'
      rw [inG_iff]
      simp only [hd.1, hd.2, true_and, hc.1]
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [h1]; unfold firstEl
      split <;> constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> omega
    · rename_i d x
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hd := hD d (by simp)
      have hx := hS x (by simp)
      simp only [keyD, keyS, Bool.and_eq_true, beq_iff_eq] at hd hx
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      simp only [List.map_cons, List.map_nil, sumN, Nat.add_zero, ind, one]
      have hxe : (x = (v, s)) ↔ x.1 = v := by
        constructor
        · intro h; rw [h]
        · intro h; exact Prod.ext h hx.1
      have key : inG K (8 * m + t) (v, s) = true ↔ (v = x.1 ∨ (d.lo ≤ v ∧ v + 32 ≤ 16 * m + d.H)) := by
        rw [inG_iff, h0, h1]
        simp only [hc.1, true_and]
        unfold firstEl
        split <;> constructor <;> intro h <;> omega
      have hne : ¬ (v = x.1 ∧ d.lo ≤ v) := by omega
      by_cases h4 : v = x.1
      · have h5 : ¬ d.lo ≤ v := fun h => hne ⟨h4, h⟩
        rw [if_pos (key.2 (Or.inl h4)), if_pos (hxe.2 h4.symm), if_neg]
        rintro ⟨_, _, h, _⟩; exact h5 h
      · rw [if_neg fun h => h4 (hxe.1 h).symm, Nat.add_zero]
        apply ite_congr'
        rw [key]
        simp [h4, hd.1, hd.2]
    · cases h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [if_neg]
    · rfl
    · intro h
      rw [inG_iff] at h
      apply hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨h.1, by omega⟩

/-- Lemma 3 for a checked row -/
theorem cover_sound {K : Kind} {t m : Nat} {ps : List Piece} (hm : 4 ≤ m)
    (h : coverOK K t ps = true) (y : El) :
    sumN (ps.map (Piece.cnt K.sided m y)) = if inG K (8 * m + t) y then 1 else 0 := by
  obtain ⟨v, s⟩ := y
  simp only [coverOK, List.all_eq_true] at h
  have h := h s (by cases s <;> simp) (v % 16) (by simp; omega)
  rw [sum_cnt, sum_filter _ (keyD s (v % 16)), sum_filter _ (keyS s (v % 16)) _ (List.flatMap _ _)]
  · exact class_sound hm (fun d hd => (List.mem_filter.1 hd).2) (fun d hd => (List.mem_filter.1 hd).2) h
  · intro x hx
    unfold one; rw [if_neg]
    rintro rfl; simp [keyS] at hx
  · intro d hd
    unfold ind; rw [if_neg]
    rintro ⟨h1, h2, _⟩
    simp [keyD, h1] at hd; simp at h2; omega

/-! ### The whole row -/

/-- the sizes `m + dl - 1` are allowed: `dl ≥ 1` when `t ≥ 4` -/
def Piece.sizeOK (t : Nat) : Piece → Bool
  | .sing _ _ => true
  | .lft _ dl _ _ _ => decide (dl ≤ 2) && (decide (t < 4) || decide (1 ≤ dl))

def rowOK (i t : Nat) (ps : List Piece) : Bool :=
  let K := (mem i).1
  ps.all (fun p => p.ok K.sided && p.sizeOK t) && jointsOK K.sided ps && coverOK K t ps &&
    match ps with
    | [] => false
    | p :: _ =>
      let e := ((p.ends K.sided).1, lastEnd K.sided ps)
      e == ((mem i).2.1, some (mem i).2.2) || e == ((mem i).2.2, some (mem i).2.1)

theorem row_sound {i t m : Nat} {ps : List Piece} (hm : 4 ≤ m) (h : rowOK i t ps = true)
    (hav : ∀ p ∈ ps, p.Avail m) : Has i (8 * m + t) := by
  cases ps with
  | nil => simp [rowOK] at h
  | cons p ps =>
    simp only [rowOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨l, c, k, f, g⟩ := glue (by omega) p ps (fun q hq => (h1 q hq).1) hav h2
    have c' := fun y => (c y).trans (cover_sound hm h3 y)
    rcases h4 with h4 | h4
    · simp only [Prod.mk.injEq] at h4
      exact ⟨l, c', k, by rw [f, h4.1], by rw [g, h4.2]⟩
    · simp only [Prod.mk.injEq] at h4
      exact Obj.reverse ⟨l, c', k, by rw [f, h4.1], by rw [g, h4.2]⟩

end CubeRow
