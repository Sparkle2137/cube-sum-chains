import CubePlusC.Pump
import CubePlusC.Walk
/-!
# Strip paths: walking along the digits

An element is stored as an index: the number x = (v - h)/2 plus an offset z, plus 2048 on side R. A path is stored by its
first index and one octal digit k for every pair of neighbours, x + y = k^3 + C. For two-sided kinds C contains 2048, so
neighbours lie on different sides.
-/
namespace CubePlusC

/-- Walk k steps. `M`: indices used so far; the current element must also avoid `N`, the next one `N'`, and so on.
    Afterwards go on with `f`, which gets the rest of the digits, the next index, the masks, and the last index. -/
noncomputable def wk (C : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (k : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec f
    (fun _ ih D x M N N' _ => Bool.rec false
      (ih (Nat.shiftRight D 3) (Nat.sub (Nat.add (Nat.pow (Nat.mod D 8) 3) C) x) (Nat.lor M (Nat.shiftLeft 1 x)) N' N x)
      (Nat.beq (Nat.land (Nat.lor M N) (Nat.shiftLeft 1 x)) 0)) k

/-- `z` is the index that follows `y` -/
def Nx (C y z : Nat) : Prop := ∃ k : Nat, k ≤ 7 ∧ z = k ^ 3 + C - y

/-- the elements avoid `N` and `N'` in turn -/
def Alt : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | N, N', y :: l => N.testBit y = false ∧ Alt N' N l

/-- what a walk of k steps gives -/
structure Seg (C k x M N N' px : Nat) (l : List Nat) (x' M' N1 N2 px' : Nat) : Prop where
  len : l.length = k
  nodup : l.Nodup
  new : ∀ y ∈ l, M.testBit y = false
  mask : ∀ y, M'.testBit y = true ↔ y ∈ l ∨ M.testBit y = true
  alt : ∀ l', Alt N1 N2 l' → Alt N N' (l ++ l')
  link : Linked (Nx C) (l ++ [x'])
  head : (l ++ [x']).head? = some x
  last : (px :: l).getLast? = some px'

theorem wk_sound {C : Nat} {f : Nat → Nat → Nat → Nat → Nat → Nat → Bool} : ∀ {k D x M N N' px : Nat},
    wk C f k D x M N N' px = true → ∃ l D' x' M' N1 N2 px',
      f D' x' M' N1 N2 px' = true ∧ Seg C k x M N N' px l x' M' N1 N2 px'
  | 0, D, x, M, N, N', px, h => ⟨[], D, x, M, N, N', px, h, by
      constructor <;> simp [Linked]⟩
  | k + 1, D, x, M, N, N', px, h => by
    have h : ((M ||| N) &&& (1 <<< x)) = 0 ∧
        wk C f k (D >>> 3) ((D % 8) ^ 3 + C - x) (M ||| (1 <<< x)) N' N x = true := by
      have := brec_eq.1 h
      exact ⟨Nat.eq_of_beq_eq_true this.1, this.2⟩
    obtain ⟨h1, h2⟩ := h
    obtain ⟨l, D', x', M', N1, N2, px', hf, s⟩ := wk_sound h2
    have hx := testBit_of_land h1
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at hx
    have key : ∀ y ∈ l, M.testBit y = false ∧ y ≠ x := by
      intro y hy
      have := s.new y hy
      rw [← Bool.not_eq_true, testBit_ins] at this
      exact ⟨by simpa using fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    refine ⟨x :: l, D', x', M', N1, N2, px', hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s.len]
    · exact List.nodup_cons.2 ⟨fun hm => (key x hm).2 rfl, s.nodup⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx.1
      · exact (key y hy).1
    · intro y
      rw [s.mask, testBit_ins, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · intro l' hl'; exact ⟨hx.2, s.alt l' hl'⟩
    · have hh := s.head
      have hl := s.link
      cases hc : l ++ [x'] with
      | nil => simp at hc
      | cons y m =>
        rw [hc] at hh hl
        simp only [List.head?_cons, Option.some.injEq] at hh
        show Linked (Nx C) (x :: (l ++ [x']))
        rw [hc]
        exact ⟨⟨D % 8, by omega, hh⟩, hl⟩
    · rfl
    · have := s.last
      rw [List.getLast?_cons_cons]; exact this

/-- the group with the lengths u, h, d, and the low part of length l behind it, as lists of indices -/
structure NGrp where
  u : List Nat
  H : List Nat
  d : List Nat
  L : List Nat

def NGrp.all (g : NGrp) : List Nat := g.u ++ (g.H ++ (g.d ++ g.L))

/-- move an index away from 0; `Q` is the mask of the negative numbers -/
noncomputable def shI (Q p x : Nat) : Nat := Bool.rec (Nat.sub x p) (Nat.add x p) (Nat.beq (Nat.land Q (Nat.shiftLeft 1 x)) 0)

/-- b or c -/
def or' (a b : Bool) : Bool := match a with | true => true | false => b

theorem or'_eq {a b : Bool} : or' a b = true ↔ a = true ∨ b = true := by cases a <;> simp [or']

/-- one group, with the masks for the signs in the order that fits the first element -/
noncomputable def grp1 (C p Q : Nat) (g : Nat × Nat × Nat × Nat) (ih : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (D x M Lo V N N' : Nat) : Bool :=
  wk C (fun D1 x1 M1 N1 N1' _ => Bool.rec false
    (wk C (fun D2 x2 M2 N2 N2' p2 =>
      wk C (fun D3 x3 M3 _ _ p3 => Bool.rec false
        (wk C (fun D4 x4 M4 _ _ p4 => ih D4 x4 M4 p4 (Nat.lor Lo (Nat.xor M4 M3))
            (Nat.lor V (Nat.lor (Nat.xor M1 M) (Nat.xor M3 M2)))) g.2.2.2 D3 x3 M3 0 0 0)
        (or' (Nat.beq g.2.2.1 0) (Nat.beq p2 (shI Q p p3)))) g.2.2.1 D2 x2 M2 N2 N2' 0) g.2.1 D1 x1 M1 N1 N1' 0)
    (or' (Nat.beq g.1 0) (Nat.beq x1 (shI Q p x)))) g.1 D x M N N' 0

/-- what is known about one group -/
structure GOk (C p Q Q' : Nat) (g : Nat × Nat × Nat × Nat) (n : NGrp) : Prop where
  lu : n.u.length = g.1
  lH : n.H.length = g.2.1
  ld : n.d.length = g.2.2.1
  lL : n.L.length = g.2.2.2
  alt : Alt Q Q' (n.u ++ (n.H ++ n.d)) ∨ Alt Q' Q (n.u ++ (n.H ++ n.d))
  hu : n.u ≠ [] → n.H ≠ [] → n.H.head? = n.u.head?.map (shI Q p)
  hd : n.d ≠ [] → n.H ≠ [] → n.H.getLast? = n.d.getLast?.map (shI Q p)

theorem xor_new {l : List Nat} {M M' : Nat} (hn : ∀ y ∈ l, M.testBit y = false)
    (hm : ∀ y, M'.testBit y = true ↔ y ∈ l ∨ M.testBit y = true) (y : Nat) : (M' ^^^ M).testBit y = true ↔ y ∈ l := by
  rw [Nat.testBit_xor]
  have a := hn y; have b := hm y
  cases h1 : M'.testBit y <;> cases h2 : M.testBit y <;> simp [h1, h2] at a b ⊢ <;> assumption

/-- a stretch of the path: it starts at x, x' is the next index, M and M' are the masks before and after -/
structure Part (C x M : Nat) (l : List Nat) (x' M' : Nat) : Prop where
  nodup : l.Nodup
  new : ∀ y ∈ l, M.testBit y = false
  mask : ∀ y, M'.testBit y = true ↔ y ∈ l ∨ M.testBit y = true
  link : Linked (Nx C) (l ++ [x'])
  head : (l ++ [x']).head? = some x

theorem Seg.part {C k x M N N' px l x' M' N1 N2 px'} (s : Seg C k x M N N' px l x' M' N1 N2 px') :
    Part C x M l x' M' := ⟨s.nodup, s.new, s.mask, s.link, s.head⟩

theorem Part.append {C x M l x' M' l' x'' M''} (s : Part C x M l x' M') (s' : Part C x' M' l' x'' M'') :
    Part C x M (l ++ l') x'' M'' where
  nodup := List.nodup_append.2 ⟨s.nodup, s'.nodup, fun a ha b hb e => by
    have := s'.new b hb
    rw [← e, (s.mask a).2 (Or.inl ha)] at this; cases this⟩
  new y hy := by
    rcases List.mem_append.1 hy with h | h
    · exact s.new y h
    · have := s'.new y h
      cases hM : M.testBit y with
      | false => rfl
      | true => rw [(s.mask y).2 (Or.inr hM)] at this; cases this
  mask y := by rw [s'.mask, s.mask, List.mem_append, ← or_assoc, or_comm (a := y ∈ l')]
  link := by
    cases h : l' ++ [x''] with
    | nil => simp at h
    | cons z m =>
      have hh := s'.head
      rw [h] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      have hl := s'.link
      rw [List.append_assoc, h]
      rw [h] at hl
      have h1 := s.link
      subst hh
      refine linked_append h1.left hl ?_
      intro a b ha hb
      exact h1.join a b ha (by simpa using hb)
  head := by
    cases l with
    | nil =>
      have := s.head
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
      rw [← this]; exact s'.head
    | cons a l => exact s.head

/-- one group -/
theorem grp1_sound {C p Q Q' N N' : Nat} (hN : (N = Q ∧ N' = Q') ∨ (N = Q' ∧ N' = Q)) {g : Nat × Nat × Nat × Nat}
    {ih : Nat → Nat → Nat → Nat → Nat → Nat → Bool} {D x M Lo V : Nat} (h : grp1 C p Q g ih D x M Lo V N N' = true) :
    ∃ n D' x' M' px' Lo' V', ih D' x' M' px' Lo' V' = true ∧ GOk C p Q Q' g n ∧ Part C x M n.all x' M' ∧
      (∀ y, Lo'.testBit y = true ↔ y ∈ n.L ∨ Lo.testBit y = true) ∧
      (∀ y, V'.testBit y = true ↔ y ∈ n.u ++ n.d ∨ V.testBit y = true) ∧
      (n.L ≠ [] → n.L.getLast? = some px') := by
  obtain ⟨u, D1, x1, M1, N1, N1', p1, h, su⟩ := wk_sound h
  obtain ⟨c1, h⟩ := brec_eq.1 h
  obtain ⟨H, D2, x2, M2, N2, N2', p2, h, sH⟩ := wk_sound h
  obtain ⟨d, D3, x3, M3, N3, N3', p3, h, sd⟩ := wk_sound h
  obtain ⟨c3, h⟩ := brec_eq.1 h
  obtain ⟨L, D4, x4, M4, N4, N4', p4, h, sL⟩ := wk_sound h
  rw [or'_eq, Nat.beq_eq, Nat.beq_eq] at c1 c3
  have last : ∀ {l : List Nat} {q q' : Nat}, (q :: l).getLast? = some q' → l ≠ [] → l.getLast? = some q' := by
    intro l q q' h1 h2
    cases l with
    | nil => exact absurd rfl h2
    | cons a l => rw [List.getLast?_cons_cons] at h1; exact h1
  have first : ∀ {l : List Nat} {q q' : Nat}, (l ++ [q']).head? = some q → l ≠ [] → l.head? = some q := by
    intro l q q' h1 h2
    rwa [head_append h2] at h1
  refine ⟨⟨u, H, d, L⟩, D4, x4, M4, p4, _, _, h, ⟨su.len, sH.len, sd.len, sL.len, ?_, ?_, ?_⟩,
    su.part.append (sH.part.append (sd.part.append sL.part)), ?_, ?_, last sL.last⟩
  · have := su.alt _ (sH.alt _ (sd.alt [] trivial))
    rw [List.append_nil] at this
    rcases hN with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at this; exact Or.inl this
    · rw [e1, e2] at this; exact Or.inr this
  · intro hu hH
    have h0 : g.1 ≠ 0 := by rw [← su.len]; exact fun e => hu (List.length_eq_zero_iff.1 e)
    show H.head? = u.head?.map _
    rw [first sH.head hH, first su.head hu, c1.resolve_left h0]; rfl
  · intro hd hH
    have h0 : g.2.2.1 ≠ 0 := by rw [← sd.len]; exact fun e => hd (List.length_eq_zero_iff.1 e)
    show H.getLast? = d.getLast?.map _
    rw [last sH.last hH, last sd.last hd, c3.resolve_left h0]; rfl
  · intro y
    show (Lo ||| (M4 ^^^ M3)).testBit y = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, xor_new sL.new sL.mask, or_comm]
  · intro y
    show (V ||| ((M1 ^^^ M) ||| (M3 ^^^ M2))).testBit y = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, xor_new su.new su.mask,
      xor_new sd.new sd.mask, or_comm, List.mem_append]

/-- run through the groups; `Lo`, `V`: masks of the low elements and of the blocks; `Q`, `Q'`: negative and other indices -/
noncomputable def grps (C p Q Q' : Nat) (fin : Nat → Nat → Nat → Nat → Bool) (gs : List (Nat × Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ M px Lo V => fin M px Lo V)
    (fun g _ ih D x M _ Lo V => Bool.rec (grp1 C p Q g ih D x M Lo V Q' Q) (grp1 C p Q g ih D x M Lo V Q Q')
      (Nat.beq (Nat.land Q (Nat.shiftLeft 1 x)) 0)) gs

/-- the relation holds for the elements at the same places, and the lengths are equal -/
def All2 {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: m => P a b ∧ All2 P l m
  | _, _ => False

/-- `q` is the last index of the last low part, if this part is not empty -/
def lastLow : List NGrp → Nat → Prop
  | [], _ => True
  | [n], q => n.L ≠ [] → n.L.getLast? = some q
  | _ :: n :: r, q => lastLow (n :: r) q

theorem grps_sound {C p Q Q' : Nat} {fin : Nat → Nat → Nat → Nat → Bool} :
    ∀ {gs : List (Nat × Nat × Nat × Nat)} {D x M px Lo V : Nat}, grps C p Q Q' fin gs D x M px Lo V = true →
    ∃ r x' M' px' Lo' V', fin M' px' Lo' V' = true ∧ All2 (GOk C p Q Q') gs r ∧
      Part C x M (r.flatMap NGrp.all) x' M' ∧
      (∀ y, Lo'.testBit y = true ↔ y ∈ r.flatMap NGrp.L ∨ Lo.testBit y = true) ∧
      (∀ y, V'.testBit y = true ↔ y ∈ r.flatMap (fun n => n.u ++ n.d) ∨ V.testBit y = true) ∧
      lastLow r px' ∧ (r = [] → px' = px)
  | [], D, x, M, px, Lo, V, h => ⟨[], x, M, px, Lo, V, h, trivial, ⟨by simp, by simp, by simp, trivial, rfl⟩,
      by simp, by simp, trivial, fun _ => rfl⟩
  | g :: gs, D, x, M, px, Lo, V, h => by
    have h : ∃ N N', ((N = Q ∧ N' = Q') ∨ (N = Q' ∧ N' = Q)) ∧
        grp1 C p Q g (grps C p Q Q' fin gs) D x M Lo V N N' = true := by
      have h : (Bool.rec (grp1 C p Q g (grps C p Q Q' fin gs) D x M Lo V Q' Q)
        (grp1 C p Q g (grps C p Q Q' fin gs) D x M Lo V Q Q')
        (Nat.beq (Nat.land Q (Nat.shiftLeft 1 x)) 0) : Bool) = true := h
      cases hb : Nat.beq (Nat.land Q (Nat.shiftLeft 1 x)) 0 with
      | false => rw [hb] at h; exact ⟨Q', Q, Or.inr ⟨rfl, rfl⟩, h⟩
      | true => rw [hb] at h; exact ⟨Q, Q', Or.inl ⟨rfl, rfl⟩, h⟩
    obtain ⟨N, N', hN, h⟩ := h
    obtain ⟨n, D1, x1, M1, p1, Lo1, V1, h, o, pt, lo, bl, la⟩ := grp1_sound hN h
    obtain ⟨r, x', M', px', Lo', V', hf, o', pt', lo', bl', la', e'⟩ := grps_sound h
    refine ⟨n :: r, x', M', px', Lo', V', hf, ⟨o, o'⟩, pt.append pt', ?_, ?_, ?_, by simp⟩
    · intro y; rw [lo', lo, List.flatMap_cons, List.mem_append, ← or_assoc, or_comm (a := y ∈ n.L)]
    · intro y; rw [bl', bl, List.flatMap_cons, List.mem_append (s := n.u ++ n.d), ← or_assoc, or_comm (a := y ∈ n.u ++ n.d)]
    · cases r with
      | nil => rw [e' rfl]; exact la
      | cons a r => exact la'

end CubePlusC
