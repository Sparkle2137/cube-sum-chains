import CubeRow.NoRowDegree
/-!
# No row because of a cut

Take away a set S of numbers from 1, ..., n. A row falls into at most |S| + 1 pieces, and the numbers of one piece stay
connected. So if the remaining numbers fall into more than |S| + 1 classes with no possible neighbours in different
classes, then there is no row.

A cut is stored as one number `C`: its digits in base 1024 are, for x = 0, 1, ..., n, the digit 0 for x in S, and for the
others the class, named by one of its members.

Two sizes (303 and 335) also need case distinctions: choose a number v and two possible neighbours a, b.
In every row v is not next to a, or v is not next to b, or v is next to no other number than a and b.
`forb` is the list of the pairs excluded so far.
-/
namespace CubeRow

/-- `x`, `y` is not an excluded pair -/
def Free (forb : List (Nat × Nat)) (x y : Nat) : Prop := (x, y) ∉ forb ∧ (y, x) ∉ forb

/-- what holds for neighbours in a row of 1, ..., n without excluded pairs -/
def Nb (n : Nat) (forb : List (Nat × Nat)) (x y : Nat) : Prop :=
  ((1 ≤ x ∧ x ≤ n) ∧ (1 ≤ y ∧ y ≤ n)) ∧ (x ≠ y ∧ CS x y) ∧ Free forb x y

/-! ### Cuts -/

/-- the classes met on a list, one entry for each piece -/
def labs (c : Nat → Nat) : List Nat → List Nat
  | [] => []
  | [a] => if c a = 0 then [] else [c a]
  | a :: b :: l => if c a = 0 ∨ c b ≠ 0 then labs c (b :: l) else c a :: labs c (b :: l)

theorem labs_length (c : Nat → Nat) : ∀ l : List Nat,
    (labs c l).length ≤ l.countP (fun x => c x == 0) + 1 ∧
    ∀ a l', l = a :: l' → c a = 0 → (labs c l).length ≤ l.countP (fun x => c x == 0)
  | [] => by simp [labs]
  | [a] => by
    by_cases h : c a = 0 <;> simp [labs, h]
  | a :: b :: l => by
    obtain ⟨i1, i2⟩ := labs_length c (b :: l)
    have i2 := i2 b l rfl
    rw [List.countP_cons]
    by_cases h : c a = 0
    · simp only [labs, h, true_or, if_true, beq_self_eq_true]
      exact ⟨by omega, fun _ _ _ _ => i1⟩
    · have h' : (c a == 0) = false := by simpa using h
      by_cases hb : c b = 0
      · have := i2 hb
        simp only [labs, h, hb, h', ne_eq, not_true, or_self, if_false, List.length_cons, Bool.false_eq_true]
        refine ⟨by omega, ?_⟩
        intro x l' e hx; injection e with e _; subst e; exact absurd hx h
      · simp only [labs, h, hb, h', ne_eq, not_false_eq_true, or_true, if_true, Bool.false_eq_true, if_false]
        refine ⟨by omega, ?_⟩
        intro x l' e hx; injection e with e _; subst e; exact absurd hx h

theorem mem_labs {c : Nat → Nat} : ∀ {l : List Nat}, Linked (fun x y => c x = 0 ∨ c y = 0 ∨ c x = c y) l →
    ∀ x ∈ l, c x ≠ 0 → c x ∈ labs c l
  | [], _, x, hx, _ => by simp at hx
  | [a], _, x, hx, h => by
    simp only [List.mem_singleton] at hx; subst hx; simp [labs, h]
  | a :: b :: l, hl, x, hx, h => by
    have ih := mem_labs hl.2
    simp only [labs]
    rcases List.mem_cons.1 hx with rfl | hx
    · split
      · rename_i h'
        have hb : c b ≠ 0 := by rcases h' with h' | h'; exact absurd h' h; exact h'
        have e : c x = c b := by
          rcases hl.1 with e | e | e
          · exact absurd e h
          · exact absurd e hb
          · exact e
        rw [e]; exact ih b (by simp) hb
      · simp
    · split
      · exact ih x hx h
      · exact List.mem_cons_of_mem _ (ih x hx h)

theorem length_le_of_subset : ∀ {L M : List Nat}, L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length
  | [], _, _, _ => by simp
  | a :: L, M, hd, hs => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    have hm := hs a (by simp)
    have := length_le_of_subset (M := M.erase a) h2 fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact h1 hx)).2 (hs x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem hm] at this
    have := List.length_pos_of_mem hm
    simp only [List.length_cons]; omega

/-- the class of `x`, or 0 for `x` in S -/
def digit (C x : Nat) : Nat := (C >>> (10 * x)) % 1024

/-- `x`, `y` is an excluded pair -/
def isForb (forb : List (Nat × Nat)) (x y : Nat) : Bool :=
  forb.any fun p => (Nat.beq p.1 x && Nat.beq p.2 y) || (Nat.beq p.1 y && Nat.beq p.2 x)

/-- all possible neighbours of `x` with cube root below `k` are in S or in the class `c`, or excluded -/
def nbOk (n : Nat) (forb : List (Nat × Nat)) (C x c : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (Nat.ble (k ^ 3) x || Nat.blt (n + x) (k ^ 3) || Nat.beq (k ^ 3) (2 * x) ||
      Nat.beq (digit C (k ^ 3 - x)) 0 || Nat.beq (digit C (k ^ 3 - x)) c || isForb forb x (k ^ 3 - x)) &&
      nbOk n forb C x c k

/-- the test of a cut -/
def cutOk (n : Nat) (forb : List (Nat × Nat)) (C : Nat) : Bool :=
  (List.range' 1 n).all (fun x => Nat.beq (digit C x) 0 || nbOk n forb C x (digit C x) 11) &&
  Nat.ble ((List.range' 1 n).countP (fun x => digit C x == 0) + 2)
    ((List.range' 1 n).filter (fun x => Nat.beq (digit C x) x)).length

theorem not_free_of_isForb {forb : List (Nat × Nat)} {x y : Nat} (h : isForb forb x y = true) : ¬ Free forb x y := by
  rintro ⟨f1, f2⟩
  obtain ⟨⟨a, b⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact f1 hm
  · exact f2 hm

theorem nbOk_sound {n : Nat} {forb : List (Nat × Nat)} {C x c : Nat} : ∀ {k : Nat}, nbOk n forb C x c k = true →
    ∀ {r y : Nat}, r < k → x + y = r ^ 3 → 1 ≤ y → y ≤ n → x ≠ y → Free forb x y → digit C y = 0 ∨ digit C y = c
  | 0, _, r, _, hr, _, _, _, _, _ => absurd hr (by omega)
  | k + 1, h, r, y, hr, hs, h1, h2, hne, hf => by
    simp only [nbOk, Bool.and_eq_true] at h
    by_cases e : r = k
    · subst e
      have ey : r ^ 3 - x = y := by omega
      rw [ey] at h
      simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
      rcases h.1 with ((((h | h) | h) | h) | h) | h
      · omega
      · omega
      · omega
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hf (not_free_of_isForb h)
    · exact nbOk_sound h.2 (by omega) hs h1 h2 hne hf

theorem cut_sound {n : Nat} {forb : List (Nat × Nat)} {C : Nat} (hn : n ≤ 472) (h : cutOk n forb C = true)
    {l : List Nat} (hp : l.Perm (List.range' 1 n)) (hl : Linked (Nb n forb) l) : False := by
  simp only [cutOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hc : Linked (fun x y => digit C x = 0 ∨ digit C y = 0 ∨ digit C x = digit C y) l := by
    have := Linked.map (S := fun x y => digit C x = 0 ∨ digit C y = 0 ∨ digit C x = digit C y) id ?_ hl
    · simpa using this
    · rintro x y - - ⟨⟨hx, hy⟩, ⟨hne, r, hr⟩, hf⟩
      have := List.all_eq_true.1 h1 x (by rw [List.mem_range'_1]; omega)
      rw [Bool.or_eq_true, Nat.beq_eq] at this
      rcases this with this | this
      · exact Or.inl this
      · have hr' : r < 11 := by
          apply Nat.lt_of_not_le; intro hk
          have := Nat.pow_le_pow_left hk 3
          omega
        rcases nbOk_sound this hr' hr hy.1 hy.2 hne hf with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e.symm)
  have b1 := (labs_length (digit C) l).1
  rw [hp.countP_eq] at b1
  have b2 : ((List.range' 1 n).filter (fun x => Nat.beq (digit C x) x)).length ≤ (labs (digit C) l).length := by
    refine length_le_of_subset (List.Nodup.sublist List.filter_sublist List.nodup_range') fun x hx => ?_
    obtain ⟨m, e⟩ := List.mem_filter.1 hx
    have e : digit C x = x := Nat.beq_eq ▸ e
    have m' := List.mem_range'_1.1 m
    have := mem_labs hc x (hp.mem_iff.2 m) (by omega)
    rwa [e] at this
  omega

/-! ### Case distinctions -/

/-- the neighbours of `v` in a list without repetitions: at most one before it and at most one after it -/
theorem linked_nb {v : Nat} {p q : List Nat} (hd : (p ++ v :: q).Nodup) :
    Linked (fun x y => (x = v → q.head? = some y) ∧ (y = v → p.getLast? = some x)) (p ++ v :: q) := by
  obtain ⟨-, n2, n3⟩ := List.nodup_append.1 hd
  have n2 := (List.nodup_cons.1 n2).1
  have n3 : v ∉ p := fun h => n3 v h v (by simp) rfl
  have out : ∀ {l : List Nat}, v ∉ l →
      Linked (fun x y => (x = v → q.head? = some y) ∧ (y = v → p.getLast? = some x)) l := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a l ih =>
      intro h
      cases l with
      | nil => trivial
      | cons b l =>
        simp only [List.mem_cons, not_or] at h
        exact ⟨⟨fun e => absurd e.symm h.1, fun e => absurd e.symm h.2.1⟩, ih (by simp [h.2])⟩
  refine linked_append (out n3) ?_ ?_
  · cases q with
    | nil => trivial
    | cons b q =>
      refine ⟨⟨fun _ => rfl, fun e => absurd (by simp [e]) n2⟩, out n2⟩
  · intro x y hx hy
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    exact ⟨fun e => absurd (e ▸ List.mem_of_getLast? hx) n3, fun _ => hx⟩

theorem linked_imp {R S : Nat → Nat → Prop} (h : ∀ x y, R x y → S x y) {l : List Nat} (hl : Linked R l) :
    Linked S l := by
  have := Linked.map (S := S) id (fun x y _ _ => h x y) hl
  simpa using this

/-- **Three cases.** Excluding `v a`, or `v b`, or all pairs `v w` with `w ≠ a, b`. -/
theorem three_cases {R : Nat → Nat → Prop} {l : List Nat} {v a b : Nat} (hab : a ≠ b) (hd : l.Nodup) (hv : v ∈ l)
    (hl : Linked R l) :
    Linked (fun x y => R x y ∧ Free [(v, a)] x y) l ∨ Linked (fun x y => R x y ∧ Free [(v, b)] x y) l ∨
    Linked (fun x y => R x y ∧ ∀ w, w ≠ a → w ≠ b → Free [(v, w)] x y) l := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hv
  have hs := linked_and hl (linked_nb hd)
  have key : ∀ c, q.head? ≠ some c → p.getLast? ≠ some c →
      Linked (fun x y => R x y ∧ Free [(v, c)] x y) (p ++ v :: q) := by
    intro c h1 h2
    refine linked_imp ?_ hs
    rintro x y ⟨hr, e1, e2⟩
    refine ⟨hr, ?_, ?_⟩
    · simp only [List.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact h1 (e1 rfl)
    · simp only [List.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact h2 (e2 rfl)
  by_cases ha : q.head? = some a ∨ p.getLast? = some a
  · by_cases hb : q.head? = some b ∨ p.getLast? = some b
    · refine Or.inr (Or.inr (linked_imp ?_ hs))
      rintro x y ⟨hr, e1, e2⟩
      refine ⟨hr, fun w wa wb => ⟨?_, ?_⟩⟩
      · simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        have e := e1 rfl
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
      · simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        have e := e2 rfl
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
    · rw [not_or] at hb; exact Or.inr (Or.inl (key b hb.1 hb.2))
  · rw [not_or] at ha; exact Or.inl (key a ha.1 ha.2)

/-- certificates: a cut, or a number `v` with two possible neighbours `a`, `b` and certificates for the three cases -/
inductive Cert where
  | cut (C : Nat)
  | cases (v a b : Nat) (s t u : Cert)

/-- the pairs excluded in the third case -/
def others (n v a b : Nat) : List (Nat × Nat) :=
  (((roots n v).map fun k => k ^ 3 - v).filter fun w => !(Nat.beq w a) && !(Nat.beq w b)).map fun w => (v, w)

def Cert.ok (n : Nat) : List (Nat × Nat) → Cert → Bool
  | forb, .cut C => cutOk n forb C
  | forb, .cases v a b s t u => Nat.ble 1 v && Nat.ble v n && !(Nat.beq a b) &&
      s.ok n ((v, a) :: forb) && t.ok n ((v, b) :: forb) && u.ok n (others n v a b ++ forb)

theorem Free.cons {p : Nat × Nat} {forb : List (Nat × Nat)} {x y : Nat} (h : Free [p] x y) (h' : Free forb x y) :
    Free (p :: forb) x y := by
  simp only [Free, List.mem_cons, List.not_mem_nil, or_false, not_or] at *
  exact ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩

theorem Cert.sound {n : Nat} (hn : n ≤ 472) {l : List Nat} (hp : l.Perm (List.range' 1 n)) :
    ∀ (c : Cert) (forb : List (Nat × Nat)), c.ok n forb = true → ¬ Linked (Nb n forb) l
  | .cut _, _, h, hl => cut_sound hn h hp hl
  | .cases v a b s t u, forb, h, hl => by
    simp only [Cert.ok, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨v1, v2⟩, hab⟩, hs⟩, ht⟩, hu⟩ := h
    have hab : a ≠ b := Nat.ne_of_beq_eq_false hab
    have hv : v ∈ l := hp.mem_iff.2 (by rw [List.mem_range'_1]; omega)
    rcases three_cases hab (hp.nodup_iff.2 List.nodup_range') hv hl with h | h | h
    · exact s.sound hn hp _ hs (linked_imp (fun x y ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h4.cons h3⟩) h)
    · exact t.sound hn hp _ ht (linked_imp (fun x y ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h4.cons h3⟩) h)
    · refine u.sound hn hp _ hu (linked_imp ?_ h)
      rintro x y ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h2, ?_, ?_⟩ <;> rw [List.mem_append, not_or]
      · refine ⟨fun hm => ?_, h3.1⟩
        simp only [others, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        obtain ⟨w, ⟨-, wa, wb⟩, e⟩ := hm
        exact (h4 w (Nat.ne_of_beq_eq_false wa) (Nat.ne_of_beq_eq_false wb)).1 (by simp [e])
      · refine ⟨fun hm => ?_, h3.2⟩
        simp only [others, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
        obtain ⟨w, ⟨-, wa, wb⟩, e⟩ := hm
        exact (h4 w (Nat.ne_of_beq_eq_false wa) (Nat.ne_of_beq_eq_false wb)).2 (by simp [e])

theorem no_row_of_cert {n : Nat} (hn : n ≤ 472) (c : Cert) (h : c.ok n [] = true) (l : List Nat) : ¬ RowL n l := by
  intro hr
  refine c.sound hn hr.1 [] h ?_
  have := Linked.map (S := Nb n []) id (fun x y hx hy h => ?_) (linked_and hr.2 (linked_ne hr.nodup))
  · simpa using this
  · exact ⟨⟨hr.mem.1 hx, hr.mem.1 hy⟩, ⟨h.2, h.1⟩, by simp [Free]⟩

/-- certificates for the sizes a, a + 1, ... -/
def allCert : Nat → List Cert → Bool
  | _, [] => true
  | n, c :: l => c.ok n [] && allCert (n + 1) l

theorem allCert_sound : ∀ {L : List Cert} {a : Nat}, allCert a L = true →
    ∀ n, a ≤ n → n < a + L.length → n ≤ 472 → ∀ l, ¬ RowL n l
  | [], a, _, n, h1, h2, _ => by simp at h2; omega
  | c :: L, a, h, n, h1, h2, h3 => by
    simp only [allCert, Bool.and_eq_true] at h
    by_cases e : n = a
    · subst e; exact no_row_of_cert h3 c h.1
    · exact allCert_sound h.2 n (by omega) (by simp only [List.length_cons] at h2; omega) h3

end CubeRow
