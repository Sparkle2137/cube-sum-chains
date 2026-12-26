import CubeRow.Slices
import CubeRow.Row
/-!
# From the path of size `n` to the path of size `n + 1`

Code of an element: `2 * value + side` in the kinds with sides, the (doubled) value otherwise.
-/
namespace CubeRow

def dec (sd : Bool) (c : Nat) : El := if sd then (c / 2, c % 2 == 1) else (c, false)
def enc (sd : Bool) (e : El) : Nat := if sd then 2 * e.1 + e.2.toNat else e.1

/-- the possible sums of two neighbouring codes -/
def cubeCode (sd : Bool) (k : Nat) : Nat := if sd then 4 * k ^ 3 + 1 else 2 * k ^ 3

/-- bit mask of the first `k` such sums -/
def cubeMask (sd : Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cubeMask sd k ||| 1 <<< cubeCode sd k

def Rel (sd : Bool) (c d : Nat) : Prop := Adj sd (dec sd c) (dec sd d)

theorem cubeMask_sound {sd : Bool} {k s : Nat} (h : (cubeMask sd k).testBit s = true) :
    ∃ j, s = cubeCode sd j := by
  induction k with
  | zero => simp [cubeMask] at h
  | succ k ih =>
    rw [cubeMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
      exact ⟨k, by simpa using (of_decide_eq_true h).symm⟩

theorem rel_of_mask {sd : Bool} {k : Nat} (c d : Nat)
    (h : (cubeMask sd k >>> (c + d)) % 2 = 1) : Rel sd c d := by
  have h' : (cubeMask sd k).testBit (c + d) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    exact decide_eq_true h
  obtain ⟨j, hj⟩ := cubeMask_sound h'
  cases sd with
  | true =>
    simp only [cubeCode, if_true] at hj
    refine ⟨?_, j, ?_⟩
    · intro _ he
      simp only [dec, if_true] at he
      have : (c % 2 = 1) ↔ (d % 2 = 1) := by
        rw [← beq_iff_eq, ← beq_iff_eq (a := d % 2), he]
      omega
    · simp only [dec, if_true]; omega
  | false =>
    simp only [cubeCode] at hj
    exact ⟨by simp, j, by simpa [dec] using hj⟩

theorem Rel.symm {sd : Bool} (c d : Nat) (h : Rel sd c d) : Rel sd d c := Adj.symm h

/-! ### The new elements -/

/-- number of new elements in one step -/
def nn (K : Kind) : Nat := if K.sided then 2 else 1

/-- codes of the new elements of size `n + 1`, packed; and in the reversed order -/
def newC (K : Kind) (n : Nat) : Nat :=
  if K.sided then 2 * (2 * n + 1 + K.hi false) + 65536 * (2 * (2 * n + 1 + K.hi true) + 1)
  else 2 * n + 1 + K.hi false
def newCr (K : Kind) (n : Nat) : Nat :=
  if K.sided then (2 * (2 * n + 1 + K.hi true) + 1) + 65536 * (2 * (2 * n + 1 + K.hi false))
  else 2 * n + 1 + K.hi false
def inc (K : Kind) : Nat := if K.sided then 4 + 65536 * 4 else 2

theorem newC_succ (K : Kind) (n : Nat) : newC K (n + 1) = newC K n + inc K := by
  unfold newC inc; split <;> omega
theorem newCr_succ (K : Kind) (n : Nat) : newCr K (n + 1) = newCr K n + inc K := by
  unfold newCr inc; split <;> omega

/-- `X` packs an enumeration of the ground set of size `n`, `Xr` the reversed one -/
structure Enum (K : Kind) (n X Xr N : Nat) : Prop where
  lt : X < 2 ^ (16 * N)
  rev : unp N Xr = (unp N X).reverse
  count : ∀ x, ((unp N X).map (dec K.sided)).count x = if inG K n x then 1 else 0

theorem hi_le (K : Kind) (s : Bool) : K.hi s ≤ 3 := by cases K <;> cases s <;> decide

theorem count_new (K : Kind) {n : Nat} (hn : n ≤ 8003) (x : El) :
    (if inG K n x then 1 else 0) + ((unp (nn K) (newC K n)).map (dec K.sided)).count x
      = if inG K (n + 1) x then 1 else 0 := by
  obtain ⟨v, s⟩ := x
  have h1 := hi_le K false
  have h2 := hi_le K true
  have e := inG_iff K n v s
  have e' := inG_iff K (n + 1) v s
  have p1 : ∀ s, (K.lo s + K.hi s) % 2 = 1 := by intro s; cases K <;> cases s <;> decide
  have p2 : ∀ s, K.lo s ≤ 2 := lo_le K
  have p3 : ∀ s, K.lo s ≤ K.hi s + 1 := by intro s; cases K <;> cases s <;> decide
  have p1 := p1 s
  have p3 := p3 s
  by_cases hs : K.sided = true
  · have a1 : newC K n % 65536 = 2 * (2 * n + 1 + K.hi false) := by
      simp only [newC, hs, if_true]; omega
    have a2 : newC K n / 65536 % 65536 = 2 * (2 * n + 1 + K.hi true) + 1 := by
      simp only [newC, hs, if_true]; omega
    have b1 : dec true (2 * (2 * n + 1 + K.hi false)) = (2 * n + 1 + K.hi false, false) := by
      simp only [dec, if_true, Prod.mk.injEq]; refine ⟨by omega, ?_⟩
      rw [beq_eq_false_iff_ne]; omega
    have b2 : dec true (2 * (2 * n + 1 + K.hi true) + 1) = (2 * n + 1 + K.hi true, true) := by
      simp only [dec, if_true, Prod.mk.injEq]; refine ⟨by omega, ?_⟩
      rw [beq_iff_eq]; omega
    simp only [nn, hs, if_true, unp, a1, a2, List.map_cons, List.map_nil, b1, b2, List.count_cons,
      List.count_nil, beq_iff_eq, Prod.mk.injEq]
    have key : inG K (n + 1) (v, s) = true ↔ (inG K n (v, s) = true ∨ v = 2 * n + 1 + K.hi s) := by
      rw [e, e']; simp only [hs, or_true, true_and]; omega
    have hne : ¬ (inG K n (v, s) = true ∧ v = 2 * n + 1 + K.hi s) := by rw [e]; omega
    by_cases c1 : v = 2 * n + 1 + K.hi s
    · have c2 : ¬ inG K n (v, s) = true := fun h => hne ⟨h, c1⟩
      rw [if_neg c2, if_pos (key.2 (Or.inr c1))]
      cases s <;> simp [c1]
    · have c3 : (inG K (n + 1) (v, s) = true) ↔ inG K n (v, s) = true := by
        rw [key]; simp [c1]
      rw [ite_congr' c3]
      cases s <;> simp <;> omega
  · have hs : K.sided = false := by simpa using hs
    have a1 : newC K n % 65536 = 2 * n + 1 + K.hi false := by
      simp only [newC, hs, Bool.false_eq_true, if_false]; omega
    simp only [nn, hs, Bool.false_eq_true, if_false, unp, a1, List.map_cons, List.map_nil, dec,
      List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq]
    cases s with
    | true =>
      have c1 : ¬ inG K n (v, true) = true := by rw [e]; simp [hs]
      have c2 : ¬ inG K (n + 1) (v, true) = true := by rw [e']; simp [hs]
      rw [if_neg c1, if_neg c2]; simp
    | false =>
      have key : inG K (n + 1) (v, false) = true ↔
          (inG K n (v, false) = true ∨ v = 2 * n + 1 + K.hi false) := by
        rw [e, e']; simp only [true_or, true_and]; omega
      have hne : ¬ (inG K n (v, false) = true ∧ v = 2 * n + 1 + K.hi false) := by rw [e]; omega
      by_cases c1 : v = 2 * n + 1 + K.hi false
      · have c2 : ¬ inG K n (v, false) = true := fun h => hne ⟨h, c1⟩
        rw [if_neg c2, if_pos (key.2 (Or.inr c1))]
        simp [c1]
      · have c3 : (inG K (n + 1) (v, false) = true) ↔ inG K n (v, false) = true := by
          rw [key]; simp [c1]
        rw [ite_congr' c3]
        simp; omega

theorem newC_facts (K : Kind) {n : Nat} (hn : n ≤ 8003) :
    newC K n < 2 ^ (16 * nn K) ∧ newCr K n < 2 ^ (16 * nn K) ∧
      unp (nn K) (newCr K n) = (unp (nn K) (newC K n)).reverse := by
  have h1 := hi_le K false
  have h2 := hi_le K true
  by_cases hs : K.sided = true
  · simp only [newC, newCr, nn, hs, if_true, unp]
    have b1 : 2 * (2 * n + 1 + K.hi false) < 65536 := by omega
    have b2 : 2 * (2 * n + 1 + K.hi true) + 1 < 65536 := by omega
    generalize 2 * (2 * n + 1 + K.hi false) = c1 at *
    generalize 2 * (2 * n + 1 + K.hi true) + 1 = c2 at *
    have m : ∀ a b, a < 65536 → b < 65536 →
        (a + 65536 * b) % 65536 = a ∧ (a + 65536 * b) / 65536 % 65536 = b := by
      intro a b ha hb; constructor <;> omega
    rw [(m c1 c2 b1 b2).1, (m c1 c2 b1 b2).2, (m c2 c1 b2 b1).1, (m c2 c1 b2 b1).2]
    refine ⟨by omega, by omega, ?_⟩
    rfl
  · have hs : K.sided = false := by simpa using hs
    simp only [newC, newCr, nn, hs, Bool.false_eq_true, if_false, unp]
    exact ⟨by omega, by omega, rfl⟩

theorem Enum.succ {K : Kind} {n X Xr N : Nat} (hn : n ≤ 8003) (h : Enum K n X Xr N) :
    Enum K (n + 1) (X + newC K n <<< (16 * N)) (Xr <<< (16 * nn K) + newCr K n) (N + nn K) := by
  obtain ⟨f1, f2, f3⟩ := newC_facts K hn
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.shiftLeft_eq]; exact concat_lt h.lt f1
  · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, unp_concat h.lt, List.reverse_append, ← f3, ← h.rev,
      Nat.add_comm N, Nat.add_comm _ (newCr K n), unp_concat f2]
  · intro x
    rw [Nat.shiftLeft_eq, unp_concat h.lt, List.map_append, List.count_append, h.count,
      count_new K hn]

/-! ### One step -/

/-- The packed path of member `i` in size `n` -/
structure Good (i n X Xr N : Nat) : Prop extends Enum (mem i).1 n X Xr N where
  path : IsPath (mem i).1 n (mem i).2.1 (mem i).2.2 ((unp N X).map (dec (mem i).1.sided))

theorem dec_ends {i : Nat} (hi : i < 45) :
    dec (mem i).1.sided (enc (mem i).1.sided (mem i).2.1) = (mem i).2.1 ∧
    dec (mem i).1.sided (enc (mem i).1.sided (mem i).2.2) = (mem i).2.2 := by
  have : ∀ i, i < 45 → dec (mem i).1.sided (enc (mem i).1.sided (mem i).2.1) = (mem i).2.1 ∧
    dec (mem i).1.sided (enc (mem i).1.sided (mem i).2.2) = (mem i).2.2 := by decide
  exact this i hi

theorem linked_of_map {α β : Type} {S : β → β → Prop} (f : α → β) {l : List α}
    (h : Linked S (l.map f)) : Linked (fun a b => S (f a) (f b)) l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l => exact ⟨h.1, ih h.2⟩

/-- test after the loop -/
noncomputable def fin (first last N2 : Nat) (c : Nat → Nat → Bool) (prev len A Ar M : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.mod A 65536) first) (Bool.and (Nat.beq prev last)
    (Bool.and (Nat.beq len N2) (Bool.and (Nat.beq (Nat.succ M) (Nat.pow 2 N2)) (c A Ar))))

theorem step_sound {i n X Xr N N2 : Nat} (hi : i < 45) (h0 : 0 < N2)
    (hE : Enum (mem i).1 n X Xr N2) (hlink : Linked (Rel (mem i).1.sided) (unp N X))
    {k D K0 : Nat} {c : Nat → Nat → Bool}
    (h : loop X Xr N N2 (cubeMask (mem i).1.sided 26)
      (fin (enc (mem i).1.sided (mem i).2.1) (enc (mem i).1.sided (mem i).2.2) N2 c)
      k D K0 0 0 0 0 = true) :
    ∃ A Ar, Good i n A Ar N2 ∧ c A Ar = true := by
  obtain ⟨prev, len, A, Ar, M, hA, hc⟩ := loop_sound (Rel := Rel (mem i).1.sided) Rel.symm
    (fun c d h => rel_of_mask c d h) hE.rev hlink k D K0 0 0 0 0
    ⟨⟨[], rfl, rfl, by simp⟩, rfl, by simp, trivial, Or.inl rfl⟩ h
  simp only [fin, Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  subst h3
  have hperm : (unp len A).Perm (unp len X) := by
    have := acc_full (L := unp len X) (prev := prev) (A := A) (Ar := Ar) (M := M)
      (by rw [unp_length]; exact hA) (by rw [unp_length]; exact h4)
    rwa [unp_length] at this
  have hcount : ∀ x, ((unp len A).map (dec (mem i).1.sided)).count x
      = if inG (mem i).1 n x then 1 else 0 := by
    intro x; rw [(hperm.map _).count_eq]; exact hE.count x
  have d := dec_ends hi
  refine ⟨A, Ar, ⟨⟨hA.lt, hA.rev, hcount⟩, ⟨hcount, ?_, ?_, ?_⟩⟩, h5⟩
  · exact Linked.map _ (fun a b _ _ h => h) hA.link
  · rw [List.head?_map, unp_head h0]
    have h1 : A % 65536 = _ := h1
    rw [h1, ← d.1]; simp [d.1]
  · rw [List.getLast?_map]
    rcases hA.last with h | h
    · omega
    · rw [h, h2]; simp [d.2]

/-! ### Many steps -/

/-- `st` lists the pairs (number of slices, slices) -/
noncomputable def run (CT K0 first last nn inc : Nat) (c : Nat → Nat → Bool) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Bool :=
  @List.rec (Nat × Nat) (fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun X Xr _ _ _ => c X Xr)
    (fun s _ ih X Xr N C Cr =>
      loop (Nat.add X (Nat.shiftLeft C (Nat.mul 16 N))) (Nat.add (Nat.shiftLeft Xr (Nat.mul 16 nn)) Cr)
        N (Nat.add N nn) CT
        (fin first last (Nat.add N nn) (fun A Ar => ih A Ar (Nat.add N nn) (Nat.add C inc) (Nat.add Cr inc)))
        s.1 s.2 K0 0 0 0 0)

theorem run_sound {i : Nat} (hi : i < 45) {K0 : Nat} {c : Nat → Nat → Bool}
    (st : List (Nat × Nat)) : ∀ (n X Xr N : Nat), n + st.length ≤ 8003 → Good i n X Xr N →
      run (cubeMask (mem i).1.sided 26) K0 (enc (mem i).1.sided (mem i).2.1)
        (enc (mem i).1.sided (mem i).2.2) (nn (mem i).1) (inc (mem i).1) c
        st X Xr N (newC (mem i).1 n) (newCr (mem i).1 n) = true →
      (∀ j, n ≤ j → j ≤ n + st.length → Has i j) ∧
      ∃ X' Xr', Good i (n + st.length) X' Xr' (N + st.length * nn (mem i).1) ∧ c X' Xr' = true := by
  induction st with
  | nil =>
    intro n X Xr N _ hG h
    refine ⟨?_, X, Xr, by simpa using hG, h⟩
    intro j h1 h2
    have : j = n := by simp at h2; omega
    subst this; exact ⟨_, hG.path⟩
  | cons s st ih =>
    intro n X Xr N hn hG h
    rw [List.length_cons] at hn
    have hE := hG.toEnum.succ (n := n) (by omega)
    have hl : Linked (Rel (mem i).1.sided) (unp N (X + newC (mem i).1 n <<< (16 * N))) := by
      have := unp_concat hG.lt 0 (newC (mem i).1 n)
      rw [Nat.add_zero, ← Nat.shiftLeft_eq] at this
      rw [this]; simp only [unp, List.append_nil]
      exact linked_of_map (dec (mem i).1.sided) hG.path.linked
    have h0 : 0 < N + nn (mem i).1 := by unfold nn; split <;> omega
    obtain ⟨A, Ar, g, h'⟩ := step_sound hi h0 hE hl h
    have h' : run (cubeMask (mem i).1.sided 26) K0 (enc (mem i).1.sided (mem i).2.1)
        (enc (mem i).1.sided (mem i).2.2) (nn (mem i).1) (inc (mem i).1) c
        st A Ar (N + nn (mem i).1) (newC (mem i).1 n + inc (mem i).1)
        (newCr (mem i).1 n + inc (mem i).1) = true := h'
    rw [← newC_succ, ← newCr_succ] at h'
    obtain ⟨r1, X', Xr', r2, r3⟩ := ih (n + 1) A Ar _ (by omega) g h'
    refine ⟨?_, X', Xr', ?_, r3⟩
    · intro j h1 h2
      by_cases e : j = n
      · subst e; exact ⟨_, hG.path⟩
      · exact r1 j (by omega) (by rw [List.length_cons] at h2; omega)
    · rw [List.length_cons]
      have e1 : n + 1 + st.length = n + (st.length + 1) := by omega
      have e2 : N + nn (mem i).1 + st.length * nn (mem i).1 = N + (st.length + 1) * nn (mem i).1 := by
        rw [Nat.succ_mul]; omega
      rw [e1, e2] at r2; exact r2

/-! ### The start: an enumeration of the ground set of size `n` -/

open Kind in
def e0 : Kind → Nat × Nat × Nat     -- packed, packed reversed, number of elements of size 0
  | C => (5 * 65536, 5, 2) | Z => (0, 0, 1) | U => (2, 2, 1) | _ => (0, 0, 0)

def size (K : Kind) (n : Nat) : Nat := (e0 K).2.2 + n * nn K

def cX (K : Kind) : Nat → Nat
  | 0 => (e0 K).1
  | n + 1 => cX K n + newC K n <<< (16 * size K n)
def cXr (K : Kind) : Nat → Nat
  | 0 => (e0 K).2.1
  | n + 1 => cXr K n <<< (16 * nn K) + newCr K n

theorem enum_zero (K : Kind) : Enum K 0 (e0 K).1 (e0 K).2.1 (e0 K).2.2 := by
  refine ⟨by cases K <;> decide, by cases K <;> decide, ?_⟩
  rintro ⟨v, s⟩
  have e := inG_iff K 0 v s
  by_cases h : inG K 0 (v, s) = true
  · rw [if_pos h]
    replace e := e.1 h
    cases K <;> cases s <;> simp [Kind.sided, Kind.lo, Kind.hi] at e <;>
      (try simp [e0, unp, dec, Kind.sided, List.count_cons]) <;> omega
  · rw [if_neg h]
    replace e := fun h' => h (e.2 h')
    cases K <;> cases s <;> simp [Kind.sided, Kind.lo, Kind.hi] at e <;>
      simp [e0, unp, dec, Kind.sided, List.count_cons] <;> omega

theorem enum_canon (K : Kind) (n : Nat) (hn : n ≤ 8003) : Enum K n (cX K n) (cXr K n) (size K n) := by
  induction n with
  | zero => simpa [size, cX, cXr] using enum_zero K
  | succ n ih =>
    have := (ih (by omega)).succ (by omega)
    have e : size K n + nn K = size K (n + 1) := by unfold size; rw [Nat.succ_mul]; omega
    rw [e] at this; exact this

/-- comparison with the stated result -/
noncomputable def same (X1 Xr1 A Ar : Nat) : Bool := Bool.and (Nat.beq A X1) (Nat.beq Ar Xr1)

def k0 (i : Nat) : Nat := if (mem i).1.sided then 501 - enc true (mem i).2.1 else 250 - enc false (mem i).2.1

/-- member `i` has paths of all sizes `1000 .. n`, and `X`, `Xr` pack the last one -/
def Cov (i n X Xr : Nat) : Prop := (∀ j, 1000 ≤ j → j ≤ n → Has i j) ∧ Good i n X Xr (size (mem i).1 n)

noncomputable def initOK (i k D X1 Xr1 : Nat) : Bool :=
  loop (cX (mem i).1 1000) (cXr (mem i).1 1000) 0 (size (mem i).1 1000) (cubeMask (mem i).1.sided 26)
    (fin (enc (mem i).1.sided (mem i).2.1) (enc (mem i).1.sided (mem i).2.2) (size (mem i).1 1000)
      (same X1 Xr1)) k D (k0 i) 0 0 0 0

noncomputable def runOK (i n : Nat) (st : List (Nat × Nat)) (X Xr X1 Xr1 : Nat) : Bool :=
  run (cubeMask (mem i).1.sided 26) (k0 i) (enc (mem i).1.sided (mem i).2.1)
        (enc (mem i).1.sided (mem i).2.2) (nn (mem i).1) (inc (mem i).1) (same X1 Xr1)
        st X Xr (size (mem i).1 n) (newC (mem i).1 n) (newCr (mem i).1 n)

theorem same_eq {X1 Xr1 A Ar : Nat} (h : same X1 Xr1 A Ar = true) : A = X1 ∧ Ar = Xr1 := by
  simpa [same, Bool.and_eq_true, Nat.beq_eq] using h

theorem cov_init {i k D X1 Xr1 : Nat} (hi : Nat.blt i 45 = true) (h : initOK i k D X1 Xr1 = true) :
    Cov i 1000 X1 Xr1 := by
  have hi : i < 45 := by simpa [Nat.blt_eq] using hi
  have h0 : 0 < size (mem i).1 1000 := by unfold size nn; split <;> omega
  obtain ⟨A, Ar, g, h'⟩ := step_sound (N := 0) hi h0 (enum_canon _ 1000 (by omega)) trivial h
  obtain ⟨rfl, rfl⟩ := same_eq h'
  refine ⟨?_, g⟩
  intro j h1 h2
  have : j = 1000 := by omega
  subst this; exact ⟨_, g.path⟩

theorem cov_run {i n n1 : Nat} {st : List (Nat × Nat)} {X Xr X1 Xr1 : Nat}
    (hc : Cov i n X Xr) (hi : Nat.blt i 45 = true) (hn : Nat.beq (Nat.add n st.length) n1 = true)
    (hn1 : Nat.ble n1 8003 = true) (h : runOK i n st X Xr X1 Xr1 = true) : Cov i n1 X1 Xr1 := by
  have hi : i < 45 := by simpa [Nat.blt_eq] using hi
  have hn : n + st.length = n1 := Nat.beq_eq ▸ hn
  have hn1 : n1 ≤ 8003 := Nat.le_of_ble_eq_true hn1
  subst hn
  obtain ⟨r1, X', Xr', r2, r3⟩ := run_sound hi st n X Xr _ hn1 hc.2 h
  obtain ⟨rfl, rfl⟩ := same_eq r3
  refine ⟨?_, ?_⟩
  · intro j h1 h2
    by_cases e : j ≤ n
    · exact hc.1 j h1 e
    · exact r1 j (by omega) h2
  · have e : size (mem i).1 n + st.length * nn (mem i).1 = size (mem i).1 (n + st.length) := by
      unfold size; rw [Nat.add_mul]; omega
    rw [e] at r2; exact r2

end CubeRow
