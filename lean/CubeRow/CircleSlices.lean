import CubeRow.Steps
import CubeRow.CircleRow
/-!
# Circles of `1, ..., n` for `n` up to 65000, packed into big numbers

The same method as in `Slices` and `Steps`, for the plain numbers `1..n` (not doubled) and with wider fields,
because `n` goes up to 64030.  A circle is stored as a row that starts with 1 and ends with 7 (`1 + 7 = 2 ^ 3`).
-/
namespace CubeRow

section
variable (X Xr N N2 CT : Nat) (cont : Nat → Nat → Nat → Nat → Nat → Bool)

/-- `K` slices, given by 40 bits each in `D`: start (16 bits), length (16 bits), reversed (1 bit).
Accumulators: last code so far, number of codes so far, packed codes, packed reversed codes,
bit mask of the positions used. -/
noncomputable def loopC : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ prev len A Ar M => cont prev len A Ar M)
    (fun _ ih D prev len A Ar M =>
      let a := Nat.mod D 65536
      let l := Nat.mod (Nat.shiftRight D 16) 65536
      let e := Nat.add a l
      let l16 := Nat.mul 16 l
      let p := Nat.pow 2 l16
      let F := Nat.mod (Nat.shiftRight X (Nat.mul 16 a)) p
      let R := Nat.mod (Nat.shiftRight Xr (Nat.mul 16 (Nat.sub N2 e))) p
      let r := Nat.mod (Nat.shiftRight D 32) 2
      let Y : Nat := @Nat.rec (fun _ => Nat) F (fun _ _ => R) r
      let Yr : Nat := @Nat.rec (fun _ => Nat) R (fun _ _ => F) r
      Bool.and (Nat.beq (Nat.mod (Nat.shiftRight CT (Nat.add prev (Nat.mod Y 65536))) 2) 1)
       (Bool.and (Bool.or (Nat.ble e N) (Nat.beq l 1))
        (Bool.and (Nat.ble e N2)
         (Bool.and (Nat.ble 1 l)
          (ih (Nat.shiftRight D 40) (Nat.mod Yr 65536) (Nat.add len l)
           (Nat.add A (Nat.shiftLeft Y (Nat.mul 16 len)))
           (Nat.add (Nat.shiftLeft Ar l16) Yr)
           (Nat.lor M (Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 l)) a)))))))

theorem loopC_succ (k D prev len A Ar M : Nat) :
    loopC X Xr N N2 CT cont (k + 1) D prev len A Ar M =
      (let a := D % 65536
       let l := (D >>> 16) % 65536
       let F := (X >>> (16 * a)) % 2 ^ (16 * l)
       let R := (Xr >>> (16 * (N2 - (a + l)))) % 2 ^ (16 * l)
       let r := (D >>> 32) % 2
       let Y : Nat := @Nat.rec (fun _ => Nat) F (fun _ _ => R) r
       let Yr : Nat := @Nat.rec (fun _ => Nat) R (fun _ _ => F) r
       (Nat.beq ((CT >>> (prev + Y % 65536)) % 2) 1) && ((Nat.ble (a + l) N || Nat.beq l 1) &&
        (Nat.ble (a + l) N2 && (Nat.ble 1 l &&
        loopC X Xr N N2 CT cont k (D >>> 40) (Yr % 65536) (len + l) (A + Y <<< (16 * len))
          (Ar <<< (16 * l) + Yr) (M ||| ((1 <<< l - 1) <<< a)))))) := rfl

variable {X Xr N N2 CT cont}

theorem loopC_sound {Rel : Nat → Nat → Prop} (hs : ∀ c d, Rel c d → Rel d c)
    (hCT : ∀ c d, (CT >>> (c + d)) % 2 = 1 → Rel c d)
    (hrev : unp N2 Xr = (unp N2 X).reverse) (hlink : Linked Rel (unp N X)) :
    ∀ (k D prev len A Ar M : Nat), Acc Rel (unp N2 X) prev len A Ar M →
      loopC X Xr N N2 CT cont k D prev len A Ar M = true →
      ∃ prev' len' A' Ar' M', Acc Rel (unp N2 X) prev' len' A' Ar' M' ∧
        cont prev' len' A' Ar' M' = true := by
  intro k
  induction k with
  | zero =>
    intro D prev len A Ar M hA h
    exact ⟨prev, len, A, Ar, M, hA, h⟩
  | succ k ih =>
    intro D prev len A Ar M hA h
    rw [loopC_succ] at h
    dsimp only at h
    generalize ha : D % 65536 = a at h
    generalize hl : (D >>> 16) % 65536 = l at h
    generalize hr : (D >>> 32) % 2 = r at h
    generalize hF : (X >>> (16 * a)) % 2 ^ (16 * l) = F at h
    generalize hR : (Xr >>> (16 * (N2 - (a + l)))) % 2 ^ (16 * l) = R at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hp : 0 < 2 ^ (16 * l) := Nat.pos_of_ne_zero (by simp)
    have uF : unp l F = (List.range' a l).map fun i => (unp N2 X).getD i 0 := by
      rw [← hF, unp_mod, Nat.shiftRight_eq_div_pow, unp_slice h3]
    have uR : unp l R = (unp l F).reverse := by
      rw [← hR, unp_mod, Nat.shiftRight_eq_div_pow, unp_slice_rev h3 hrev, ← hF, unp_mod,
        Nat.shiftRight_eq_div_pow]
    have lF : F < 2 ^ (16 * l) := by rw [← hF]; exact Nat.mod_lt _ hp
    have lR : R < 2 ^ (16 * l) := by rw [← hR]; exact Nat.mod_lt _ hp
    have kF : Linked Rel (unp l F) := by
      rcases h2 with h2 | h2
      · have e : unp N X = unp a X ++ (unp l (X / 2 ^ (16 * a)) ++
            unp (N - a - l) (X / 2 ^ (16 * a) / 2 ^ (16 * l))) := by
          rw [← unp_add, ← unp_add]; congr 1; omega
        rw [e] at hlink
        rw [← hF, unp_mod, Nat.shiftRight_eq_div_pow]
        exact hlink.right.left
      · subst h2; trivial
    -- the slice that is really used
    have key : ∃ Y Yr, (@Nat.rec (fun _ => Nat) F (fun _ _ => R) r : Nat) = Y ∧
        (@Nat.rec (fun _ => Nat) R (fun _ _ => F) r : Nat) = Yr ∧
        (∃ J : List Nat, J.length = l ∧ unp l Y = J.map (fun i => (unp N2 X).getD i 0) ∧
          ∀ i, a ≤ i → i < a + l → i ∈ J) ∧
        unp l Yr = (unp l Y).reverse ∧ Y < 2 ^ (16 * l) ∧ Yr < 2 ^ (16 * l) ∧
        Linked Rel (unp l Y) := by
      cases r with
      | zero =>
        refine ⟨F, R, rfl, rfl, ⟨List.range' a l, by simp, uF, ?_⟩, uR, lF, lR, kF⟩
        intro i h1 h2; rw [List.mem_range'_1]; exact ⟨h1, h2⟩
      | succ r =>
        refine ⟨R, F, rfl, rfl, ⟨(List.range' a l).reverse, by simp, ?_, ?_⟩, ?_, lR, lF, ?_⟩
        · rw [uR, uF, List.map_reverse]
        · intro i h1 h2; rw [List.mem_reverse, List.mem_range'_1]; exact ⟨h1, h2⟩
        · rw [uR, List.reverse_reverse]
        · rw [uR]; exact kF.reverse hs
    obtain ⟨Y, Yr, eY, eYr, ⟨J, J1, J2, J3⟩, y1, y2, y3, y4⟩ := key
    rw [eY] at h1 h5
    rw [eYr] at h5
    refine ih _ _ _ _ _ _ ?_ h5
    obtain ⟨I, I1, I2, I3⟩ := hA.ex
    have eA : unp (len + l) (A + Y <<< (16 * len)) = unp len A ++ unp l Y := by
      rw [Nat.shiftLeft_eq, unp_concat hA.lt]
    refine ⟨⟨I ++ J, by simp [I1, J1], ?_, ?_⟩, ?_, ?_, ?_, Or.inr ?_⟩
    · rw [eA, List.map_append, I2, J2]
    · intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rw [List.mem_append]
      rcases hi with hi | hi
      · exact Or.inl (I3 i hi)
      · right
        rw [Nat.shiftLeft_eq 1, Nat.one_mul, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at hi
        simp at hi
        exact J3 i hi.1 (by omega)
    · rw [eA, List.reverse_append, ← y1, ← hA.rev, Nat.add_comm len l, Nat.shiftLeft_eq,
        Nat.add_comm _ Yr, unp_concat y3]
    · rw [Nat.shiftLeft_eq]; exact concat_lt hA.lt y2
    · rw [eA]
      refine linked_append hA.link y4 ?_
      intro c d hc hd
      rw [unp_head (by omega)] at hd
      cases hd
      rcases hA.last with h0 | h0
      · subst h0; simp [unp] at hc
      · rw [h0] at hc; cases hc; exact hCT _ _ h1
    · have hl' : (unp l Y).getLast? = some (Yr % 65536) := by
        rw [← List.head?_reverse, ← y1, unp_head (by omega)]
      rw [eA, List.getLast?_append, hl']; rfl

end

/-! ### Rows of `1..n` from 1 to 7 -/

/-- `X` packs a row of `1..n` that starts with 1 and ends with 7, `Xr` the reversed row -/
structure GoodC (n X Xr : Nat) : Prop where
  lt : X < 2 ^ (16 * n)
  rev : unp n Xr = (unp n X).reverse
  perm : (unp n X).Perm (List.range' 1 n)
  link : Linked CS (unp n X)
  first : (unp n X).head? = some 1
  last : (unp n X).getLast? = some 7

theorem GoodC.circ {n X Xr : Nat} (h : GoodC n X Xr) : Circ n :=
  ⟨_, h.perm, h.link, 1, 7, h.first, h.last, 2, rfl⟩

/-- bit mask of the cubes `0, 1, 8, ..., (k-1)^3` -/
def maskC : Nat → Nat
  | 0 => 0
  | k + 1 => maskC k ||| 1 <<< k ^ 3

theorem maskC_sound {k s : Nat} (h : (maskC k).testBit s = true) : ∃ j, s = j ^ 3 := by
  induction k with
  | zero => simp [maskC] at h
  | succ k ih =>
    rw [maskC, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
      exact ⟨k, by simpa using (of_decide_eq_true h).symm⟩

theorem cs_of_mask {k : Nat} (c d : Nat) (h : (maskC k >>> (c + d)) % 2 = 1) : CS c d := by
  have h' : (maskC k).testBit (c + d) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    exact decide_eq_true h
  exact maskC_sound h'

/-- one rearrangement: `X` packs some order of `1..n` whose first `N` entries are already linked -/
theorem stepC_sound {n X Xr N : Nat} (h0 : 0 < n) (hr : unp n Xr = (unp n X).reverse)
    (hp : (unp n X).Perm (List.range' 1 n)) (hlink : Linked CS (unp N X))
    {b k D K0 : Nat} {c : Nat → Nat → Bool}
    (h : loopC X Xr N n (maskC b) (fin 1 7 n c) k D K0 0 0 0 0 = true) :
    ∃ A Ar, GoodC n A Ar ∧ c A Ar = true := by
  obtain ⟨prev, len, A, Ar, M, hA, hc⟩ := loopC_sound (Rel := CS) CS.symm
    (fun c d h => cs_of_mask c d h) hr hlink k D K0 0 0 0 0
    ⟨⟨[], rfl, rfl, by simp⟩, rfl, by simp, trivial, Or.inl rfl⟩ h
  simp only [fin, Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  subst h3
  have hperm : (unp len A).Perm (unp len X) := by
    have := acc_full (L := unp len X) (prev := prev) (A := A) (Ar := Ar) (M := M)
      (by rw [unp_length]; exact hA) (by rw [unp_length]; exact h4)
    rwa [unp_length] at this
  refine ⟨A, Ar, ⟨hA.lt, hA.rev, hperm.trans hp, hA.link, ?_, ?_⟩, h5⟩
  · rw [unp_head h0]
    have h1 : A % 65536 = 1 := h1
    rw [h1]
  · rcases hA.last with h | h
    · omega
    · rw [h, h2]

/-! ### Many steps -/

/-- `st` lists the pairs (number of slices, slices); `C = n + 1` is the new number -/
noncomputable def runC (CT : Nat) (c : Nat → Nat → Bool) : List (Nat × Nat) → Nat → Nat → Nat → Bool :=
  @List.rec (Nat × Nat) (fun _ => Nat → Nat → Nat → Bool)
    (fun X Xr _ => c X Xr)
    (fun s _ ih X Xr n =>
      loopC (Nat.add X (Nat.shiftLeft (Nat.succ n) (Nat.mul 16 n))) (Nat.add (Nat.shiftLeft Xr 16) (Nat.succ n))
        n (Nat.succ n) CT (fin 1 7 (Nat.succ n) (fun A Ar => ih A Ar (Nat.succ n))) s.1 s.2 7 0 0 0 0)

theorem range'_snoc (a n : Nat) : List.range' a (n + 1) = List.range' a n ++ [a + n] := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, ih, List.range'_succ (n := n), List.cons_append]
    congr 3; omega

theorem unp_one {v : Nat} (h : v < 65536) : unp 1 v = [v] := by
  simp only [unp, Nat.mod_eq_of_lt h]

/-- appending the new number `n + 1` -/
theorem snocC {n X Xr : Nat} (hn : n + 1 < 65536) (lt : X < 2 ^ (16 * n))
    (rev : unp n Xr = (unp n X).reverse) (perm : (unp n X).Perm (List.range' 1 n)) :
    X + (n + 1) <<< (16 * n) < 2 ^ (16 * (n + 1)) ∧
    unp (n + 1) (Xr <<< 16 + (n + 1)) = (unp (n + 1) (X + (n + 1) <<< (16 * n))).reverse ∧
    (unp (n + 1) (X + (n + 1) <<< (16 * n))).Perm (List.range' 1 (n + 1)) := by
  have hv : n + 1 < 2 ^ (16 * 1) := by omega
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, unp_concat lt, unp_one hn]
  refine ⟨concat_lt lt hv, ?_, ?_⟩
  · have := unp_concat hv n Xr
    rw [unp_one hn, Nat.add_comm 1 n, Nat.add_comm (n + 1) _] at this
    rw [show (2 : Nat) ^ 16 = 2 ^ (16 * 1) from rfl, this, rev]; simp
  · rw [range'_snoc, Nat.add_comm 1 n]
    exact perm.append_right _

theorem runC_sound {b : Nat} {c : Nat → Nat → Bool} (st : List (Nat × Nat)) :
    ∀ (n X Xr : Nat), n + st.length < 65536 → GoodC n X Xr →
      runC (maskC b) c st X Xr n = true →
      (∀ j, n ≤ j → j ≤ n + st.length → Circ j) ∧
      ∃ X' Xr', GoodC (n + st.length) X' Xr' ∧ c X' Xr' = true := by
  induction st with
  | nil =>
    intro n X Xr _ hG h
    refine ⟨?_, X, Xr, by simpa using hG, h⟩
    intro j h1 h2
    have : j = n := by simp at h2; omega
    subst this; exact hG.circ
  | cons s st ih =>
    intro n X Xr hn hG h
    rw [List.length_cons] at hn
    obtain ⟨s1, s2, s3⟩ := snocC (by omega) hG.lt hG.rev hG.perm
    have hl : Linked CS (unp n (X + (n + 1) <<< (16 * n))) := by
      have := unp_concat hG.lt 0 (n + 1)
      rw [Nat.add_zero, ← Nat.shiftLeft_eq] at this
      rw [this]; simp only [unp, List.append_nil]
      exact hG.link
    obtain ⟨A, Ar, g, h'⟩ := stepC_sound (by omega) s2 s3 hl h
    obtain ⟨r1, X', Xr', r2, r3⟩ := ih (n + 1) A Ar (by omega) g h'
    refine ⟨?_, X', Xr', ?_, r3⟩
    · intro j h1 h2
      by_cases e : j = n
      · subst e; exact hG.circ
      · exact r1 j (by omega) (by rw [List.length_cons] at h2; omega)
    · rw [List.length_cons]
      have e1 : n + 1 + st.length = n + (st.length + 1) := by omega
      rw [e1] at r2; exact r2

/-! ### The start: `1, 2, ..., n` in the natural order -/

def canX : Nat → Nat
  | 0 => 0
  | n + 1 => canX n + (n + 1) <<< (16 * n)
def canXr : Nat → Nat
  | 0 => 0
  | n + 1 => canXr n <<< 16 + (n + 1)

theorem can_ok (n : Nat) (hn : n < 65536) : canX n < 2 ^ (16 * n) ∧
    unp n (canXr n) = (unp n (canX n)).reverse ∧ (unp n (canX n)).Perm (List.range' 1 n) := by
  induction n with
  | zero => exact ⟨by decide, rfl, List.Perm.refl _⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    exact snocC hn h1 h2 h3

noncomputable def initC (CT k D X1 Xr1 : Nat) : Bool :=
  loopC (canX 1000) (canXr 1000) 0 1000 CT (fin 1 7 1000 (same X1 Xr1)) k D 7 0 0 0 0

theorem goodC_init {CT k D X1 Xr1 : Nat} (hCT : Nat.beq CT (maskC 51) = true)
    (h : initC CT k D X1 Xr1 = true) : GoodC 1000 X1 Xr1 := by
  have hCT : CT = maskC 51 := Nat.beq_eq ▸ hCT
  subst hCT
  obtain ⟨_, c2, c3⟩ := can_ok 1000 (by omega)
  obtain ⟨A, Ar, g, h'⟩ := stepC_sound (N := 0) (by omega) c2 c3 trivial h
  obtain ⟨rfl, rfl⟩ := same_eq h'
  exact g

/-- circles for all sizes `n0 .. n`, and the packed one of size `n` -/
def CovC (n0 n X Xr : Nat) : Prop := (∀ j, n0 ≤ j → j ≤ n → Circ j) ∧ GoodC n X Xr

theorem covC_start {n X Xr : Nat} (h : GoodC n X Xr) : CovC n n X Xr :=
  ⟨fun j h1 h2 => by have : j = n := by omega
                     subst this; exact h.circ, h⟩

theorem covC_run {CT n0 n n1 : Nat} {st : List (Nat × Nat)} {X Xr X1 Xr1 : Nat}
    (hc : CovC n0 n X Xr) (hCT : Nat.beq CT (maskC 51) = true)
    (hn : Nat.beq (Nat.add n st.length) n1 = true) (hn1 : Nat.ble n1 65535 = true)
    (h : runC CT (same X1 Xr1) st X Xr n = true) : CovC n0 n1 X1 Xr1 := by
  have hCT : CT = maskC 51 := Nat.beq_eq ▸ hCT
  have hn : n + st.length = n1 := Nat.beq_eq ▸ hn
  have hn1 : n1 ≤ 65535 := Nat.le_of_ble_eq_true hn1
  subst hn hCT
  obtain ⟨r1, X', Xr', r2, r3⟩ := runC_sound st n X Xr (by omega) hc.2 h
  obtain ⟨rfl, rfl⟩ := same_eq r3
  refine ⟨fun j h1 h2 => ?_, r2⟩
  by_cases e : j ≤ n
  · exact hc.1 j h1 e
  · exact r1 j (by omega) h2

theorem CovC.join {n0 n1 n2 X Xr X' Xr' : Nat} (h : CovC n0 n1 X Xr)
    (h' : GoodC n1 X Xr → CovC n1 n2 X' Xr') : CovC n0 n2 X' Xr' := by
  have h'' := h' h.2
  refine ⟨fun j h1 h2 => ?_, h''.2⟩
  by_cases e : j ≤ n1
  · exact h.1 j h1 e
  · exact h''.1 j (by omega) h2

end CubeRow
