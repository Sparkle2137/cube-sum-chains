import CubeRow.Defs
/-!
# Paths packed into big natural numbers, and rearranging them slice by slice

A list of codes below `65536` is packed into one natural number, 16 bits per code.
Next to it we keep the packed reversed list.  The path of size `n + 1` is given as a sequence of
slices (forward or reversed) of "path of size `n`, followed by the new elements".
Everything is written with the recursors and the raw functions of `Nat`, for which the kernel
has fast big-number arithmetic.
-/
namespace CubeRow

def unp : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, X => X % 65536 :: unp k (X / 65536)

theorem unp_length (k X : Nat) : (unp k X).length = k := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih => simp [unp, ih]

theorem pow16 (j : Nat) : 2 ^ (16 * (j + 1)) = 65536 * 2 ^ (16 * j) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

theorem unp_add (j k X : Nat) : unp (j + k) X = unp j X ++ unp k (X / 2 ^ (16 * j)) := by
  induction j generalizing X with
  | zero => simp [unp]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [unp, List.cons_append]
    rw [ih, Nat.div_div_eq_div_mul, pow16]

theorem unp_mod (l X : Nat) : unp l (X % 2 ^ (16 * l)) = unp l X := by
  induction l generalizing X with
  | zero => rfl
  | succ l ih =>
    simp only [unp]
    rw [pow16]
    congr 1
    · exact Nat.mod_mul_right_mod _ _ _
    · rw [Nat.mod_mul_right_div_self, ih]

theorem unp_concat {j A : Nat} (hA : A < 2 ^ (16 * j)) (k Y : Nat) :
    unp (j + k) (A + Y * 2 ^ (16 * j)) = unp j A ++ unp k Y := by
  have hp : 0 < 2 ^ (16 * j) := Nat.pos_of_ne_zero (by simp)
  rw [unp_add, ← unp_mod j (A + _), Nat.add_mul_mod_self_right, unp_mod,
    Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hA, Nat.zero_add]

theorem concat_lt {j A l Y : Nat} (hA : A < 2 ^ (16 * j)) (hY : Y < 2 ^ (16 * l)) :
    A + Y * 2 ^ (16 * j) < 2 ^ (16 * (j + l)) := by
  rw [Nat.mul_add, Nat.pow_add]
  generalize 2 ^ (16 * j) = p at *
  generalize 2 ^ (16 * l) = q at *
  have h1 : (Y + 1) * p ≤ q * p := Nat.mul_le_mul_right _ hY
  rw [Nat.succ_mul] at h1
  rw [Nat.mul_comm p q]
  omega

theorem unp_slice {N X a l : Nat} (h : a + l ≤ N) :
    unp l (X / 2 ^ (16 * a)) = (List.range' a l).map fun i => (unp N X).getD i 0 := by
  have e : unp N X = unp a X ++ (unp l (X / 2 ^ (16 * a)) ++
      unp (N - a - l) (X / 2 ^ (16 * a) / 2 ^ (16 * l))) := by
    rw [← unp_add, ← unp_add]; congr 1; omega
  rw [e]
  apply List.ext_getElem
  · simp [unp_length]
  · intro i h1 h2
    rw [unp_length] at h1
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [unp_length]),
      List.getElem?_append_left (by simp [unp_length]; omega)]
    simp [unp_length, h1]

/-- a slice of the reversed list is the reversed slice -/
theorem unp_slice_rev {N X Xr a l : Nat} (h : a + l ≤ N) (hr : unp N Xr = (unp N X).reverse) :
    unp l (Xr / 2 ^ (16 * (N - (a + l)))) = (unp l (X / 2 ^ (16 * a))).reverse := by
  have e : unp N X = unp a X ++ (unp l (X / 2 ^ (16 * a)) ++
      unp (N - (a + l)) (X / 2 ^ (16 * a) / 2 ^ (16 * l))) := by
    rw [← unp_add, ← unp_add]; congr 1; omega
  have e' : unp N Xr = unp (N - (a + l)) Xr ++ (unp l (Xr / 2 ^ (16 * (N - (a + l)))) ++
      unp a (Xr / 2 ^ (16 * (N - (a + l))) / 2 ^ (16 * l))) := by
    rw [← unp_add, ← unp_add]; congr 1; omega
  rw [e', e] at hr
  simp only [List.reverse_append, List.append_assoc] at hr
  have h1 := (List.append_inj hr (by simp [unp_length])).2
  exact (List.append_inj h1 (by simp [unp_length])).1

theorem unp_head {k X : Nat} (hk : 0 < k) : (unp k X).head? = some (X % 65536) := by
  cases k with
  | zero => omega
  | succ k => rfl

/-! ### Pigeonhole -/

theorem perm_of_subset {l₁ l₂ : List Nat} (hn : l₁.Nodup) (hs : ∀ x ∈ l₁, x ∈ l₂)
    (hl : l₂.length ≤ l₁.length) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    have : l₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    rw [this]
  | cons a l₁ ih =>
    have ha := hs a List.mem_cons_self
    have hp := List.perm_cons_erase ha
    refine (List.Perm.cons a (ih (List.nodup_cons.1 hn).2 ?_ ?_)).trans hp.symm
    · intro x hx
      have hne : x ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hs x (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem ha]; simp at hl; omega

/-! ### The loop over the slices -/

section
variable (X Xr N N2 CT : Nat) (cont : Nat → Nat → Nat → Nat → Nat → Bool)

/-- `K` slices, given by 32 bits each in `D`: start (15 bits), length (15 bits), reversed (1 bit).
Accumulators: last code so far, number of codes so far, packed codes, packed reversed codes,
bit mask of the positions used. -/
noncomputable def loop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ prev len A Ar M => cont prev len A Ar M)
    (fun _ ih D prev len A Ar M =>
      let a := Nat.mod D 32768
      let l := Nat.mod (Nat.shiftRight D 15) 32768
      let e := Nat.add a l
      let l16 := Nat.mul 16 l
      let p := Nat.pow 2 l16
      let F := Nat.mod (Nat.shiftRight X (Nat.mul 16 a)) p
      let R := Nat.mod (Nat.shiftRight Xr (Nat.mul 16 (Nat.sub N2 e))) p
      let r := Nat.mod (Nat.shiftRight D 30) 2
      let Y : Nat := @Nat.rec (fun _ => Nat) F (fun _ _ => R) r
      let Yr : Nat := @Nat.rec (fun _ => Nat) R (fun _ _ => F) r
      Bool.and (Nat.beq (Nat.mod (Nat.shiftRight CT (Nat.add prev (Nat.mod Y 65536))) 2) 1)
       (Bool.and (Bool.or (Nat.ble e N) (Nat.beq l 1))
        (Bool.and (Nat.ble e N2)
         (Bool.and (Nat.ble 1 l)
          (ih (Nat.shiftRight D 32) (Nat.mod Yr 65536) (Nat.add len l)
           (Nat.add A (Nat.shiftLeft Y (Nat.mul 16 len)))
           (Nat.add (Nat.shiftLeft Ar l16) Yr)
           (Nat.lor M (Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 l)) a)))))))

theorem loop_succ (k D prev len A Ar M : Nat) :
    loop X Xr N N2 CT cont (k + 1) D prev len A Ar M =
      (let a := D % 32768
       let l := (D >>> 15) % 32768
       let F := (X >>> (16 * a)) % 2 ^ (16 * l)
       let R := (Xr >>> (16 * (N2 - (a + l)))) % 2 ^ (16 * l)
       let r := (D >>> 30) % 2
       let Y : Nat := @Nat.rec (fun _ => Nat) F (fun _ _ => R) r
       let Yr : Nat := @Nat.rec (fun _ => Nat) R (fun _ _ => F) r
       (Nat.beq ((CT >>> (prev + Y % 65536)) % 2) 1) && ((Nat.ble (a + l) N || Nat.beq l 1) &&
        (Nat.ble (a + l) N2 && (Nat.ble 1 l &&
        loop X Xr N N2 CT cont k (D >>> 32) (Yr % 65536) (len + l) (A + Y <<< (16 * len))
          (Ar <<< (16 * l) + Yr) (M ||| ((1 <<< l - 1) <<< a)))))) := rfl

/-- what the accumulators mean -/
structure Acc (Rel : Nat → Nat → Prop) (L : List Nat) (prev len A Ar M : Nat) : Prop where
  ex : ∃ I : List Nat, I.length = len ∧ unp len A = I.map (fun i => L.getD i 0) ∧
    (∀ i, M.testBit i = true → i ∈ I)
  rev : unp len Ar = (unp len A).reverse
  lt : A < 2 ^ (16 * len)
  link : Linked Rel (unp len A)
  last : len = 0 ∨ (unp len A).getLast? = some prev

variable {X Xr N N2 CT cont}

theorem loop_sound {Rel : Nat → Nat → Prop} (hs : ∀ c d, Rel c d → Rel d c)
    (hCT : ∀ c d, (CT >>> (c + d)) % 2 = 1 → Rel c d)
    (hrev : unp N2 Xr = (unp N2 X).reverse) (hlink : Linked Rel (unp N X)) :
    ∀ (k D prev len A Ar M : Nat), Acc Rel (unp N2 X) prev len A Ar M →
      loop X Xr N N2 CT cont k D prev len A Ar M = true →
      ∃ prev' len' A' Ar' M', Acc Rel (unp N2 X) prev' len' A' Ar' M' ∧
        cont prev' len' A' Ar' M' = true := by
  intro k
  induction k with
  | zero =>
    intro D prev len A Ar M hA h
    exact ⟨prev, len, A, Ar, M, hA, h⟩
  | succ k ih =>
    intro D prev len A Ar M hA h
    rw [loop_succ] at h
    dsimp only at h
    generalize ha : D % 32768 = a at h
    generalize hl : (D >>> 15) % 32768 = l at h
    generalize hr : (D >>> 30) % 2 = r at h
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

/-- the final test after the loop -/
theorem acc_full {Rel : Nat → Nat → Prop} {L : List Nat} {prev A Ar M : Nat}
    (h : Acc Rel L prev L.length A Ar M) (hM : M + 1 = 2 ^ L.length) :
    (unp L.length A).Perm L := by
  obtain ⟨I, h1, h2, h3⟩ := h.ex
  have hp : (List.range L.length).Perm I := by
    refine perm_of_subset List.nodup_range ?_ (by simp [h1])
    intro i hi
    apply h3
    have : M = 2 ^ L.length - 1 := by omega
    rw [this, Nat.testBit_two_pow_sub_one]
    simpa using hi
  rw [h2]
  refine (hp.symm.map _).trans ?_
  have : (List.range L.length).map (fun i => L.getD i 0) = L := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [List.getD_eq_getElem?_getD, h2]
  rw [this]

end

end CubeRow
