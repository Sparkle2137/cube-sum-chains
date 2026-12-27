import CubePlusC.Walk
import CubePlusC.RowCheck
/-!
# "No row" by weights and a few case distinctions

A leaf of a certificate gives every number v = 1, ..., n a weight y(v), and it gives some sets S a weight z(S) ≥ 0.  For a row we add up
y(u) + y(v) - sum of z(S) over the S with u, v ∈ S, over all pairs of neighbours u, v.  From below this sum is known: every number is counted twice,
except the two ends, and at most |S| - 1 pairs of neighbours lie in S.  From above it is at most the sum of the positive terms over all
pairs u < v with u + v = k^3 + c.  If the lower bound is larger, there is no row.  An inner node of a certificate distinguishes whether a pair
u, v is a pair of neighbours or not.

In the checker the weights are stored as D(v) = y(v) + 128, one byte each, so that all numbers are natural numbers.
-/
namespace CubePlusC

/-- `leaf Y θ Z`: the bytes D(v), a bound for the ends, the sets as (z, bit mask); `node u v A B`: A if u, v are neighbours, B if not -/
inductive Cert where
  | leaf (Y θ : Nat) (Z : List (Nat × Nat))
  | node (u v : Nat) (A B : Cert)

/-! ## The checker -/

noncomputable def dig (Y v : Nat) : Nat := Nat.mod (Nat.shiftRight Y (Nat.mul 8 v)) 256
/-- the sum of z(S) over the S that contain u and v -/
noncomputable def inZ (Z : List (Nat × Nat)) (u v : Nat) : Nat :=
  List.rec 0 (fun e _ r => Nat.add (Nat.mul e.1 (Nat.mod (Nat.land (Nat.shiftRight e.2 u) (Nat.shiftRight e.2 v)) 2)) r) Z
noncomputable def sumZ (Z : List (Nat × Nat)) : Nat := List.rec 0 (fun e _ r => Nat.add e.1 r) Z
/-- every set contains a number from 1, ..., n -/
noncomputable def okZ (n : Nat) (Z : List (Nat × Nat)) : Bool :=
  List.rec true (fun e _ r => Bool.rec false (Bool.rec false r (Nat.ble 2 e.2)) (Nat.ble (Nat.succ e.2) (Nat.shiftLeft 2 n))) Z

/-- the positive and the negative part of the term of a pair -/
noncomputable def wp (Y : Nat) (Z : List (Nat × Nat)) (u v : Nat) : Nat := Nat.sub (Nat.add (dig Y u) (dig Y v)) (Nat.add 256 (inZ Z u v))
noncomputable def wm (Y : Nat) (Z : List (Nat × Nat)) (u v : Nat) : Nat := Nat.sub (Nat.add 256 (inZ Z u v)) (Nat.add (dig Y u) (dig Y v))

/-- f lo + ... + f (lo + m - 1) -/
noncomputable def sumN (f : Nat → Nat) (lo m : Nat) : Nat := Nat.rec 0 (fun i r => Nat.add (f (Nat.add lo i)) r) m
noncomputable def sumP (f : Nat → Nat → Nat) (l : List (Nat × Nat)) : Nat := List.rec 0 (fun e _ r => Nat.add (f e.1 e.2) r) l

/-- the cubes k^3 for k < 9 -/
def cub9 : List Nat := [0, 1, 8, 27, 64, 125, 216, 343, 512]

noncomputable def loS (n s : Nat) : Nat := Nat.add (Nat.sub (Nat.sub s n) 1) 1
/-- the sum of f u v over all u < v ≤ n with u + v = k^3 + c -/
noncomputable def sumG (c n : Nat) (f : Nat → Nat → Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun q _ r => Nat.add (frc (fun s => frc (fun lo => sumN (fun u => f u (Nat.sub s u)) lo (Nat.sub (Nat.div (Nat.succ s) 2) lo)) (loS n s)) (Nat.add q c)) r) l

noncomputable def leafOk (c n Y θ : Nat) (Z I X : List (Nat × Nat)) : Bool :=
  Bool.rec false (Nat.ble
    (Nat.succ (Nat.add (Nat.add (sumG c n (wp Y Z) cub9) (Nat.mul 256 n)) (Nat.add (Nat.mul 2 θ) (sumN (fun v => Nat.add (Nat.sub (dig Y v) θ) (inZ Z v v)) 1 n))))
    (Nat.add (Nat.add (Nat.mul 2 (sumN (dig Y) 1 n)) 256) (Nat.add (sumZ Z) (Nat.add (sumP (wm Y Z) I) (sumP (wp Y Z) X)))))
    (okZ n Z)

noncomputable def memP (u v : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec false (fun e _ r => Bool.rec r true (Nat.beq (Nat.add (Nat.mul e.1 1024) e.2) (Nat.add (Nat.mul u 1024) v))) l

/-- u < v ≤ n is a pair with u + v = k^3 + c, k < 9 -/
def pairOk (c n u v : Nat) : Bool := Nat.ble 1 u && (Nat.blt u v && (Nat.ble v n && cub9.any fun q => Nat.beq (u + v) (q + c)))

noncomputable def chkT (c n : Nat) (T : Cert) : List (Nat × Nat) → List (Nat × Nat) → Bool :=
  Cert.rec (fun Y θ Z I X => leafOk c n Y θ Z I X)
    (fun u v _ _ a b I X => Bool.rec false (Bool.rec (Bool.rec (Bool.rec false (b I ((u, v) :: X)) (a ((u, v) :: I) X)) false (memP u v X)) false (memP u v I))
      (pairOk c n u v)) T

/-- one pair (c, n) with its certificate -/
noncomputable def noRowOk (x : Nat × Nat × Cert) : Bool :=
  Bool.rec false (Bool.rec false (chkT x.1 x.2.1 x.2.2 [] []) (Nat.ble 2 x.2.1)) (Nat.ble (Nat.mul 2 x.2.1) (Nat.add 729 x.1))

noncomputable def allNo (l : List (Nat × Nat × Cert)) : Bool := List.rec true (fun x _ r => Bool.rec false r (noRowOk x)) l

/-! ## Sums over lists -/

/-- the sum of f over a list -/
def sm {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => f x + sm f l

section
variable {α : Type}

theorem sm_append (f : α → Nat) (l l' : List α) : sm f (l ++ l') = sm f l + sm f l' := by
  induction l with
  | nil => simp [sm]
  | cons x l ih => simp only [List.cons_append, sm, ih]; omega

theorem sm_perm {f : α → Nat} {l l' : List α} (h : l.Perm l') : sm f l = sm f l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sm, ih]
  | swap x y l => simp only [sm]; omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem sm_le [DecidableEq α] (f : α → Nat) : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → sm f l ≤ sm f m
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, h, hs => by
    have hx := hs x List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have := sm_le f (l := l) (m := m.erase x) h2 fun y hy =>
      (List.mem_erase_of_ne (fun e => h1 (by rw [← e]; exact hy))).2 (hs y (List.mem_cons_of_mem _ hy))
    rw [sm_perm (List.perm_cons_erase hx)]
    simp only [sm]; omega

theorem sm_add (f g : α → Nat) (l : List α) : sm (fun x => f x + g x) l = sm f l + sm g l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sm, ih]; omega

theorem sm_congr {f g : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = g x) : sm f l = sm g l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sm]; rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
end

theorem sumN_eq (f : Nat → Nat) (lo : Nat) : ∀ m, sumN f lo m = sm f (List.range' lo m)
  | 0 => rfl
  | m + 1 => by
    show f (lo + m) + sumN f lo m = _
    rw [sumN_eq f lo m, List.range'_concat, sm_append]; simp only [sm, Nat.one_mul]; omega

theorem sumP_eq (f : Nat → Nat → Nat) : ∀ l, sumP f l = sm (fun e => f e.1 e.2) l
  | [] => rfl
  | x :: l => congrArg (f x.1 x.2 + ·) (sumP_eq f l)

/-! ## Pairs of neighbours -/

def nor (x y : Nat) : Nat × Nat := if x < y then (x, y) else (y, x)

/-- the pairs of neighbours of a list, the smaller number first -/
def prs : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | x :: y :: l => nor x y :: prs (y :: l)

theorem nor_cases (x y : Nat) : nor x y = (x, y) ∨ nor x y = (y, x) := by unfold nor; split <;> simp

theorem prs_mem {u v : Nat} : ∀ {l : List Nat}, (u, v) ∈ prs l → u ∈ l ∧ v ∈ l
  | [], h => by simp [prs] at h
  | [_], h => by simp [prs] at h
  | x :: y :: l, h => by
    rcases List.mem_cons.1 h with h | h
    · rcases nor_cases x y with e | e <;> rw [e] at h <;> cases h <;> simp
    · have := prs_mem h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

theorem prs_nodup : ∀ {l : List Nat}, l.Nodup → (prs l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | x :: y :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => ?_, prs_nodup h2⟩
    rcases nor_cases x y with e | e <;> rw [e] at hm
    · exact h1 (prs_mem hm).1
    · exact h1 (prs_mem hm).2

theorem prs_len : ∀ {l : List Nat}, l ≠ [] → (prs l).length + 1 = l.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: l, _ => by
    have := prs_len (l := y :: l) (by simp)
    simp only [prs, List.length_cons] at this ⊢; omega

/-- every number is counted twice, except the ends -/
theorem prs_sum (D : Nat → Nat) : ∀ {l : List Nat} {p q : Nat}, l.head? = some p → l.getLast? = some q →
    sm (fun e : Nat × Nat => D e.1 + D e.2) (prs l) + D p + D q = 2 * sm D l
  | [], _, _, h, _ => by simp at h
  | [x], p, q, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; simp [prs, sm]; omega
  | x :: y :: l, p, q, h1, h2 => by
    have := prs_sum D (l := y :: l) (p := y) (q := q) rfl (by rw [← h2]; simp)
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have e : D (nor x y).1 + D (nor x y).2 = D x + D y := by rcases nor_cases x y with e | e <;> rw [e] <;> simp only <;> omega
    simp only [prs, sm] at this ⊢; omega

theorem mod2_land (S u v : Nat) : ((S >>> u) &&& (S >>> v)) % 2 = if S.testBit u = true ∧ S.testBit v = true then 1 else 0 := by
  have h : (((S >>> u) &&& (S >>> v)) % 2 = 1) ↔ (S.testBit u = true ∧ S.testBit v = true) := by
    have := Nat.testBit_and (S >>> u) (S >>> v) 0
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_zero, Nat.add_zero, Nat.add_zero] at this
    rw [← decide_eq_true_iff (p := _ % 2 = 1), this, Bool.and_eq_true]
  split
  · rename_i h'; exact h.2 h'
  · rename_i h'
    rcases Nat.mod_two_eq_zero_or_one ((S >>> u) &&& (S >>> v)) with e | e
    · exact e
    · exact absurd (h.1 e) h'

/-- at most |S| - 1 pairs of neighbours lie in S -/
theorem prs_set (S : Nat) : ∀ {l : List Nat}, (∃ v ∈ l, S.testBit v = true) →
    sm (fun e : Nat × Nat => ((S >>> e.1) &&& (S >>> e.2)) % 2) (prs l) + 1 ≤ sm (fun v => ((S >>> v) &&& (S >>> v)) % 2) l := by
  have key : ∀ l : List Nat, sm (fun e : Nat × Nat => ((S >>> e.1) &&& (S >>> e.2)) % 2) (prs l) ≤ sm (fun v => ((S >>> v) &&& (S >>> v)) % 2) l ∧
      (∀ x l', l = x :: l' → S.testBit x = true →
        sm (fun e : Nat × Nat => ((S >>> e.1) &&& (S >>> e.2)) % 2) (prs l) + 1 ≤ sm (fun v => ((S >>> v) &&& (S >>> v)) % 2) l) ∧
      ((∃ v ∈ l, S.testBit v = true) →
        sm (fun e : Nat × Nat => ((S >>> e.1) &&& (S >>> e.2)) % 2) (prs l) + 1 ≤ sm (fun v => ((S >>> v) &&& (S >>> v)) % 2) l) := by
    intro l
    induction l with
    | nil => simp [prs, sm]
    | cons x l ih =>
      cases l with
      | nil =>
        simp only [prs, sm, mod2_land]
        refine ⟨Nat.zero_le _, ?_, ?_⟩
        · rintro z l' h hz; cases h; simp [hz]
        · rintro ⟨v, hv, h⟩; rw [List.mem_singleton] at hv; subst hv; simp [h]
      | cons y l =>
        obtain ⟨i1, i2, i3⟩ := ih
        have i2 := i2 y l rfl
        have e : ((S >>> (nor x y).1) &&& (S >>> (nor x y).2)) % 2 = if S.testBit x = true ∧ S.testBit y = true then 1 else 0 := by
          rw [mod2_land]; rcases nor_cases x y with e | e <;> rw [e] <;> simp only [and_comm]
        have ex : ((S >>> x) &&& (S >>> x)) % 2 = if S.testBit x = true then 1 else 0 := by rw [mod2_land]; simp only [and_self]
        simp only [prs, sm] at i1 i2 i3 ⊢
        rw [e, ex]
        refine ⟨?_, ?_, ?_⟩
        · by_cases hx : S.testBit x = true
          · by_cases hy : S.testBit y = true
            · have := i2 hy; simp only [hx, hy, and_self, if_true]; omega
            · simp only [hx, hy, and_false, if_false, if_true]; simp at i1 ⊢; omega
          · simp only [hx, false_and, if_false]; simp at i1 ⊢; omega
        · rintro z l' h hz
          cases h
          by_cases hy : S.testBit y = true
          · have := i2 hy; simp only [hz, hy, and_self, if_true]; omega
          · simp only [hz, hy, and_false, if_false, if_true]; simp at i1 ⊢; omega
        · rintro ⟨v, hv, h⟩
          by_cases hx : S.testBit x = true
          · by_cases hy : S.testBit y = true
            · have := i2 hy; simp only [hx, hy, and_self, if_true]; omega
            · simp only [hx, hy, and_false, if_false, if_true]; simp at i1 ⊢; omega
          · have hv : v ∈ y :: l := by
              rcases List.mem_cons.1 hv with rfl | hv
              · exact absurd h hx
              · exact hv
            have := i3 ⟨v, hv, h⟩
            simp only [hx, false_and, if_false]; simp at this ⊢; omega
  intro l h
  exact (key l).2.2 h

/-! ## Soundness -/

theorem inZ_sum {n : Nat} {l : List Nat} (hl : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) : ∀ {Z : List (Nat × Nat)}, okZ n Z = true →
    sm (fun e : Nat × Nat => inZ Z e.1 e.2) (prs l) + sumZ Z ≤ sm (fun v => inZ Z v v) l
  | [], _ => by
    have h0 : ∀ {α : Type} (l : List α), sm (fun _ => 0) l = 0 := by
      intro α l; induction l with | nil => rfl | cons _ _ ih => simp only [sm, ih]
    show sm (fun _ => 0) (prs l) + 0 ≤ _
    rw [h0]; exact Nat.zero_le _
  | (z, S) :: Z, h => by
    obtain ⟨h1, h⟩ := brec_eq.1 h
    obtain ⟨h2, h⟩ := brec_eq.1 h
    have h1 : S + 1 ≤ 2 <<< n := Nat.le_of_ble_eq_true h1
    have h2 : 2 ≤ S := Nat.le_of_ble_eq_true h2
    have ih := inZ_sum hl h
    have hS : ∃ v ∈ l, S.testBit v = true := by
      refine ⟨S.log2, (hl _).2 ⟨?_, ?_⟩, Nat.testBit_log2 (by omega)⟩
      · exact (Nat.le_log2 (by omega)).2 (by omega)
      · have : S < 2 ^ (n + 1) := by rw [Nat.shiftLeft_eq] at h1; rw [Nat.pow_succ]; omega
        have := (Nat.log2_lt (by omega)).2 this
        omega
    have a := prs_set S hS
    have mulsm : ∀ {α : Type} (f : α → Nat) (l : List α), sm (fun x => z * f x) l = z * sm f l := by
      intro α f l; induction l with | nil => rfl | cons _ _ ih => simp only [sm, ih, Nat.mul_add]
    have b := Nat.mul_le_mul_left z a
    show sm (fun e : Nat × Nat => z * (((S >>> e.1) &&& (S >>> e.2)) % 2) + inZ Z e.1 e.2) (prs l) + (z + sumZ Z) ≤
      sm (fun v => z * (((S >>> v) &&& (S >>> v)) % 2) + inZ Z v v) l
    rw [sm_add, sm_add, mulsm, mulsm]
    rw [Nat.mul_add] at b; omega

/-- all pairs u < v ≤ n with u + v = q + c, q in the list -/
noncomputable def allP (c n : Nat) (l : List Nat) : List (Nat × Nat) :=
  l.flatMap fun q => (List.range' (loS n (q + c)) ((q + c + 1) / 2 - loS n (q + c))).map fun u => (u, q + c - u)

theorem sumG_eq (c n : Nat) (f : Nat → Nat → Nat) : ∀ l, sumG c n f l = sm (fun e => f e.1 e.2) (allP c n l)
  | [] => rfl
  | q :: l => by
    have mp : ∀ (g : Nat → Nat × Nat) (h : Nat × Nat → Nat) (m : List Nat), sm h (m.map g) = sm (fun x => h (g x)) m := by
      intro g h m; induction m with | nil => rfl | cons _ _ ih => simp only [List.map_cons, sm, ih]
    have h : sumG c n f (q :: l) = frc (fun s => frc (fun lo => sumN (fun u => f u (Nat.sub s u)) lo (Nat.sub (Nat.div (Nat.succ s) 2) lo)) (loS n s)) (Nat.add q c)
      + sumG c n f l := rfl
    rw [h, frc_eq, frc_eq, sumN_eq, sumG_eq c n f l]
    unfold allP
    rw [List.flatMap_cons, sm_append, mp]; rfl

theorem mem_allP {c n u v q : Nat} {l : List Nat} (hq : q ∈ l) (h : u + v = q + c) (h1 : 1 ≤ u) (h2 : u < v) (h3 : v ≤ n) : (u, v) ∈ allP c n l := by
  refine List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨u, ?_, by rw [← h, Nat.add_sub_cancel_left]⟩⟩
  rw [List.mem_range'_1]
  have : loS n (q + c) = q + c - n - 1 + 1 := rfl
  omega

section
variable {c n : Nat} {l : List Nat}

theorem cub9_of {k : Nat} (h : k < 9) : k ^ 3 ∈ cub9 := by
  have : ∀ k, k < 9 → k ^ 3 ∈ cub9 := by decide
  exact this k h

theorem prs_ok (h : RowL c n l) (hn : 2 * n ≤ 729 + c) {u v : Nat} (hp : (u, v) ∈ prs l) : (u, v) ∈ allP c n cub9 ∧ u < v := by
  have key : ∀ {l : List Nat}, l.Nodup → (∀ x ∈ l, 1 ≤ x ∧ x ≤ n) → Linked (CS c) l → (u, v) ∈ prs l → (u, v) ∈ allP c n cub9 ∧ u < v := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp [prs] at h
    | cons x l ih =>
      cases l with
      | nil => intro _ _ _ h; simp [prs] at h
      | cons y l =>
        intro hd hm hk hp
        rcases List.mem_cons.1 hp with hp | hp
        · obtain ⟨k, hk⟩ := hk.1
          have a := hm x List.mem_cons_self
          have b := hm y (List.mem_cons_of_mem _ List.mem_cons_self)
          have ne : x ≠ y := fun e => (List.nodup_cons.1 hd).1 (e ▸ List.mem_cons_self)
          have k9 : k < 9 := by
            rcases Nat.lt_or_ge k 9 with h | h
            · exact h
            · have := Nat.pow_le_pow_left h 3; omega
          unfold nor at hp
          split at hp <;> cases hp
          · exact ⟨mem_allP (cub9_of k9) hk a.1 (by omega) b.2, by omega⟩
          · exact ⟨mem_allP (cub9_of k9) (by omega) b.1 (by omega) a.2, by omega⟩
        · exact ih (List.nodup_cons.1 hd).2 (fun z hz => hm z (List.mem_cons_of_mem _ hz)) hk.2 hp
  exact key h.nodup (fun x hx => h.mem.1 hx) h.2 hp

theorem leafOk_sound {Y θ : Nat} {Z I X : List (Nat × Nat)} (h : leafOk c n Y θ Z I X = true) (hr : RowL c n l) (hn2 : 2 ≤ n) (hn : 2 * n ≤ 729 + c)
    (i1 : I.Nodup) (i2 : ∀ e ∈ I, e ∈ prs l) (x1 : X.Nodup) (x2 : ∀ e ∈ X, e ∉ prs l ∧ e ∈ allP c n cub9) : False := by
  obtain ⟨hz, h⟩ := brec_eq.1 h
  have h : sumG c n (wp Y Z) cub9 + 256 * n + (2 * θ + sumN (fun v => (dig Y v - θ) + inZ Z v v) 1 n) + 1 ≤
    2 * sumN (dig Y) 1 n + 256 + (sumZ Z + (sumP (wm Y Z) I + sumP (wp Y Z) X)) := Nat.le_of_ble_eq_true h
  rw [sumG_eq, sumN_eq, sumN_eq, sumP_eq, sumP_eq, ← sm_perm hr.1, ← sm_perm hr.1, sm_add] at h
  have len : l.length = n := by rw [hr.1.length_eq, List.length_range']
  have ne : l ≠ [] := by intro e; rw [e] at len; simp at len; omega
  obtain ⟨p, hp⟩ : ∃ p, l.head? = some p := by cases l with | nil => exact absurd rfl ne | cons x _ => exact ⟨x, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, l.getLast? = some q := by
    cases e : l.getLast? with | none => exact absurd (List.getLast?_eq_none_iff.1 e) ne | some q => exact ⟨q, rfl⟩
  -- the ends
  have pq : p ≠ q := by
    intro e
    subst e
    cases l with
    | nil => exact ne rfl
    | cons x l =>
      simp only [List.head?_cons, Option.some.injEq] at hp
      subst hp
      cases l with
      | nil => simp at len; omega
      | cons y l =>
        rw [List.getLast?_cons_cons] at hq
        exact (List.nodup_cons.1 hr.nodup).1 (List.mem_of_getLast? hq)
  have ends := sm_le (fun v => dig Y v - θ) (l := [p, q]) (m := l) (by simp [pq]) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_of_head? hp
    · rw [List.mem_singleton] at hx; subst hx; exact List.mem_of_getLast? hq)
  simp only [sm] at ends
  have two := prs_sum (dig Y) hp hq
  have sets := inZ_sum (fun x => hr.mem) hz
  have plen := prs_len ne
  -- above
  have up := sm_le (fun e : Nat × Nat => wp Y Z e.1 e.2) (l := prs l ++ X) (m := allP c n cub9)
    (List.nodup_append.2 ⟨prs_nodup hr.nodup, x1, fun a ha b hb e => (x2 b hb).1 (e ▸ ha)⟩)
    (by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact (prs_ok hr hn (u := e.1) (v := e.2) he).1
      · exact (x2 e he).2)
  have low := sm_le (fun e : Nat × Nat => wm Y Z e.1 e.2) i1 i2
  rw [sm_append] at up
  -- positive part and negative part
  have bal : sm (fun e : Nat × Nat => wp Y Z e.1 e.2) (prs l) + (256 * (prs l).length + sm (fun e : Nat × Nat => inZ Z e.1 e.2) (prs l)) =
      sm (fun e : Nat × Nat => wm Y Z e.1 e.2) (prs l) + sm (fun e : Nat × Nat => dig Y e.1 + dig Y e.2) (prs l) := by
    generalize prs l = P
    induction P with
    | nil => rfl
    | cons e P ih =>
      have : wp Y Z e.1 e.2 + (256 + inZ Z e.1 e.2) = wm Y Z e.1 e.2 + (dig Y e.1 + dig Y e.2) := by
        show (dig Y e.1 + dig Y e.2 - (256 + inZ Z e.1 e.2)) + _ = ((256 + inZ Z e.1 e.2) - (dig Y e.1 + dig Y e.2)) + _
        omega
      simp only [sm, List.length_cons]; omega
  omega

theorem memP_ok {u v : Nat} : ∀ {L : List (Nat × Nat)}, memP u v L = false → (u, v) ∉ L
  | [], _, h => by simp at h
  | e :: L, h, hm => by
    have h : (Bool.rec (memP u v L) true (Nat.beq (e.1 * 1024 + e.2) (u * 1024 + v)) : Bool) = false := h
    cases hb : Nat.beq (e.1 * 1024 + e.2) (u * 1024 + v) with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [show Nat.beq (u * 1024 + v) (u * 1024 + v) = true from Nat.beq_refl _] at hb; cases hb
      · exact memP_ok h hm

theorem chkT_sound (hr : RowL c n l) (hn2 : 2 ≤ n) (hn : 2 * n ≤ 729 + c) : ∀ (T : Cert) {I X : List (Nat × Nat)}, chkT c n T I X = true →
    I.Nodup → (∀ e ∈ I, e ∈ prs l) → X.Nodup → (∀ e ∈ X, e ∉ prs l ∧ e ∈ allP c n cub9) → False
  | .leaf Y θ Z, I, X, h, i1, i2, x1, x2 => leafOk_sound h hr hn2 hn i1 i2 x1 x2
  | .node u v A B, I, X, h, i1, i2, x1, x2 => by
    obtain ⟨h1, h⟩ := brec_eq.1 h
    cases hI : memP u v I with
    | true => rw [hI] at h; cases h
    | false =>
      rw [hI] at h
      cases hX : memP u v X with
      | true => rw [hX] at h; cases h
      | false =>
        rw [hX] at h
        obtain ⟨hA, hB⟩ := brec_eq.1 h
        by_cases hp : (u, v) ∈ prs l
        · refine chkT_sound hr hn2 hn A hA (List.nodup_cons.2 ⟨memP_ok hI, i1⟩) ?_ x1 x2
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact hp
          · exact i2 e he
        · refine chkT_sound hr hn2 hn B hB i1 i2 (List.nodup_cons.2 ⟨memP_ok hX, x1⟩) ?_
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · refine ⟨hp, ?_⟩
            unfold pairOk at h1
            simp only [Bool.and_eq_true] at h1
            obtain ⟨a1, a2, a3, a4⟩ := h1
            obtain ⟨q, hq, a4⟩ := List.any_eq_true.1 a4
            exact mem_allP hq (Nat.eq_of_beq_eq_true a4) (Nat.le_of_ble_eq_true a1) (Nat.le_of_ble_eq_true a2) (Nat.le_of_ble_eq_true a3)
          · exact x2 e he
end

theorem noRowOk_sound {x : Nat × Nat × Cert} (h : noRowOk x = true) : ¬ HasRow x.1 x.2.1 := by
  obtain ⟨h1, h⟩ := brec_eq.1 h
  obtain ⟨h2, h⟩ := brec_eq.1 h
  rw [hasRow_iff]
  rintro ⟨l, hr⟩
  exact chkT_sound hr (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h1) x.2.2 h List.nodup_nil (by simp) List.nodup_nil (by simp)

theorem allNo_sound : ∀ {L : List (Nat × Nat × Cert)}, allNo L = true → ∀ x ∈ L, ¬ HasRow x.1 x.2.1
  | [], _, x, hx => by simp at hx
  | y :: L, h, x, hx => by
    obtain ⟨h1, h2⟩ := brec_eq.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact noRowOk_sound h1
    · exact allNo_sound h2 x hx

end CubePlusC
