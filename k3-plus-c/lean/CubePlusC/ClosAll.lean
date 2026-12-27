import CubePlusC.Clos00
import CubePlusC.Clos01
import CubePlusC.Clos02
import CubePlusC.Clos03
import CubePlusC.Clos04
import CubePlusC.Clos05
import CubePlusC.Clos06
import CubePlusC.Clos07
import CubePlusC.Clos08
import CubePlusC.Clos09
import CubePlusC.Clos10
import CubePlusC.Clos11
import CubePlusC.Clos12
import CubePlusC.Clos13
import CubePlusC.Clos14
import CubePlusC.RowsTop
/-! # Proposition 11 for all kinds, and: every case has its line of gluing rows -/
set_option maxRecDepth 100000
namespace CubePlusC

/-- all lines of a list of lists -/
noncomputable def allY (f : KeyLine → Bool) (Y : List (List KeyLine)) : Bool :=
  List.rec true (fun l _ r => Bool.rec false r (List.rec true (fun y _ r' => Bool.rec false r' (f y)) l)) Y

theorem allY_ok {f : KeyLine → Bool} : ∀ {Y : List (List KeyLine)}, allY f Y = true → ∀ l ∈ Y, ∀ y ∈ l, f y = true
  | [], _, l, hl => by simp at hl
  | l0 :: Y, h, l, hl => by
    have h := brec_eq.1 h
    rcases List.mem_cons.1 hl with rfl | hl
    · have key : ∀ l : List KeyLine, (List.rec true (fun y _ r' => Bool.rec false r' (f y)) l : Bool) = true → ∀ y ∈ l, f y = true := by
        intro l
        induction l with
        | nil => intro _ y hy; simp at hy
        | cons x l ih =>
          intro h y hy
          have h := brec_eq.1 h
          rcases List.mem_cons.1 hy with rfl | hy
          · exact h.1
          · exact ih h.2 y hy
      exact key l h.1
    · exact allY_ok h.2 l hl

theorem keys_lt : allY (fun y => Nat.ble y.1 14) rowKeys = true := by decide +kernel

theorem clos_all : ∀ l ∈ rowKeys, ∀ y ∈ l, keyLnOk y = true := by
  intro l hl y hy
  have := Nat.le_of_ble_eq_true (allY_ok keys_lt l hl y hy)
  have c : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4 ∨ y.1 = 5 ∨ y.1 = 6 ∨ y.1 = 7 ∨ y.1 = 8 ∨ y.1 = 9 ∨ y.1 = 10 ∨ y.1 = 11 ∨
    y.1 = 12 ∨ y.1 = 13 ∨ y.1 = 14 := by omega
  rcases c with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · exact kindOk_ok clos00 l hl y hy e
  · exact kindOk_ok clos01 l hl y hy e
  · exact kindOk_ok clos02 l hl y hy e
  · exact kindOk_ok clos03 l hl y hy e
  · exact kindOk_ok clos04 l hl y hy e
  · exact kindOk_ok clos05 l hl y hy e
  · exact kindOk_ok clos06 l hl y hy e
  · exact kindOk_ok clos07 l hl y hy e
  · exact kindOk_ok clos08 l hl y hy e
  · exact kindOk_ok clos09 l hl y hy e
  · exact kindOk_ok clos10 l hl y hy e
  · exact kindOk_ok clos11 l hl y hy e
  · exact kindOk_ok clos12 l hl y hy e
  · exact kindOk_ok clos13 l hl y hy e
  · exact kindOk_ok clos14 l hl y hy e

/-! ## The keys belong to classes that exist -/

def keyV (k key : Nat) : Bool := valid (kd k) (key / 4) && (!Nat.beq (key % 4) 1 || Nat.beq (hO (kd k).h (key / 4)) 0)
/-- the mask of the keys that can occur for the kind k -/
def vM (k : Nat) : Nat := (List.range 32).foldr (fun key M => match keyV k key with | true => M ||| (1 <<< key) | false => M) 0

theorem testBit_vM {k key : Nat} (h : (vM k).testBit key = true) : keyV k key = true := by
  unfold vM at h
  generalize List.range 32 = l at h
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.foldr_cons] at h
    split at h
    · rename_i hx
      rw [testBit_ins] at h
      rcases h with h | rfl
      · exact ih h
      · exact hx
    · exact ih h

def lnV (y : KeyLine) : Bool := y.2.2.all fun um => Nat.beq (Nat.land um (vM y.1)) um
theorem keys_valid : allY lnV rowKeys = true := by decide +kernel
theorem keys_valid_top : (RowsTop.k.all lnV) = true := by decide +kernel

theorem lnV_ok {y : KeyLine} (h : lnV y = true) {t um key : Nat} (hu : y.2.2[t]? = some um) (hk : um.testBit key = true) :
    keyV y.1 key = true := by
  have h := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h um (List.mem_of_getElem? hu))
  have h : um &&& vM y.1 = um := h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hk
  exact testBit_vM hk.2

/-! ## Every case with members has its line -/

/-- the bit k + 16 a1 for every line -/
noncomputable def kM (Y : List (List KeyLine)) : Nat :=
  List.rec 0 (fun l _ r => List.rec r (fun y _ r' => Nat.lor r' (Nat.shiftLeft 1 (Nat.add y.1 (Nat.mul 16 y.2.1)))) l) Y

theorem kM_ok {i : Nat} : ∀ {Y : List (List KeyLine)}, (kM Y).testBit i = true → ∃ l ∈ Y, ∃ y ∈ l, i = y.1 + 16 * y.2.1
  | [], h => by simp [kM] at h
  | l0 :: Y, h => by
    have key : ∀ (l : List KeyLine) (r : Nat), (List.rec r (fun y _ r' => Nat.lor r' (Nat.shiftLeft 1 (Nat.add y.1 (Nat.mul 16 y.2.1)))) l : Nat).testBit i
        = true → r.testBit i = true ∨ ∃ y ∈ l, i = y.1 + 16 * y.2.1 := by
      intro l r
      induction l with
      | nil => exact fun h => Or.inl h
      | cons x l ih =>
        intro h
        have h : ((_ : Nat) ||| (1 <<< (x.1 + 16 * x.2.1))).testBit i = true := h
        rw [testBit_ins] at h
        rcases h with h | h
        · rcases ih h with h | ⟨y, hy, e⟩
          · exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
        · exact Or.inr ⟨x, List.mem_cons_self, h⟩
    rcases key l0 (kM Y) h with h | ⟨y, hy, e⟩
    · obtain ⟨l, hl, h⟩ := kM_ok h
      exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
    · exact ⟨l0, List.mem_cons_self, y, hy, e⟩

noncomputable def isNil {α : Type} (l : List α) : Bool := List.rec true (fun _ _ _ => false) l
theorem isNil_ok {α : Type} {l : List α} (h : isNil l = true) : l = [] := by cases l with | nil => rfl | cons _ _ => cases h

/-- for all a1 in the list and all k < 15: there is a line, or there are no members -/
noncomputable def haveOk (M : Nat) (A : List Nat) : Bool :=
  List.rec true (fun a1 _ r => Bool.rec false r (List.rec true (fun k _ r' => Bool.rec (Bool.rec false r' (isNil (nthR (nthR memT k) (mn a1 45)))) r'
    (Nat.beq (Nat.mod (Nat.shiftRight M (Nat.add k (Nat.mul 16 a1))) 2) 1)) (List.range 15))) A

theorem haveOk_ok {M : Nat} : ∀ {A : List Nat}, haveOk M A = true → ∀ a1 ∈ A, ∀ k < 15, mem k a1 = [] ∨ M.testBit (k + 16 * a1) = true
  | [], _, a1, h => by simp at h
  | x :: A, h, a1, ha => by
    have h := brec_eq.1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · have key : ∀ l : List Nat, (List.rec true (fun k _ r' => Bool.rec (Bool.rec false r' (isNil (nthR (nthR memT k) (mn a1 45)))) r'
          (Nat.beq (Nat.mod (Nat.shiftRight M (Nat.add k (Nat.mul 16 a1))) 2) 1)) l : Bool) = true →
          ∀ k ∈ l, mem k a1 = [] ∨ M.testBit (k + 16 * a1) = true := by
        intro l
        induction l with
        | nil => intro _ k hk; simp at hk
        | cons x l ih =>
          intro h k hk
          cases e : Nat.beq (Nat.mod (Nat.shiftRight M (Nat.add x (Nat.mul 16 a1))) 2) 1 with
          | true =>
            simp only [e] at h
            rcases List.mem_cons.1 hk with rfl | hk
            · right
              rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
              exact Nat.eq_of_beq_eq_true e
            · exact ih h k hk
          | false =>
            simp only [e] at h
            have h := brec_eq.1 h
            rcases List.mem_cons.1 hk with rfl | hk
            · left
              have := isNil_ok h.1
              rw [nthR_eq, nthR_eq, mn_eq] at this
              exact this
            · exact ih h.2 k hk
      exact fun k hk => key _ h.1 k (List.mem_range.2 hk)
    · exact haveOk_ok h.2 a1 ha

/-- the a1 = a + 1 with their own rows, and the representatives 1001, ..., 1008 -/
def ownA : List Nat := List.range 357 ++ (List.range' 1001 8 ++ List.range' 1981 17)
theorem have_all : frc (fun M => haveOk M ownA) (kM rowKeys) = true := by decide +kernel

theorem line_ex {k g : Nat} (hk : k < 15) (hg : g ≤ 356 ∨ (1001 ≤ g ∧ g ≤ 1008) ∨ (1981 ≤ g ∧ g ≤ 1997)) (hm : mem k g ≠ []) :
    ∃ l ∈ rowKeys, ∃ ums, (k, g, ums) ∈ l := by
  have h := have_all
  rw [frc_eq] at h
  have hg' : g ∈ ownA := by
    unfold ownA
    rw [List.mem_append, List.mem_append, List.mem_range, List.mem_range'_1, List.mem_range'_1]; omega
  rcases haveOk_ok h g hg' k hk with h | h
  · exact absurd h hm
  · obtain ⟨l, hl, y, hy, e⟩ := kM_ok h
    have := Nat.le_of_ble_eq_true (allY_ok keys_lt l hl y hy)
    have e1 : y.1 = k := by omega
    have e2 : y.2.1 = g := by omega
    exact ⟨l, hl, y.2.2, by rw [← e1, ← e2]; exact hy⟩

end CubePlusC
