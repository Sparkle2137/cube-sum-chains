import CubePlusC.RowGlue
import CubePlusC.Members
/-! # What a group of checked rows says -/
namespace CubePlusC

def smB (c : Nat) : Bool := decide (c < 500 ∨ (2048 ≤ c ∧ c < 2548))

theorem memT_small : (memT.all fun l => l.all fun m => m.all fun e => smB e.1 && smB e.2) = true := by decide +kernel

theorem getD_mem {α : Type} (l : List (List α)) (i : Nat) {x : α} (h : x ∈ l.getD i []) : ∃ m ∈ l, x ∈ m := by
  rw [List.getD_eq_getElem?_getD] at h
  cases h' : l[i]? with
  | none => rw [h'] at h; simp at h
  | some m => rw [h'] at h; exact ⟨m, List.mem_of_getElem? h', h⟩

theorem mem_small (k a : Nat) : ∀ e ∈ mem k a, Sm e.1 ∧ Sm e.2 := by
  intro e he
  unfold mem at he
  obtain ⟨m, hm, he⟩ := getD_mem _ _ he
  obtain ⟨l, hl, hm⟩ := getD_mem _ _ hm
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 memT_small l hl) m hm) e he
  rw [Bool.and_eq_true] at this
  have sm : ∀ c, smB c = true → Sm c := fun c h => of_decide_eq_true (p := c < 500 ∨ (2048 ≤ c ∧ c < 2548)) h
  exact ⟨sm _ this.1, sm _ this.2⟩

theorem mm_sub (k a : Nat) : ∀ e ∈ mm k a, e ∈ mem k a := by
  intro e he
  unfold mm at he
  split at he
  · exact (List.mem_filter.1 he).1
  · exact he

theorem mm_small (k a : Nat) : ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2 := fun e he => mem_small k a e (mm_sub k a e he)

/-- the targets of the extra rows of Section 7: the ends 1 and 2 for the kinds and a in members_top.txt -/
def topM (k a1 : Nat) : List (Nat × Nat) := match topT.any fun x => Nat.beq x.1 k && Nat.beq x.2 a1 with
  | true => [(65, 66)] | false => []

theorem topM_small (k a : Nat) : ∀ e ∈ topM k a, Sm e.1 ∧ Sm e.2 := by
  intro e he
  unfold topM at he
  split at he
  · rw [List.mem_singleton] at he; subst he; exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · simp at he

/-- the rows for the kind number k, a = a1 - 1 and b mod 8 = t; the keys that they use are in `um` -/
def RowsOK (tg : Nat → Nat → List (Nat × Nat)) (k a1 t um : Nat) : Prop :=
  ∀ a1', Rel a1 a1' → ∀ b : Int, 8 ≤ b → (t : Int) = b % 8 → Parts mm (kd k) a1 a1' t um b →
    ∀ M ∈ tg k a1, HasObject (kd k) ((a1' : Int) - 1) b (en (kd k) M.1) (en (kd k) M.2)

/-- (kind number, a + 1, keys for t = 0, ..., 7) -/
abbrev KeyLine := Nat × Nat × List Nat

def expand8 (y : KeyLine) : List (Nat × Nat × Nat × Nat) := (y.2.2.zipIdx).map fun p => (y.1, y.2.1, p.2, p.1)

noncomputable def allGrp (tg : Nat → Nat → List (Nat × Nat)) (d : List (Nat × Nat × Nat × Nat × List Nat)) : Bool :=
  List.rec true (fun x _ ih => Bool.rec false ih (grpChk mm tg x)) d

theorem allGrp_sound {tg : Nat → Nat → List (Nat × Nat)} (hg : ∀ k a, ∀ e ∈ tg k a, Sm e.1 ∧ Sm e.2) :
    ∀ {d : List (Nat × Nat × Nat × Nat × List Nat)}, allGrp tg d = true →
    ∀ z ∈ d.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)), RowsOK tg z.1 z.2.1 z.2.2.1 z.2.2.2
  | [], _, z, hz => by simp at hz
  | x :: d, h, z, hz => by
    have h : grpChk mm tg x = true ∧ allGrp tg d = true := brec_eq.1 h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact fun a1' hr b hb ht hp => grpChk_sound mm_small hg h.1 hr hb ht hp
    · exact allGrp_sound hg h.2 z hz

/-- all residues of one line -/
def LineOK (tg : Nat → Nat → List (Nat × Nat)) (y : KeyLine) : Prop :=
  y.2.2.length = 8 ∧ ∀ t um, y.2.2[t]? = some um → RowsOK tg y.1 y.2.1 t um

theorem rows_block {tg : Nat → Nat → List (Nat × Nat)} (hg : ∀ k a, ∀ e ∈ tg k a, Sm e.1 ∧ Sm e.2)
    {d : List (Nat × Nat × Nat × Nat × List Nat)} {Y : List KeyLine} (h : allGrp tg d = true)
    (e : (d.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) == Y.flatMap expand8) = true)
    (l : (Y.all fun y => Nat.beq y.2.2.length 8) = true) : ∀ y ∈ Y, LineOK tg y := by
  intro y hy
  refine ⟨Nat.eq_of_beq_eq_true (List.all_eq_true.1 l y hy), fun t um ht => ?_⟩
  refine allGrp_sound hg h (y.1, y.2.1, t, um) ?_
  rw [eq_of_beq e, List.mem_flatMap]
  exact ⟨y, hy, List.mem_map.2 ⟨(um, t), List.mem_zipIdx_iff_getElem?.2 (by simpa using ht), rfl⟩⟩

end CubePlusC
