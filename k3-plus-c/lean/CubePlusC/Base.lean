import CubePlusC.BaseTab
/-!
# The hypothesis `BaseHolds`

`baseData` holds the members, the lines of the reports, and the extra pairs of Section 7.  Nothing about it is proved or assumed here.
-/
namespace CubePlusC

def toMember (k : Nat) (e : Nat × Nat) : Member := ⟨kd k, en (kd k) e.1, en (kd k) e.2⟩

/-- the line with the kind number k, a = a1 - 1 and the range w = lo + 65536 hi -/
def toLine (k a1 w : Nat) : BaseLine := ⟨kd k, (a1 : Int) - 1, (w % 65536 : Nat), (w / 65536 : Nat)⟩

def baseData : BaseData where
  members a := (List.range 15).flatMap fun k => (mem k (a + 1).toNat).map (toMember k)
  lines := baseT.zipIdx.flatMap fun x => x.1.zipIdx.flatMap fun y => y.1.map (toLine x.2 y.2)
  membersTop a := (topT.filter fun x => Nat.beq x.2 (a + 1).toNat).map fun x => toMember x.1 (65, 66)
  linesTop := baseTopT.flatMap fun x => x.2.2.map (toLine x.1 x.2.1)

/-- The base computation: every line of `baseData` has all its paths. -/
def BaseHolds : Prop := BaseHoldsFor baseData

theorem base_line (H : BaseHolds) {k a1 w b : Nat} (hk : k < 15) (hw : w ∈ (baseT.getD k []).getD a1 []) (h1 : w % 65536 ≤ b)
    (h2 : b ≤ w / 65536) : ∀ e ∈ mem k a1, HasObject (kd k) ((a1 : Int) - 1) b (en (kd k) e.1) (en (kd k) e.2) := by
  intro e he
  refine H.1 (toLine k a1 w) ?_ b (by show ((_ : Nat) : Int) ≤ _; omega) (by show _ ≤ ((_ : Nat) : Int); omega) (toMember k e) ?_ rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hw
    cases h : baseT[k]? with
    | none => rw [h] at hw; simp at hw
    | some T =>
      rw [h] at hw; simp only [Option.getD_some] at hw
      cases h' : T[a1]? with
      | none => rw [h'] at hw; simp at hw
      | some l =>
        rw [h'] at hw
        exact List.mem_flatMap.2 ⟨(T, k), List.mem_zipIdx_iff_getElem?.2 h, List.mem_flatMap.2 ⟨(l, a1), List.mem_zipIdx_iff_getElem?.2 h',
          List.mem_map.2 ⟨w, hw, rfl⟩⟩⟩
  · show toMember k e ∈ (List.range 15).flatMap fun k' => (mem k' (((a1 : Int) - 1) + 1).toNat).map (toMember k')
    have : (((a1 : Int) - 1) + 1).toNat = a1 := by omega
    refine List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map.2 ⟨e, ?_, rfl⟩⟩
    show e ∈ mem k (((a1 : Int) - 1) + 1).toNat
    rw [this]; exact he

theorem base_top (H : BaseHolds) {x : Nat × Nat × List Nat} (hx : x ∈ baseTopT) {w b : Nat} (hw : w ∈ x.2.2) (h1 : w % 65536 ≤ b)
    (h2 : b ≤ w / 65536) (ht : (x.1, x.2.1) ∈ topT) :
    HasObject (kd x.1) ((x.2.1 : Int) - 1) b (en (kd x.1) 65) (en (kd x.1) 66) := by
  refine H.2 (toLine x.1 x.2.1 w) (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨w, hw, rfl⟩⟩) b (by show ((_ : Nat) : Int) ≤ _; omega)
    (by show _ ≤ ((_ : Nat) : Int); omega) (toMember x.1 (65, 66)) ?_ rfl
  have : (((x.2.1 : Int) - 1) + 1).toNat = x.2.1 := by omega
  refine List.mem_map.2 ⟨(x.1, x.2.1), List.mem_filter.2 ⟨ht, ?_⟩, rfl⟩
  show Nat.beq x.2.1 (((x.2.1 : Int) - 1) + 1).toNat = true
  rw [this]; exact Nat.beq_refl _

end CubePlusC
