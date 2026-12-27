import CubePlusC.StripCheck
/-! # The kinds that occur, the ends as natural numbers, and the family of Appendix B -/
namespace CubePlusC

def kinds : List Kind := [
  ⟨0, false, 0, 0, false⟩, ⟨0, false, 0, 0, true⟩, ⟨1, false, 0, 0, false⟩,
  ⟨0, true, 0, 0, false⟩, ⟨0, true, 0, 1, false⟩, ⟨0, true, 1, 0, false⟩, ⟨0, true, 1, 1, false⟩,
  ⟨0, true, 0, 0, true⟩, ⟨0, true, 0, 1, true⟩, ⟨0, true, 1, 0, true⟩, ⟨0, true, 1, 1, true⟩,
  ⟨1, true, 0, 0, false⟩, ⟨1, true, 0, 1, false⟩, ⟨1, true, 1, 0, false⟩, ⟨1, true, 1, 1, false⟩]

/-- the kind with the number i -/
def kd (i : Nat) : Kind := kinds.getD i ⟨0, false, 0, 0, false⟩

/-- min(α, β) for two-sided kinds, 0 for one-sided kinds -/
def mb (K : Kind) : Nat := match K.twoSided with | false => 0 | true => min K.α K.β

/-- the end with the code c: (v - h)/2 + 64, plus 2048 on side R -/
def en (K : Kind) (c : Nat) : Elem := dec 64 K.h c

theorem dec_shift {z h c : Nat} (hz : 64 ≤ z) (h1 : c < 2048 → c + z - 64 < 2048) : dec z h (c + z - 64) = dec 64 h c := by
  by_cases hc : c < 2048
  · rw [dec_lo hc, dec_lo (h1 hc)]; exact Prod.ext (by simp only; omega) rfl
  · obtain ⟨X, rfl⟩ : ∃ X, c = 2048 + X := ⟨c - 2048, by omega⟩
    rw [dec_hi, show 2048 + X + z - 64 = 2048 + (X + z - 64) by omega, dec_hi]
    exact Prod.ext (by simp only; omega) rfl

end CubePlusC
