import CubePlusC.StripAll
import CubePlusC.StripFree
import CubePlusC.Shift
import CubePlusC.Lower
/-! # Large c, n ≤ c + 46 (no hypothesis) -/
namespace CubePlusC

theorem strip_row_iff (c n : Nat) (hc : 680 ≤ c) (hn : 2 ≤ n) (h : n ≤ c + 46) : HasRow c n ↔ c ≤ n + 1 := by
  constructor
  · intro hr
    rcases Nat.lt_or_ge (n + 1) c with h' | h'
    · exact absurd hr (no_row_of_lt c n hn h')
    · exact h'
  · intro h'
    by_cases h0 : n + 1 = c ∨ n = c
    · exact row_zigzag (by omega) h0
    have h1 : c + 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = c + m := ⟨n - c, by omega⟩
    -- b - a = m + 1 for both parities
    rcases Nat.mod_two_eq_zero_or_one c with e | e
    · obtain ⟨a, rfl⟩ : ∃ a, c = 2 * a + 2 := ⟨c / 2 - 1, by omega⟩
      refine row_of_path (h := 0) (a := a) (b := (a : Int) + (m + 1 : Nat)) (by omega) (by omega) (by omega) ?_
      by_cases hm : m ≤ 4
      · exact strip_free (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨s, hs, hs'⟩ := startT_all (m + 1) (by omega) (by omega)
        have := strip_family (M := (1, 65, 66)) (by decide) hs (a := a) (by omega)
        refine path_add_zero (q := (4, false)) (by omega) (by omega) ?_
        have e2 : (a : Int) + (m + 1 : Nat) - mb (kd 1) = (a : Int) + (m + 1 : Nat) := by
          rw [show mb (kd 1) = 0 from rfl]; omega
        rw [e2] at this; exact this
    · obtain ⟨a, rfl⟩ : ∃ a, c = 2 * a + 3 := ⟨(c - 3) / 2, by omega⟩
      refine row_of_path (h := 1) (a := a) (b := (a : Int) + (m + 1 : Nat)) (by omega) (by omega) (by omega) ?_
      by_cases hm : m ≤ 4
      · exact strip_free (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨s, hs, hs'⟩ := startT_all (m + 1) (by omega) (by omega)
        have := strip_family (M := (2, 64, 67)) (by decide) hs (a := a) (by omega)
        have e2 : (a : Int) + (m + 1 : Nat) - mb (kd 2) = (a : Int) + (m + 1 : Nat) := by
          rw [show mb (kd 2) = 0 from rfl]; omega
        rw [e2] at this
        rw [hasObject_iff] at this
        obtain ⟨l, h1, h2, -⟩ := this
        exact ⟨l, h1, h2⟩

end CubePlusC
