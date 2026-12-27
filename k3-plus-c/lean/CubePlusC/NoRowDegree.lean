import CubePlusC.DegreeData
/-! # No row for the pairs of `degreePairs` (no hypothesis) -/
namespace CubePlusC

theorem degreeRuns_ok : (degreeRuns.all fun r => noRun r.1 r.2.2.1 r.2.1 r.2.2.2) = true := by decide +kernel

theorem degreePairs_length : degreePairs.length = 17851 := by decide +kernel

theorem no_row_degree : ∀ x ∈ degreePairs, ¬ HasRow x.1 x.2 := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  have := List.all_eq_true.1 degreeRuns_ok r hr
  rw [List.mem_range'_1] at hn
  exact noRun_sound this n hn.1 hn.2

end CubePlusC
