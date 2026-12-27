import CubePlusC.Search00
import CubePlusC.Search01
import CubePlusC.Search02
import CubePlusC.Search03
import CubePlusC.Search04
import CubePlusC.Search05
import CubePlusC.Search06
import CubePlusC.Search07
/-! # No row for the pairs of `searchPairs` (no hypothesis).  Written by `tools/mksearch.py`. -/
namespace CubePlusC

/-- the certificates, in blocks -/
def searchData : List (List (Nat × Nat × Cert)) := Search00.data ++ Search01.data ++ Search02.data ++ Search03.data ++ Search04.data ++ Search05.data ++ Search06.data ++ Search07.data

/-- the pairs (c, n) of Appendix A without a row that `degreePairs` does not contain -/
def searchPairs : List (Nat × Nat) := searchData.flatMap fun d => d.map fun x => (x.1, x.2.1)

theorem searchPairs_length : searchPairs.length = 1657 := by decide +kernel

theorem no_row_search : ∀ x ∈ searchPairs, ¬ HasRow x.1 x.2 := by
  intro x hx
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  refine allNo_sound (L := d) ?_ y hy
  simp only [searchData, List.mem_append, or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · exact Search00.ok d h
  · exact Search01.ok d h
  · exact Search02.ok d h
  · exact Search03.ok d h
  · exact Search04.ok d h
  · exact Search05.ok d h
  · exact Search06.ok d h
  · exact Search07.ok d h

end CubePlusC
