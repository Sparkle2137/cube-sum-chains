import CubePlusC.Free00
import CubePlusC.Free01
import CubePlusC.Free02
import CubePlusC.Free03
import CubePlusC.Free04
import CubePlusC.Free05
import CubePlusC.Free06
import CubePlusC.Free07
import CubePlusC.Free08
import CubePlusC.Free09
import CubePlusC.Free10
import CubePlusC.Free11
import CubePlusC.Free12
import CubePlusC.Free13
import CubePlusC.Free14
import CubePlusC.Free15
/-! # The rows for single pairs (no hypothesis).  Written by `tools/mkfree.py`. -/
namespace CubePlusC

/-- runs (c, first n, number of n), one list for each block of the data files -/
def freeRuns : List (List (Nat × Nat × Nat)) := Free00.runs ++ (Free01.runs ++ (Free02.runs ++ (Free03.runs ++ (Free04.runs ++ (Free05.runs ++ (Free06.runs ++ (Free07.runs ++ (Free08.runs ++ (Free09.runs ++ (Free10.runs ++ (Free11.runs ++ (Free12.runs ++ (Free13.runs ++ (Free14.runs ++ (Free15.runs)))))))))))))))

/-- the pairs (c, n) -/
def freeRows : List (Nat × Nat) := freeRuns.flatMap expand

theorem freeRows_length : freeRows.length = 35552 := by decide +kernel

theorem free_rows_ok : ∀ x ∈ freeRows, HasRow x.1 x.2 := by
  intro x hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
  simp only [freeRuns, List.mem_append] at hl
  rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
  · exact Free00.ok l hl x hx
  · exact Free01.ok l hl x hx
  · exact Free02.ok l hl x hx
  · exact Free03.ok l hl x hx
  · exact Free04.ok l hl x hx
  · exact Free05.ok l hl x hx
  · exact Free06.ok l hl x hx
  · exact Free07.ok l hl x hx
  · exact Free08.ok l hl x hx
  · exact Free09.ok l hl x hx
  · exact Free10.ok l hl x hx
  · exact Free11.ok l hl x hx
  · exact Free12.ok l hl x hx
  · exact Free13.ok l hl x hx
  · exact Free14.ok l hl x hx
  · exact Free15.ok l hl x hx

end CubePlusC
