import CubePlusC.Rows00
import CubePlusC.Rows01
import CubePlusC.Rows02
import CubePlusC.Rows03
import CubePlusC.Rows04
import CubePlusC.Rows05
import CubePlusC.Rows06
import CubePlusC.Rows07
import CubePlusC.Rows08
import CubePlusC.Rows09
import CubePlusC.Rows10
import CubePlusC.Rows11
import CubePlusC.Rows12
import CubePlusC.Rows13
import CubePlusC.Rows14
import CubePlusC.Rows15
import CubePlusC.Rows16
import CubePlusC.Rows17
import CubePlusC.Rows18
import CubePlusC.Rows19
import CubePlusC.Rows20
import CubePlusC.Rows21
import CubePlusC.Rows22
import CubePlusC.Rows23
import CubePlusC.Rows24
import CubePlusC.Rows25
import CubePlusC.Rows26
import CubePlusC.Rows27
import CubePlusC.Rows28
import CubePlusC.Rows29
import CubePlusC.Rows30
import CubePlusC.Rows31
import CubePlusC.Rows32
import CubePlusC.Rows33
import CubePlusC.Rows34
import CubePlusC.Rows35
import CubePlusC.Rows36
import CubePlusC.Rows37
import CubePlusC.Rows38
import CubePlusC.Rows39
import CubePlusC.Rows40
import CubePlusC.Rows41
import CubePlusC.Rows42
import CubePlusC.Rows43
import CubePlusC.Rows44
import CubePlusC.Rows45
import CubePlusC.Rows46
import CubePlusC.Rows47
/-! # Proposition 7: all gluing rows.  Written by `tools/mkrows.py`. -/
namespace CubePlusC

/-- the lines of the 48 data files, one list for each file -/
def rowKeys : List (List KeyLine) := [Rows00.keys, Rows01.keys, Rows02.keys, Rows03.keys, Rows04.keys, Rows05.keys, Rows06.keys, Rows07.keys, Rows08.keys, Rows09.keys, Rows10.keys, Rows11.keys, Rows12.keys, Rows13.keys, Rows14.keys, Rows15.keys, Rows16.keys, Rows17.keys, Rows18.keys, Rows19.keys, Rows20.keys, Rows21.keys, Rows22.keys, Rows23.keys, Rows24.keys, Rows25.keys, Rows26.keys, Rows27.keys, Rows28.keys, Rows29.keys, Rows30.keys, Rows31.keys, Rows32.keys, Rows33.keys, Rows34.keys, Rows35.keys, Rows36.keys, Rows37.keys, Rows38.keys, Rows39.keys, Rows40.keys, Rows41.keys, Rows42.keys, Rows43.keys, Rows44.keys, Rows45.keys, Rows46.keys, Rows47.keys]

theorem rows_all : ∀ l ∈ rowKeys, ∀ y ∈ l, LineOK mm y := by
  intro l hl
  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rows00.ok
  · exact Rows01.ok
  · exact Rows02.ok
  · exact Rows03.ok
  · exact Rows04.ok
  · exact Rows05.ok
  · exact Rows06.ok
  · exact Rows07.ok
  · exact Rows08.ok
  · exact Rows09.ok
  · exact Rows10.ok
  · exact Rows11.ok
  · exact Rows12.ok
  · exact Rows13.ok
  · exact Rows14.ok
  · exact Rows15.ok
  · exact Rows16.ok
  · exact Rows17.ok
  · exact Rows18.ok
  · exact Rows19.ok
  · exact Rows20.ok
  · exact Rows21.ok
  · exact Rows22.ok
  · exact Rows23.ok
  · exact Rows24.ok
  · exact Rows25.ok
  · exact Rows26.ok
  · exact Rows27.ok
  · exact Rows28.ok
  · exact Rows29.ok
  · exact Rows30.ok
  · exact Rows31.ok
  · exact Rows32.ok
  · exact Rows33.ok
  · exact Rows34.ok
  · exact Rows35.ok
  · exact Rows36.ok
  · exact Rows37.ok
  · exact Rows38.ok
  · exact Rows39.ok
  · exact Rows40.ok
  · exact Rows41.ok
  · exact Rows42.ok
  · exact Rows43.ok
  · exact Rows44.ok
  · exact Rows45.ok
  · exact Rows46.ok
  · exact Rows47.ok

end CubePlusC
