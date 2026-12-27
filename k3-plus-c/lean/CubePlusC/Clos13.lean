import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 13. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos13 : kindOk 13 rowKeys = true := by decide +kernel

end CubePlusC
