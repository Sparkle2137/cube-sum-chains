import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 6. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos06 : kindOk 6 rowKeys = true := by decide +kernel

end CubePlusC
