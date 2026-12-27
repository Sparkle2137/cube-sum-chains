import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 8. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos08 : kindOk 8 rowKeys = true := by decide +kernel

end CubePlusC
