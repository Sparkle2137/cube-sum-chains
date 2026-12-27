import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 9. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos09 : kindOk 9 rowKeys = true := by decide +kernel

end CubePlusC
