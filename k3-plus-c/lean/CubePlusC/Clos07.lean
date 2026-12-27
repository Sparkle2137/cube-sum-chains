import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 7. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos07 : kindOk 7 rowKeys = true := by decide +kernel

end CubePlusC
