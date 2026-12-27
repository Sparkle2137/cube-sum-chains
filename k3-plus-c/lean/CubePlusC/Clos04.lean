import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 4. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos04 : kindOk 4 rowKeys = true := by decide +kernel

end CubePlusC
