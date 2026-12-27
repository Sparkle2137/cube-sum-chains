import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 11. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos11 : kindOk 11 rowKeys = true := by decide +kernel

end CubePlusC
