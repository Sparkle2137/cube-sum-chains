import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 12. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos12 : kindOk 12 rowKeys = true := by decide +kernel

end CubePlusC
