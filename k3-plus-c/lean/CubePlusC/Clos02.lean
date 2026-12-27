import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 2. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos02 : kindOk 2 rowKeys = true := by decide +kernel

end CubePlusC
