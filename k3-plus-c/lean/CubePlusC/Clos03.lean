import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 3. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos03 : kindOk 3 rowKeys = true := by decide +kernel

end CubePlusC
