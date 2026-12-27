import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 5. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos05 : kindOk 5 rowKeys = true := by decide +kernel

end CubePlusC
