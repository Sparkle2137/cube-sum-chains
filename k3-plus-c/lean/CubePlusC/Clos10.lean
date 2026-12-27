import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 10. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos10 : kindOk 10 rowKeys = true := by decide +kernel

end CubePlusC
