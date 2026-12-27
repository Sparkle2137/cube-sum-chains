import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 14. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos14 : kindOk 14 rowKeys = true := by decide +kernel

end CubePlusC
