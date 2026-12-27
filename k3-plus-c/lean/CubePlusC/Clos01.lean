import CubePlusC.ClosDef
import CubePlusC.RowsAll
/-! Proposition 11 for the kind number 1. -/
set_option maxRecDepth 100000
namespace CubePlusC

theorem clos01 : kindOk 1 rowKeys = true := by decide +kernel

end CubePlusC
