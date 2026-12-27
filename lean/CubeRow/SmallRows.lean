import CubeRow.SmallRowCheck
import CubeRow.SmallRowData
/-! The rows for n = 305, 333 and 385, ..., 472, evaluated by the kernel. -/
namespace CubeRow

theorem row305_ok : allRchk 305 row305 = true := by decide +kernel
theorem row333_ok : allRchk 333 row333 = true := by decide +kernel
theorem rows385_ok : allRchk 385 rows385 = true := by decide +kernel
theorem rows429_ok : allRchk 429 rows429 = true := by decide +kernel

end CubeRow
