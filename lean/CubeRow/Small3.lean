import CubeRow.SmallCheck
import CubeRow.SmallData
/-! Explicit circles for sizes below 1000, part 4 of 4, evaluated by the kernel. -/
namespace CubeRow

theorem small_ok26 : allChk 889 small26 = true := by decide +kernel
theorem small_ok27 : allChk 905 small27 = true := by decide +kernel
theorem small_ok28 : allChk 921 small28 = true := by decide +kernel
theorem small_ok29 : allChk 937 small29 = true := by decide +kernel
theorem small_ok30 : allChk 953 small30 = true := by decide +kernel
theorem small_ok31 : allChk 969 small31 = true := by decide +kernel
theorem small_ok32 : allChk 985 small32 = true := by decide +kernel

end CubeRow
