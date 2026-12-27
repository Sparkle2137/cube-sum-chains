import CubeRow.SmallCheck
import CubeRow.SmallData
/-! Explicit circles for sizes below 1000, part 3 of 4, evaluated by the kernel. -/
namespace CubeRow

theorem small_ok18 : allChk 761 small18 = true := by decide +kernel
theorem small_ok19 : allChk 777 small19 = true := by decide +kernel
theorem small_ok20 : allChk 793 small20 = true := by decide +kernel
theorem small_ok21 : allChk 809 small21 = true := by decide +kernel
theorem small_ok22 : allChk 825 small22 = true := by decide +kernel
theorem small_ok23 : allChk 841 small23 = true := by decide +kernel
theorem small_ok24 : allChk 857 small24 = true := by decide +kernel
theorem small_ok25 : allChk 873 small25 = true := by decide +kernel

end CubeRow
