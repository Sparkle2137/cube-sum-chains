import CubeRow.SmallCheck
import CubeRow.SmallData
/-! Explicit circles for sizes below 1000, part 2 of 4, evaluated by the kernel. -/
namespace CubeRow

theorem small_ok9 : allChk 617 small9 = true := by decide +kernel
theorem small_ok10 : allChk 633 small10 = true := by decide +kernel
theorem small_ok11 : allChk 649 small11 = true := by decide +kernel
theorem small_ok12 : allChk 665 small12 = true := by decide +kernel
theorem small_ok13 : allChk 681 small13 = true := by decide +kernel
theorem small_ok14 : allChk 697 small14 = true := by decide +kernel
theorem small_ok15 : allChk 713 small15 = true := by decide +kernel
theorem small_ok16 : allChk 729 small16 = true := by decide +kernel
theorem small_ok17 : allChk 745 small17 = true := by decide +kernel

end CubeRow
