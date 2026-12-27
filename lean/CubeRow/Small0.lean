import CubeRow.SmallCheck
import CubeRow.SmallData
/-! Explicit circles for sizes below 1000, part 1 of 4, evaluated by the kernel. -/
namespace CubeRow

theorem small_ok0 : allChk 473 small0 = true := by decide +kernel
theorem small_ok1 : allChk 489 small1 = true := by decide +kernel
theorem small_ok2 : allChk 505 small2 = true := by decide +kernel
theorem small_ok3 : allChk 521 small3 = true := by decide +kernel
theorem small_ok4 : allChk 537 small4 = true := by decide +kernel
theorem small_ok5 : allChk 553 small5 = true := by decide +kernel
theorem small_ok6 : allChk 569 small6 = true := by decide +kernel
theorem small_ok7 : allChk 585 small7 = true := by decide +kernel
theorem small_ok8 : allChk 601 small8 = true := by decide +kernel

end CubeRow
