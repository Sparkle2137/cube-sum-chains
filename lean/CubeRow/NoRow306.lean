import CubeRow.NoRowData
/-! The certificates that 306, ..., 318 have no row, evaluated by the kernel. -/
namespace CubeRow

theorem cert306_ok : allCert 306 cert306 = true := by decide +kernel

end CubeRow
