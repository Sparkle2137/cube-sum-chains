import CubeRow.NoRowData
/-! The certificates that 334, ..., 343 have no row, evaluated by the kernel. -/
namespace CubeRow

theorem cert334_ok : allCert 334 cert334 = true := by decide +kernel

end CubeRow
