import CubeRow.NoRowData
/-! The certificates that 295, ..., 304 have no row, evaluated by the kernel. -/
namespace CubeRow

theorem cert295_ok : allCert 295 cert295 = true := by decide +kernel

end CubeRow
