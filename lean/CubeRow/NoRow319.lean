import CubeRow.NoRowData
/-! The certificates that 319, ..., 332 have no row, evaluated by the kernel. -/
namespace CubeRow

theorem cert319_ok : allCert 319 cert319 = true := by decide +kernel

end CubeRow
