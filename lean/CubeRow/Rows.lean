import CubeRow.Row
/-!
# Proposition 6: all 360 rows pass the check (evaluated by the kernel)
-/
namespace CubeRow

def rowsOK : Bool :=
  (List.range 45).all fun i => (List.range 8).all fun t => rowOK i t (rows.getD (8 * i + t) [])

theorem rows_ok : rowsOK = true := by decide +kernel

theorem row_ok {i t : Nat} (hi : i < 45) (ht : t < 8) :
    rowOK i t (rows.getD (8 * i + t) []) = true := by
  have h := rows_ok
  simp only [rowsOK, List.all_eq_true, List.mem_range] at h
  exact h i hi t ht

end CubeRow
