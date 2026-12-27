import CubeRow.CircleAll
import CubeRow.SmallRows
import CubeRow.NoRow295
import CubeRow.NoRow306
import CubeRow.NoRow319
import CubeRow.NoRow334
/-!
# The complete answer for rows

`cube_row_iff`: for `n ≥ 2` the numbers `1, ..., n` can be arranged in a row with cube neighbour sums if and only if
`n = 305`, `n = 333` or `n ≥ 385`.
-/
namespace CubeRow

/-! ### The rows for n = 305, 333 and 385, ..., 472 -/

theorem row_small {n : Nat} (h : n = 305 ∨ n = 333 ∨ (385 ≤ n ∧ n ≤ 472)) : ∃ l, RowL n l := by
  rcases h with h | h | h
  · exact allRchk_sound row305_ok n (by omega) (by simp only [row305, List.length_cons, List.length_nil]; omega)
  · exact allRchk_sound row333_ok n (by omega) (by simp only [row333, List.length_cons, List.length_nil]; omega)
  · by_cases h' : n < 429
    · exact allRchk_sound rows385_ok n h.1 (by simp only [rows385, List.length_cons, List.length_nil]; omega)
    · exact allRchk_sound rows429_ok n (by omega) (by simp only [rows429, List.length_cons, List.length_nil]; omega)

/-! ### No row for 295, ..., 304, 306, ..., 332 and 334, ..., 343 -/

theorem no_row_cut {n : Nat} (h : (295 ≤ n ∧ n ≤ 304) ∨ (306 ≤ n ∧ n ≤ 332) ∨ (334 ≤ n ∧ n ≤ 343)) (l : List Nat) :
    ¬ RowL n l := by
  rcases h with h | h | h
  · exact allCert_sound cert295_ok n h.1 (by simp only [cert295, List.length_cons, List.length_nil]; omega) (by omega) l
  · by_cases h' : n < 319
    · exact allCert_sound cert306_ok n h.1 (by simp only [cert306, List.length_cons, List.length_nil]; omega) (by omega) l
    · exact allCert_sound cert319_ok n (by omega) (by simp only [cert319, List.length_cons, List.length_nil]; omega)
        (by omega) l
  · exact allCert_sound cert334_ok n h.1 (by simp only [cert334, List.length_cons, List.length_nil]; omega) (by omega) l

/-- **Main theorem for rows.** For `n ≥ 2`: the numbers `1, ..., n` can be arranged in a row so that every two neighbours
sum to a perfect cube if and only if `n = 305`, `n = 333` or `n ≥ 385`. -/
theorem cube_row_iff (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ↔ n = 305 ∨ n = 333 ∨ 385 ≤ n := by
  constructor
  · rintro ⟨l, hp, hl⟩
    have hr : RowL n l := ⟨hp, linked_of_get hl⟩
    have h1 : ¬ ((2 ≤ n ∧ n ≤ 294) ∨ (344 ≤ n ∧ n ≤ 384)) := fun h => no_row_degree h l hr
    have h2 : ¬ ((295 ≤ n ∧ n ≤ 304) ∨ (306 ≤ n ∧ n ≤ 332) ∨ (334 ≤ n ∧ n ≤ 343)) := fun h => no_row_cut h l hr
    omega
  · intro h
    by_cases h' : 473 ≤ n
    · exact cube_row_473 n h'
    · obtain ⟨l, hp, hl⟩ := row_small (n := n) (by omega)
      exact ⟨l, hp, fun i hi => linked_get hl i hi⟩

end CubeRow

#check @CubeRow.cube_row_iff
#print axioms CubeRow.cube_row_iff
