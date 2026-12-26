import CubeRow.Base00
import CubeRow.Base01
import CubeRow.Base02
import CubeRow.Base03
import CubeRow.Base04
import CubeRow.Base05
import CubeRow.Base06
import CubeRow.Base07
import CubeRow.Base08
import CubeRow.Base09
import CubeRow.Base10
import CubeRow.Base11
import CubeRow.Base12
import CubeRow.Base13
import CubeRow.Base14
import CubeRow.Base15
import CubeRow.Base16
import CubeRow.Base17
import CubeRow.Base18
import CubeRow.Base19
import CubeRow.Base20
import CubeRow.Base21
import CubeRow.Base22
import CubeRow.Base23
import CubeRow.Base24
import CubeRow.Base25
import CubeRow.Base26
import CubeRow.Base27
import CubeRow.Base28
import CubeRow.Base29
import CubeRow.Base30
import CubeRow.Base31
import CubeRow.Base32
import CubeRow.Base33
import CubeRow.Base34
import CubeRow.Base35
import CubeRow.Base36
import CubeRow.Base37
import CubeRow.Base38
import CubeRow.Base39
import CubeRow.Base40
import CubeRow.Base41
import CubeRow.Base42
import CubeRow.Base43
import CubeRow.Base44
/-!
# The unconditional theorem
-/
namespace CubeRow

/-- Proposition 7: the base range, for all 45 members -/
theorem base_all : Base := by
  intro n h1 h2 i hi
  match i, hi with
  | 0, _ => exact base_0 n h1 h2
  | 1, _ => exact base_1 n h1 h2
  | 2, _ => exact base_2 n h1 h2
  | 3, _ => exact base_3 n h1 h2
  | 4, _ => exact base_4 n h1 h2
  | 5, _ => exact base_5 n h1 h2
  | 6, _ => exact base_6 n h1 h2
  | 7, _ => exact base_7 n h1 h2
  | 8, _ => exact base_8 n h1 h2
  | 9, _ => exact base_9 n h1 h2
  | 10, _ => exact base_10 n h1 h2
  | 11, _ => exact base_11 n h1 h2
  | 12, _ => exact base_12 n h1 h2
  | 13, _ => exact base_13 n h1 h2
  | 14, _ => exact base_14 n h1 h2
  | 15, _ => exact base_15 n h1 h2
  | 16, _ => exact base_16 n h1 h2
  | 17, _ => exact base_17 n h1 h2
  | 18, _ => exact base_18 n h1 h2
  | 19, _ => exact base_19 n h1 h2
  | 20, _ => exact base_20 n h1 h2
  | 21, _ => exact base_21 n h1 h2
  | 22, _ => exact base_22 n h1 h2
  | 23, _ => exact base_23 n h1 h2
  | 24, _ => exact base_24 n h1 h2
  | 25, _ => exact base_25 n h1 h2
  | 26, _ => exact base_26 n h1 h2
  | 27, _ => exact base_27 n h1 h2
  | 28, _ => exact base_28 n h1 h2
  | 29, _ => exact base_29 n h1 h2
  | 30, _ => exact base_30 n h1 h2
  | 31, _ => exact base_31 n h1 h2
  | 32, _ => exact base_32 n h1 h2
  | 33, _ => exact base_33 n h1 h2
  | 34, _ => exact base_34 n h1 h2
  | 35, _ => exact base_35 n h1 h2
  | 36, _ => exact base_36 n h1 h2
  | 37, _ => exact base_37 n h1 h2
  | 38, _ => exact base_38 n h1 h2
  | 39, _ => exact base_39 n h1 h2
  | 40, _ => exact base_40 n h1 h2
  | 41, _ => exact base_41 n h1 h2
  | 42, _ => exact base_42 n h1 h2
  | 43, _ => exact base_43 n h1 h2
  | 44, _ => exact base_44 n h1 h2
  | i + 45, hi => exact absurd hi (by omega)

/-- **Theorem 1.** For every `n ≥ 1000` the numbers `1, ..., n` can be written in a row (`l` is a
permutation of `[1, ..., n]`) so that every two neighbours sum to a perfect cube.
The row can be chosen to start with `10` and end with `80`. -/
theorem cube_row (n : Nat) (hn : 1000 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      (∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ∧
      l.head? = some 10 ∧ l.getLast? = some 80 :=
  cube_row_of_base base_all n hn

/-- The original question of Berlekamp and Guy: every sufficiently large `n`. -/
theorem cube_row_eventually :
    ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3 :=
  ⟨1000, fun n hn => (cube_row n hn).elim fun l h => ⟨l, h.1, h.2.1⟩⟩

end CubeRow

#check @CubeRow.cube_row
#check @CubeRow.cube_row_eventually
#print axioms CubeRow.cube_row
#print axioms CubeRow.cube_row_eventually
