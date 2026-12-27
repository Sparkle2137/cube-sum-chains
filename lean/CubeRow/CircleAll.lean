import CubeRow.CircleFinal
import CubeRow.CircleSmall
/-!
# The complete answer for circles

`cube_circle_iff`: for `n ≥ 1` the numbers `1, ..., n` can be arranged in a circle with cube neighbour sums
if and only if `n ≥ 473`.
-/
namespace CubeRow

theorem isCubeCircle_of_circ {n : Nat} (hn : 0 < n) (h : Circ n) : ∃ l : List Nat, IsCubeCircle n l := by
  obtain ⟨l, hp, hl, a, b, ha, hb, hab⟩ := h
  have len : l.length = n := by rw [hp.length_eq, List.length_range']
  refine ⟨l, hp, ?_⟩
  intro i h
  by_cases hi : i + 1 < l.length
  · have e : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e]
    exact linked_get hl i hi
  · have hi : i + 1 = l.length := by omega
    have e : (i + 1) % l.length = 0 := by rw [hi, Nat.mod_self]
    simp only [e]
    have h0 : 0 < l.length := by omega
    have e1 : l[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at ha
      exact Option.some.inj ha
    have e2 : l[i] = b := by
      rw [List.getLast?_eq_getElem?, show l.length - 1 = i by omega, List.getElem?_eq_getElem h] at hb
      exact Option.some.inj hb
    rw [e1, e2]; exact hab

/-- **Main theorem.** For `n ≥ 1`: the numbers `1, ..., n` can be arranged in a circle so that every two neighbours
sum to a perfect cube if and only if `n ≥ 473`. -/
theorem cube_circle_iff (n : Nat) (hn : 1 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = k ^ 3) ↔ 473 ≤ n := by
  constructor
  · rintro ⟨l, hl⟩
    apply Nat.le_of_not_lt; intro h
    exact no_circle hn (by omega) l hl
  · intro h
    by_cases h2 : n ≤ 999
    · exact isCubeCircle_of_circ hn (circ_473_999 n h h2)
    · exact cube_circle n (by omega)

/-- Rows (not closed) for every `n ≥ 473`: read the circle as a row. -/
theorem cube_row_473 (n : Nat) (hn : 473 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3 := by
  obtain ⟨l, hp, hl⟩ := (cube_circle_iff n (by omega)).2 hn
  refine ⟨l, hp, fun i h => ?_⟩
  obtain ⟨k, hk⟩ := hl i (by omega)
  have e : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt h
  simp only [e] at hk
  exact ⟨k, hk⟩

end CubeRow

#check @CubeRow.cube_circle_iff
#check @CubeRow.cube_row_473
#print axioms CubeRow.cube_circle_iff
#print axioms CubeRow.cube_row_473
