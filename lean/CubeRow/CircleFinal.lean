import CubeRow.Final
import CubeRow.CircleRow
import CubeRow.Seg00
import CubeRow.Seg01
import CubeRow.Seg02
import CubeRow.Seg03
import CubeRow.Seg04
import CubeRow.Seg05
import CubeRow.Seg06
import CubeRow.Seg07
import CubeRow.Seg08
import CubeRow.Seg09
import CubeRow.Seg10
import CubeRow.Seg11
import CubeRow.Seg12
import CubeRow.Seg13
import CubeRow.Seg14
import CubeRow.Seg15
/-!
# The circle theorem, without hypotheses
-/
namespace CubeRow

/-- the explicit circles for `n = 1000 .. 64030` -/
theorem circ_small (n : Nat) (h1 : 1000 ≤ n) (h2 : n ≤ 64030) : Circ n :=
  (((((((((((((((((covC_start good_0).join seg_0).join seg_1).join seg_2).join seg_3).join seg_4).join
    seg_5).join seg_6).join seg_7).join seg_8).join seg_9).join seg_10).join seg_11).join seg_12).join
    seg_13).join seg_14).join seg_15).1 n h1 h2

theorem circ_all (n : Nat) (hn : 1000 ≤ n) : Circ n := by
  by_cases h : n ≤ 64030
  · exact circ_small n hn h
  · exact circ_large (P_all base_all) n (by omega)

/-- **Theorem 1.** For every `n ≥ 1000` the numbers `1, ..., n` can be arranged in a circle (`l` is a permutation of
`[1, ..., n]`, read cyclically) so that every two neighbours sum to a perfect cube. -/
theorem cube_circle (n : Nat) (hn : 1000 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = k ^ 3 := by
  obtain ⟨l, hp, hl, a, b, ha, hb, hab⟩ := circ_all n hn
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

/-- The question as usually asked: every sufficiently large `n`. -/
theorem cube_circle_eventually :
    ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = k ^ 3 :=
  ⟨1000, cube_circle⟩

end CubeRow

#check @CubeRow.cube_circle
#check @CubeRow.cube_circle_eventually
#print axioms CubeRow.cube_circle
#print axioms CubeRow.cube_circle_eventually
