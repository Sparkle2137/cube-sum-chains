import CubeRow.Small0
import CubeRow.Small1
import CubeRow.Small2
import CubeRow.Small3
/-!
# Sizes below 1000

* `circ_473_999`: explicit circles for n = 473, ..., 999 (data of F. Nouvier), evaluated by the kernel;
* `no_circle`: for 1 ≤ n ≤ 472 there is no circle, because some number has at most one possible neighbour.
-/
namespace CubeRow

theorem circ_473_999 (n : Nat) (h1 : 473 ≤ n) (h2 : n ≤ 999) : Circ n := by
  have : (473 ≤ n ∧ n < 489) ∨ (489 ≤ n ∧ n < 505) ∨ (505 ≤ n ∧ n < 521) ∨ (521 ≤ n ∧ n < 537) ∨ (537 ≤ n ∧ n < 553) ∨ (553 ≤ n ∧ n < 569) ∨ (569 ≤ n ∧ n < 585) ∨ (585 ≤ n ∧ n < 601) ∨ (601 ≤ n ∧ n < 617) ∨ (617 ≤ n ∧ n < 633) ∨ (633 ≤ n ∧ n < 649) ∨ (649 ≤ n ∧ n < 665) ∨ (665 ≤ n ∧ n < 681) ∨ (681 ≤ n ∧ n < 697) ∨ (697 ≤ n ∧ n < 713) ∨ (713 ≤ n ∧ n < 729) ∨ (729 ≤ n ∧ n < 745) ∨ (745 ≤ n ∧ n < 761) ∨ (761 ≤ n ∧ n < 777) ∨ (777 ≤ n ∧ n < 793) ∨ (793 ≤ n ∧ n < 809) ∨ (809 ≤ n ∧ n < 825) ∨ (825 ≤ n ∧ n < 841) ∨ (841 ≤ n ∧ n < 857) ∨ (857 ≤ n ∧ n < 873) ∨ (873 ≤ n ∧ n < 889) ∨ (889 ≤ n ∧ n < 905) ∨ (905 ≤ n ∧ n < 921) ∨ (921 ≤ n ∧ n < 937) ∨ (937 ≤ n ∧ n < 953) ∨ (953 ≤ n ∧ n < 969) ∨ (969 ≤ n ∧ n < 985) ∨ (985 ≤ n ∧ n < 1000) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact allChk_sound small_ok0 n (by omega) (by simp only [small0, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok1 n (by omega) (by simp only [small1, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok2 n (by omega) (by simp only [small2, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok3 n (by omega) (by simp only [small3, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok4 n (by omega) (by simp only [small4, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok5 n (by omega) (by simp only [small5, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok6 n (by omega) (by simp only [small6, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok7 n (by omega) (by simp only [small7, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok8 n (by omega) (by simp only [small8, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok9 n (by omega) (by simp only [small9, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok10 n (by omega) (by simp only [small10, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok11 n (by omega) (by simp only [small11, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok12 n (by omega) (by simp only [small12, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok13 n (by omega) (by simp only [small13, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok14 n (by omega) (by simp only [small14, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok15 n (by omega) (by simp only [small15, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok16 n (by omega) (by simp only [small16, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok17 n (by omega) (by simp only [small17, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok18 n (by omega) (by simp only [small18, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok19 n (by omega) (by simp only [small19, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok20 n (by omega) (by simp only [small20, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok21 n (by omega) (by simp only [small21, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok22 n (by omega) (by simp only [small22, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok23 n (by omega) (by simp only [small23, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok24 n (by omega) (by simp only [small24, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok25 n (by omega) (by simp only [small25, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok26 n (by omega) (by simp only [small26, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok27 n (by omega) (by simp only [small27, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok28 n (by omega) (by simp only [small28, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok29 n (by omega) (by simp only [small29, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok30 n (by omega) (by simp only [small30, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok31 n (by omega) (by simp only [small31, List.length_cons, List.length_nil]; omega)
  · exact allChk_sound small_ok32 n (by omega) (by simp only [small32, List.length_cons, List.length_nil]; omega)

/-! ### No circle for 1 ≤ n ≤ 472 -/

/-- possible cube roots of `x + y` for a neighbour `y ≠ x`, `1 ≤ y ≤ n` -/
def roots (n x : Nat) : List Nat :=
  (List.range 11).filter fun k => decide (x < k ^ 3) && decide (k ^ 3 ≤ n + x) && decide (k ^ 3 ≠ 2 * x)

/-- a number with at most one possible neighbour in size `n` -/
def wit (n : Nat) : Nat :=
  if n ≤ 25 then 1 else
  if n ≤ 59 then 4 else
  if n ≤ 183 then 32 else
  if n ≤ 234 then 108 else
  if n ≤ 295 then 216 else 256

def lonely (n : Nat) : Bool := decide (1 ≤ wit n ∧ wit n ≤ n ∧ (roots n (wit n)).length ≤ 1)

theorem lonely_all : ((List.range' 3 470).all lonely) = true := by decide +kernel

theorem mem_roots {n x y k : Nat} (hx : x ≤ n) (hn : n ≤ 472) (hy : 1 ≤ y) (hy' : y ≤ n) (hxy : y ≠ x)
    (h : x + y = k ^ 3) : k ∈ roots n x := by
  have hk : k < 11 := by
    apply Nat.lt_of_not_le; intro hk
    have := Nat.pow_le_pow_left hk 3
    omega
  simp only [roots, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hk, ⟨by omega, by omega⟩, by omega⟩

theorem eq_of_mem_short {l : List Nat} (h : l.length ≤ 1) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => simp at ha
  | [c], _ => simp at ha hb; rw [ha, hb]
  | _ :: _ :: _, h => simp at h

/-- The numbers 1, ..., n on a circle with cube neighbour sums (the statement of Theorem 1). -/
def IsCubeCircle (n : Nat) (l : List Nat) : Prop :=
  l.Perm (List.range' 1 n) ∧
    ∀ (i : Nat) (h : i < l.length), ∃ k, l[i] + l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = k ^ 3

theorem not_cube {k : Nat} : k ^ 3 ≠ 2 ∧ k ^ 3 ≠ 3 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
  · subst h; decide
  · subst h; decide
  · have := Nat.pow_le_pow_left h 3; omega

theorem no_circle {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 472) (l : List Nat) : ¬ IsCubeCircle n l := by
  rintro ⟨hp, hs⟩
  have len : l.length = n := by rw [hp.length_eq, List.length_range']
  have nd : l.Nodup := hp.nodup_iff.2 List.nodup_range'
  have mem : ∀ {i : Nat} (h : i < l.length), 1 ≤ l[i] ∧ l[i] ≤ n := by
    intro i h
    have := (hp.mem_iff (a := l[i])).1 (List.getElem_mem h)
    rw [List.mem_range'_1] at this; omega
  have inj : ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
    intro i j hi hj e
    have pw := List.pairwise_iff_getElem.1 nd
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (pw i j hi hj h)
    · exact h
    · exact absurd e.symm (pw j i hj hi h)
  by_cases h3 : n ≤ 2
  · -- sizes 1 and 2
    obtain ⟨k, hk⟩ := hs 0 (by omega)
    have m0 := mem (i := 0) (by omega)
    have m1 := mem (i := (0 + 1) % l.length) (Nat.mod_lt _ (by omega))
    have nc := @not_cube k
    rcases (by omega : n = 1 ∨ n = 2) with e | e
    · omega
    · have e1 : (0 + 1) % l.length = 1 := by rw [len, e]
      have i0 : 0 < l.length := by omega
      have i1 : (0 + 1) % l.length < l.length := Nat.mod_lt _ i0
      have hne := mt (inj i0 i1) (by omega)
      omega
  · have hl := List.all_eq_true.1 lonely_all n (by rw [List.mem_range'_1]; omega)
    obtain ⟨w1, w2, hr⟩ := of_decide_eq_true hl
    obtain ⟨i, hi, e0⟩ := List.getElem_of_mem ((hp.mem_iff).2 (List.mem_range'_1.2 (show 1 ≤ wit n ∧ wit n < 1 + n by omega)))
    rw [← e0] at hr
    -- the two neighbours of position i
    have hj : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    have hq : (i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    have back : ((i + l.length - 1) % l.length + 1) % l.length = i := by
      by_cases h0 : i = 0
      · subst h0
        rw [Nat.mod_eq_of_lt (by omega : 0 + l.length - 1 < l.length), show 0 + l.length - 1 + 1 = l.length by omega, Nat.mod_self]
      · rw [show i + l.length - 1 = (i - 1) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < l.length),
          show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
    have ne1 : (i + 1) % l.length ≠ i := by
      by_cases h0 : i + 1 = l.length
      · rw [h0, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have ne2 : (i + l.length - 1) % l.length ≠ i := by
      intro e; rw [e] at back; exact ne1 back
    have ne3 : (i + 1) % l.length ≠ (i + l.length - 1) % l.length := by
      by_cases h0 : i = 0
      · subst h0
        rw [Nat.mod_eq_of_lt (by omega : 0 + l.length - 1 < l.length), Nat.mod_eq_of_lt (by omega : 0 + 1 < l.length)]; omega
      · rw [show i + l.length - 1 = (i - 1) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < l.length)]
        by_cases h0 : i + 1 = l.length
        · rw [h0, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨k, hk⟩ := hs i hi
    obtain ⟨k', hk'⟩ := hs _ hq
    simp only [back] at hk'
    have r1 := mem_roots (mem hi).2 h2 (mem hj).1 (mem hj).2 (fun e => ne1 (inj hj hi e)) hk
    have r2 := mem_roots (mem hi).2 h2 (mem hq).1 (mem hq).2 (fun e => ne2 (inj hq hi e)) (by rw [Nat.add_comm]; exact hk')
    have := eq_of_mem_short hr r1 r2
    subst this
    exact ne3 (inj hj hq (by omega))

end CubeRow
