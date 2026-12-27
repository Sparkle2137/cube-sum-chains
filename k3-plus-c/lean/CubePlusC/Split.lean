import CubePlusC.Lift
/-! # The classes form a partition; lifted objects; the sets without zeros -/
namespace CubePlusC

/-- the class of an element -/
def clsOf (K : Kind) (e : Elem) : Nat :=
  let r := e.1 % 16
  let s : Nat := if e.2 then 1 else 0
  let s' : Nat := if K.twoSided && !e.2 then 1 else 0
  if K.h = 0 then (if r = 0 then 0 else if r = 8 then 1 else if r = 2 then 2 + s else if r = 4 then 4 + s else if r = 6 then 6 + s
    else if r = 14 then 2 + s' else if r = 12 then 4 + s' else 6 + s')
  else (if r = 1 then s else if r = 3 then 2 + s else if r = 5 then 4 + s else if r = 7 then 6 + s
    else if r = 15 then s' else if r = 13 then 2 + s' else if r = 11 then 4 + s' else 6 + s')

/-- the element of the smaller set -/
def chOf (K : Kind) (e : Elem) : Elem :=
  if K.h = 0 ∧ (e.1 % 16 = 0 ∨ e.1 % 16 = 8) then (e.1 / 8, e.2)
  else if e.1 % 16 < 8 then ((e.1 - e.1 % 16) / 8, false) else ((e.1 + (16 - e.1 % 16)) / 8, true)

section
variable {K : Kind}

theorem clsOf_lift (hK : K.Std) {i : Nat} (hi : valid K i = true) {e : Elem} (he : Fits K i e) :
    clsOf K (lift K i e) = i ∧ chOf K (lift K i e) = e := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, -, -, -, -⟩ := hK
  simp only at k1
  obtain ⟨v, s⟩ := e
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hi, hv⟩ := hi
  obtain ⟨g1, g2⟩ := he
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;> cases s <;>
    simp [qO, sO, hO, tO] at hv g1 g2 <;>
    simp [lift, clsOf, chOf, qO, sO] <;>
    simp (disch := omega) only [if_pos, if_neg, true_and, and_true, Prod.mk.injEq] <;>
    first | omega | exact ⟨fun _ => trivial, by omega⟩

theorem lift_cls (hK : K.Std) {e : Elem} (h1 : e.1 % 2 = K.h) (h2 : e.2 = true → K.twoSided = true) :
    valid K (clsOf K e) = true ∧ Fits K (clsOf K e) (chOf K e) ∧ lift K (clsOf K e) (chOf K e) = e := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, -, -, -, -⟩ := hK
  simp only at k1 h1 h2
  obtain ⟨v, s⟩ := e
  simp only at h1 h2
  rcases k1 with rfl | rfl
  · have hr : v % 16 = 0 ∨ v % 16 = 8 ∨ v % 16 = 2 ∨ v % 16 = 4 ∨ v % 16 = 6 ∨ v % 16 = 14 ∨ v % 16 = 12 ∨ v % 16 = 10 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> cases two <;> cases s <;> simp at h2 <;>
      simp [clsOf, chOf, hr, valid, Fits, lift, qO, sO, hO, tO] <;> omega
  · have hr : v % 16 = 1 ∨ v % 16 = 3 ∨ v % 16 = 5 ∨ v % 16 = 7 ∨ v % 16 = 15 ∨ v % 16 = 13 ∨ v % 16 = 11 ∨ v % 16 = 9 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> cases two <;> cases s <;> simp at h2 <;>
      simp [clsOf, chOf, hr, valid, Fits, lift, qO, sO, hO, tO] <;> omega

theorem lift_adj {i : Nat} {x y : Elem} (h : Adj (tO K i) x y) :
    Adj K.twoSided (lift K i x) (lift K i y) := by
  obtain ⟨⟨k, hk⟩, h2⟩ := h
  have e8 : (2 : Int) * ((2 * k : Nat) : Int) ^ 3 = 8 * (2 * (k : Int) ^ 3) := by
    rw [Int.natCast_mul, Int.mul_pow]; omega
  unfold lift
  by_cases hq : qO K.h i = 0
  · rw [if_pos hq, if_pos hq]
    refine ⟨⟨2 * k, by rw [e8]; simp only; omega⟩, fun ht => h2 ?_⟩
    unfold tO; rw [ht]
  · rw [if_neg hq, if_neg hq]
    have ht : tO K i = true := by
      unfold tO
      cases K.twoSided with
      | true => rfl
      | false => cases hh : qO K.h i with
        | zero => exact absurd hh hq
        | succ n => rfl
    have := h2 ht
    obtain ⟨v, s⟩ := x; obtain ⟨w, r⟩ := y
    cases s <;> cases r <;> simp at this ⊢ <;> refine ⟨⟨2 * k, by rw [e8]; simp only at hk ⊢; omega⟩, fun h => by simp [h]⟩

end

end CubePlusC
