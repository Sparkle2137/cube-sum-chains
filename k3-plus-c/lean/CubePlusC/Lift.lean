import CubePlusC.Kinds
/-!
# Lifting and splitting (Lemmas 3, 4, 5)

A set is split into at most 8 classes, numbered i = 0, ..., 7. For h = 0: class 0 is x ↦ 8x, class 1 is x ↦ 8x on half-integers
(class 4 of the paper), and i = 2, ..., 7 belong to q = 1, 2, 3 (doubled: 2, 4, 6) and s = L (i even) or R (i odd). For h = 1: q = 1/2, ..., 7/2
(doubled: 1, 3, 5, 7), again with s = L for even i. One-sided sets have only the classes with s = L.
-/
namespace CubePlusC

/-- the doubled q -/
def qO (h i : Nat) : Nat := match h with
  | 0 => (match i with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 4 | _ => 6)
  | _ => (match i with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 5 | 5 => 5 | _ => 7)

/-- s = R -/
def sO (h i : Nat) : Bool := match i with
  | 1 => (match h with | 0 => false | _ => true) | 3 => true | 5 => true | 7 => true | _ => false

/-- h of the smaller set -/
def hO (h i : Nat) : Nat := match h with | 0 => (match i with | 1 => 1 | _ => 0) | _ => 0

/-- the smaller set is two-sided -/
def tO (K : Kind) (i : Nat) : Bool := match K.twoSided with | true => true | false => (match qO K.h i with | 0 => false | _ => true)

/-- the class exists -/
def valid (K : Kind) (i : Nat) : Bool := decide (i < 8) && (K.twoSided || !sO K.h i)

/-- the kinds that we use -/
structure Kind.Std (K : Kind) : Prop where
  h : K.h = 0 ∨ K.h = 1
  α : K.α ≤ 1
  β : K.β ≤ 1
  one : K.twoSided = false → K.α = 0 ∧ K.β = 0
  cored : K.cored = true → K.h = 0

/-- Lemma 3: the lifting map of class i -/
def lift (K : Kind) (i : Nat) (e : Elem) : Elem :=
  if qO K.h i = 0 then (8 * e.1, e.2)
  else if e.2 then (8 * e.1 - qO K.h i, K.twoSided && !sO K.h i) else (8 * e.1 + qO K.h i, K.twoSided && sO K.h i)

/-- the parameters of the smaller set (Lemma 4), as natural numbers: a1 = a + 1, t = b mod 8.
    `cA` = a' + 1, `cA2` = a' - α' + 1, `cB` = b' + 1 - ⌊b/8⌋, `cB2` = b' + β' + 1 - ⌊b/8⌋ -/
def cA (K : Kind) (i a1 : Nat) : Nat := (a1 + ((K.h + qO K.h i) / 2 + 7 - 4 * hO K.h i - (match sO K.h i with | true => K.α | false => 0))) / 8
def cA2 (K : Kind) (i a1 : Nat) : Nat := (a1 + (7 - (qO K.h i - K.h) / 2 - 4 * hO K.h i - (match sO K.h i with | true => 0 | false => K.α))) / 8
def cB (K : Kind) (i t : Nat) : Nat := (t + (8 - (qO K.h i - K.h) / 2 - 4 * hO K.h i + (match sO K.h i with | true => K.β | false => 0))) / 8
def cB2 (K : Kind) (i t : Nat) : Nat := (t + (8 + (K.h + qO K.h i) / 2 - 4 * hO K.h i + (match sO K.h i with | true => 0 | false => K.β))) / 8

/-- the kind of the smaller set -/
def chK (K : Kind) (i a1 t : Nat) : Kind := ⟨hO K.h i, tO K i, cA K i a1 - cA2 K i a1, cB2 K i t - cB K i t, false⟩

/-- the kind K with 0 put back -/
def Kind.unc (K : Kind) : Kind := ⟨K.h, K.twoSided, K.α, K.β, false⟩

/-- an element that can belong to the smaller set of class i -/
def Fits (K : Kind) (i : Nat) (e : Elem) : Prop := e.1 % 2 = hO K.h i ∧ (e.2 = true → tO K i = true)

theorem lt8 {i : Nat} (h : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

/-- Lemma 4: membership -/
theorem inSet_lift {K : Kind} (hK : K.Std) {i a1 : Nat} (hi : valid K i = true) {b : Int} {t : Nat} (ht : (t : Int) = b % 8)
    (e : Elem) : InSet (chK K i a1 t) ((cA K i a1 : Int) - 1) (b / 8 + cB K i t - 1) e ↔
      Fits K i e ∧ InSet K.unc ((a1 : Int) - 1) b (lift K i e) := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, k2, k3, k4, -⟩ := hK
  simp only at k1 k2 k3 k4
  obtain ⟨v, s⟩ := e
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hi, hv⟩ := hi
  unfold InSet Fits lift chK Kind.unc cA cA2 cB cB2
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;> cases s <;>
    simp [qO, sO, hO, tO] at hv k4 ⊢ <;> omega

end CubePlusC
