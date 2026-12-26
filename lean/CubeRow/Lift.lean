import CubeRow.Defs
/-!
# Lifting (`x ↦ 8x + q` on one side, `y ↦ 8y - q` on the other)

`kt` says whether the target kind has sides, `sd` is the side that receives `8x + q`.
-/
namespace CubeRow

def lift (kt sd : Bool) (q : Nat) (x : El) : El :=
  if x.2 then (8 * x.1 - q, kt && !sd) else (8 * x.1 + q, kt && sd)

/-- The elements `v` of side `s` with `v ≡ lo (mod 16)`, `lo ≤ v` and `v + 32 ≤ 16 m + H`. -/
structure Desc where
  s : Bool
  lo : Nat
  H : Nat
deriving DecidableEq, Repr

def ind (m : Nat) (d : Desc) (y : El) : Nat :=
  if d.s = y.2 ∧ y.1 % 16 = d.lo % 16 ∧ d.lo ≤ y.1 ∧ y.1 + 32 ≤ 16 * m + d.H then 1 else 0

/-- what a lifted path of kind `K` and size `m + dl - 1` covers -/
def descs (K : Kind) (kt sd : Bool) (dl q : Nat) : List Desc :=
  ⟨kt && sd, 8 * K.lo false + q, 16 * dl + 8 * K.hi false + 8 + q⟩ ::
    (if K.sided then [⟨kt && !sd, 8 * K.lo true - q, 16 * dl + 8 * K.hi true + 8 - q⟩] else [])

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => a + sumN l

theorem sumN_append (a b : List Nat) : sumN (a ++ b) = sumN a + sumN b := by
  induction a with
  | nil => simp [sumN]
  | cons x a ih => simp [sumN, ih, Nat.add_assoc]

theorem count_map_lift (kt sd : Bool) (q : Nat) (l : List El)
    (hl : ∀ x ∈ l, x.2 = true → q ≤ 8 * x.1) (y : El) :
    (l.map (lift kt sd q)).count y =
      (if y.2 = (kt && sd) ∧ q ≤ y.1 ∧ (y.1 - q) % 8 = 0 then l.count ((y.1 - q) / 8, false) else 0)
      + (if y.2 = (kt && !sd) ∧ (y.1 + q) % 8 = 0 then l.count ((y.1 + q) / 8, true) else 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hx := hl x List.mem_cons_self
    rw [List.map_cons, List.count_cons, ih]
    obtain ⟨v, s⟩ := x
    obtain ⟨w, s'⟩ := y
    simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq] at *
    cases s
    · simp only [lift, Bool.false_eq_true, if_false, and_false, and_true, Prod.mk.injEq, false_and,
        Nat.add_zero, reduceCtorEq]
      by_cases h : 8 * v + q = w ∧ (kt && sd) = s'
      · obtain ⟨rfl, rfl⟩ := h
        have : (8 * v + q - q) / 8 = v := by omega
        simp [this]; omega
      · rw [if_neg h]
        by_cases h2 : s' = (kt && sd) ∧ q ≤ w ∧ (w - q) % 8 = 0
        · have : ¬ v = (w - q) / 8 := by
            intro h3; exact h ⟨by omega, h2.1.symm⟩
          simp [h2, this]
        · simp [h2]
    · have hx := hx rfl
      simp only [lift, if_true, and_false, and_true, Prod.mk.injEq, false_and, if_false,
        Nat.add_zero, reduceCtorEq]
      by_cases h : 8 * v - q = w ∧ (kt && !sd) = s'
      · obtain ⟨rfl, rfl⟩ := h
        have h1 : (8 * v - q + q) / 8 = v := by omega
        have h2 : (8 * v - q + q) % 8 = 0 := by omega
        simp [h1, h2]; omega
      · rw [if_neg h]
        by_cases h2 : s' = (kt && !sd) ∧ (w + q) % 8 = 0
        · have : ¬ v = (w + q) / 8 := by
            intro h3; exact h ⟨by omega, h2.1.symm⟩
          simp [h2, this]
        · simp [h2]

theorem lo_true_pos (K : Kind) : 1 ≤ K.lo true := by cases K <;> decide

theorem inG_iff (K : Kind) (n v : Nat) (s : Bool) : inG K n (v, s) = true ↔
    (s = false ∨ K.sided = true) ∧ v % 2 = K.lo s % 2 ∧ K.lo s ≤ v ∧ v + 1 ≤ 2 * n + K.hi s := by
  simp [inG, and_assoc]

theorem ite_congr' {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun hq => hp (h.2 hq)]

theorem ite_ite' {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : (p ∧ q) ↔ r) :
    (if p then (if q then 1 else 0) else 0 : Nat) = if r then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

/-- Lemma 2 and the bookkeeping of Lemma 3: what the lift of a path covers. -/
theorem count_lift {K : Kind} {m dl q : Nat} {kt sd : Bool} {a b : El} {l : List El}
    (hm : 1 ≤ m) (hq : q ≤ 7) (h : IsPath K (m + dl - 1) a b l) (y : El) :
    (l.map (lift kt sd q)).count y = sumN ((descs K kt sd dl q).map fun d => ind m d y) := by
  have hR : ∀ x ∈ l, x.2 = true → q ≤ 8 * x.1 := by
    intro x hx hs
    have := h.mem hx
    obtain ⟨v, s⟩ := x
    rw [inG_iff] at this
    simp at hs; subst hs
    have := lo_true_pos K
    simp; omega
  rw [count_map_lift _ _ _ _ hR, h.count, h.count]
  obtain ⟨w, s'⟩ := y
  have h1 : (if s' = (kt && sd) ∧ q ≤ w ∧ (w - q) % 8 = 0 then
        (if inG K (m + dl - 1) ((w - q) / 8, false) = true then 1 else 0) else 0 : Nat)
      = ind m ⟨kt && sd, 8 * K.lo false + q, 16 * dl + 8 * K.hi false + 8 + q⟩ (w, s') := by
    unfold ind
    apply ite_ite'
    rw [inG_iff]
    simp only [true_or, true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨h1.symm, by omega, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1.symm, by omega, by omega⟩, by omega, by omega, by omega⟩
  have hp := lo_true_pos K
  rw [h1]
  by_cases hs : K.sided = true
  · have h2 : (if s' = (kt && !sd) ∧ (w + q) % 8 = 0 then
          (if inG K (m + dl - 1) ((w + q) / 8, true) = true then 1 else 0) else 0 : Nat)
        = ind m ⟨kt && !sd, 8 * K.lo true - q, 16 * dl + 8 * K.hi true + 8 - q⟩ (w, s') := by
      unfold ind
      apply ite_ite'
      rw [inG_iff]
      simp only [hs, or_true, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h4, h5, h6⟩
        exact ⟨h1.symm, by omega, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1.symm, by omega⟩, by omega, by omega, by omega⟩
    simp [h2, descs, hs, sumN]
  · have h2 : inG K (m + dl - 1) ((w + q) / 8, true) = false := by
      simp [inG, hs]
    simp [h2, descs, hs, sumN]

/-- Lemma 2: lifting keeps cube sums and alternation. -/
theorem linked_lift {K : Kind} {n q : Nat} {kt sd : Bool} {a b : El} {l : List El} (hq : q ≤ 7)
    (hk : K.sided = false → kt = false ∧ q = 0) (h : IsPath K n a b l) :
    Linked (Adj kt) (l.map (lift kt sd q)) := by
  refine Linked.map _ ?_ h.linked
  intro x y hx hy hxy
  have hx := h.mem hx
  have hy := h.mem hy
  obtain ⟨u, s⟩ := x
  obtain ⟨v, s'⟩ := y
  rw [inG_iff] at hx hy
  obtain ⟨hs, k, hk'⟩ := hxy
  have hp := lo_true_pos K
  simp only at hs hk'
  have e : 2 * (2 * k) ^ 3 = 8 * (2 * k ^ 3) := by rw [Nat.mul_pow]; omega
  by_cases hK : K.sided = true
  · have hs := hs hK
    cases s <;> cases s' <;> simp at hs
    · refine ⟨?_, 2 * k, ?_⟩
      · intro h; subst h; cases sd <;> simp [lift]
      · rw [e, ← hk']; simp only [lift]; simp; omega
    · refine ⟨?_, 2 * k, ?_⟩
      · intro h; subst h; cases sd <;> simp [lift]
      · rw [e, ← hk']; simp only [lift]; simp; omega
  · have hK : K.sided = false := by simpa using hK
    obtain ⟨rfl, rfl⟩ := hk hK
    refine ⟨by simp, 2 * k, ?_⟩
    rw [e, ← hk']; simp only [lift]
    cases s <;> cases s' <;> simp <;> omega

end CubeRow
