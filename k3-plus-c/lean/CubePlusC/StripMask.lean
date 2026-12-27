import CubePlusC.StripWalk
/-! # Strip paths: indices, bit masks and the sets of Section 2 -/
namespace CubePlusC

/-- the element with the index Y -/
def dec (z h Y : Nat) : Elem :=
  if Y < 2048 then (2 * ((Y : Int) - z) + h, false) else (2 * ((Y : Int) - 2048 - z) + h, true)

/-- the bits lo, ..., hi -/
def rng (lo hi : Nat) : Nat := (1 <<< (hi + 1)) - (1 <<< lo)

theorem testBit_rng {lo hi : Nat} (h : lo ≤ hi + 1) (i : Nat) : (rng lo hi).testBit i = true ↔ lo ≤ i ∧ i ≤ hi := by
  have e : rng lo hi = 2 ^ lo * (2 ^ (hi + 1 - lo) - 1) := by
    unfold rng
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.mul_sub, ← Nat.pow_add, Nat.mul_one]
    congr 2; omega
  rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  simp; omega

/-- one side of the set: the bits lo, ..., hi, without z for cored kinds -/
def sideM (cored : Bool) (z lo hi : Nat) : Nat :=
  match cored with
  | false => rng lo hi
  | true => rng lo hi ^^^ (1 <<< z)

theorem testBit_sideM {cored : Bool} {z lo hi : Nat} (h : lo ≤ hi + 1) (hz : cored = true → lo ≤ z ∧ z ≤ hi) (i : Nat) :
    (sideM cored z lo hi).testBit i = true ↔ lo ≤ i ∧ i ≤ hi ∧ (cored = true → i ≠ z) := by
  cases cored with
  | false => simp [sideM, testBit_rng h]
  | true =>
    have hz := hz rfl
    have a := testBit_rng h i
    simp only [sideM]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases e : i = z
    · subst e; rw [a.2 hz]; simp
    · have : decide (z = i) = false := by simp; omega
      rw [this, Bool.xor_false, a]; simp [e]

/-- the mask of a set; z - a - h = lo and z + b = hi -/
def setM (K : Kind) (z lo hi : Nat) : Nat :=
  match K.twoSided with
  | false => sideM K.cored z lo hi
  | true => sideM K.cored z lo hi ||| (sideM K.cored z (lo + K.α) (hi + K.β) <<< 2048)

theorem testBit_side_lt {cored : Bool} {z lo hi i : Nat} (h : lo ≤ hi + 1) (hz : cored = true → lo ≤ z ∧ z ≤ hi)
    (hh : hi < 2048) (hi' : 2048 ≤ i) : (sideM cored z lo hi).testBit i = false := by
  rw [← Bool.not_eq_true, testBit_sideM h hz]; omega

theorem testBit_setM {K : Kind} (hK : K.Ok) (hc0 : K.cored = true → K.h = 0) {z lo hi : Nat} {a b : Int}
    (ha : (lo : Int) = z - a - K.h) (hb : (hi : Int) = z + b)
    (h1 : lo + 1 ≤ z) (h2 : z ≤ hi) (h3 : hi + 1 < 2048) (Y : Nat) :
    (setM K z lo hi).testBit Y = true ↔ Y < 4096 ∧ InSet K a b (dec z K.h Y) := by
  obtain ⟨k1, k2, k3⟩ := hK
  have s0 := testBit_sideM (cored := K.cored) (z := z) (lo := lo) (hi := hi) (by omega) (fun _ => by omega)
  have s1 := testBit_sideM (cored := K.cored) (z := z) (lo := lo + K.α) (hi := hi + K.β) (by omega) (fun _ => by omega)
  have key0 : ∀ Y : Nat, Y < 2048 → ((sideM K.cored z lo hi).testBit Y = true ↔ InSet K a b (dec z K.h Y)) := by
    intro Y hY
    rw [s0]
    unfold dec InSet; rw [if_pos hY]
    simp only [Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨g1, g2, g3⟩
      exact ⟨by omega, by simp, fun hc => by have := g3 hc; have := hc0 hc; omega, by omega, by omega⟩
    · rintro ⟨-, -, g3, g4, g5⟩
      exact ⟨by omega, by omega, fun hc => by have := g3 hc; have := hc0 hc; omega⟩
  have key1 : ∀ Y : Nat, K.twoSided = true → 2048 ≤ Y →
      ((sideM K.cored z (lo + K.α) (hi + K.β)).testBit (Y - 2048) = true ↔ InSet K a b (dec z K.h Y)) := by
    intro Y ht hY
    rw [s1]
    unfold dec InSet; rw [if_neg (by omega)]
    simp only [if_true]
    constructor
    · rintro ⟨g1, g2, g3⟩
      exact ⟨by omega, fun _ => ht, fun hc => by have := g3 hc; have := hc0 hc; omega, by omega, by omega⟩
    · rintro ⟨-, -, g3, g4, g5⟩
      exact ⟨by omega, by omega, fun hc => by have := g3 hc; have := hc0 hc; omega⟩
  have lt0 : ∀ Y : Nat, 2048 ≤ Y → (sideM K.cored z lo hi).testBit Y = false :=
    fun Y hY => testBit_side_lt (by omega) (fun _ => by omega) (by omega) hY
  unfold setM
  cases ht : K.twoSided with
  | false =>
    simp only
    by_cases hY : Y < 2048
    · rw [key0 Y hY]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    · rw [lt0 Y (by omega)]
      refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
      have := h.2.2.1
      rw [ht] at this
      unfold dec at this; rw [if_neg hY] at this
      cases this rfl
  | true =>
    simp only
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hY : Y < 2048
    · have : decide (Y ≥ 2048) = false := by simp; omega
      rw [this, Bool.false_and, Bool.or_false, key0 Y hY]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    · have : decide (Y ≥ 2048) = true := by simp; omega
      rw [this, Bool.true_and, lt0 Y (by omega), Bool.false_or, key1 Y ht (by omega)]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      have := (s1 (Y - 2048)).1 ((key1 Y ht (by omega)).2 h); omega

/-- every element of the set has an index -/
theorem exists_dec {K : Kind} (hK : K.Ok) {z : Nat} {a b : Int} (ha : a + K.h ≤ z) (hb : (z : Int) + b + 1 < 2048)
    {e : Elem} (he : InSet K a b e) : ∃ Y, Y < 4096 ∧ dec z K.h Y = e := by
  obtain ⟨k1, k2, k3⟩ := hK
  obtain ⟨v, s⟩ := e
  obtain ⟨g1, g2, g3, g4, g5⟩ := he
  simp only at g1 g4 g5
  cases s with
  | false =>
    simp only [Bool.false_eq_true, if_false] at g4 g5
    refine ⟨((v - K.h) / 2 + z).toNat, by omega, ?_⟩
    unfold dec; rw [if_pos (by omega)]
    exact Prod.ext (by simp only; omega) rfl
  | true =>
    simp only [if_true] at g4 g5
    refine ⟨((v - K.h) / 2 + z).toNat + 2048, by omega, ?_⟩
    unfold dec; rw [if_neg (by omega)]
    exact Prod.ext (by simp only; omega) rfl

theorem dec_inj {z h Y Y' : Nat} (e : dec z h Y = dec z h Y') : Y = Y' := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  unfold dec at e1 e2
  split at e1 <;> split at e1 <;> simp_all <;> omega

/-- the masks of the negative and of the other indices -/
def negM (z : Nat) : Nat := rng 0 (z - 1) ||| (rng 0 (z - 1) <<< 2048)
def posM (z : Nat) : Nat := rng 0 4095 ^^^ negM z

theorem testBit_negM {z h Y : Nat} (hz : 1 ≤ z) (hz' : z < 2048) (hh : h ≤ 1) (hY : Y < 4096) :
    (negM z).testBit Y = true ↔ (dec z h Y).1 < 0 := by
  have r := testBit_rng (lo := 0) (hi := z - 1) (by omega)
  unfold negM dec
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, r, r, decide_eq_true_eq]
  split <;> simp only <;> omega

theorem testBit_posM {z h Y : Nat} (hz : 1 ≤ z) (hz' : z < 2048) (hh : h ≤ 1) (hY : Y < 4096) :
    (posM z).testBit Y = true ↔ 0 ≤ (dec z h Y).1 := by
  have a := testBit_negM hz hz' hh hY
  have r := (testBit_rng (lo := 0) (hi := 4095) (by omega) Y).2 (by omega)
  unfold posM
  rw [Nat.testBit_xor, r]
  cases hb : (negM z).testBit Y with
  | false => rw [hb] at a; simp; have := (not_congr a).1 (by simp); omega
  | true => rw [hb] at a; simp; have := a.1 rfl; omega

theorem opp_of_alt {z h : Nat} (hz : 1 ≤ z) (hz' : z < 2048) (hh : h ≤ 1) : ∀ {l : List Nat}, (∀ y ∈ l, y < 4096) →
    Alt (negM z) (posM z) l ∨ Alt (posM z) (negM z) l → Linked (fun x y => Opp (dec z h x) (dec z h y)) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | x :: y :: l, hl, ha => by
    have hx := hl x (by simp)
    have hy := hl y (by simp)
    have nx := not_congr (testBit_negM hz hz' hh hx)
    have ny := not_congr (testBit_negM hz hz' hh hy)
    have px := not_congr (testBit_posM hz hz' hh hx)
    have py := not_congr (testBit_posM hz hz' hh hy)
    rcases ha with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have a := nx.1 (by simp [a]); have b' := py.1 (by simp [b])
      exact ⟨Or.inr ⟨by omega, by omega⟩, opp_of_alt hz hz' hh (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (Or.inr ⟨b, c⟩)⟩
    · have a := px.1 (by simp [a]); have b' := ny.1 (by simp [b])
      exact ⟨Or.inl ⟨by omega, by omega⟩, opp_of_alt hz hz' hh (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (Or.inl ⟨b, c⟩)⟩

/-- the condition of `flat_exact` for one side: `A` is the smaller set without the low elements, `R` the larger set without
    low elements and blocks; moving away from 0 takes `A` to `R` -/
def ray (z p A R : Nat) : Bool :=
  and' (Nat.beq (A % 2 ^ z) ((R % 2 ^ z) <<< p)) (Nat.beq ((A >>> z) <<< p) (R >>> z))

theorem ray_neg {z p A R : Nat} (h : ray z p A R = true) (i : Nat) (hi : i < z) :
    (A.testBit i = true ↔ p ≤ i ∧ R.testBit (i - p) = true) ∧ (R.testBit i = true → i + p < z ∧ A.testBit (i + p) = true) := by
  have h := Nat.eq_of_beq_eq_true (and'_eq.1 h).1
  have t : ∀ j, (decide (j < z) && A.testBit j) = (decide (j ≥ p) && (decide (j - p < z) && R.testBit (j - p))) := by
    intro j; rw [← Nat.testBit_mod_two_pow, h, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  constructor
  · have := t i
    rw [show decide (i < z) = true by simpa using hi, Bool.true_and] at this
    rw [this]; simp; omega
  · intro hR
    have := t (i + p)
    rw [Nat.add_sub_cancel, hR, show decide (i < z) = true by simpa using hi, show decide (i + p ≥ p) = true by simp] at this
    simpa using this

theorem ray_pos {z p A R : Nat} (h : ray z p A R = true) (i : Nat) (hi : z ≤ i) :
    (R.testBit i = true ↔ z + p ≤ i ∧ A.testBit (i - p) = true) ∧ (A.testBit i = true → R.testBit (i + p) = true) := by
  have h := Nat.eq_of_beq_eq_true (and'_eq.1 h).2
  have t : ∀ j, R.testBit (z + j) = (decide (j ≥ p) && A.testBit (z + (j - p))) := by
    intro j; rw [← Nat.testBit_shiftRight, ← h, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  constructor
  · have := t (i - z)
    rw [show z + (i - z) = i by omega] at this
    rw [this]
    by_cases hp : z + p ≤ i
    · rw [show z + (i - z - p) = i - p by omega]; simp; omega
    · simp; omega
  · intro hA
    have := t (i + p - z)
    rw [show z + (i + p - z) = i + p by omega, show z + (i + p - z - p) = i by omega, hA] at this
    rw [this]; simp; omega

end CubePlusC
