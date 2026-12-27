import CubePlusC.RowsDef
import CubePlusC.BaseTab
import CubePlusC.DomTab
import CubePlusC.StripAll
/-!
# The closure (Proposition 11): the set D and the checker

`DomB k a1 b`: the kind number k, a = a1 - 1 and b belong to the set D of Theorem 10.  For b < 5400 the checker works with bit masks over b;
the masks for one residue t = b mod 8 have the bit 8c for b = 8c + t.
-/
namespace CubePlusC

noncomputable def nthR {α : Type} (l : List (List α)) (n : Nat) : List α :=
  List.rec (fun _ => []) (fun x _ ih n => Nat.rec x (fun m _ => ih m) n) l n

theorem nthR_eq {α : Type} : ∀ (l : List (List α)) (n : Nat), nthR l n = l.getD n []
  | [], n => by simp [nthR]
  | x :: l, 0 => rfl
  | x :: l, n + 1 => by
    show nthR l n = _
    rw [nthR_eq l n]; simp

noncomputable def domR (k a1 : Nat) : List Nat := nthR (nthR domT k) a1

/-- the set D -/
def DomB (k a1 b : Nat) : Prop :=
  (a1 ≤ 131 ∧ ∃ w ∈ domR k a1, w % 65536 ≤ b ∧ (b ≤ w / 65536 ∨ w / 65536 = 65535)) ∨ (132 ≤ a1 ∧ a1 + 5 ≤ b + mb (kd k))

/-! ## Masks -/

/-- the bits lo, ..., h - 1 -/
noncomputable def rg (lo h : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 h) (Nat.shiftLeft 1 lo)
/-- the bits 0, 8, ..., 8(n - 1) -/
noncomputable def geo (n : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 n)) 1) 255
/-- the bits 8 lo, ..., 8 (h - 1) -/
noncomputable def gR (lo h : Nat) : Nat := Nat.shiftLeft (geo (Nat.sub h lo)) (Nat.mul 8 lo)
noncomputable def mn (x y : Nat) : Nat := Bool.rec y x (Nat.ble x y)
noncomputable def orM (f : Nat → Nat) (l : List Nat) : Nat := List.rec 0 (fun x _ r => Nat.lor (f x) r) l

theorem mn_eq (x y : Nat) : mn x y = min x y := by
  unfold mn
  cases h : Nat.ble x y with
  | true => have := Nat.le_of_ble_eq_true h; simp; omega
  | false => have : ¬ x ≤ y := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
             simp; omega

theorem testBit_rg (lo h i : Nat) : (rg lo h).testBit i = true ↔ lo ≤ i ∧ i < h := by
  have e : rg lo h = 2 ^ h - 2 ^ lo := by
    show 1 <<< h - 1 <<< lo = _; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
  rw [e]
  by_cases hl : lo ≤ h
  · have e : 2 ^ h - 2 ^ lo = 2 ^ lo * (2 ^ (h - lo) - 1) := by
      rw [Nat.mul_sub, ← Nat.pow_add, Nat.mul_one]; congr 2; omega
    rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by omega) (by omega)), Nat.zero_testBit]
    simp; omega

theorem geo_succ (n : Nat) : geo (n + 1) = 1 + 256 * geo n := by
  have p : ∀ n, geo n = (256 ^ n - 1) / 255 := by
    intro n
    show ((1 <<< (8 * n)) - 1) / 255 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  have d : ∀ n, 255 ∣ 256 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : 1 ≤ 256 ^ n := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ]; omega
  rw [p, p]
  have := d n
  have h : 1 ≤ 256 ^ n := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ]; omega

theorem testBit_geo : ∀ (n j : Nat), (geo n).testBit (8 * j) = true ↔ j < n
  | 0, j => by
    have : geo 0 = 0 := by decide +kernel
    rw [this, Nat.zero_testBit]; simp
  | n + 1, 0 => by rw [geo_succ, Nat.mul_zero, Nat.testBit_zero]; simp; omega
  | n + 1, j + 1 => by
    have := testBit_geo n j
    rw [geo_succ, show 8 * (j + 1) = 8 * j + 8 by omega, Nat.testBit_add, show (1 + 256 * geo n) / 2 ^ 8 = geo n by omega, this]
    omega

theorem testBit_gR (lo h j : Nat) : (gR lo h).testBit (8 * j) = true ↔ lo ≤ j ∧ j < h := by
  show (geo (h - lo) <<< (8 * lo)).testBit (8 * j) = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hl : lo ≤ j
  · rw [show 8 * j - 8 * lo = 8 * (j - lo) by omega, testBit_geo]; omega
  · constructor
    · rintro ⟨h, -⟩; omega
    · rintro ⟨h, -⟩; omega

theorem testBit_orM (f : Nat → Nat) (i : Nat) : ∀ l : List Nat, (orM f l).testBit i = true ↔ ∃ w ∈ l, (f w).testBit i = true
  | [] => by simp [orM]
  | x :: l => by
    show ((f x) ||| (orM f l)).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_orM f i l]; simp

/-- the b < 5400 in D -/
noncomputable def dM (k a1 : Nat) : Nat := Bool.rec (rg (Nat.sub (Nat.add a1 5) (mb (kd k))) 5400)
  (orM (fun w => rg (Nat.mod w 65536) (mn (Nat.succ (Nat.div w 65536)) 5400)) (domR k a1)) (Nat.ble a1 131)

/-- the same for a child: the bit 8 (b' + 1) for b' < 677 in D -/
noncomputable def sD (k a1 : Nat) : Nat := Nat.shiftLeft (Bool.rec (gR (Nat.sub (Nat.add a1 5) (mb (kd k))) 677)
  (orM (fun w => gR (Nat.mod w 65536) (mn (Nat.succ (Nat.div w 65536)) 677)) (domR k a1)) (Nat.ble a1 131)) 8

theorem dM_ok {k a1 b : Nat} (hb : b < 5400) (h : DomB k a1 b) : (dM k a1).testBit b = true := by
  unfold dM
  rcases h with ⟨h1, w, hw, h2, h3⟩ | ⟨h1, h2⟩
  · rw [Nat.ble_eq_true_of_le h1]
    refine (testBit_orM _ _ _).2 ⟨w, hw, (testBit_rg _ _ _).2 ⟨h2, ?_⟩⟩
    rw [mn_eq]; show b < min (w / 65536 + 1) 5400; omega
  · have : Nat.ble a1 131 = false := by
      cases h : Nat.ble a1 131 with
      | true => have := Nat.le_of_ble_eq_true h; omega
      | false => rfl
    rw [this]
    refine (testBit_rg _ _ _).2 ⟨?_, hb⟩
    show a1 + 5 - mb (kd k) ≤ b; omega

theorem sD_ok {k a1 j : Nat} (h : (sD k a1).testBit (8 * j) = true) : 1 ≤ j ∧ DomB k a1 (j - 1) := by
  have h : ((_ : Nat) <<< 8).testBit (8 * j) = true := h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h⟩ := h
  refine ⟨by omega, ?_⟩
  rw [show 8 * j - 8 = 8 * (j - 1) by omega] at h
  cases hb : Nat.ble a1 131 with
  | true =>
    rw [hb] at h
    obtain ⟨w, hw, h⟩ := (testBit_orM _ _ _).1 h
    have h := (testBit_gR _ _ _).1 h
    rw [mn_eq] at h
    have h2 : j - 1 < min (w / 65536 + 1) 677 := h.2
    exact Or.inl ⟨Nat.le_of_ble_eq_true hb, w, hw, h.1, Or.inl (by omega)⟩
  | false =>
    rw [hb] at h
    have h := (testBit_gR _ _ _).1 h
    have h1 : a1 + 5 - mb (kd k) ≤ j - 1 := h.1
    refine Or.inr ⟨?_, by omega⟩
    rcases Nat.lt_or_ge 131 a1 with h | h
    · exact h
    · rw [Nat.ble_eq_true_of_le h] at hb; cases hb

/-- the numbers mu = 6, ..., 47 with S(mu) ≤ a -/
noncomputable def stM (a1 : Nat) : Nat := Bool.rec (Bool.rec
  (List.rec 0 (fun x _ r => Bool.rec r (Nat.lor (Nat.shiftLeft 1 x.1) r) (Nat.ble (Nat.succ x.2) a1)) startT)
  0 (Nat.ble a1 186)) (rg 6 48) (Nat.ble 340 a1)

theorem stM_ok {a1 mu : Nat} (h : (stM a1).testBit mu = true) : ∃ s, (mu, s) ∈ startT ∧ s + 1 ≤ a1 := by
  unfold stM at h
  cases h1 : Nat.ble 340 a1 with
  | true =>
    rw [h1] at h
    have h := (testBit_rg _ _ _).1 h
    obtain ⟨s, hs, hs'⟩ := startT_all mu (by omega) (by omega)
    have := Nat.le_of_ble_eq_true h1
    exact ⟨s, hs, by omega⟩
  | false =>
    rw [h1] at h
    cases h2 : Nat.ble a1 186 with
    | true => rw [h2] at h; simp at h
    | false =>
      rw [h2] at h
      have key : ∀ l : List (Nat × Nat), (List.rec 0 (fun x _ r => Bool.rec r (Nat.lor (Nat.shiftLeft 1 x.1) r) (Nat.ble (Nat.succ x.2) a1)) l : Nat).testBit mu
          = true → ∃ s, (mu, s) ∈ l ∧ s + 1 ≤ a1 := by
        intro l
        induction l with
        | nil => intro h; simp at h
        | cons x l ih =>
          intro h
          cases h3 : Nat.ble (Nat.succ x.2) a1 with
          | false =>
            simp only [h3] at h
            obtain ⟨s, hs, hs'⟩ := ih h
            exact ⟨s, List.mem_cons_of_mem _ hs, hs'⟩
          | true =>
            simp only [h3] at h
            have h : ((1 <<< x.1) ||| (_ : Nat)).testBit mu = true := h
            rw [Nat.or_comm, testBit_ins] at h
            rcases h with h | h
            · obtain ⟨s, hs, hs'⟩ := ih h
              exact ⟨s, List.mem_cons_of_mem _ hs, hs'⟩
            · exact ⟨x.2, by rw [h]; exact List.mem_cons_self, Nat.le_of_ble_eq_true h3⟩
      exact key _ h

/-! ## One residue -/

/-- a small representative with the same children, up to a shift of a -/
noncomputable def rho (a1 : Nat) : Nat := Bool.rec (Nat.add 16 (Nat.mod a1 8)) a1 (Nat.ble a1 23)

theorem rho_ok (a1 : Nat) : ∃ s, a1 = rho a1 + 8 * s ∧ (a1 - rho a1) / 8 = s ∧ (s = 0 ∨ 16 ≤ rho a1) := by
  unfold rho
  cases h : Nat.ble a1 23 with
  | true => exact ⟨0, by simp, by simp, Or.inl rfl⟩
  | false =>
    have : ¬ a1 ≤ 23 := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    refine ⟨a1 / 8 - 2, ?_, ?_, Or.inr ?_⟩
    · show a1 = 16 + a1 % 8 + _; omega
    · show (a1 - (16 + a1 % 8)) / 8 = _; omega
    · show 16 ≤ 16 + a1 % 8; omega

theorem cA_add (K : Kind) (i r s : Nat) : cA K i (r + 8 * s) = cA K i r + s := by
  unfold cA; generalize (K.h + qO K.h i) / 2 + 7 - 4 * hO K.h i - _ = u; omega
theorem cA2_add (K : Kind) (i r s : Nat) : cA2 K i (r + 8 * s) = cA2 K i r + s := by
  unfold cA2; generalize 7 - (qO K.h i - K.h) / 2 - 4 * hO K.h i - _ = u; omega
theorem cA_ge (K : Kind) (i : Nat) {r : Nat} (h : 16 ≤ r) : 2 ≤ cA K i r := by
  unfold cA; generalize (K.h + qO K.h i) / 2 + 7 - 4 * hO K.h i - _ = u; omega

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  | false => rfl

theorem knO_add (K : Kind) {r : Nat} (s t key : Nat) (h : s = 0 ∨ 16 ≤ r) : knO K (r + 8 * s) t key = knO K r t key := by
  rcases h with rfl | h
  · rfl
  · unfold knO kn0 kn1
    rw [cA_add, cA2_add, beq_false (by have := cA_ge K (key / 4) h; omega : cA K (key / 4) r + s ≠ 1),
      beq_false (by have := cA_ge K (key / 4) h; omega : cA K (key / 4) r ≠ 1), show ∀ x y : Nat, x + s - (y + s) = x - y by omega]

theorem anO_add (K : Kind) {r : Nat} (s key : Nat) (h : s = 0 ∨ 16 ≤ r) : anO K (r + 8 * s) key = anO K r key + s := by
  rcases h with rfl | h
  · rfl
  · unfold anO coA
    rw [cA_add, beq_false (by have := cA_ge K (key / 4) h; omega : cA K (key / 4) r + s ≠ 1),
      beq_false (by have := cA_ge K (key / 4) h; omega : cA K (key / 4) r ≠ 1)]
    cases Nat.beq (key % 4) 0 <;> rfl

noncomputable def keyOk (k r s t V key : Nat) : Bool :=
  frc (fun c => frc (fun a' => frc (fun k' => frc (fun sp => Nat.beq (Nat.land V (Nat.shiftRight sp (Nat.mul 8 c))) V)
    (sD k' a')) (knO (kd k) r t key)) (Nat.add (anO (kd k) r key) s)) (cB (kd k) (key / 4) t)

def keys16 : List Nat := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]

noncomputable def keysOk (k r s t V um : Nat) (l : List Nat) : Bool :=
  List.rec true (fun key _ ih => Bool.rec ih (Bool.rec false ih (keyOk k r s t V key)) (Nat.beq (Nat.mod (Nat.shiftRight um key) 2) 1)) l

/-- one residue: V = bits 8c for the b = 8c + t that need the rows -/
noncomputable def resOk (k r s t um V : Nat) : Bool := Bool.rec (keysOk k r s t V um keys16) true (Nat.beq V 0)

noncomputable def umsOk (k r s U : Nat) (ums : List Nat) : Nat → Bool :=
  List.rec (fun _ => true) (fun um _ ih t => Bool.rec false (ih (Nat.succ t)) (frc (resOk k r s t um) (Nat.land (Nat.shiftRight U t) (geo 675)))) ums

/-- the b in D that are neither in a range of R nor on a strip -/
noncomputable def needM (k a1 : Nat) (R : List Nat) : Nat := frc (fun D => Nat.xor D (Nat.land D
  (Nat.lor (orM (fun w => rg (Nat.mod w 65536) (Nat.succ (Nat.div w 65536))) R) (Nat.shiftLeft (stM a1) (Nat.sub a1 (Nat.succ (mb (kd k)))))))) (dM k a1)

noncomputable def clOk (k a1 : Nat) (ums R : List Nat) : Bool :=
  frc (fun r => frc (fun s => frc (fun U => umsOk k r s U ums 0) (needM k a1 R)) (Nat.div (Nat.sub a1 r) 8)) (rho a1)

/-! ## Soundness -/

/-- what the checker gives for one b that needs the rows -/
def Kids (k a1 t um b : Nat) : Prop := ∀ key, key < 32 → key % 4 ≤ 1 → um.testBit key = true →
  1 ≤ b / 8 + cB (kd k) (key / 4) t ∧ DomB (knO (kd k) a1 t key) (anO (kd k) a1 key) (b / 8 + cB (kd k) (key / 4) t - 1)

theorem keyOk_ok {k r s t V key c a1 : Nat} (h : keyOk k r s t V key = true) (hV : V.testBit (8 * c) = true)
    (ha : a1 = r + 8 * s) (hr : s = 0 ∨ 16 ≤ r) :
    1 ≤ c + cB (kd k) (key / 4) t ∧ DomB (knO (kd k) a1 t key) (anO (kd k) a1 key) (c + cB (kd k) (key / 4) t - 1) := by
  unfold keyOk at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
  have h : V &&& (sD (knO (kd k) r t key) (anO (kd k) r key + s) >>> (8 * cB (kd k) (key / 4) t)) = V := Nat.eq_of_beq_eq_true h
  rw [← h, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, show 8 * cB (kd k) (key / 4) t + 8 * c = 8 * (c + cB (kd k) (key / 4) t) by omega] at hV
  have := sD_ok hV.2
  rw [ha, knO_add _ _ _ _ hr, anO_add _ _ _ hr]
  exact this

theorem keysOk_ok {k r s t V um key : Nat} : ∀ {l : List Nat}, keysOk k r s t V um l = true → key ∈ l → um.testBit key = true →
    keyOk k r s t V key = true
  | [], _, h, _ => by simp at h
  | x :: l, h, hk, ht => by
    have h : (Bool.rec (keysOk k r s t V um l) (Bool.rec false (keysOk k r s t V um l) (keyOk k r s t V x)) (Nat.beq (um >>> x % 2) 1) : Bool) = true := h
    cases e : Nat.beq (um >>> x % 2) 1 with
    | true =>
      rw [e] at h
      have h := brec_eq.1 h
      rcases List.mem_cons.1 hk with rfl | hk
      · exact h.1
      · exact keysOk_ok h.2 hk ht
    | false =>
      rw [e] at h
      rcases List.mem_cons.1 hk with rfl | hk
      · rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq] at ht
        rw [ht] at e; cases e
      · exact keysOk_ok h hk ht

theorem umsOk_ok {k r s U : Nat} : ∀ {ums : List Nat} {t0 t um : Nat}, umsOk k r s U ums t0 = true → ums[t]? = some um →
    resOk k r s (t0 + t) um ((U >>> (t0 + t)) &&& geo 675) = true
  | [], _, _, _, _, h => by simp at h
  | u :: ums, t0, t, um, h, hu => by
    have h := brec_eq.1 h
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      have h1 := h.1
      rw [frc_eq] at h1
      rw [← hu]; exact h1
    | succ t =>
      have := umsOk_ok h.2 (t := t) (um := um) (by simpa using hu)
      rw [show t0 + (t + 1) = Nat.succ t0 + t by omega]; exact this

theorem clOk_ok {k a1 : Nat} {ums R : List Nat} (h : clOk k a1 ums R = true) {b : Nat} (hb : b < 5400) (hd : DomB k a1 b) :
    (∃ w ∈ R, w % 65536 ≤ b ∧ b ≤ w / 65536) ∨ (∃ mu s, (mu, s) ∈ startT ∧ s + 1 ≤ a1 ∧ b = mu + (a1 - (mb (kd k) + 1))) ∨
    ∀ um, ums[b % 8]? = some um → Kids k a1 (b % 8) um b := by
  unfold clOk at h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨s, h1, h2, h3⟩ := rho_ok a1
  have h : umsOk k (rho a1) ((a1 - rho a1) / 8) (needM k a1 R) ums 0 = true := h
  rw [h2] at h
  unfold needM at h
  rw [frc_eq] at h
  by_cases hB : (orM (fun w => rg (Nat.mod w 65536) (Nat.succ (Nat.div w 65536))) R).testBit b = true
  · obtain ⟨w, hw, hB⟩ := (testBit_orM _ _ _).1 hB
    have := (testBit_rg _ _ _).1 hB
    exact Or.inl ⟨w, hw, this.1, Nat.le_of_lt_succ this.2⟩
  by_cases hS : (stM a1 <<< (a1 - (mb (kd k) + 1))).testBit b = true
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hS
    obtain ⟨s', h4, h5⟩ := stM_ok hS.2
    exact Or.inr (Or.inl ⟨_, s', h4, h5, by omega⟩)
  right; right
  intro um hum key hk hk4 ht
  have h := umsOk_ok h hum
  rw [Nat.zero_add] at h
  have hU : (Nat.xor (dM k a1) (Nat.land (dM k a1) (Nat.lor (orM (fun w => rg (Nat.mod w 65536) (Nat.succ (Nat.div w 65536))) R)
      (Nat.shiftLeft (stM a1) (Nat.sub a1 (Nat.succ (mb (kd k)))))))).testBit b = true := by
    show (dM k a1 ^^^ (dM k a1 &&& (orM _ R ||| (stM a1 <<< (a1 - (mb (kd k) + 1)))))).testBit b = true
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, dM_ok hb hd, Bool.eq_false_iff.2 hB, Bool.eq_false_iff.2 hS]; rfl
  generalize Nat.xor (dM k a1) _ = U at h hU
  have hV : ((U >>> (b % 8)) &&& geo 675).testBit (8 * (b / 8)) = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show b % 8 + 8 * (b / 8) = b by omega, hU, (testBit_geo _ _).2 (by omega)]; rfl
  have hk16 : key ∈ keys16 := by
    have : ((List.range 32).all fun key => !decide (key % 4 ≤ 1) || decide (key ∈ keys16)) = true := by decide
    have := List.all_eq_true.1 this key (List.mem_range.2 hk)
    simpa [hk4] using this
  unfold resOk at h
  cases e : Nat.beq ((U >>> (b % 8)) &&& geo 675) 0 with
  | true => rw [Nat.eq_of_beq_eq_true e, Nat.zero_testBit] at hV; cases hV
  | false =>
    rw [e] at h
    exact keyOk_ok (keysOk_ok h hk16 ht) hV h1 h3

/-! ## All lines of one kind -/

/-- the lines a + 1 = 1001, ..., 1008 stand for all a ≥ 356 with the same residue -/
noncomputable def genOk (k g : Nat) (ums : List Nat) (L : List (List Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun R _ ih a1 => Bool.rec false (frc ih (Nat.add a1 1))
    (Bool.rec true (Bool.rec true (clOk k a1 ums R) (Nat.beq (Nat.mod a1 8) (Nat.mod g 8))) (Nat.ble 357 a1))) L

theorem genOk_ok {k g : Nat} {ums : List Nat} : ∀ {L : List (List Nat)} {a0 j : Nat}, genOk k g ums L a0 = true → j < L.length →
    357 ≤ a0 + j → (a0 + j) % 8 = g % 8 → clOk k (a0 + j) ums (L.getD j []) = true
  | [], _, _, _, h, _, _ => by simp at h
  | R :: L, a0, j, h, hj, h1, h2 => by
    have h := brec_eq.1 h
    cases j with
    | zero =>
      have h := h.1
      rw [Nat.ble_eq_true_of_le (show 357 ≤ a0 from h1), show Nat.beq (Nat.mod a0 8) (Nat.mod g 8) = true from by rw [Nat.beq_eq]; exact h2] at h
      exact h
    | succ j =>
      have h' := h.2
      rw [frc_eq] at h'
      have := genOk_ok (j := j) h' (by simpa using hj) (by show 357 ≤ a0 + 1 + j; omega) (by show (a0 + 1 + j) % 8 = _; rw [← h2]; congr 1; omega)
      rw [show a0 + (j + 1) = Nat.add a0 1 + j by show _ = a0 + 1 + j; omega]
      simpa using this

noncomputable def keyLnOk (y : KeyLine) : Bool :=
  Bool.rec (Bool.rec true (genOk y.1 y.2.1 y.2.2 (nthR baseT y.1) 0) (Nat.ble y.2.1 1008))
    (clOk y.1 y.2.1 y.2.2 (nthR (nthR baseT y.1) y.2.1)) (Nat.ble y.2.1 356)

noncomputable def kindOk (k : Nat) (Y : List (List KeyLine)) : Bool :=
  List.rec true (fun l _ r => Bool.rec false r (List.rec true (fun y _ r' => Bool.rec false r' (Bool.rec true (keyLnOk y) (Nat.beq y.1 k))) l)) Y

theorem kindOk_ok {k : Nat} : ∀ {Y : List (List KeyLine)}, kindOk k Y = true → ∀ l ∈ Y, ∀ y ∈ l, y.1 = k → keyLnOk y = true
  | [], _, l, hl => by simp at hl
  | l0 :: Y, h, l, hl => by
    have h := brec_eq.1 h
    rcases List.mem_cons.1 hl with rfl | hl
    · have key : ∀ l : List KeyLine, (List.rec true (fun y _ r' => Bool.rec false r' (Bool.rec true (keyLnOk y) (Nat.beq y.1 k))) l : Bool) = true →
          ∀ y ∈ l, y.1 = k → keyLnOk y = true := by
        intro l
        induction l with
        | nil => intro _ y hy; simp at hy
        | cons x l ih =>
          intro h y hy e
          have h := brec_eq.1 h
          rcases List.mem_cons.1 hy with rfl | hy
          · have h := h.1
            rw [show Nat.beq y.1 k = true from by rw [Nat.beq_eq]; exact e] at h; exact h
          · exact ih h.2 y hy e
      exact key l h.1
    · exact kindOk_ok h.2 l hl

end CubePlusC
