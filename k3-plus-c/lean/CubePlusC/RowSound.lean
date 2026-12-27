import CubePlusC.RowCheck
/-! # Gluing rows: the checker is right -/
namespace CubePlusC

theorem swap_object {K : Kind} (h2 : K.twoSided = true) (ha : K.α = 0) (hb : K.β = 0) {a b : Int} {p q : Elem}
    (P : HasObject K a b p q) : HasObject K a b (p.1, !p.2) (q.1, !q.2) := by
  rw [hasObject_iff] at P ⊢
  obtain ⟨l, h1, h3, h4, h5⟩ := P
  rw [exact_iff] at h1
  refine ⟨l.map fun e => (e.1, !e.2), exact_iff.2 ⟨?_, fun e => ?_⟩, ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (h1.1.imp fun {x y} h e => h ?_)
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    simp only at e1 e2
    exact Prod.ext e1 (by simpa using e2)
  · have s : ∀ e : Elem, InSet K a b (e.1, !e.2) ↔ InSet K a b e := by
      intro ⟨v, s⟩; unfold InSet; rw [ha, hb, h2]; cases s <;> simp
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (s x).2 ((h1.2 x).1 hx)
    · intro he; exact ⟨(e.1, !e.2), (h1.2 _).2 ((s e).2 he), by simp⟩
  · exact h3.map _ fun x y _ _ h => ⟨h.1, fun e => by have := h.2 e; simpa using this⟩
  · rw [List.head?_map, h4]; rfl
  · rw [List.getLast?_map, h5]; rfl

theorem rev_object {K : Kind} {a b : Int} {p q : Elem} (P : HasObject K a b p q) : HasObject K a b q p := by
  rw [hasObject_iff] at P ⊢
  obtain ⟨l, h1, h3, h4, h5⟩ := P
  rw [exact_iff] at h1
  exact ⟨l.reverse, exact_iff.2 ⟨(List.reverse_perm l).nodup_iff.2 h1.1, fun e => by rw [List.mem_reverse]; exact h1.2 e⟩,
    h3.reverse fun _ _ => Adj.symm, by rw [List.head?_reverse]; exact h5, by rw [List.getLast?_reverse]; exact h4⟩

/-- codes of ends that are small enough for the coding of the lifted ends -/
def Sm (c : Nat) : Prop := c < 500 ∨ (2048 ≤ c ∧ c < 2548)

/-- a lifted end as an element -/
def decY (Y : Nat) : Elem := if Y < 16384 then ((Y : Int) - 4096, false) else ((Y : Int) - 20480, true)

theorem lY_dec {K : Kind} (hK : K.Std) {i c : Nat} (hi : valid K i = true) (hc : Sm c) (ht : 2048 ≤ c → tO K i = true) :
    lift K i (dec 64 (hO K.h i) c) = decY (lY K i c) ∧
    lY K i c < 12288 + (if (decY (lY K i c)).2 then 16384 else 0) ∧ ((decY (lY K i c)).2 = true → K.twoSided = true) := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, -, -, -, -⟩ := hK
  simp only at k1
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hi, hv⟩ := hi
  rcases hc with hc | ⟨hc, hc'⟩
  · have hb : Nat.ble 2048 c = false := by
      cases h' : Nat.ble 2048 c with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true h'; omega
    rw [dec_lo (by omega)]
    unfold lY; rw [hb]
    rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;>
      simp [qO, sO, hO] at hv <;> simp [lift, qO, sO, hO, cL, decY] <;>
      (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> simp <;> omega
  · have hb : Nat.ble 2048 c = true := Nat.ble_eq_true_of_le hc
    obtain ⟨X, rfl⟩ : ∃ X, c = 2048 + X := ⟨c - 2048, by omega⟩
    have ht := ht (by omega)
    rw [dec_hi]
    unfold lY; rw [hb]
    rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;>
      simp [qO, sO, hO, tO] at hv ht <;> simp [lift, qO, sO, hO, cR, decY] <;>
      (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> simp <;> omega

theorem tY_dec {K : Kind} (hh : K.h ≤ 1) {c : Nat} (hc : Sm c) : dec 64 K.h c = decY (tY K c) := by
  rcases hc with hc | ⟨hc, hc'⟩
  · have hb : Nat.ble 2048 c = false := by
      cases h' : Nat.ble 2048 c with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true h'; omega
    rw [dec_lo (by omega)]; unfold tY decY; rw [hb]; simp only
    rw [if_pos (by omega)]; exact Prod.ext (by simp only; omega) rfl
  · have hb : Nat.ble 2048 c = true := Nat.ble_eq_true_of_le hc
    obtain ⟨X, rfl⟩ : ∃ X, c = 2048 + X := ⟨c - 2048, by omega⟩
    rw [dec_hi]; unfold tY decY; rw [hb]; simp only
    rw [if_neg (by omega)]; exact Prod.ext (by simp only; omega) rfl

theorem cubes_fold (l : List Nat) (M y : Nat) : (l.foldl (fun M k => M ||| (1 <<< (2 * k ^ 3 + 8192))) M).testBit y = true ↔
    M.testBit y = true ∨ ∃ k ∈ l, y = 2 * k ^ 3 + 8192 := by
  induction l generalizing M with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, testBit_ins]
    simp [or_assoc]

theorem testBit_cubes0 {y : Nat} (h : cubes0.testBit y = true) : ∃ k : Nat, k < 16 ∧ y = 2 * k ^ 3 + 8192 := by
  unfold cubes0 at h
  rw [cubes_fold] at h
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, List.mem_range.1 hk, e⟩

theorem testBit_of_shift {M y : Nat} (h : Nat.beq (Nat.mod (Nat.shiftRight M y) 2) 1 = true) : M.testBit y = true := by
  have h : (M >>> y) % 2 = 1 := Nat.eq_of_beq_eq_true h
  rw [show y = y + 0 from rfl, ← Nat.testBit_shiftRight, Nat.testBit_zero]; simp [h]

attribute [local irreducible] cubes0

/-- the test at a joint -/
theorem cubeB_adj {K : Kind} {Y Z : Nat} (h : cubeB K (Y + Z) = true)
    (h1 : Y < 12288 + (if (decY Y).2 then 16384 else 0) ∧ ((decY Y).2 = true → K.twoSided = true))
    (h2 : Z < 12288 + (if (decY Z).2 then 16384 else 0) ∧ ((decY Z).2 = true → K.twoSided = true)) :
    Adj K.twoSided (decY Y) (decY Z) := by
  have h := testBit_of_shift h
  unfold cubesOf at h
  have c3 : ∀ k : Nat, ((k ^ 3 : Nat) : Int) = (k : Int) ^ 3 := fun k => Int.natCast_pow k 3
  have b3 : ∀ k : Nat, k < 16 → k ^ 3 ≤ 3375 := fun k hk => Nat.pow_le_pow_left (show k ≤ 15 by omega) 3
  have sY : (decY Y).2 = decide (¬ Y < 16384) := by unfold decY; split <;> simp [*]
  have sZ : (decY Z).2 = decide (¬ Z < 16384) := by unfold decY; split <;> simp [*]
  rw [sY] at h1; rw [sZ] at h2
  cases ht : K.twoSided with
  | false =>
    rw [ht] at h h1 h2; simp only at h
    obtain ⟨k, hk, e⟩ := testBit_cubes0 h
    have y1 : Y < 16384 := by
      by_cases y1 : Y < 16384
      · exact y1
      · have := h1.2 (by simp [y1]); cases this
    have z1 : Z < 16384 := by
      by_cases z1 : Z < 16384
      · exact z1
      · have := h2.2 (by simp [z1]); cases this
    refine ⟨⟨k, ?_⟩, by simp⟩
    unfold decY; rw [if_pos y1, if_pos z1, ← c3]; simp only; omega
  | true =>
    rw [ht] at h
    have h : (cubes0 <<< 16384).testBit (Y + Z) = true := h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, hk, e⟩ := testBit_cubes0 h.2
    have := b3 k hk
    have a1 := h1.1; have a2 := h2.1
    by_cases y1 : Y < 16384 <;> by_cases z1 : Z < 16384 <;> simp [y1, z1] at a1 a2
    · omega
    · refine ⟨⟨k, ?_⟩, ?_⟩ <;> unfold decY <;> rw [if_pos y1, if_neg z1] <;> simp only
      · rw [← c3]; omega
      · simp
    · refine ⟨⟨k, ?_⟩, ?_⟩ <;> unfold decY <;> rw [if_neg y1, if_pos z1] <;> simp only
      · rw [← c3]; omega
      · simp
    · omega

theorem shr_add {r : Nat} (hr : r < 4294967296) (q n : Nat) : (r + 4294967296 * q) >>> (32 + n) = q >>> n := by
  have : (r + 4294967296 * q) >>> 32 = q := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.shiftRight_add, this]

theorem pk_get : ∀ {l : List (Nat × Nat)} {j : Nat}, (∀ e ∈ l, e.1 < 65536 ∧ e.2 < 65536) →
    (pk l >>> (32 * j)) % 4294967296 = 0 ∨ ∃ e ∈ l, (pk l >>> (32 * j)) % 4294967296 = e.1 + 65536 * e.2
  | [], j, _ => by left; show (0 >>> (32 * j)) % _ = 0; rw [Nat.zero_shiftRight]
  | e :: l, j, h => by
    have he := h e (by simp)
    have ex : pk (e :: l) = e.1 + 65536 * e.2 + 4294967296 * pk l := by
      show e.1 + (e.2 <<< 16) + (pk l <<< 32) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
    cases j with
    | zero => right; refine ⟨e, by simp, ?_⟩; rw [Nat.mul_zero, Nat.shiftRight_zero, ex]; omega
    | succ j =>
      have : pk (e :: l) >>> (32 * (j + 1)) = pk l >>> (32 * j) := by
        rw [show 32 * (j + 1) = 32 + 32 * j by omega, ex]; exact shr_add (by omega) _ _
      rw [this]
      rcases pk_get (l := l) (j := j) (fun e he => h e (List.mem_cons_of_mem _ he)) with h' | ⟨e', h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ h1, h2⟩

section
variable {mm : Nat → Nat → List (Nat × Nat)} {K : Kind} {a1 t : Nat}

/-- what the checker knows about a piece with the key `key` and the codes x, y of its ends -/
def TV (mm : Nat → Nat → List (Nat × Nat)) (K : Kind) (a1 t key x y : Nat) : Prop :=
  key < 32 ∧ ((key % 4 = 2 ∧ x = 64 ∧ y = 64) ∨ (key % 4 = 3 ∧ x = 2112 ∧ y = 2112) ∨
    (key % 4 ≤ 1 ∧ ∃ e ∈ mm (knO K a1 t key) (anO K a1 key), (x, y) = e ∨ (y, x) = e ∨
      (swOk K a1 t key = true ∧ ((x, y) = (e.1 ^^^ 2048, e.2 ^^^ 2048) ∨ (y, x) = (e.1 ^^^ 2048, e.2 ^^^ 2048)))))

theorem tabP_get (hs : ∀ k a, ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2) {key j w : Nat}
    (hw : w = (tabP mm K a1 t key >>> (32 * j)) % 4294967296) :
    w = 0 ∨ (key % 4 = 2 ∧ w = 64 + 65536 * 64) ∨ (key % 4 = 3 ∧ w = 2112 + 65536 * 2112) ∨
      (key % 4 ≤ 1 ∧ ∃ e ∈ mm (knO K a1 t key) (anO K a1 key), w = e.1 + 65536 * e.2) := by
  have zz : ∀ n : Nat, n < 4294967296 → (n >>> (32 * j)) % 4294967296 = 0 ∨ (n >>> (32 * j)) % 4294967296 = n := by
    intro n hn
    cases j with
    | zero => right; rw [Nat.mul_zero, Nat.shiftRight_zero]; omega
    | succ j =>
      left
      rw [show 32 * (j + 1) = 32 + 32 * j by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 32,
        Nat.div_eq_of_lt hn, Nat.zero_shiftRight]
  unfold tabP at hw
  cases h1 : Nat.ble (key % 4) 1 with
  | true =>
    have h1' := Nat.le_of_ble_eq_true h1
    rw [h1] at hw; simp only [frc_eq] at hw
    rcases pk_get (l := mm (knO K a1 t key) (anO K a1 key)) (j := j) (fun e he => by
      have := hs _ _ e he; unfold Sm at this; omega) with h | ⟨e, he, h⟩
    · left; rw [hw, h]
    · exact Or.inr (Or.inr (Or.inr ⟨h1', e, he, by rw [hw, h]⟩))
  | false =>
    have h1' : ¬ key % 4 ≤ 1 := fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1
    rw [h1] at hw; simp only at hw
    cases h2 : Nat.beq (key % 4) 2 with
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      rw [h2] at hw; simp only at hw
      rcases zz 4194368 (by omega) with h | h
      · left; omega
      · right; left; omega
    | false =>
      have h2' := Nat.ne_of_beq_eq_false h2
      rw [h2] at hw; simp only at hw
      rcases zz 138414144 (by omega) with h | h
      · left; omega
      · right; right; left; omega

theorem xor_xor (a : Nat) : a ^^^ 2048 ^^^ 2048 = a := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- one step of the walk -/
theorem pc_sound (hs : ∀ k a, ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2) {key : Nat} (hk : key < 32) {J ih W M s j w}
    (hw : w = (tabP mm K a1 t key >>> (32 * j)) % 4294967296) (h : pc K a1 t key J ih W M s w = true) :
    ∃ x y, TV mm K a1 t key x y ∧ M.testBit key = false ∧ J (lY K (key / 4) x) = true ∧
      ih W (fun z => cubeB K (lY K (key / 4) y + z)) (lY K (key / 4) y) (M ||| (1 <<< key)) = true := by
  obtain ⟨h0, h⟩ := brec_eq.1 h
  have hM := testBit_of_land (Nat.eq_of_beq_eq_true h0)
  have p1 : ∀ x y, pc1 K (key / 4) J ih W (Nat.lor M (Nat.shiftLeft 1 key)) x y = true → 1 ≤ x % 2048 ∧
      J (lY K (key / 4) x) = true ∧
      ih W (fun z => cubeB K (lY K (key / 4) y + z)) (lY K (key / 4) y) (M ||| (1 <<< key)) = true := by
    intro x y h
    obtain ⟨a, h⟩ := brec_eq.1 h
    obtain ⟨b, h⟩ := brec_eq.1 h
    exact ⟨Nat.le_of_ble_eq_true a, b, h⟩
  have g := tabP_get (K := K) (a1 := a1) (t := t) hs hw
  have sm : ∀ e ∈ mm (knO K a1 t key) (anO K a1 key), e.1 < 65536 ∧ e.2 < 65536 := by
    intro e he; have := hs _ _ e he; unfold Sm at this; omega
  have hd : w >>> 16 = w / 65536 := Nat.shiftRight_eq_div_pow w 16
  cases h64 : Nat.beq (Nat.land s 64) 0 with
  | true =>
    rw [h64] at h; simp only at h
    have fin : ∀ x y, ((x, y) = (w % 65536, w / 65536) ∨ (y, x) = (w % 65536, w / 65536)) → 1 ≤ x % 2048 → TV mm K a1 t key x y := by
      intro x y hxy hx
      refine ⟨hk, ?_⟩
      rcases g with g | ⟨g1, g⟩ | ⟨g1, g⟩ | ⟨g1, e, he, g⟩
      · rw [g] at hxy; simp at hxy; omega
      · left; rw [g] at hxy; simp at hxy; omega
      · right; left; rw [g] at hxy; simp at hxy; omega
      · have := sm e he
        have e1 : w % 65536 = e.1 := by omega
        have e2 : w / 65536 = e.2 := by omega
        rw [e1, e2] at hxy
        exact Or.inr (Or.inr ⟨g1, e, he, hxy.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    cases h32 : Nat.beq (Nat.land s 32) 0 with
    | true =>
      rw [h32] at h
      obtain ⟨a, b, c⟩ := p1 _ _ h
      exact ⟨_, _, fin _ _ (Or.inl (by rw [← hd]; rfl)) a, hM, b, c⟩
    | false =>
      rw [h32] at h
      obtain ⟨a, b, c⟩ := p1 _ _ h
      exact ⟨_, _, fin _ _ (Or.inr (by rw [← hd]; rfl)) a, hM, b, c⟩
  | false =>
    rw [h64] at h; simp only at h
    obtain ⟨sw, h⟩ := brec_eq.1 h
    have hm : key % 4 ≤ 1 := by
      unfold swOk at sw
      cases h1 : Nat.ble (key % 4) 1 with
      | true => exact Nat.le_of_ble_eq_true h1
      | false => rw [h1] at sw; cases sw
    have fin : ∀ x y, ((x, y) = ((w % 65536) ^^^ 2048, (w / 65536) ^^^ 2048) ∨ (y, x) = ((w % 65536) ^^^ 2048, (w / 65536) ^^^ 2048)) →
        1 ≤ x % 2048 → TV mm K a1 t key x y := by
      intro x y hxy hx
      refine ⟨hk, ?_⟩
      rcases g with g | ⟨g1, g⟩ | ⟨g1, g⟩ | ⟨g1, e, he, g⟩
      · rw [g] at hxy; simp at hxy; omega
      · omega
      · omega
      · have := sm e he
        have e1 : w % 65536 = e.1 := by omega
        have e2 : w / 65536 = e.2 := by omega
        rw [e1, e2] at hxy
        exact Or.inr (Or.inr ⟨g1, e, he, Or.inr (Or.inr ⟨sw, hxy⟩)⟩)
    cases h32 : Nat.beq (Nat.land s 32) 0 with
    | true =>
      rw [h32] at h
      obtain ⟨a, b, c⟩ := p1 _ _ h
      exact ⟨_, _, fin _ _ (Or.inl (by rw [← hd]; rfl)) a, hM, b, c⟩
    | false =>
      rw [h32] at h
      obtain ⟨a, b, c⟩ := p1 _ _ h
      exact ⟨_, _, fin _ _ (Or.inr (by rw [← hd]; rfl)) a, hM, b, c⟩

/-- the tests at the joints -/
def Chain (K : Kind) (E : Nat) : (Nat → Bool) → Nat → List (Nat × Nat × Nat) → Prop
  | _, Y, [] => Y = E
  | J, _, P :: r => J (lY K (P.1 / 4) P.2.1) = true ∧
      Chain K E (fun z => cubeB K (lY K (P.1 / 4) P.2.2 + z)) (lY K (P.1 / 4) P.2.2) r

theorem rwk_sound (hs : ∀ k a, ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2) {um E : Nat} : ∀ {n W : Nat} {J : Nat → Bool} {Y M : Nat},
    rwk mm K a1 t um E n W J Y M = true → ∃ (Ps : List (Nat × Nat × Nat)) (M' : Nat), Ps.length = n ∧
      (∀ P ∈ Ps, TV mm K a1 t P.1 P.2.1 P.2.2) ∧ (Ps.map (·.1)).Nodup ∧ (∀ P ∈ Ps, M.testBit P.1 = false) ∧
      (∀ k, M'.testBit k = true ↔ k ∈ Ps.map (·.1) ∨ M.testBit k = true) ∧ covOk K a1 um M' = true ∧ Chain K E J Y Ps
  | 0, W, J, Y, M, h => by
    obtain ⟨h1, h2⟩ := brec_eq.1 h
    exact ⟨[], M, rfl, by simp, by simp, by simp, by simp, h2, Nat.eq_of_beq_eq_true h1⟩
  | n + 1, W, J, Y, M, h => by
    have h : frc (fun key => pc K a1 t key J (rwk mm K a1 t um E n) (Nat.shiftRight W 16) M (Nat.mod W 65536)
      (Nat.mod (Nat.shiftRight (tabP mm K a1 t key) (Nat.mul 32 (Nat.shiftRight (Nat.mod W 65536) 7))) 4294967296)) (Nat.mod W 32) = true := h
    rw [frc_eq] at h
    obtain ⟨x, y, tv, hM, hJ, h⟩ := pc_sound hs (Nat.mod_lt _ (by omega)) rfl h
    obtain ⟨Ps, M', h1, h2, h3, h4, h5, h6, h7⟩ := rwk_sound hs h
    have key : ∀ P ∈ Ps, M.testBit P.1 = false ∧ P.1 ≠ W % 32 := by
      intro P hP
      have := h4 P hP
      rw [← Bool.not_eq_true, testBit_ins] at this
      exact ⟨by simpa using fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    refine ⟨(W % 32, x, y) :: Ps, M', by simp [h1], ?_, ?_, ?_, ?_, h6, hJ, h7⟩
    · intro P hP
      rcases List.mem_cons.1 hP with rfl | hP
      · exact tv
      · exact h2 P hP
    · refine List.nodup_cons.2 ⟨fun hm => ?_, h3⟩
      obtain ⟨P, hP, e⟩ := List.mem_map.1 hm
      exact (key P hP).2 e
    · intro P hP
      rcases List.mem_cons.1 hP with rfl | hP
      · exact hM
      · exact (key P hP).1
    · intro k
      rw [h5, testBit_ins, List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

end

end CubePlusC
