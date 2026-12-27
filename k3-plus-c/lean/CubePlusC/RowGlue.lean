import CubePlusC.RowSound
/-! # A checked gluing row gives an object, if the pieces exist (Lemma 6) -/
namespace CubePlusC

/-- the row was checked for a1; it is used for a1' -/
def Rel (a1 a1' : Nat) : Prop := a1 = a1' ∨ (a1 % 8 = a1' % 8 ∧ 16 ≤ a1 ∧ 16 ≤ a1')

section
variable {K : Kind} {a1 a1' t : Nat}

theorem rel_ch (h : Rel a1 a1') (i : Nat) : chK K i a1 t = chK K i a1' t ∧ (cA K i a1 = 1 ↔ cA K i a1' = 1) ∧
    (1 ≤ cA K i a1 ↔ 1 ≤ cA K i a1') ∧ (1 ≤ cA2 K i a1 ↔ 1 ≤ cA2 K i a1') := by
  rcases h with rfl | ⟨h1, h2, h3⟩
  · simp
  · unfold chK cA cA2
    generalize (K.h + qO K.h i) / 2 + 7 - 4 * hO K.h i - _ = u
    generalize 7 - (qO K.h i - K.h) / 2 - 4 * hO K.h i - _ = w
    refine ⟨?_, by omega, by omega, by omega⟩
    rw [show (a1 + u) / 8 - (a1 + w) / 8 = (a1' + u) / 8 - (a1' + w) / 8 by omega]

theorem rel_co (h : Rel a1 a1') (i : Nat) : coK K i a1 t = coK K i a1' t := by
  obtain ⟨h1, h2, -, -⟩ := rel_ch (K := K) (t := t) h i
  have h1 := congrArg Kind.α h1
  simp only [chK] at h1
  unfold coK
  have : Nat.beq (cA K i a1) 1 = Nat.beq (cA K i a1') 1 := by
    cases h3 : Nat.beq (cA K i a1) 1 with
    | true => rw [h2.1 (Nat.eq_of_beq_eq_true h3)]; rfl
    | false =>
      cases h4 : Nat.beq (cA K i a1') 1 with
      | true => rw [h2.2 (Nat.eq_of_beq_eq_true h4)] at h3; cases h3
      | false => rfl
  rw [this, h1]

theorem rel_cov (h : Rel a1 a1') {S : List Nat} {i : Nat} (c : Cov K a1 S i) : Cov K a1' S i := by
  obtain ⟨-, -, h3, h4⟩ := rel_ch (K := K) (t := 0) h i
  unfold Cov at c ⊢; rw [← h3, ← h4]; exact c

/-- the kinds with the numbers from the tables are the kinds of the smaller sets -/
theorem kd_kn0 (hK : K.Std) {i : Nat} (hi : valid K i = true) : kd (kn0 K a1 t i) = chK K i a1 t := by
  obtain ⟨c1, c2, c3, c4⟩ := ch_le hK hi a1 t
  unfold kn0 chK
  refine kd_kN ?_ (by omega) (by omega) ?_ (by simp)
  · unfold hO; cases K.h with
    | zero => simp only; split <;> simp
    | succ n => simp
  · intro ht
    obtain ⟨h, two, α, β, cored⟩ := K
    obtain ⟨k1, k2, k3, k4, -⟩ := hK
    simp only at k1 k2 k3 k4
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hi, hv⟩ := hi
    unfold cA cA2 cB cB2
    rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;>
      simp [qO, sO, hO, tO] at hv ht k4 ⊢ <;> omega

theorem one_ab (hK : K.Std) {i : Nat} (hi : valid K i = true) (ht : tO K i = false) :
    cA K i a1 - cA2 K i a1 = 0 ∧ cB2 K i t - cB K i t = 0 := by
  have h := kd_kn0 (a1 := a1) (t := t) hK hi
  have s := kd_std (kn0 K a1 t i)
  rw [h] at s; exact s.one ht

theorem kd_kn1 (hK : K.Std) {i : Nat} (hi : valid K i = true) : kd (kn1 K a1 t i) = coK K i a1 t := by
  obtain ⟨c1, c2, c3, c4⟩ := ch_le hK hi a1 t
  have o := one_ab (a1 := a1) (t := t) hK hi
  unfold kn1 coK
  cases Nat.beq (cA K i a1) 1 with
  | true => exact kd_kN (Or.inl rfl) (by omega) (by omega) (fun h => ⟨rfl, (o h).2⟩) (by simp)
  | false => exact kd_kN (Or.inl rfl) (by omega) (by omega) o (by simp)

set_option maxRecDepth 100000 in
theorem xor_code : ∀ c, c < 4096 → c ^^^ 2048 = if c < 2048 then c + 2048 else c - 2048 := by
  have : ((List.range 4096).all fun c => c ^^^ 2048 == if c < 2048 then c + 2048 else c - 2048) = true := by decide +kernel
  intro c hc; simpa using List.all_eq_true.1 this c (List.mem_range.2 hc)

theorem sm_xor {c : Nat} (h : Sm c) : Sm (c ^^^ 2048) := by
  rw [xor_code c (by unfold Sm at h; omega)]; unfold Sm at *; split <;> omega

theorem dec_xor {c h : Nat} (hc : Sm c) : dec 64 h (c ^^^ 2048) = ((dec 64 h c).1, !(dec 64 h c).2) := by
  rw [xor_code c (by unfold Sm at hc; omega)]
  rcases hc with hc | hc
  · rw [if_pos (by omega), Nat.add_comm, dec_hi, dec_lo (by omega)]; rfl
  · obtain ⟨X, rfl⟩ : ∃ X, c = 2048 + X := ⟨c - 2048, by omega⟩
    rw [if_neg (by omega), dec_hi, dec_lo (by omega), Nat.add_sub_cancel_left]; rfl

/-- `covOk` gives `Cov` for all classes -/
theorem covOk_sound {um M : Nat} (h : covOk K a1 um M = true) {S : List Nat} (hS : ∀ k, M.testBit k = true ↔ k ∈ S) :
    (∀ k ∈ S, um.testBit k = true) ∧ ∀ i, i < 8 → Cov K a1 S i := by
  obtain ⟨h7, h⟩ := brec_eq.1 h
  obtain ⟨h6, h⟩ := brec_eq.1 h
  obtain ⟨h5, h⟩ := brec_eq.1 h
  obtain ⟨h4, h⟩ := brec_eq.1 h
  obtain ⟨h3, h⟩ := brec_eq.1 h
  obtain ⟨h2, h⟩ := brec_eq.1 h
  obtain ⟨h1, h⟩ := brec_eq.1 h
  obtain ⟨h0, h⟩ := brec_eq.1 h
  have hu : M ||| um = um := Nat.eq_of_beq_eq_true h
  have f1 : ∀ i f, fOk K a1 i f = true → (f = 1 ∧ fU K i = true) ∨ f = fC K a1 i := by
    intro i f h
    unfold fOk at h
    cases hf : Nat.beq f 1 with
    | true => rw [hf] at h; exact Or.inl ⟨Nat.eq_of_beq_eq_true hf, h⟩
    | false => rw [hf] at h; exact Or.inr (Nat.eq_of_beq_eq_true h)
  refine ⟨?_, ?_⟩
  · intro k hk; rw [← hu, Nat.testBit_or, (hS k).2 hk]; rfl
  · have gen : ∀ i, i < 8 → (∃ f, f < 16 ∧ fOk K a1 i f = true ∧ ∀ m, m < 4 → M.testBit (4 * i + m) = f.testBit m) → Cov K a1 S i := by
      rintro i hi ⟨f, hf16, hf, hb⟩
      have m0 := hb 0 (by omega); have m1 := hb 1 (by omega); have m2 := hb 2 (by omega); have m3 := hb 3 (by omega)
      have e : ∀ m, 4 * i + m ∈ S ↔ M.testBit (4 * i + m) = true := fun m => (hS _).symm
      have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
      rw [Nat.add_zero] at m0 e0
      unfold Cov
      rcases f1 i f hf with ⟨rfl, hu⟩ | rfl
      · right; left
        unfold fU at hu
        rw [Bool.and_eq_true] at hu
        have s0 : (1 : Nat).testBit 0 = true := rfl
        have s1 : (1 : Nat).testBit 1 = false := rfl
        have s2 : (1 : Nat).testBit 2 = false := rfl
        have s3 : (1 : Nat).testBit 3 = false := rfl
        rw [e0, e1, e2, e3, m0, m1, m2, m3, s0, s1, s2, s3]
        refine ⟨hu.1, ?_, rfl, by simp, by simp, by simp⟩
        rintro ⟨h1, rfl⟩; have := hu.2; rw [h1] at this; cases this
      · unfold fC at m0 m1 m2 m3 hf16
        have bit : ∀ (v : Nat), v = 0 ∨ v = 2 ∨ v = 6 ∨ v = 14 → v.testBit 0 = false ∧
            (v.testBit 1 = true ↔ v ≠ 0) ∧ (v.testBit 2 = true ↔ v = 6 ∨ v = 14) ∧ (v.testBit 3 = true ↔ v = 14) := by
          rintro v (rfl | rfl | rfl | rfl) <;> decide
        rw [e0, e1, e2, e3, m0, m1, m2, m3]
        cases hv : valid K i with
        | false =>
          left
          rw [hv] at m0 m1 m2 m3
          refine ⟨rfl, fun m hm => ?_⟩
          rw [e m, hb m hm]
          unfold fC; rw [hv]; simp
        | true =>
          right; right
          rw [hv] at hf16
          simp only at hf16 ⊢
          split at hf16
          · rename_i hO0 hcA
            have hcA := Nat.le_of_ble_eq_true hcA
            split at hf16
            · rename_i hc
              rw [Bool.and_eq_true, Nat.beq_eq] at hc
              obtain ⟨b0, b1, b2, b3⟩ := bit 2 (by omega)
              rw [b0, b1, b2, b3]
              refine ⟨trivial, hO0, hcA, by simp, by simp, ?_, ?_⟩
              · constructor
                · intro h; omega
                · intro h; exact absurd hc h
              · constructor
                · intro h; omega
                · intro h; exact absurd hc h.1
            · rename_i hc0
              have hc : ¬ (K.cored = true ∧ i = 0) := by
                rintro ⟨h1, rfl⟩; rw [h1] at hc0; cases hc0
              split at hf16
              · rename_i h3
                rw [Bool.and_eq_true] at h3
                obtain ⟨b0, b1, b2, b3⟩ := bit 14 (by omega)
                rw [b0, b1, b2, b3]
                exact ⟨trivial, hO0, hcA, by simp, by simp, ⟨fun _ => hc, fun _ => by omega⟩,
                  ⟨fun _ => ⟨hc, h3.1, Nat.le_of_ble_eq_true h3.2⟩, fun _ => rfl⟩⟩
              · rename_i h3
                obtain ⟨b0, b1, b2, b3⟩ := bit 6 (by omega)
                rw [b0, b1, b2, b3]
                refine ⟨trivial, hO0, hcA, by simp, by simp, ⟨fun _ => hc, fun _ => by omega⟩, ⟨fun h => by omega, fun h => ?_⟩⟩
                rw [h.2.1, Nat.ble_eq_true_of_le h.2.2] at h3; cases h3
          · omega
    have low : ∀ j : Nat, ∀ m, m < 4 → M.testBit (j + m) = ((M >>> j) % 16).testBit m := by
      intro j m hm
      rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [hm]
    have md : ∀ x : Nat, x % 16 < 16 := fun x => Nat.mod_lt _ (by omega)
    intro i hi
    refine gen i hi ?_
    rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, md _, h0, low 0⟩
    · exact ⟨_, md _, h1, low 4⟩
    · exact ⟨_, md _, h2, low 8⟩
    · exact ⟨_, md _, h3, low 12⟩
    · exact ⟨_, md _, h4, low 16⟩
    · exact ⟨_, md _, h5, low 20⟩
    · exact ⟨_, md _, h6, low 24⟩
    · exact ⟨_, md _, h7, low 28⟩

/-- the pieces exist: for every key 4i + m, m ≤ 1, that occurs in `um`, all members of the list are ends of objects -/
def Parts (mm : Nat → Nat → List (Nat × Nat)) (K : Kind) (a1 a1' t um : Nat) (b : Int) : Prop :=
  ∀ key, key < 32 → key % 4 ≤ 1 → um.testBit key = true → ∀ e ∈ mm (knO K a1 t key) (anO K a1 key),
    HasObject (kd (knO K a1 t key)) ((anO K a1' key : Int) - 1) (b / 8 + cB K (key / 4) t - 1)
      (en (kd (knO K a1 t key)) e.1) (en (kd (knO K a1 t key)) e.2)

theorem hO_kn (hK : K.Std) {key : Nat} (hi : valid K (key / 4) = true) (h : key % 4 = 1 → hO K.h (key / 4) = 0) (hm : key % 4 ≤ 1) :
    (kd (knO K a1 t key)).h = hO K.h (key / 4) ∧ (kd (knO K a1 t key)).twoSided = tO K (key / 4) := by
  unfold knO
  cases hb : Nat.beq (key % 4) 0 with
  | true => simp only; rw [kd_kn0 hK hi]; exact ⟨rfl, rfl⟩
  | false =>
    have : key % 4 = 1 := by have := Nat.ne_of_beq_eq_false hb; omega
    simp only; rw [kd_kn1 hK hi, h this]
    unfold coK; split <;> exact ⟨rfl, rfl⟩

/-- what we know about the ends and the elements of one piece -/
structure PieceOk (K : Kind) (a1 : Nat) (b : Int) (t key x y : Nat) (l : List Elem) : Prop where
  i : key / 4 < 8
  val : valid K (key / 4) = true
  ok : Piece.Ok K a1 b t ⟨key / 4, key % 4, l⟩
  link : Linked (Adj (tO K (key / 4))) l
  head : l.head? = some (dec 64 (hO K.h (key / 4)) x)
  last : l.getLast? = some (dec 64 (hO K.h (key / 4)) y)
  sx : Sm x
  sy : Sm y
  tx : 2048 ≤ x → tO K (key / 4) = true
  ty : 2048 ≤ y → tO K (key / 4) = true

theorem piece_ok {mm : Nat → Nat → List (Nat × Nat)} (hs : ∀ k a, ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2) (hK : K.Std) (hr : Rel a1 a1')
    {um : Nat} {b : Int} (hp : Parts mm K a1 a1' t um b) {S : List Nat} (hu : ∀ k ∈ S, um.testBit k = true)
    (hc : ∀ i, i < 8 → Cov K a1 S i) {key x y : Nat} (hkS : key ∈ S) (tv : TV mm K a1 t key x y) :
    ∃ l, PieceOk K a1' b t key x y l := by
  obtain ⟨hk, tv⟩ := tv
  have hi : key / 4 < 8 := by omega
  have ek : 4 * (key / 4) + key % 4 = key := by omega
  have cv := hc _ hi
  have ek' : ∀ m, key % 4 = m → 4 * (key / 4) + m = key := by omega
  -- the class exists; in the modes 1, 2, 3 the set contains 0
  have info : valid K (key / 4) = true ∧ (key % 4 ≠ 0 → hO K.h (key / 4) = 0 ∧ 1 ≤ cA K (key / 4) a1) ∧
      (key % 4 = 3 → tO K (key / 4) = true) := by
    rcases cv with c | c | c
    · exact absurd (by rw [ek]; exact hkS) (c.2 (key % 4) (by omega))
    · refine ⟨c.1, fun h => ?_, fun h => ?_⟩
      · have : key % 4 = 1 ∨ key % 4 = 2 ∨ key % 4 = 3 := by omega
        rcases this with h | h | h
        · exact absurd (by rw [ek' 1 h]; exact hkS) c.2.2.2.1
        · exact absurd (by rw [ek' 2 h]; exact hkS) c.2.2.2.2.1
        · exact absurd (by rw [ek' 3 h]; exact hkS) c.2.2.2.2.2
      · exact absurd (by rw [ek' 3 h]; exact hkS) c.2.2.2.2.2
    · exact ⟨c.1, fun _ => ⟨c.2.1, c.2.2.1⟩, fun h => (c.2.2.2.2.2.2.1 (by rw [ek' 3 h]; exact hkS)).2.1⟩
  obtain ⟨hv, hz, h3⟩ := info
  rcases tv with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, e, he, hxy⟩
  · obtain ⟨z1, z2⟩ := hz (by omega)
    refine ⟨[(0, false)], hi, hv, ⟨by simp, Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))⟩, trivial, ?_, ?_, Or.inl (by omega), Or.inl (by omega),
      by omega, by omega⟩ <;> rw [z1] <;> rfl
  · obtain ⟨z1, z2⟩ := hz (by omega)
    refine ⟨[(0, true)], hi, hv, ⟨by simp, Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))⟩, trivial, ?_, ?_, Or.inr (by omega), Or.inr (by omega),
      fun _ => h3 m, fun _ => h3 m⟩ <;> rw [z1] <;> rfl
  · -- an object from the list of members
    obtain ⟨kh, k2⟩ := hO_kn (a1 := a1) (t := t) hK hv (fun h => (hz (by omega)).1) m
    have O := hp key hk m (hu key hkS) e he
    have se := hs _ _ e he
    unfold en at O
    rw [kh] at O
    have fin : ∀ x y, Sm x → Sm y → HasObject (kd (knO K a1 t key)) ((anO K a1' key : Int) - 1) (b / 8 + cB K (key / 4) t - 1)
        (dec 64 (hO K.h (key / 4)) x) (dec 64 (hO K.h (key / 4)) y) → ∃ l, PieceOk K a1' b t key x y l := by
      intro x y sx sy O
      rw [hasObject_iff] at O
      obtain ⟨l, h1, h2, h4, h5⟩ := O
      rw [k2] at h2
      have mx := (h1.mem _).1 (List.mem_of_head? h4)
      have my := (h1.mem _).1 (List.mem_of_getLast? h5)
      have side : ∀ c, 2048 ≤ c → (dec 64 (hO K.h (key / 4)) c).2 = true := by
        intro c hc
        obtain ⟨X, rfl⟩ : ∃ X, c = 2048 + X := ⟨c - 2048, by omega⟩
        rw [dec_hi]
      refine ⟨l, hi, hv, ⟨h1.nodup, ?_⟩, h2, h4, h5, sx, sy, fun h => k2 ▸ mx.2.1 (side x h), fun h => k2 ▸ my.2.1 (side y h)⟩
      have hm : key % 4 = 0 ∨ key % 4 = 1 := by omega
      rcases hm with hm | hm
      · refine Or.inl ⟨hm, fun e => ?_⟩
        rw [h1.mem]
        unfold knO anO InCh
        rw [hm]
        show InSet (kd (kn0 K a1 t (key / 4))) _ _ e ↔ _
        rw [kd_kn0 hK hv, (rel_ch (K := K) (t := t) hr (key / 4)).1]
      · refine Or.inr (Or.inl ⟨hm, fun e => ?_⟩)
        obtain ⟨z1, z2⟩ := hz (by omega)
        rw [h1.mem]
        unfold knO anO
        rw [hm]
        show InSet (kd (kn1 K a1 t (key / 4))) _ _ e ↔ _
        rw [kd_kn1 hK hv, rel_co (K := K) (t := t) hr (key / 4)]
        exact core_iff hK hv z1 ((rel_ch (K := K) (t := t) hr (key / 4)).2.2.1.1 z2) e
    rcases hxy with h | h | ⟨sw, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact fin _ _ se.1 se.2 O
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact fin _ _ se.2 se.1 (rev_object O)
    · have sab : (kd (knO K a1 t key)).twoSided = true ∧ (kd (knO K a1 t key)).α = 0 ∧ (kd (knO K a1 t key)).β = 0 := by
        unfold swOk at sw
        rw [Nat.ble_eq_true_of_le m] at sw
        simp only at sw
        generalize kd (knO K a1 t key) = Q at sw
        obtain ⟨h, two, α, β, cored⟩ := Q
        cases two with
        | false => cases sw
        | true => have : α + β = 0 := Nat.eq_of_beq_eq_true sw; exact ⟨rfl, by simp only; omega, by simp only; omega⟩
      have O' := swap_object sab.1 sab.2.1 sab.2.2 O
      rw [← dec_xor se.1, ← dec_xor se.2] at O'
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact fin _ _ (sm_xor se.1) (sm_xor se.2) O'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact fin _ _ (sm_xor se.2) (sm_xor se.1) (rev_object O')

/-- the pieces of a chain, one after another -/
theorem chain_glue (hK : K.Std) {b : Int} {E : Nat} : ∀ {Ps : List (Nat × Nat × Nat)} {J : Nat → Bool} {Y : Nat},
    Chain K E J Y Ps → (∀ P ∈ Ps, ∃ l, PieceOk K a1' b t P.1 P.2.1 P.2.2 l) →
    ∃ Qs : List Piece, (Qs.map fun Q => 4 * Q.i + Q.m) = Ps.map (·.1) ∧ (∀ Q ∈ Qs, Q.i < 8 ∧ Q.Ok K a1' b t) ∧
      Linked (Adj K.twoSided) (glued K Qs) ∧
      (Ps = [] → Y = E ∧ Qs = []) ∧
      (Ps ≠ [] → (∃ Z, J Z = true ∧ (Z < 12288 + (if (decY Z).2 then 16384 else 0) ∧ ((decY Z).2 = true → K.twoSided = true)) ∧
        (glued K Qs).head? = some (decY Z)) ∧ (glued K Qs).getLast? = some (decY E))
  | [], J, Y, h, _ => ⟨[], rfl, by simp, trivial, fun _ => ⟨h, rfl⟩, fun h => absurd rfl h⟩
  | P :: Ps, J, Y, h, hp => by
    obtain ⟨hJ, h⟩ := h
    obtain ⟨Qs, q1, q2, q3, q4, q5⟩ := chain_glue hK h (fun P hP => hp P (List.mem_cons_of_mem _ hP))
    obtain ⟨l, o⟩ := hp P (by simp)
    have ne : l ≠ [] := by rintro e; have := o.head; rw [e] at this; cases this
    have bx := lY_dec hK o.val o.sx o.tx
    have b_y := lY_dec hK o.val o.sy o.ty
    have hd : (l.map (lift K (P.1 / 4))).head? = some (decY (lY K (P.1 / 4) P.2.1)) := by
      rw [List.head?_map, o.head, ← bx.1]; rfl
    have la : (l.map (lift K (P.1 / 4))).getLast? = some (decY (lY K (P.1 / 4) P.2.2)) := by
      rw [List.getLast?_map, o.last, ← b_y.1]; rfl
    have ne' : l.map (lift K (P.1 / 4)) ≠ [] := by simpa using ne
    have eg : glued K (⟨P.1 / 4, P.1 % 4, l⟩ :: Qs) = l.map (lift K (P.1 / 4)) ++ glued K Qs := by simp [glued]
    refine ⟨⟨P.1 / 4, P.1 % 4, l⟩ :: Qs, ?_, ?_, ?_, by simp, fun _ => ⟨⟨_, hJ, bx.2, ?_⟩, ?_⟩⟩
    · rw [List.map_cons, List.map_cons, q1]; congr 1; simp only; omega
    · intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact ⟨o.i, o.ok⟩
      · exact q2 Q hQ
    · rw [eg]
      refine linked_append (o.link.map _ fun _ _ _ _ h => lift_adj h) q3 ?_
      intro u v hu hv
      rw [la] at hu
      have hu := Option.some.inj hu
      by_cases e : Ps = []
      · rw [(q4 e).2] at hv; cases hv
      · obtain ⟨⟨Z, z1, z2, z3⟩, -⟩ := q5 e
        rw [z3] at hv
        rw [← hu, ← Option.some.inj hv]
        exact cubeB_adj z1 b_y.2 z2
    · rw [eg, head_append ne']; exact hd
    · rw [eg]
      by_cases e : Ps = []
      · obtain ⟨h1, h2⟩ := q4 e
        rw [h2, show glued K ([] : List Piece) = [] from rfl, List.append_nil, la, h1]
      · obtain ⟨⟨Z, z1, z2, z3⟩, z4⟩ := q5 e
        have : glued K Qs ≠ [] := by rintro e; rw [e] at z3; cases z3
        rw [last_append this, z4]

/-- **Lemma 6 (gluing), for a checked row.** -/
theorem rowChk_sound {mm : Nat → Nat → List (Nat × Nat)} (hs : ∀ k a, ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2) (hK : K.Std) (hr : Rel a1 a1')
    {um W : Nat} {M : Nat × Nat} (h1 : Sm M.1) (h2 : Sm M.2) (h : rowChk mm K a1 t um M W = true)
    {b : Int} (hb : 8 ≤ b) (ht : (t : Int) = b % 8) (hp : Parts mm K a1 a1' t um b) :
    HasObject K ((a1' : Int) - 1) b (en K M.1) (en K M.2) := by
  obtain ⟨Ps, M', -, p1, p2, -, p4, p5, p6⟩ := rwk_sound hs h
  have hS : ∀ k, M'.testBit k = true ↔ k ∈ Ps.map (·.1) := by intro k; rw [p4]; simp
  obtain ⟨c1, c2⟩ := covOk_sound p5 hS
  have pc : ∀ P ∈ Ps, ∃ l, PieceOk K a1' b t P.1 P.2.1 P.2.2 l := fun P hP =>
    piece_ok hs hK hr hp c1 c2 (List.mem_map.2 ⟨P, hP, rfl⟩) (p1 P hP)
  obtain ⟨Qs, q1, q2, q3, q4, q5⟩ := chain_glue hK p6 pc
  have hh : K.h ≤ 1 := by have := hK.h; omega
  have ne : Ps ≠ [] := by
    intro e
    have := (q4 e).1
    unfold tY at this; split at this <;> omega
  obtain ⟨⟨Z, z1, z2, z3⟩, z4⟩ := q5 ne
  rw [hasObject_iff]
  refine ⟨glued K Qs, glued_exact hK ht hb q2 (by rw [q1]; exact p2) (fun i hi => by rw [q1]; exact rel_cov hr (c2 i hi)), q3, ?_, ?_⟩
  · rw [z3, Nat.eq_of_beq_eq_true z1]; unfold en; rw [tY_dec hh h1]
  · rw [z4]; unfold en; rw [tY_dec hh h2]

theorem rowsChk_sound {mm : Nat → Nat → List (Nat × Nat)} {um : Nat} : ∀ {T : List (Nat × Nat)} {l : List Nat},
    rowsChk mm K a1 t um T l = true → ∀ M ∈ T, ∃ W, rowChk mm K a1 t um M W = true
  | [], _, _, M, hM => by simp at hM
  | _ :: _, [], h, _, _ => by cases h
  | M :: T, W :: l, h, M', hM => by
    have h : rowChk mm K a1 t um M W = true ∧ rowsChk mm K a1 t um T l = true := brec_eq.1 h
    rcases List.mem_cons.1 hM with rfl | hM
    · exact ⟨W, h.1⟩
    · exact rowsChk_sound h.2 M' hM

end

/-- **The use of a group of rows**, x = (kind number, a + 1, t, keys, rows) -/
theorem grpChk_sound {mm tg : Nat → Nat → List (Nat × Nat)} (hs : ∀ k a, ∀ e ∈ mm k a, Sm e.1 ∧ Sm e.2)
    (hg : ∀ k a, ∀ e ∈ tg k a, Sm e.1 ∧ Sm e.2) {x : Nat × Nat × Nat × Nat × List Nat} (h : grpChk mm tg x = true)
    {a1' : Nat} (hr : Rel x.2.1 a1') {b : Int} (hb : 8 ≤ b) (ht : (x.2.2.1 : Int) = b % 8)
    (hp : Parts mm (kd x.1) x.2.1 a1' x.2.2.1 x.2.2.2.1 b) :
    ∀ M ∈ tg x.1 x.2.1, HasObject (kd x.1) ((a1' : Int) - 1) b (en (kd x.1) M.1) (en (kd x.1) M.2) := by
  intro M hM
  unfold grpChk at h
  simp only [frc_eq] at h
  obtain ⟨W, hW⟩ := rowsChk_sound h M hM
  have := hg _ _ M hM
  exact rowChk_sound hs (kd_std _) hr this.1 this.2 hW hb ht hp

end CubePlusC
