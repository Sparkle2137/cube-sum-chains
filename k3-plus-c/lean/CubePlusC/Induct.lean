import CubePlusC.ClosAll
import CubePlusC.Base
/-!
# Theorem 10

If the base computation holds, then every member of a kind has a path for all a, b in the set D.  Induction on (a + 1) + b.
-/
namespace CubePlusC

/-! ## Bounds for the children (Lemma 4) -/

theorem valid_lt {K : Kind} {i : Nat} (h : valid K i = true) : i < 8 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem keyV_ok {k key : Nat} (h : keyV k key = true) : valid (kd k) (key / 4) = true ∧ (key % 4 = 1 → hO (kd k).h (key / 4) = 0) := by
  unfold keyV at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, fun e => ?_⟩
  have := h.2
  rw [e] at this
  exact Nat.eq_of_beq_eq_true (by simpa using this)

theorem cA_bd {K : Kind} (hK : K.Std) {i : Nat} (hi : i < 8) (a1 : Nat) : (a1 + 3) / 8 ≤ cA K i a1 ∧ cA K i a1 ≤ (a1 + 11) / 8 := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, k2, k3, k4, -⟩ := hK
  simp only at k1 k2 k3 k4
  unfold cA
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [qO, sO, hO] <;> omega

theorem cB_bd {K : Kind} (hK : K.Std) {i : Nat} (hi : i < 8) {t : Nat} (ht : t < 8) : cB K i t ≤ 2 := by
  obtain ⟨h, two, α, β, cored⟩ := K
  obtain ⟨k1, k2, k3, k4, -⟩ := hK
  simp only at k1 k2 k3 k4
  unfold cB
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [qO, sO, hO] <;> omega

theorem anO_le {K : Kind} (hK : K.Std) {key : Nat} (hi : key / 4 < 8) (a1 : Nat) : anO K a1 key ≤ (a1 + 11) / 8 := by
  have := (cA_bd hK hi a1).2
  unfold anO coA
  cases Nat.beq (key % 4) 0 with
  | true => exact this
  | false => cases Nat.beq (cA K (key / 4) a1) 1 with
    | true => exact Nat.zero_le _
    | false => exact this

theorem anO_eq {K : Kind} {a1 : Nat} (h : 16 ≤ a1) (key : Nat) : anO K a1 key = cA K (key / 4) a1 := by
  unfold anO coA
  rw [beq_false (by have := cA_ge K (key / 4) h; omega : cA K (key / 4) a1 ≠ 1)]
  cases Nat.beq (key % 4) 0 <;> rfl

/-- mu ≥ 48 for the set gives mu ≥ 6 for its children -/
theorem mu_child {k key a1 b : Nat} (hv : keyV k key = true) (ha : 16 ≤ a1) (h : a1 + 47 ≤ b + mb (kd k)) :
    anO (kd k) a1 key + 5 ≤ b / 8 + cB (kd k) (key / 4) (b % 8) - 1 + mb (kd (knO (kd k) a1 (b % 8) key)) := by
  obtain ⟨hv, h0⟩ := keyV_ok hv
  have hK := kd_std k
  rw [anO_eq ha]
  have e : mb (kd (knO (kd k) a1 (b % 8) key)) = match tO (kd k) (key / 4) with
      | false => 0
      | true => min (cA (kd k) (key / 4) a1 - cA2 (kd k) (key / 4) a1) (cB2 (kd k) (key / 4) (b % 8) - cB (kd k) (key / 4) (b % 8)) := by
    unfold knO
    cases hm : Nat.beq (key % 4) 0 with
    | true => simp only; rw [kd_kn0 hK hv]; rfl
    | false =>
      simp only; rw [kd_kn1 hK hv]
      unfold coK
      rw [beq_false (by have := cA_ge (kd k) (key / 4) ha; omega : cA (kd k) (key / 4) a1 ≠ 1)]; rfl
  rw [e]
  clear e h0
  obtain ⟨c1, -, c3, -⟩ := ch_le hK hv a1 (b % 8)
  obtain ⟨x, hx⟩ : ∃ x, x = cA (kd k) (key / 4) a1 - cA2 (kd k) (key / 4) a1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = cB2 (kd k) (key / 4) (b % 8) - cB (kd k) (key / 4) (b % 8) := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have hx : cA (kd k) (key / 4) a1 = cA2 (kd k) (key / 4) a1 + x := by omega
  have hy : cB2 (kd k) (key / 4) (b % 8) = cB (kd k) (key / 4) (b % 8) + y := by omega
  clear c1 c3
  have hi := valid_lt hv
  generalize kd k = K at *
  generalize key / 4 = i at *
  obtain ⟨h', two, α, β, cored⟩ := K
  obtain ⟨k1, k2, k3, k4, -⟩ := hK
  simp only at k1 k2 k3 k4
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hv := hv.2
  unfold cA cA2 at hx
  unfold cB cB2 at hy
  unfold cA cB
  unfold mb at h
  have a : α = 0 ∨ α = 1 := by omega
  have b : β = 0 ∨ β = 1 := by omega
  rcases k1 with rfl | rfl <;> rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases two <;>
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp [qO, sO, hO, tO, Nat.min_def] at hv h k4 hx hy ⊢ <;> (try split) <;> omega

/-! ## Facts about the tables -/

theorem dom_low : ((List.range 15).all fun k => (List.range 132).all fun a1 => (domR k a1).all fun w => Nat.ble 8 (w % 65536)) = true := by
  decide +kernel

/-- the last range is open and starts at 660 or before, if there are members -/
theorem dom_open : ((List.range 15).all fun k => (List.range 132).all fun a1 => isNil (nthR (nthR memT k) (mn a1 45)) ||
    (domR k a1).any fun w => Nat.beq (w / 65536) 65535 && Nat.ble (w % 65536) 660) = true := by decide +kernel

theorem mem_ge {k : Nat} (hk : 15 ≤ k) (a1 : Nat) : mem k a1 = [] := by
  unfold mem
  rw [List.getD_eq_getElem?_getD (l := memT), List.getElem?_eq_none (by show 15 ≤ k; exact hk)]; rfl

theorem mm_nil {k a1 : Nat} (h : mem k a1 = []) : mm k a1 = [] := by
  unfold mm; rw [h]; split <;> rfl

theorem dom_b {k a1 b : Nat} (hk : k < 15) (h : DomB k a1 b) : 8 ≤ b := by
  rcases h with ⟨h1, w, hw, h2, -⟩ | ⟨h1, h2⟩
  · have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 dom_low k (List.mem_range.2 hk)) a1 (List.mem_range.2 (by omega))) w hw
    have := Nat.le_of_ble_eq_true this
    omega
  · have : mb (kd k) ≤ 1 := by
      have s := (kd_std k).α
      unfold mb; split <;> omega
    omega

theorem dom_large {k a1 b : Nat} (h1 : a1 ≤ 131) (hb : 660 ≤ b) : mm k a1 = [] ∨ DomB k a1 b := by
  by_cases hk : 15 ≤ k
  · exact Or.inl (mm_nil (mem_ge hk a1))
  have := List.all_eq_true.1 (List.all_eq_true.1 dom_open k (List.mem_range.2 (by omega))) a1 (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · left
    have := isNil_ok h
    rw [nthR_eq, nthR_eq, mn_eq] at this
    exact mm_nil this
  · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at h
    have h2 := Nat.eq_of_beq_eq_true h.1
    have h3 := Nat.le_of_ble_eq_true h.2
    exact Or.inr (Or.inl ⟨h1, w, hw, by omega, Or.inr h2⟩)

theorem mem_45 {k a1 : Nat} (h : 45 ≤ a1) : mem k a1 = mem k 45 := by
  unfold mem; rw [Nat.min_eq_right h]; rfl
theorem mm_45 {k a1 : Nat} (h : 45 ≤ a1) (h' : a1 ≠ 249) : mm k a1 = mem k 45 := by
  unfold mm; rw [beq_false h']; exact mem_45 h
theorem mm_mem {k a1 : Nat} (h : a1 ≠ 249) : mm k a1 = mem k a1 := by
  unfold mm; rw [beq_false h]; rfl

theorem fam_mem : ((List.range 15).all fun k => (mem k 45).all fun e => famF.any fun f => Nat.beq f.1 k && (Nat.beq f.2.1 e.1 && Nat.beq f.2.2 e.2)) = true := by
  decide +kernel

theorem fam_ok {k a1 : Nat} (ha : 45 ≤ a1) {e : Nat × Nat} (he : e ∈ mm k a1) : (k, e.1, e.2) ∈ famF := by
  have he := mm_sub k a1 e he
  rw [mem_45 ha] at he
  by_cases hk : 15 ≤ k
  · rw [mem_ge hk] at he; simp at he
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 fam_mem k (List.mem_range.2 (by omega))) e he)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨f1, f2, f3⟩ := f
  have h1 : f1 = k := Nat.eq_of_beq_eq_true h.1
  have h2 : f2 = e.1 := Nat.eq_of_beq_eq_true h.2.1
  have h3 : f3 = e.2 := Nat.eq_of_beq_eq_true h.2.2
  rw [← h1, ← h2, ← h3]; exact hf

theorem start_ge : ∀ x ∈ startT, 186 ≤ x.2 := by decide +kernel

/-! ## The step -/

/-- the line for g = a' + 1 serves a = a1 - 1 -/
def Serves (g a1 : Nat) : Prop := g = a1 ∨ (1001 ≤ g ∧ g ≤ 1008 ∧ g % 8 = a1 % 8 ∧ 357 ≤ a1 ∧ (a1 < 1981 ∨ 1997 < a1))

theorem Serves.mm {g a1 : Nat} (h : Serves g a1) (k : Nat) : mm k g = mm k a1 := by
  rcases h with rfl | h
  · rfl
  · rw [mm_45 (by omega) (by omega), mm_45 (by omega) (by omega)]

theorem Serves.rel {g a1 : Nat} (h : Serves g a1) : Rel g a1 := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by omega)

theorem Serves.kid {g a1 : Nat} (h : Serves g a1) {k : Nat} (t key : Nat) (hi : key / 4 < 8) :
    CubePlusC.mm (knO (kd k) g t key) (anO (kd k) g key) = CubePlusC.mm (knO (kd k) a1 t key) (anO (kd k) a1 key) := by
  rcases h with rfl | h
  · rfl
  · obtain ⟨s, hs⟩ : ∃ s, a1 = 16 + g % 8 + 8 * s := ⟨a1 / 8 - 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s, g = 16 + g % 8 + 8 * s := ⟨g / 8 - 2, by omega⟩
    have e1 : knO (kd k) g t key = knO (kd k) a1 t key := by
      rw [hs, knO_add _ _ _ _ (Or.inr (by omega))]
      conv => lhs; rw [hs']
      rw [knO_add _ _ _ _ (Or.inr (by omega))]
    have b1 := cA_bd (kd_std k) hi g
    have b2 := cA_bd (kd_std k) hi a1
    rw [e1, mm_45 (by rw [anO_eq (by omega)]; omega) (by rw [anO_eq (by omega)]; omega),
      mm_45 (by rw [anO_eq (by omega)]; omega) (by rw [anO_eq (by omega)]; omega)]

/-- the objects for k, a = a1 - 1, b and the members of the list -/
def Has (k a1 b : Nat) (L : List (Nat × Nat)) : Prop :=
  ∀ e ∈ L, HasObject (kd k) ((a1 : Int) - 1) b (en (kd k) e.1) (en (kd k) e.2)

/-- the children that a line needs: in D, or without members -/
def Need (k a1 um b : Nat) : Prop := ∀ key, key < 32 → key % 4 ≤ 1 → um.testBit key = true →
  1 ≤ b / 8 + cB (kd k) (key / 4) (b % 8) ∧ (mm (knO (kd k) a1 (b % 8) key) (anO (kd k) a1 key) = [] ∨
    DomB (knO (kd k) a1 (b % 8) key) (anO (kd k) a1 key) (b / 8 + cB (kd k) (key / 4) (b % 8) - 1))

theorem step {tg : Nat → Nat → List (Nat × Nat)} {k g a1 b : Nat} {ums : List Nat} (hy : LineOK tg (k, g, ums)) (hs : Serves g a1) (hb : 8 ≤ b)
    (hn : ∀ um, ums[b % 8]? = some um → Need k a1 um b)
    (IH : ∀ k' a' b', a' + b' < a1 + b → DomB k' a' b' → Has k' a' b' (mm k' a')) : Has k a1 b (tg k g) := by
  obtain ⟨hl, hy⟩ := hy
  have hl : ums.length = 8 := hl
  have ht : b % 8 < ums.length := by omega
  have hu := List.getElem?_eq_getElem ht
  refine hy (b % 8) _ hu a1 hs.rel b (by omega) (by omega) ?_
  intro key hk hk4 hkt e he
  obtain ⟨h1, h2⟩ := hn _ hu key hk hk4 hkt
  have he : e ∈ mm (knO (kd k) g (b % 8) key) (anO (kd k) g key) := he
  rw [hs.kid _ _ (by omega)] at he
  have kn : knO (kd k) g (b % 8) key = knO (kd k) a1 (b % 8) key := by
    rcases hs with rfl | h
    · rfl
    · obtain ⟨s, hs⟩ : ∃ s, a1 = 16 + g % 8 + 8 * s := ⟨a1 / 8 - 2, by omega⟩
      obtain ⟨s', hs'⟩ : ∃ s, g = 16 + g % 8 + 8 * s := ⟨g / 8 - 2, by omega⟩
      rw [hs, knO_add _ _ _ _ (Or.inr (by omega))]
      conv => lhs; rw [hs']
      rw [knO_add _ _ _ _ (Or.inr (by omega))]
  rcases h2 with h2 | h2
  · rw [h2] at he; simp at he
  · have := IH _ _ _ (by
      have := anO_le (kd_std k) (key := key) (by omega) a1
      have := cB_bd (kd_std k) (i := key / 4) (by omega) (t := b % 8) (by omega)
      omega) h2 e he
    show HasObject (kd (knO (kd k) g (b % 8) key)) _ _ (en (kd (knO (kd k) g (b % 8) key)) e.1) (en (kd (knO (kd k) g (b % 8) key)) e.2)
    rw [kn]
    have c : ((b / 8 + cB (kd k) (key / 4) (b % 8) - 1 : Nat) : Int) = (b : Int) / 8 + cB (kd k) (key / 4) (b % 8) - 1 := by omega
    rw [c] at this
    exact this

theorem Kids.need {k a1 um b : Nat} (h : Kids k a1 (b % 8) um b) : Need k a1 um b :=
  fun key h1 h2 h3 => ⟨(h key h1 h2 h3).1, Or.inr (h key h1 h2 h3).2⟩

/-- large a or b (Lemma 4) -/
theorem need_large {k a1 um b : Nat} (hv : ∀ key, um.testBit key = true → keyV k key = true) (hl : 1061 < a1 ∨ 5400 ≤ b)
    (hd : 132 ≤ a1 → a1 + 47 ≤ b + mb (kd k)) : Need k a1 um b := by
  intro key hk hk4 hkt
  have mb1 : mb (kd k) ≤ 1 := by
    have s := (kd_std k).α
    unfold mb; split <;> omega
  have hi : key / 4 < 8 := by omega
  have b1 := anO_le (kd_std k) hi a1
  refine ⟨by omega, ?_⟩
  by_cases h : anO (kd k) a1 key ≤ 131
  · have : a1 ≤ 1061 := by
      rcases Nat.lt_or_ge 1061 a1 with h' | h'
      · rw [anO_eq (by omega)] at h
        have := (cA_bd (kd_std k) hi a1).1; omega
      · exact h'
    exact dom_large h (by omega)
  · have ha : 132 ≤ a1 := by omega
    exact Or.inr (Or.inr ⟨by omega, mu_child (hv key hkt) (by omega) (hd ha)⟩)

/-- Theorem 10 -/
theorem theorem_10 (H : BaseHolds) : ∀ n k a1 b, a1 + b = n → DomB k a1 b → Has k a1 b (mm k a1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro k a1 b hn hd
  by_cases hm : mem k a1 = []
  · rw [mm_nil hm]; intro e he; simp at he
  have hk : k < 15 := Nat.lt_of_not_le fun h => hm (mem_ge h a1)
  have hb := dom_b hk hd
  have IH : ∀ k' a' b', a' + b' < a1 + b → DomB k' a' b' → Has k' a' b' (mm k' a') := fun k' a' b' h h' => ih _ (by omega) k' a' b' rfl h'
  -- the strip
  have strip : ∀ {mu s}, (mu, s) ∈ startT → s + 1 ≤ a1 → b = mu + (a1 - (mb (kd k) + 1)) → Has k a1 b (mm k a1) := by
    intro mu s hs h1 h2 e he
    have h3 : 186 ≤ s := start_ge _ hs
    have mb1 : mb (kd k) ≤ 1 := by
      have s := (kd_std k).α
      unfold mb; split <;> omega
    have := strip_family (fam_ok (by omega) he) hs (a := a1 - 1) (by omega)
    have e1 : ((a1 - 1 : Nat) : Int) = (a1 : Int) - 1 := by omega
    have e2 : ((a1 - 1 : Nat) : Int) + mu - mb (kd k) = b := by omega
    rw [e2, e1] at this
    exact this
  -- the rows, once the line and the children are known
  have rows : ∀ {l g ums}, l ∈ rowKeys → (k, g, ums) ∈ l → Serves g a1 → (∀ um, ums[b % 8]? = some um → Need k a1 um b) → Has k a1 b (mm k a1) := by
    intro l g ums hl hy hs hn
    have := step (rows_all l hl _ hy) hs hb hn IH
    rw [hs.mm] at this; exact this
  by_cases small : a1 ≤ 1061 ∧ b < 5400
  · obtain ⟨g, hg, hs, hc⟩ : ∃ g, (g ≤ 356 ∨ (1001 ≤ g ∧ g ≤ 1008) ∨ (1981 ≤ g ∧ g ≤ 1997)) ∧ Serves g a1 ∧
        ∀ l ∈ rowKeys, ∀ ums, (k, g, ums) ∈ l → clOk k a1 ums ((baseT.getD k []).getD a1 []) = true := by
      by_cases h : a1 ≤ 356
      · refine ⟨a1, Or.inl h, Or.inl rfl, fun l hl ums hy => ?_⟩
        have := clos_all l hl _ hy
        unfold keyLnOk at this
        rw [Nat.ble_eq_true_of_le h, nthR_eq, nthR_eq] at this
        exact this
      · refine ⟨1001 + (a1 - 1) % 8, Or.inr (Or.inl (by omega)), Or.inr (by omega), fun l hl ums hy => ?_⟩
        have := clos_all l hl _ hy
        unfold keyLnOk at this
        have e : Nat.ble (1001 + (a1 - 1) % 8) 356 = false := by
          cases e : Nat.ble (1001 + (a1 - 1) % 8) 356 with
          | true => have := Nat.le_of_ble_eq_true e; omega
          | false => rfl
        simp only [e, Nat.ble_eq_true_of_le (show 1001 + (a1 - 1) % 8 ≤ 1008 by omega), nthR_eq] at this
        have len : ((List.range 15).all fun k => Nat.ble 1062 (nthR baseT k).length) = true := by decide +kernel
        have len := Nat.le_of_ble_eq_true (List.all_eq_true.1 len k (List.mem_range.2 hk))
        rw [nthR_eq] at len
        have := genOk_ok (j := a1) this (by omega) (by omega) (by omega)
        rw [Nat.zero_add] at this
        exact this
    have hm' : mem k g ≠ [] := by
      rcases hs with rfl | h
      · exact hm
      · rw [mem_45 (by omega)] at hm ⊢; exact hm
    obtain ⟨l, hl, ums, hy⟩ := line_ex hk hg hm'
    rcases clOk_ok (hc l hl ums hy) small.2 hd with ⟨w, hw, h1, h2⟩ | ⟨mu, s, h1, h2, h3⟩ | h
    · exact fun e he => base_line H hk hw h1 h2 e (mm_sub k a1 e he)
    · exact strip h1 h2 h3
    · exact rows hl hy hs fun um hu => (h um hu).need
  · have hl' : 1061 < a1 ∨ 5400 ≤ b := by omega
    have mb1 : mb (kd k) ≤ 1 := by
      have s := (kd_std k).α
      unfold mb; split <;> omega
    by_cases hmu : 132 ≤ a1 ∧ b + mb (kd k) < a1 + 47
    · have hd' : a1 + 5 ≤ b + mb (kd k) := by
        rcases hd with ⟨h, -⟩ | h
        · omega
        · exact h.2
      obtain ⟨s, hs, hs'⟩ := startT_all (b + mb (kd k) + 1 - a1) (by omega) (by omega)
      exact strip hs (by omega) (by omega)
    · obtain ⟨g, hg, hs⟩ : ∃ g, (g ≤ 356 ∨ (1001 ≤ g ∧ g ≤ 1008) ∨ (1981 ≤ g ∧ g ≤ 1997)) ∧ Serves g a1 := by
        by_cases h : a1 ≤ 356 ∨ (1981 ≤ a1 ∧ a1 ≤ 1997)
        · exact ⟨a1, by omega, Or.inl rfl⟩
        · exact ⟨1001 + (a1 - 1) % 8, Or.inr (Or.inl (by omega)), Or.inr (by omega)⟩
      have hm' : mem k g ≠ [] := by
        rcases hs with rfl | h
        · exact hm
        · rw [mem_45 (by omega)] at hm ⊢; exact hm
      obtain ⟨l, hl, ums, hy⟩ := line_ex hk hg hm'
      refine rows hl hy hs fun um hu => need_large (fun key h => ?_) hl' (by omega)
      exact lnV_ok (y := (k, g, ums)) (allY_ok keys_valid l hl _ hy) hu h

/-! ## The 17 extra pairs of Section 7 -/

noncomputable def topOk (X : List (Nat × Nat × List Nat)) : List KeyLine → Bool :=
  List.rec (fun Y => List.rec true (fun _ _ _ => false) Y) (fun x _ ih Y => List.rec false (fun y Y _ => Bool.rec false (ih Y)
    (Bool.rec false (clOk x.1 x.2.1 y.2.2 x.2.2) (Bool.rec false (Nat.beq x.2.1 y.2.1) (Nat.beq x.1 y.1)))) Y) X

theorem clos_top : topOk baseTopT RowsTop.k = true := by decide +kernel
theorem top_keys : (baseTopT.map fun x => (x.1, x.2.1)) = topT := by decide +kernel
theorem top_small : ∀ x ∈ topT, x.1 < 15 ∧ x.2 ≤ 43 := by decide +kernel

theorem topOk_ok {x : Nat × Nat × List Nat} : ∀ {X : List (Nat × Nat × List Nat)} {Y : List KeyLine}, topOk X Y = true → x ∈ X →
    ∃ ums, (x.1, x.2.1, ums) ∈ Y ∧ clOk x.1 x.2.1 ums x.2.2 = true
  | [], _, _, h => by simp at h
  | z :: X, [], h, _ => by cases h
  | z :: X, y :: Y, h, hx => by
    have h := brec_eq.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · have h1 := brec_eq.1 h.1
      have h2 := brec_eq.1 h1.1
      have e1 := Nat.eq_of_beq_eq_true h2.1
      have e2 := Nat.eq_of_beq_eq_true h2.2
      first
        | exact ⟨y.2.2, by rw [e1, e2]; exact List.mem_cons_self, h1.2⟩
        | exact ⟨y.2.2, by rw [e2, e1]; exact List.mem_cons_self, h1.2⟩
    · obtain ⟨ums, h1, h2⟩ := topOk_ok h.2 hx
      exact ⟨ums, List.mem_cons_of_mem _ h1, h2⟩

theorem top_pairs (H : BaseHolds) {k a1 b : Nat} (hx : (k, a1) ∈ topT) (hd : DomB k a1 b) :
    HasObject (kd k) ((a1 : Int) - 1) b (en (kd k) 65) (en (kd k) 66) := by
  obtain ⟨hk, ha⟩ : k < 15 ∧ a1 ≤ 43 := top_small _ hx
  have hb := dom_b hk hd
  have hx' := hx
  rw [← top_keys] at hx'
  obtain ⟨x, hxm, hxe⟩ := List.mem_map.1 hx'
  have e1 : x.1 = k := congrArg Prod.fst hxe
  have e2 : x.2.1 = a1 := congrArg Prod.snd hxe
  subst e1 e2
  obtain ⟨ums, hy, hc⟩ := topOk_ok clos_top hxm
  have rows : (∀ um, ums[b % 8]? = some um → Need x.1 x.2.1 um b) →
      HasObject (kd x.1) ((x.2.1 : Int) - 1) b (en (kd x.1) 65) (en (kd x.1) 66) := by
    intro hn
    refine step (tg := topM) (RowsTop.o _ hy) (Or.inl rfl) hb hn (fun k' a' b' _ h => theorem_10 H _ k' a' b' rfl h) (65, 66) ?_
    unfold topM
    have : (topT.any fun z => Nat.beq z.1 x.1 && Nat.beq z.2 x.2.1) = true :=
      List.any_eq_true.2 ⟨_, hx, by simp⟩
    rw [this]; exact List.mem_cons_self
  by_cases small : b < 5400
  · rcases clOk_ok hc small hd with ⟨w, hw, h1, h2⟩ | ⟨mu, s, h1, h2, -⟩ | h
    · exact base_top H hxm hw h1 h2 hx
    · have := start_ge _ h1; simp only at this; omega
    · exact rows fun um hu => (h um hu).need
  · refine rows fun um hu => need_large (fun key h => ?_) (Or.inr (by omega)) (by omega)
    exact lnV_ok (y := (x.1, x.2.1, ums)) (List.all_eq_true.1 keys_valid_top _ hy) hu h

end CubePlusC
