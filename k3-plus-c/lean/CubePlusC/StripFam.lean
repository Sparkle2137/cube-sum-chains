import CubePlusC.Kinds
/-! # Families of strip paths: one path for each residue of a modulo p -/
namespace CubePlusC

/-- a stored path: a (after one pumping step), length of the first low part, lengths of the groups, digits -/
abbrev SLine := Nat × Nat × List (Nat × Nat × Nat × Nat) × Nat

/-- the path belongs to a residue class of a; `s` is the smallest a of this class that is claimed -/
noncomputable def lineOk (K : Kind) (m p c1 c2 s : Nat) (L : SLine) : Bool :=
  and' (Nat.ble L.1 (s + p)) <| and' (Nat.beq ((s + p - L.1) % p) 0) <| and' (Nat.ble 64 (L.1 + K.h + 1)) <|
  and' (or' (Nat.ble 2048 c1) (Nat.ble (c1 + (L.1 + K.h + 1)) 2111)) <|
  and' (or' (Nat.ble 2048 c2) (Nat.ble (c2 + (L.1 + K.h + 1)) 2111)) <|
  and' (Nat.ble 1 (c2 + (L.1 + K.h + 1) - 64)) <|
  stripOk K L.1 (L.1 + m) p L.2.1 L.2.2.1 (c1 + (L.1 + K.h + 1) - 64) L.2.2.2 (c2 + (L.1 + K.h + 1) - 64)

theorem lineOk_sound {K : Kind} {m p c1 c2 s : Nat} {L : SLine} (h : lineOk K m p c1 c2 s L = true)
    {a : Nat} (ha : s ≤ a) (hr : (a - s) % p = 0) : HasObject K a (a + m) (en K c1) (en K c2) := by
  unfold lineOk at h
  simp only [and'_eq, or'_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h2
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hr
  obtain ⟨l, e1, e2, e3⟩ := strip_sound h7 (u + w)
  obtain ⟨e4, e5⟩ := e3 (by omega)
  have hpw : (p : Int) * ((u + w : Nat) : Int) = (p * u : Nat) + (p * w : Nat) := by
    rw [Int.natCast_add, Int.mul_add, Int.natCast_mul, Int.natCast_mul]
  have ea : ((L.1 : Nat) : Int) - p + ((u + w : Nat) : Int) * p = a := by rw [Int.mul_comm, hpw]; omega
  have eb : ((L.1 + m : Nat) : Int) - p + ((u + w : Nat) : Int) * p = a + m := by rw [Int.mul_comm, hpw]; omega
  rw [ea, eb] at e1
  rw [dec_shift h3 (by omega)] at e4 e5
  exact hasObject_iff.2 ⟨l, e1, e2, e4, e5⟩

/-- the paths for the residues r, r + 1, ... -/
noncomputable def linesOk (K : Kind) (m p c1 c2 : Nat) (l : List SLine) : Nat → Bool :=
  List.rec (fun _ => true) (fun L _ ih s => Bool.rec false (ih (Nat.succ s)) (lineOk K m p c1 c2 s L)) l

theorem linesOk_sound {K : Kind} {m p c1 c2 : Nat} : ∀ {l : List SLine} {s : Nat}, linesOk K m p c1 c2 l s = true →
    ∀ i, i < l.length → ∀ a, s + i ≤ a → (a - (s + i)) % p = 0 → HasObject K a (a + m) (en K c1) (en K c2)
  | [], _, _, i, hi, _, _, _ => by simp at hi
  | L :: l, s, h, i, hi, a, h1, h2 => by
    have h : lineOk K m p c1 c2 s L = true ∧ linesOk K m p c1 c2 l (s + 1) = true := brec_eq.1 h
    cases i with
    | zero => exact lineOk_sound h.1 h1 h2
    | succ i =>
      exact linesOk_sound h.2 i (by simpa using hi) a (by omega) (by rw [show s + 1 + i = s + (i + 1) by omega]; exact h2)

/-- the family for one member and one mu -/
noncomputable def famOk (K : Kind) (c1 c2 : Nat) (f : Nat × Nat × Nat × List SLine) : Bool :=
  and' (Nat.beq f.2.2.2.length f.2.2.1) <| and' (Nat.ble 1 f.2.2.1) <| and' (Nat.ble (mb K) f.1) <|
  linesOk K (f.1 - mb K) f.2.2.1 c1 c2 f.2.2.2 f.2.1

theorem famOk_sound {K : Kind} {c1 c2 : Nat} {f : Nat × Nat × Nat × List SLine} (h : famOk K c1 c2 f = true)
    {a : Nat} (ha : f.2.1 ≤ a) : HasObject K a ((a : Int) + f.1 - mb K) (en K c1) (en K c2) := by
  unfold famOk at h
  simp only [and'_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr := Nat.mod_lt (a - f.2.1) h2
  have := linesOk_sound h4 ((a - f.2.1) % f.2.2.1) (by omega) a (by have := Nat.mod_le (a - f.2.1) f.2.2.1; omega) (by
    rw [show a - (f.2.1 + (a - f.2.1) % f.2.2.1) = (a - f.2.1) - (a - f.2.1) % f.2.2.1 by omega]
    exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_mod]))
  rw [show (a : Int) + f.1 - mb K = a + ((f.1 - mb K : Nat) : Int) by omega]
  exact this

/-- a list of families (mu, S(mu), p, paths) for one member -/
noncomputable def famsOk (K : Kind) (c1 c2 : Nat) (l : List (Nat × Nat × Nat × List SLine)) : Bool :=
  List.rec true (fun f _ ih => Bool.rec false ih (famOk K c1 c2 f)) l

/-- objects for this member, this mu, and all a ≥ S -/
def StripAll (K : Kind) (c1 c2 : Nat) (x : Nat × Nat) : Prop :=
  ∀ a : Nat, x.2 ≤ a → HasObject K a ((a : Int) + x.1 - mb K) (en K c1) (en K c2)

theorem famsOk_sound {K : Kind} {c1 c2 : Nat} : ∀ {l : List (Nat × Nat × Nat × List SLine)}, famsOk K c1 c2 l = true →
    ∀ x ∈ l.map (fun f => (f.1, f.2.1)), StripAll K c1 c2 x
  | [], _, x, hx => by simp at hx
  | f :: l, h, x, hx => by
    have h : famOk K c1 c2 f = true ∧ famsOk K c1 c2 l = true := brec_eq.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fun a ha => famOk_sound h.1 ha
    · exact famsOk_sound h.2 x hx

/-- one block of the data files, for the member (kind number, codes of the ends) -/
theorem strip_block {M : Nat × Nat × Nat} {l : List (Nat × Nat × Nat × List SLine)} {T : List (Nat × Nat)}
    (h : famsOk (kd M.1) M.2.1 M.2.2 l = true) (e : (l.map (fun f => (f.1, f.2.1)) == T) = true) :
    ∀ x ∈ T, StripAll (kd M.1) M.2.1 M.2.2 x := eq_of_beq e ▸ famsOk_sound h

/-! ### Free ends -/

/-- as `lineOk`, for a path without a condition on the ends; it starts at the index x0 -/
noncomputable def freeLineOk (K : Kind) (m p s : Nat) (L : Nat × SLine) : Bool :=
  and' (Nat.ble L.2.1 (s + p)) <| and' (Nat.beq ((s + p - L.2.1) % p) 0) <|
  stripOk K L.2.1 (L.2.1 + m) p L.2.2.1 L.2.2.2.1 L.1 L.2.2.2.2 0

/-- a path on the set, with some ends -/
def HasPath (K : Kind) (a b : Int) : Prop := ∃ l : List Elem, Exact K a b l ∧ Linked (Adj K.twoSided) l

theorem freeLineOk_sound {K : Kind} {m p s : Nat} {L : Nat × SLine} (h : freeLineOk K m p s L = true)
    {a : Nat} (ha : s ≤ a) (hr : (a - s) % p = 0) : HasPath K a (a + m) := by
  unfold freeLineOk at h
  simp only [and'_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h7⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h2
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hr
  obtain ⟨l, e1, e2, -⟩ := strip_sound h7 (u + w)
  have hpw : (p : Int) * ((u + w : Nat) : Int) = (p * u : Nat) + (p * w : Nat) := by
    rw [Int.natCast_add, Int.mul_add, Int.natCast_mul, Int.natCast_mul]
  have ea : ((L.2.1 : Nat) : Int) - p + ((u + w : Nat) : Int) * p = a := by rw [Int.mul_comm, hpw]; omega
  have eb : ((L.2.1 + m : Nat) : Int) - p + ((u + w : Nat) : Int) * p = a + m := by rw [Int.mul_comm, hpw]; omega
  rw [ea, eb] at e1
  exact ⟨l, e1, e2⟩

noncomputable def freeLinesOk (K : Kind) (m p : Nat) (l : List (Nat × SLine)) : Nat → Bool :=
  List.rec (fun _ => true) (fun L _ ih s => Bool.rec false (ih (Nat.succ s)) (freeLineOk K m p s L)) l

theorem freeLinesOk_sound {K : Kind} {m p : Nat} : ∀ {l : List (Nat × SLine)} {s : Nat}, freeLinesOk K m p l s = true →
    ∀ i, i < l.length → ∀ a, s + i ≤ a → (a - (s + i)) % p = 0 → HasPath K a (a + m)
  | [], _, _, i, hi, _, _, _ => by simp at hi
  | L :: l, s, h, i, hi, a, h1, h2 => by
    have h : freeLineOk K m p s L = true ∧ freeLinesOk K m p l (s + 1) = true := brec_eq.1 h
    cases i with
    | zero => exact freeLineOk_sound h.1 h1 h2
    | succ i =>
      exact freeLinesOk_sound h.2 i (by simpa using hi) a (by omega) (by rw [show s + 1 + i = s + (i + 1) by omega]; exact h2)

/-- Proposition 9 (2) for one kind and one b - a = m; f = (m, first a, p, paths) -/
noncomputable def freeFamOk (K : Kind) (f : Nat × Nat × Nat × List (Nat × SLine)) : Bool :=
  and' (Nat.beq f.2.2.2.length f.2.2.1) <| and' (Nat.ble 1 f.2.2.1) <| freeLinesOk K f.1 f.2.2.1 f.2.2.2 f.2.1

theorem freeFamOk_sound {K : Kind} {f : Nat × Nat × Nat × List (Nat × SLine)} (h : freeFamOk K f = true)
    {a : Nat} (ha : f.2.1 ≤ a) : HasPath K a (a + f.1) := by
  unfold freeFamOk at h
  simp only [and'_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h4⟩ := h
  have hr := Nat.mod_lt (a - f.2.1) h2
  exact freeLinesOk_sound h4 ((a - f.2.1) % f.2.2.1) (by omega) a (by have := Nat.mod_le (a - f.2.1) f.2.2.1; omega) (by
    rw [show a - (f.2.1 + (a - f.2.1) % f.2.2.1) = (a - f.2.1) - (a - f.2.1) % f.2.2.1 by omega]
    exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_mod]))

end CubePlusC
