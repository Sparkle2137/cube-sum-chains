import CubePlusC.StripMask
/-! # Strip paths: the checker, and the proof that it is right -/
namespace CubePlusC

/-- which lengths may be 0 (see `Joined`); `b`: something comes before the group -/
def shape : Bool → List (Nat × Nat × Nat × Nat) → Bool
  | _, [] => true
  | b, g :: gs => decide (g.2.1 ≠ 0 ∧ (b = true → g.1 ≠ 0) ∧ (g.2.2.2 ≠ 0 ∨ gs ≠ [] → g.2.2.1 ≠ 0)) && shape true gs

/-- the length of the last low part -/
def lastLen : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | [g] => g.2.2.2
  | _ :: g :: gs => lastLen (g :: gs)

/-- the constant of the walk -/
def wC (K : Kind) (z : Nat) : Nat := 2 * z - K.h + (match K.twoSided with | true => 2048 | false => 0)

/-- the conditions on the numbers; z = a + h + 1 -/
def szOk (K : Kind) (a b p : Nat) : Bool :=
  decide (K.h ≤ 1 ∧ K.α ≤ 1 ∧ K.β ≤ 1 ∧ (K.cored = true → K.h = 0) ∧ 1 ≤ p ∧ p + 2 ≤ a ∧ p + 1 ≤ b ∧ a + b + 4 ≤ 1024 ∧ a ≤ 700)

/-- the last test, on the masks: `M` = all, `Lo` = low, `V` = blocks -/
noncomputable def stripFin (z p T1 T0 : Nat) (M Lo V : Nat) : Bool :=
  and' (Nat.beq M T1) <| and' (Nat.beq (Nat.land Lo T0) Lo) <|
  and' (ray z p (Nat.xor T0 Lo % 2 ^ 2048) (Nat.xor T1 (Nat.lor Lo V) % 2 ^ 2048))
    (ray z p (Nat.xor T0 Lo >>> 2048) (Nat.xor T1 (Nat.lor Lo V) >>> 2048))

/-- The path with the parameters a, b, which is the pumped version of a path with a - p, b - p.
    `k0`: length of the first low part; `gs`: lengths of the groups; `x0`: first index, `D`: digits; `q`: last index or 0. -/
noncomputable def stripOk (K : Kind) (a b p k0 : Nat) (gs : List (Nat × Nat × Nat × Nat)) (x0 D q : Nat) : Bool :=
  and' (szOk K a b p) <| and' (shape (decide (k0 ≠ 0)) gs) <|
  and' (or' (Nat.beq q 0) (decide (k0 ≠ 0 ∧ gs ≠ [] ∧ lastLen gs ≠ 0))) <|
  wk (wC K (a + K.h + 1)) (fun D x M _ _ px => grps (wC K (a + K.h + 1)) p (negM (a + K.h + 1)) (posM (a + K.h + 1))
    (fun M px Lo V => and' (or' (Nat.beq q 0) (Nat.beq px q)) (stripFin (a + K.h + 1) p
      (setM K (a + K.h + 1) 1 (a + K.h + 1 + b)) (setM K (a + K.h + 1) (1 + p) (a + K.h + 1 + b - p)) M Lo V))
    gs D x M px M 0) k0 D x0 0 0 0 0

/-- move back towards 0 -/
def unsh (d : Int) (e : Elem) : Elem := if e.1 < 0 then (e.1 + 2 * d, e.2) else (e.1 - 2 * d, e.2)

theorem sh_lt {d v : Int} {s : Bool} (h : v < 0) : sh d (v, s) = (v - 2 * d, s) := if_pos h
theorem sh_ge {d v : Int} {s : Bool} (h : ¬ v < 0) : sh d (v, s) = (v + 2 * d, s) := if_neg h

theorem unsh_sh {d : Int} (hd : 0 ≤ d) (e : Elem) : unsh d (sh d e) = e := by
  obtain ⟨v, s⟩ := e
  by_cases h : v < 0
  · rw [sh_lt h]; unfold unsh; rw [if_pos (by simp only; omega)]; exact Prod.ext (by simp only; omega) rfl
  · rw [sh_ge h]; unfold unsh; rw [if_neg (by simp only; omega)]; exact Prod.ext (by simp only; omega) rfl

/-- a group of indices as a group of elements -/
def NGrp.toG (z h : Nat) (p : Int) (n : NGrp) : Grp :=
  ⟨n.u.map (dec z h), (n.H.map (dec z h)).map (unsh p), n.d.map (dec z h), n.L.map (dec z h)⟩

theorem count_ngrp (r : List NGrp) (Y : Nat) : (r.flatMap NGrp.all).count Y =
    (r.flatMap NGrp.L).count Y + (r.flatMap (fun n => n.u ++ n.d)).count Y + (r.flatMap NGrp.H).count Y := by
  induction r with
  | nil => rfl
  | cons n r ih => simp only [List.flatMap_cons, List.count_append, NGrp.all, ih]; omega

section
variable {K : Kind} {z : Nat}

/-- consecutive indices belong to legal neighbours -/
theorem adj_of_nx {x y : Nat} (hh : K.h ≤ 1) (hz : 1 ≤ z) (hz' : z ≤ 800) (h : Nx (wC K z) x y) (hy : y ≠ 0)
    (h1 : K.twoSided = false → x < 2048 ∧ y < 2048)
    (h2 : K.twoSided = true → (x < 2048 → x < 1024) ∧ (y < 2048 → y < 1024)) :
    Adj K.twoSided (dec z K.h x) (dec z K.h y) := by
  obtain ⟨k, hk, e⟩ := h
  have hk3 : k ^ 3 ≤ 343 := Nat.pow_le_pow_left hk 3
  unfold wC at e
  cases ht : K.twoSided with
  | false =>
    rw [ht] at e; simp only at e
    obtain ⟨a1, a2⟩ := h1 ht
    refine ⟨⟨k, ?_⟩, by simp⟩
    unfold dec; rw [if_pos a1, if_pos a2]; simp only
    have : ((k ^ 3 : Nat) : Int) = (k : Int) ^ 3 := Int.natCast_pow k 3
    omega
  | true =>
    rw [ht] at e; simp only at e
    obtain ⟨a1, a2⟩ := h2 ht
    have : ((k ^ 3 : Nat) : Int) = (k : Int) ^ 3 := Int.natCast_pow k 3
    by_cases hx : x < 2048 <;> by_cases hy' : y < 2048
    · have := a1 hx; have := a2 hy'; omega
    · refine ⟨⟨k, ?_⟩, ?_⟩ <;> unfold dec <;> rw [if_pos hx, if_neg hy'] <;> simp only
      · omega
      · simp
    · refine ⟨⟨k, ?_⟩, ?_⟩ <;> unfold dec <;> rw [if_neg hx, if_pos hy'] <;> simp only
      · omega
      · simp
    · omega

theorem dec_lo {h Y : Nat} (hY : Y < 2048) : dec z h Y = (2 * ((Y : Int) - z) + h, false) := if_pos hY
theorem dec_hi {h : Nat} (X : Nat) : dec z h (2048 + X) = (2 * ((X : Int) - z) + h, true) := by
  unfold dec; rw [if_neg (by omega)]; exact Prod.ext (by simp only; omega) rfl

set_option exponentiation.threshold 5000 in
/-- the two rays of the two sides: `R` is the image of `A` -/
theorem move_of_ray {p A R : Nat} (hz : z ≤ 800)
    (h0 : ray z p (A % 2 ^ 2048) (R % 2 ^ 2048) = true) (h1 : ray z p (A >>> 2048) (R >>> 2048) = true)
    {h : Nat} (hh : h ≤ 1) :
    (∀ Y, R.testBit Y = true → ∃ Y', A.testBit Y' = true ∧ dec z h Y = sh p (dec z h Y')) ∧
    (∀ Y', A.testBit Y' = true → ∃ Y, R.testBit Y = true ∧ dec z h Y = sh p (dec z h Y')) := by
  have lowb : ∀ (M i : Nat), (M % 2 ^ 2048).testBit i = true ↔ i < 2048 ∧ M.testBit i = true := by
    intro M i; rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  have hib : ∀ (M i : Nat), (M >>> 2048).testBit i = M.testBit (2048 + i) := fun M i => Nat.testBit_shiftRight ..
  constructor
  · intro Y hY
    by_cases hs : Y < 2048
    · have b := (lowb R Y).2 ⟨hs, hY⟩
      by_cases hn : Y < z
      · obtain ⟨c1, c2⟩ := (ray_neg h0 Y hn).2 b
        refine ⟨Y + p, ((lowb A _).1 c2).2, ?_⟩
        rw [dec_lo hs, dec_lo (by omega)]
        rw [sh_lt (by omega)]; exact Prod.ext (by simp only; omega) rfl
      · obtain ⟨c1, c2⟩ := (ray_pos h0 Y (by omega)).1.1 b
        refine ⟨Y - p, ((lowb A _).1 c2).2, ?_⟩
        rw [dec_lo hs, dec_lo (by omega)]
        rw [sh_ge (by omega)]; exact Prod.ext (by simp only; omega) rfl
    · obtain ⟨X, rfl⟩ : ∃ X, Y = 2048 + X := ⟨Y - 2048, by omega⟩
      have b : (R >>> 2048).testBit X = true := by rw [hib]; exact hY
      by_cases hn : X < z
      · obtain ⟨c1, c2⟩ := (ray_neg h1 X hn).2 b
        rw [hib] at c2
        refine ⟨_, c2, ?_⟩
        rw [dec_hi, dec_hi]
        rw [sh_lt (by omega)]; exact Prod.ext (by simp only; omega) rfl
      · obtain ⟨c1, c2⟩ := (ray_pos h1 X (by omega)).1.1 b
        rw [hib] at c2
        refine ⟨_, c2, ?_⟩
        rw [dec_hi, dec_hi]
        rw [sh_ge (by omega)]; exact Prod.ext (by simp only; omega) rfl
  · intro Y hY
    by_cases hs : Y < 2048
    · have b := (lowb A Y).2 ⟨hs, hY⟩
      by_cases hn : Y < z
      · obtain ⟨c1, c2⟩ := (ray_neg h0 Y hn).1.1 b
        refine ⟨Y - p, ((lowb R _).1 c2).2, ?_⟩
        rw [dec_lo hs, dec_lo (by omega)]
        rw [sh_lt (by omega)]; exact Prod.ext (by simp only; omega) rfl
      · have c2 := (ray_pos h0 Y (by omega)).2 b
        have c := (lowb R _).1 c2
        refine ⟨Y + p, c.2, ?_⟩
        rw [dec_lo hs, dec_lo c.1]
        rw [sh_ge (by omega)]; exact Prod.ext (by simp only; omega) rfl
    · obtain ⟨X, rfl⟩ : ∃ X, Y = 2048 + X := ⟨Y - 2048, by omega⟩
      have b : (A >>> 2048).testBit X = true := by rw [hib]; exact hY
      by_cases hn : X < z
      · obtain ⟨c1, c2⟩ := (ray_neg h1 X hn).1.1 b
        rw [hib] at c2
        refine ⟨_, c2, ?_⟩
        rw [dec_hi, dec_hi]
        rw [sh_lt (by omega)]; exact Prod.ext (by simp only; omega) rfl
      · have c2 := (ray_pos h1 X (by omega)).2 b
        rw [hib] at c2
        refine ⟨_, c2, ?_⟩
        rw [dec_hi, dec_hi]
        rw [sh_ge (by omega)]; exact Prod.ext (by simp only; omega) rfl

end

/-- `Joined` and `Grp.Good` from the lengths and the links -/
theorem groups_ok {sd : Bool} {C p z h : Nat} (hz : 1 ≤ z) (hz' : z < 2048) (hh : h ≤ 1) :
    ∀ {gs : List (Nat × Nat × Nat × Nat)} {r : List NGrp} {l0 : List Nat} {b : Bool}, (l0 ≠ [] → b = true) →
    shape b gs = true → All2 (GOk C p (negM z) (posM z)) gs r →
    (∀ y ∈ l0 ++ r.flatMap NGrp.all, y < 4096) →
    Linked (Adj sd) ((l0 ++ r.flatMap NGrp.all).map (dec z h)) →
    (∀ n ∈ r, ∀ y ∈ n.H, ∃ e, dec z h y = sh p e) →
    (∀ y, y ∈ l0 ++ r.flatMap NGrp.all → ∀ Y, Y ∈ l0 ++ r.flatMap NGrp.all → Y = shI (negM z) p y →
      dec z h Y = sh p (dec z h y)) →
    (∀ g ∈ r.map (NGrp.toG z h p), g.Good sd p) ∧ Joined sd b (l0.map (dec z h)) (r.map (NGrp.toG z h p))
  | [], [], l0, _, _, _, _, _, hl, _, _ => by
    refine ⟨by simp, ?_⟩
    simpa [Joined] using hl
  | [], _ :: _, _, _, _, _, h, _, _, _, _ => absurd h id
  | _ :: _, [], _, _, _, _, h, _, _, _, _ => absurd h id
  | g :: gs, n :: r, l0, b, hb0, hs, ho, hb, hl, hm, hsh => by
    obtain ⟨o, ho⟩ := ho
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨s1, s2, s3⟩, s5⟩ := hs
    have hp0 : (0 : Int) ≤ p := Int.natCast_nonneg p
    have ne : ∀ {l : List Nat}, l ≠ [] ↔ l.length ≠ 0 := by
      intro l; rw [Ne, Ne, List.length_eq_zero_iff]
    have nH : n.H ≠ [] := ne.2 (by rw [o.lH]; exact s1)
    have e : l0 ++ (n :: r).flatMap NGrp.all = l0 ++ ((n.u ++ (n.H ++ n.d)) ++ (n.L ++ r.flatMap NGrp.all)) := by
      simp [NGrp.all]
    rw [e, List.map_append, List.map_append] at hl
    have hl2 := hl.right
    have hlG := hl2.left
    have hlR := hl2.right
    have sub : ∀ y, y ∈ n.u ++ (n.H ++ n.d) → y ∈ l0 ++ (n :: r).flatMap NGrp.all := by
      intro y hy; rw [e]; exact List.mem_append_right _ (List.mem_append_left _ hy)
    have subR : ∀ y, y ∈ n.L ++ r.flatMap NGrp.all → y ∈ l0 ++ (n :: r).flatMap NGrp.all := by
      intro y hy; rw [e]; exact List.mem_append_right _ (List.mem_append_right _ hy)
    -- signs
    have opp : Linked Opp ((n.u ++ (n.H ++ n.d)).map (dec z h)) := by
      refine Linked.map (R := fun x y => Opp (dec z h x) (dec z h y)) _ (fun _ _ _ _ h => h) ?_
      exact opp_of_alt hz hz' hh (fun y hy => hb y (sub y hy)) o.alt
    have ro : Linked (RO sd) ((n.u ++ (n.H ++ n.d)).map (dec z h)) := linked_and hlG opp
    rw [List.map_append, List.map_append] at ro
    have roH := ro.right.left
    have hmH : ∀ x ∈ n.H.map (dec z h), sh p (unsh p x) = x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨f, hf⟩ := hm n (by simp) y hy
      rw [hf, unsh_sh hp0]
    have mu : ∀ y ∈ n.u, y ∈ l0 ++ (n :: r).flatMap NGrp.all := fun y hy => sub y (by simp [hy])
    have mH : ∀ y ∈ n.H, y ∈ l0 ++ (n :: r).flatMap NGrp.all := fun y hy => sub y (by simp [hy])
    have md : ∀ y ∈ n.d, y ∈ l0 ++ (n :: r).flatMap NGrp.all := fun y hy => sub y (by simp [hy])
    -- first element of H
    have uH : n.u ≠ [] → ∃ yu yH, n.u.head? = some yu ∧ n.H.head? = some yH ∧ dec z h yH = sh p (dec z h yu) := by
      intro hu
      obtain ⟨yu, hyu⟩ := Option.ne_none_iff_exists'.1 (fun h => hu (List.head?_eq_none_iff.1 h))
      have := o.hu hu nH
      rw [hyu] at this
      have mm := List.mem_of_head? this
      exact ⟨yu, _, hyu, this, hsh yu (mu yu (List.mem_of_head? hyu)) _ (mH _ mm) rfl⟩
    have dH : n.d ≠ [] → ∃ yd yH, n.d.getLast? = some yd ∧ n.H.getLast? = some yH ∧ dec z h yH = sh p (dec z h yd) := by
      intro hd
      obtain ⟨yd, hyd⟩ := Option.ne_none_iff_exists'.1 (fun h => hd (List.getLast?_eq_none_iff.1 h))
      have := o.hd hd nH
      rw [hyd] at this
      have mm := List.mem_of_getLast? this
      exact ⟨yd, _, hyd, this, hsh yd (md yd (List.mem_of_getLast? hyd)) _ (mH _ mm) rfl⟩
    have good : (n.toG z h p).Good sd p := by
      refine ⟨by simp [NGrp.toG, nH], ?_, ro.left, ro.right.right, ?_, ?_⟩
      · refine Linked.map _ (fun a b ha hb h => ?_) roH
        refine RO.of_move hp0 ?_
        rw [hmH a ha, hmH b hb]; exact h
      · intro hu
        have hu' : n.u ≠ [] := by rintro e; simp [NGrp.toG, e] at hu
        obtain ⟨yu, yH, a1, a2, a3⟩ := uH hu'
        constructor
        · simp only [NGrp.toG, List.head?_map, a1, a2, Option.map_some, a3, unsh_sh hp0]
        · intro x y hx hy
          simp only [NGrp.toG, List.head?_map, a1, Option.map_some, Option.some.injEq] at hy
          rw [← hy, ← a3]
          refine ro.join x _ hx ?_
          rw [head_append (by simp [nH]), List.head?_map, a2]; rfl
      · intro hd
        have hd' : n.d ≠ [] := by rintro e; simp [NGrp.toG, e] at hd
        obtain ⟨yd, yH, a1, a2, a3⟩ := dH hd'
        constructor
        · simp only [NGrp.toG, List.getLast?_map, a1, a2, Option.map_some, a3, unsh_sh hp0]
        · intro x y hx hy
          simp only [NGrp.toG, List.getLast?_map, a1, Option.map_some, Option.some.injEq] at hx
          rw [← hx, ← a3]
          refine ro.right.join _ y ?_ hy
          rw [List.getLast?_map, a2]; rfl
    have ih := groups_ok (sd := sd) (C := C) (p := p) hz hz' hh (gs := gs) (r := r) (l0 := n.L) (h := h) (b := true)
      (fun _ => rfl) s5 ho
      (fun y hy => hb y (subR y hy)) hlR (fun n hn => hm n (List.mem_cons_of_mem _ hn))
      (fun y hy Y hY => hsh y (subR y hy) Y (subR Y hY))
    have gsr : r ≠ [] → gs ≠ [] := by
      rintro h1 rfl
      cases r with
      | nil => exact h1 rfl
      | cons _ _ => exact ho
    have hd0 : (n.L.map (dec z h)) ≠ [] ∨ (r.map (NGrp.toG z h p)) ≠ [] → n.d ≠ [] := by
      intro h1
      have : g.2.2.1 ≠ 0 := s3 (by
        rcases h1 with h1 | h1
        · left; rw [← o.lL]; exact ne.1 (by rintro e; simp [e] at h1)
        · right; exact gsr (by rintro e; simp [e] at h1))
      exact ne.2 (by rw [o.ld]; exact this)
    refine ⟨?_, ?_⟩
    · intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact good
      · exact ih.1 g' hg'
    · refine ⟨hl.left, ?_, ?_, ?_, ?_, ih.2⟩
      · intro h0
        have hb1 : b = true := by
          rcases h0 with h0 | h0
          · exact h0
          · exact hb0 (by rintro e; simp [e] at h0)
        have hu : n.u ≠ [] := ne.2 (by rw [o.lu]; exact s2 hb1)
        simp [NGrp.toG, hu]
      · intro x y hx hy
        have hu : n.u ≠ [] := by rintro e; simp [NGrp.toG, e] at hy
        refine hl.join x y hx ?_
        rw [List.map_append, head_append (by simp [hu]), List.map_append, head_append (by simp [hu])]; exact hy
      · intro h0; have := hd0 h0; simp [NGrp.toG, this]
      · intro x y hx hy
        have hd : n.d ≠ [] := by rintro e; simp [NGrp.toG, e] at hx
        refine hl2.join x y ?_ ?_
        · rw [List.map_append, List.map_append, last_append (by simp [hd]), last_append (by simp [hd])]; exact hx
        · cases hL : n.L with
          | cons a L => rw [NGrp.toG, hL] at hy; rw [← hy]; rfl
          | nil =>
            cases r with
            | nil => rw [NGrp.toG, hL] at hy; simp [firstOf] at hy
            | cons n' r =>
              have hu : n'.u ≠ [] := by
                rintro e; rw [NGrp.toG, hL] at hy; simp [firstOf, NGrp.toG, e] at hy
              rw [NGrp.toG, hL] at hy
              have hy : (n'.u.map (dec z h)).head? = some y := hy
              rw [List.nil_append, List.flatMap_cons, NGrp.all, List.append_assoc, List.map_append,
                head_append (by simp [hu])]
              exact hy

theorem lastLow_eq {C p Q Q' q : Nat} (z h : Nat) : ∀ {gs : List (Nat × Nat × Nat × Nat)} {r : List NGrp} {L : List Elem},
    All2 (GOk C p Q Q') gs r → gs ≠ [] → lastLen gs ≠ 0 → lastLow r q →
    lastL L (r.map (NGrp.toG z h p)) ≠ [] ∧ (lastL L (r.map (NGrp.toG z h p))).getLast? = some (dec z h q)
  | [], _, _, _, h, _, _ => absurd rfl h
  | _ :: _, [], _, h, _, _, _ => absurd h id
  | [g], [n], L, ho, _, h1, h2 => by
    have hn : n.L ≠ [] := by rintro e; have := ho.1.lL; rw [e] at this; exact h1 this.symm
    have := h2 hn
    refine ⟨by simp [lastL, NGrp.toG, hn], ?_⟩
    simp [lastL, NGrp.toG, List.getLast?_map, this]
  | [_], _ :: _ :: _, _, h, _, _, _ => absurd h.2 id
  | _ :: _ :: _, [_], _, h, _, _, _ => absurd h.2 id
  | _ :: g :: gs, n :: m :: r, L, ho, _, h1, h2 =>
    lastLow_eq z h (gs := g :: gs) (r := m :: r) (L := (n.toG z h p).L) ho.2 (by simp) h1 h2

theorem xor3 {m l v : Bool} {p a b c : Nat} (e1 : m = true ↔ 0 < p) (e2 : l = true ↔ 0 < a) (e3 : v = true ↔ 0 < b)
    (h : p = a + b + c) (h1 : p ≤ 1) : (m ^^ (l || v)) = true ↔ 0 < c := by
  cases m <;> cases l <;> cases v <;> simp at e1 e2 e3 ⊢ <;> omega

set_option exponentiation.threshold 5000 in
/-- **A checked strip path gives objects for all t.** -/
theorem strip_sound {K : Kind} {a b p k0 : Nat} {gs : List (Nat × Nat × Nat × Nat)} {x0 D q : Nat}
    (h : stripOk K a b p k0 gs x0 D q = true) (t : Nat) :
    ∃ l : List Elem, Exact K ((a : Int) - p + t * p) ((b : Int) - p + t * p) l ∧ Linked (Adj K.twoSided) l ∧
      (q ≠ 0 → l.head? = some (dec (a + K.h + 1) K.h x0) ∧ l.getLast? = some (dec (a + K.h + 1) K.h q)) := by
  unfold stripOk at h
  simp only [and'_eq] at h
  obtain ⟨hz, hs, hq, h⟩ := h
  obtain ⟨k1, k2, k3, kc, p1, pa, pb, ab, a7⟩ := of_decide_eq_true hz
  have hK : K.Ok := ⟨k1, k2, k3⟩
  obtain ⟨l0, D', x', M', N1, N2, px, h, s0⟩ := wk_sound h
  obtain ⟨r, x'', M, px', Lo, V, hf, ho, pt, lo, bl, la, -⟩ := grps_sound h
  simp only [and'_eq, stripFin, Nat.beq_eq] at hf
  obtain ⟨hpq, hM, hL, r0, r1⟩ := hf
  generalize hzz : a + K.h + 1 = z at *
  have P := s0.part.append pt
  have m1 : ∀ Y, M.testBit Y = true ↔ Y < 4096 ∧ InSet K a b (dec z K.h Y) := by
    rw [hM]; exact testBit_setM hK kc (by omega) (by omega) (by omega) (by omega) (by omega)
  have m0 : ∀ Y, (setM K z (1 + p) (z + b - p)).testBit Y = true ↔ Y < 4096 ∧ InSet K ((a : Int) - p) ((b : Int) - p) (dec z K.h Y) :=
    testBit_setM hK kc (by omega) (by omega) (by omega) (by omega) (by omega)
  have hP : ∀ Y, Y ∈ l0 ++ r.flatMap NGrp.all ↔ Y < 4096 ∧ InSet K a b (dec z K.h Y) := by
    intro Y; rw [← m1, P.mask]; simp
  have lo' : ∀ Y, Lo.testBit Y = true ↔ Y ∈ l0 ++ r.flatMap NGrp.L := by
    intro Y; rw [lo, s0.mask, List.mem_append]; simp [or_comm]
  have bl' : ∀ Y, V.testBit Y = true ↔ Y ∈ r.flatMap (fun n => n.u ++ n.d) := by intro Y; rw [bl]; simp
  have cnt : ∀ Y, (l0 ++ r.flatMap NGrp.all).count Y = (l0 ++ r.flatMap NGrp.L).count Y +
      (r.flatMap (fun n => n.u ++ n.d)).count Y + (r.flatMap NGrp.H).count Y := by
    intro Y; rw [List.count_append, List.count_append, count_ngrp]; omega
  have cle : ∀ Y, (l0 ++ r.flatMap NGrp.all).count Y ≤ 1 := List.nodup_iff_count.1 P.nodup
  have hAb : ∀ Y, (setM K z (1 + p) (z + b - p) ^^^ Lo).testBit Y = true ↔
      (Y < 4096 ∧ InSet K ((a : Int) - p) ((b : Int) - p) (dec z K.h Y)) ∧ ¬ Y ∈ l0 ++ r.flatMap NGrp.L := by
    intro Y
    rw [← m0, ← lo', Nat.testBit_xor]
    have : (Lo &&& setM K z (1 + p) (z + b - p)).testBit Y = Lo.testBit Y := congrArg (·.testBit Y) hL
    rw [Nat.testBit_and] at this
    cases h1 : Lo.testBit Y <;> cases h2 : (setM K z (1 + p) (z + b - p)).testBit Y <;> simp_all
  have hLT : ∀ Y, Y ∈ l0 ++ r.flatMap NGrp.L → InSet K ((a : Int) - p) ((b : Int) - p) (dec z K.h Y) := by
    intro Y hY
    have : (Lo &&& setM K z (1 + p) (z + b - p)).testBit Y = Lo.testBit Y := congrArg (·.testBit Y) hL
    rw [(lo' Y).2 hY, Nat.testBit_and, Bool.and_eq_true] at this
    exact ((m0 Y).1 this.2).2
  have hRb : ∀ Y, (setM K z 1 (z + b) ^^^ (Lo ||| V)).testBit Y = true ↔ Y ∈ r.flatMap NGrp.H := by
    intro Y
    rw [← hM, Nat.testBit_xor, Nat.testBit_or]
    have c := cnt Y
    have c1 := cle Y
    have e1 : M.testBit Y = true ↔ 0 < (l0 ++ r.flatMap NGrp.all).count Y := by rw [List.count_pos_iff, hP, m1]
    have e2 : Lo.testBit Y = true ↔ 0 < (l0 ++ r.flatMap NGrp.L).count Y := by rw [List.count_pos_iff, lo']
    have e3 : V.testBit Y = true ↔ 0 < (r.flatMap (fun n => n.u ++ n.d)).count Y := by rw [List.count_pos_iff, bl']
    rw [← List.count_pos_iff]
    exact xor3 e1 e2 e3 c c1
  obtain ⟨mv, mv'⟩ := move_of_ray (z := z) (p := p) (by omega) r0 r1 k1
  -- the links
  have nz : ∀ Y, Y ∈ l0 ++ r.flatMap NGrp.all → Y ≠ 0 ∧ (K.twoSided = false → Y < 2048) ∧ (Y < 2048 → Y < 1024) := by
    intro Y hY
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := (hP Y).1 hY
    by_cases hs : Y < 2048
    · rw [dec_lo hs] at g4 g5; simp only [Bool.false_eq_true, if_false] at g4 g5
      exact ⟨by omega, fun _ => hs, fun _ => by omega⟩
    · refine ⟨by omega, fun ht => ?_, fun h => absurd h hs⟩
      obtain ⟨X, rfl⟩ : ∃ X, Y = 2048 + X := ⟨Y - 2048, by omega⟩
      rw [dec_hi] at g2; rw [ht] at g2; cases g2 rfl
  have lk : Linked (Adj K.twoSided) ((l0 ++ r.flatMap NGrp.all).map (dec z K.h)) := by
    refine P.link.left.map _ fun x y hx hy hxy => ?_
    have nx := nz x hx; have ny := nz y hy
    exact adj_of_nx k1 (by omega) (by omega) hxy ny.1 (fun ht => ⟨nx.2.1 ht, ny.2.1 ht⟩) (fun _ => ⟨nx.2.2, ny.2.2⟩)
  have hHs : ∀ n ∈ r, ∀ y ∈ n.H, ∃ Y', dec z K.h y = sh p (dec z K.h Y') := by
    intro n hn y hy
    obtain ⟨Y', -, e⟩ := mv y ((hRb y).2 (List.mem_flatMap.2 ⟨n, hn, hy⟩))
    exact ⟨Y', e⟩
  have shi : ∀ y, y ∈ l0 ++ r.flatMap NGrp.all → ∀ Y, Y ∈ l0 ++ r.flatMap NGrp.all → Y = shI (negM z) p y →
      dec z K.h Y = sh p (dec z K.h y) := by
    intro y hy Y hY e
    have b := ((hP y).1 hy).1
    have n := testBit_negM (z := z) (h := K.h) (by omega) (by omega) k1 b
    have n1 := nz y hy
    have n2 := nz Y hY
    have e' : Y = if (dec z K.h y).1 < 0 then y - p else y + p := by
      rw [e]; unfold shI
      cases hb : Nat.beq (Nat.land (negM z) (Nat.shiftLeft 1 y)) 0 with
      | true =>
        have := testBit_of_land (Nat.eq_of_beq_eq_true hb)
        rw [this] at n; rw [if_neg (by rw [← n]; simp)]; rfl
      | false =>
        rw [if_pos]; · rfl
        rw [← n]
        cases h' : (negM z).testBit y with
        | true => rfl
        | false =>
          have : (negM z) &&& (1 <<< y) = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hi : y = i
            · subst hi; rw [h']; rfl
            · simp [hi]
          have : Nat.beq (Nat.land (negM z) (Nat.shiftLeft 1 y)) 0 = true := by rw [Nat.beq_eq]; exact this
          rw [this] at hb; cases hb
    by_cases hs : y < 2048
    · have n1 := n1.2.2 hs
      by_cases hv : (dec z K.h y).1 < 0
      · rw [if_pos hv] at e'
        rw [dec_lo hs] at hv ⊢; simp only at hv
        rw [sh_lt hv, dec_lo (by omega)]; exact Prod.ext (by simp only; omega) rfl
      · rw [if_neg hv] at e'
        rw [dec_lo hs] at hv ⊢; simp only at hv
        rw [sh_ge hv, dec_lo (by omega)]; exact Prod.ext (by simp only; omega) rfl
    · obtain ⟨X, rfl⟩ : ∃ X, y = 2048 + X := ⟨y - 2048, by omega⟩
      by_cases hv : (dec z K.h (2048 + X)).1 < 0
      · rw [if_pos hv] at e'
        have : 2048 ≤ Y := by
          by_cases h : Y < 2048
          · have := n2.2.2 h; omega
          · omega
        obtain ⟨X', rfl⟩ : ∃ X', Y = 2048 + X' := ⟨Y - 2048, by omega⟩
        rw [dec_hi X] at hv; simp only at hv
        rw [dec_hi X, sh_lt hv, dec_hi X']; exact Prod.ext (by simp only; omega) rfl
      · rw [if_neg hv] at e'
        obtain ⟨X', rfl⟩ : ∃ X', Y = 2048 + X' := ⟨Y - 2048, by omega⟩
        rw [dec_hi X] at hv; simp only at hv
        rw [dec_hi X, sh_ge hv, dec_hi X']; exact Prod.ext (by simp only; omega) rfl
  have hg := groups_ok (sd := K.twoSided) (C := wC K z) (p := p) (z := z) (h := K.h) (by omega) (by omega) k1
    (gs := gs) (r := r) (l0 := l0) (fun h => decide_eq_true (by rw [← s0.len]; exact fun e => h (List.length_eq_zero_iff.1 e))) hs ho (fun y hy => ((hP y).1 hy).1) lk
    (fun n hn y hy => by obtain ⟨Y', e⟩ := hHs n hn y hy; exact ⟨_, e⟩) shi
  -- the path itself
  have hp0 : (0 : Int) ≤ p := Int.natCast_nonneg p
  have f1 : flat p (l0.map (dec z K.h)) (r.map (NGrp.toG z K.h p)) 1 = (l0 ++ r.flatMap NGrp.all).map (dec z K.h) := by
    unfold flat
    rw [List.map_append, List.flatMap_map, List.map_flatMap]
    congr 1
    refine congrArg List.flatten (List.map_congr_left fun n hn => ?_)
    have : ∀ y ∈ n.H, sh p (unsh p (dec z K.h y)) = dec z K.h y := by
      intro y hy
      obtain ⟨Y', e⟩ := hHs n hn y hy
      rw [e, unsh_sh hp0]
    simp only [NGrp.toG, Grp.at, NGrp.all, List.map_append, List.map_map]
    simpa using this
  have inj : ∀ {l : List Nat}, l.Nodup → (l.map (dec z K.h)).Nodup := by
    intro l hl
    exact List.pairwise_map.2 (hl.imp fun h e => h (dec_inj e))
  have x1 : Exact K ((a : Int) - p + p) ((b : Int) - p + p) (flat p (l0.map (dec z K.h)) (r.map (NGrp.toG z K.h p)) 1) := by
    rw [f1, Int.sub_add_cancel, Int.sub_add_cancel, exact_iff]
    refine ⟨inj P.nodup, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 he; exact ((hP Y).1 hY).2
    · obtain ⟨Y, hY, rfl⟩ := exists_dec hK (z := z) (by omega) (by omega) he
      exact List.mem_map.2 ⟨Y, (hP Y).2 ⟨hY, he⟩, rfl⟩
  have x0 : Exact K ((a : Int) - p) ((b : Int) - p) (flat p (l0.map (dec z K.h)) (r.map (NGrp.toG z K.h p)) 0) := by
    have e1 : lows (l0.map (dec z K.h)) (r.map (NGrp.toG z K.h p)) = (l0 ++ r.flatMap NGrp.L).map (dec z K.h) := by
      unfold lows; rw [List.map_append, List.flatMap_map, List.map_flatMap]; rfl
    have e2 : (highs p (r.map (NGrp.toG z K.h p)) 0).map (sh p) = (r.flatMap NGrp.H).map (dec z K.h) := by
      unfold highs
      rw [List.flatMap_map, List.map_flatMap, List.map_flatMap]
      refine congrArg List.flatten (List.map_congr_left fun n hn => ?_)
      have : ∀ y ∈ n.H, sh p (unsh p (dec z K.h y)) = dec z K.h y := by
        intro y hy
        obtain ⟨Y', e⟩ := hHs n hn y hy
        rw [e, unsh_sh hp0]
      simp only [NGrp.toG, Grp.at, List.map_map]
      simpa using this
    have nL : (l0 ++ r.flatMap NGrp.L).Nodup := List.nodup_iff_count.2 fun Y => by
      have := cnt Y; have := cle Y; omega
    have nHs : (r.flatMap NGrp.H).Nodup := List.nodup_iff_count.2 fun Y => by
      have := cnt Y; have := cle Y; omega
    intro e
    rw [count_flat, e1, ← count_sh hp0 (highs _ _ _) e, e2]
    have c1 := List.nodup_iff_count.1 (inj nL) e
    have c2 := List.nodup_iff_count.1 (inj nHs) (sh p e)
    have p1 : 0 < ((l0 ++ r.flatMap NGrp.L).map (dec z K.h)).count e → InSet K ((a : Int) - p) ((b : Int) - p) e := by
      intro h
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 h); exact hLT Y hY
    have p2 : 0 < ((r.flatMap NGrp.H).map (dec z K.h)).count (sh p e) → InSet K ((a : Int) - p) ((b : Int) - p) e ∧
        ¬ 0 < ((l0 ++ r.flatMap NGrp.L).map (dec z K.h)).count e := by
      intro h
      obtain ⟨Y, hY, he⟩ := List.mem_map.1 (List.count_pos_iff.1 h)
      obtain ⟨Y', hY', he'⟩ := mv Y ((hRb Y).2 hY)
      have : dec z K.h Y' = e := sh_inj hp0 (he'.symm.trans he)
      have hh := (hAb Y').1 hY'
      refine ⟨this ▸ hh.1.2, fun h' => hh.2 ?_⟩
      obtain ⟨Y2, h2, e3⟩ := List.mem_map.1 (List.count_pos_iff.1 h')
      rw [dec_inj (this.trans e3.symm)]; exact h2
    constructor
    · intro he
      obtain ⟨Y', hY', rfl⟩ := exists_dec hK (z := z) (by omega) (by omega) he
      by_cases hl : Y' ∈ l0 ++ r.flatMap NGrp.L
      · have : 0 < ((l0 ++ r.flatMap NGrp.L).map (dec z K.h)).count (dec z K.h Y') :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨Y', hl, rfl⟩)
        have := mt (fun h => (p2 h).2) (fun h => h this)
        omega
      · obtain ⟨Y, hY, e⟩ := mv' Y' ((hAb Y').2 ⟨⟨hY', he⟩, hl⟩)
        have : 0 < ((r.flatMap NGrp.H).map (dec z K.h)).count (sh p (dec z K.h Y')) :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨Y, (hRb Y).1 hY, e⟩)
        have := (p2 this).2
        omega
    · intro he
      have a1 := mt p1 he
      have a2 := mt (fun h => (p2 h).1) he
      omega
  obtain ⟨l, y1, y2, y3, y4⟩ := pump hK (by omega) (by omega) (by omega) hg.1 hg.2 x1 x0 t
  refine ⟨l, y1, y2, fun hq0 => ?_⟩
  rw [or'_eq, Nat.beq_eq] at hq hpq
  obtain ⟨j1, j2, j3⟩ := of_decide_eq_true (hq.resolve_left hq0)
  have hpq := Nat.eq_of_beq_eq_true (hpq.resolve_left hq0)
  have hl0 : l0 ≠ [] := by rintro e; have := s0.len; rw [e] at this; exact j1 this.symm
  constructor
  · rw [y3 (by simp [hl0]), List.head?_map]
    have := s0.head
    rw [head_append hl0] at this
    rw [this]; rfl
  · obtain ⟨u1, u2⟩ := lastLow_eq z K.h (L := l0.map (dec z K.h)) ho j2 j3 la
    rw [y4 u1, u2, hpq]

end CubePlusC
