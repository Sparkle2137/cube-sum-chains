import CubePlusC.Linked
/-!
# The pumping lemma (Lemma 8), in a form with explicit blocks

A path is cut into low parts (they stay), and high groups `u ++ H ++ d` between them. One pumping step moves every element
of a group away from 0 by p and puts the block `u` in front of it and the block `d` behind it. Neighbours inside a group
have different signs, so their sums do not change. In the paper the blocks `u`, `d` are described by the strand graph of a
pattern; here they are given explicitly, and the conditions are those that can be checked on one path.
-/
namespace CubePlusC

/-- legal neighbours; `sd` is true for two-sided kinds -/
def Adj (sd : Bool) (x y : Elem) : Prop :=
  (∃ k : Nat, x.1 + y.1 = 2 * (k : Int) ^ 3) ∧ (sd = true → x.2 ≠ y.2)

theorem Adj.symm {sd : Bool} {x y : Elem} (h : Adj sd x y) : Adj sd y x :=
  ⟨by obtain ⟨k, hk⟩ := h.1; exact ⟨k, by omega⟩, fun e => (h.2 e).symm⟩

/-- move away from 0 by d (values are doubled) -/
def sh (d : Int) (e : Elem) : Elem := if e.1 < 0 then (e.1 - 2 * d, e.2) else (e.1 + 2 * d, e.2)

/-- different signs -/
def Opp (x y : Elem) : Prop := (x.1 < 0 ∧ 0 ≤ y.1) ∨ (0 ≤ x.1 ∧ y.1 < 0)

/-- legal neighbours with different signs -/
def RO (sd : Bool) (x y : Elem) : Prop := Adj sd x y ∧ Opp x y

theorem sh_snd (d : Int) (e : Elem) : (sh d e).2 = e.2 := by unfold sh; split <;> rfl

theorem sh_neg {d : Int} (hd : 0 ≤ d) (e : Elem) : (sh d e).1 < 0 ↔ e.1 < 0 := by
  unfold sh; split <;> simp only <;> omega

theorem sh_inj {d : Int} (hd : 0 ≤ d) {e f : Elem} (h : sh d e = sh d f) : e = f := by
  have h1 := sh_neg hd e
  have h2 := sh_neg hd f
  have h3 := congrArg Prod.snd h
  rw [sh_snd, sh_snd] at h3
  have h4 := congrArg Prod.fst h
  rw [h] at h1
  refine Prod.ext ?_ h3
  unfold sh at h4
  split at h4 <;> split at h4 <;> simp only at h4 <;> omega

theorem RO.move {sd : Bool} {d : Int} (hd : 0 ≤ d) {x y : Elem} (h : RO sd x y) :
    RO sd (CubePlusC.sh d x) (CubePlusC.sh d y) := by
  obtain ⟨⟨⟨k, hk⟩, h2⟩, h3⟩ := h
  refine ⟨⟨⟨k, ?_⟩, by rw [sh_snd, sh_snd]; exact h2⟩, ?_⟩
  · unfold CubePlusC.sh; rcases h3 with h3 | h3 <;> split <;> split <;> simp only <;> omega
  · have a := sh_neg hd x; have b := sh_neg hd y; unfold Opp at *; omega

theorem RO.of_move {sd : Bool} {d : Int} (hd : 0 ≤ d) {x y : Elem} (h : RO sd (sh d x) (sh d y)) : RO sd x y := by
  obtain ⟨⟨⟨k, hk⟩, h2⟩, h3⟩ := h
  have a := sh_neg hd x
  have b := sh_neg hd y
  rw [sh_snd, sh_snd] at h2
  have h3 : Opp x y := by unfold Opp at *; omega
  refine ⟨⟨⟨k, ?_⟩, h2⟩, h3⟩
  unfold sh at hk; rcases h3 with h3 | h3 <;> split at hk <;> split at hk <;> simp only at hk <;> omega

/-- a high group (its elements before the first pumping step in `H`) and the low part behind it -/
structure Grp where
  u : List Elem
  H : List Elem
  d : List Elem
  L : List Elem

/-- the group after t steps -/
def Grp.at (p : Int) (g : Grp) : Nat → List Elem
  | 0 => g.H
  | t + 1 => g.u ++ (g.at p t).map (sh p) ++ g.d

/-- the path after t steps -/
def flat (p : Int) (L : List Elem) (r : List Grp) (t : Nat) : List Elem :=
  L ++ r.flatMap fun g => g.at p t ++ g.L

/-- the conditions on one group -/
structure Grp.Good (sd : Bool) (p : Int) (g : Grp) : Prop where
  ne : g.H ≠ []
  lH : Linked (RO sd) g.H
  lu : Linked (RO sd) g.u
  ld : Linked (RO sd) g.d
  hu : g.u ≠ [] → g.H.head? = g.u.head? ∧ ∀ x y, g.u.getLast? = some x → g.u.head? = some y → RO sd x (sh p y)
  hd : g.d ≠ [] → g.H.getLast? = g.d.getLast? ∧ ∀ x y, g.d.getLast? = some x → g.d.head? = some y → RO sd (sh p x) y

section
variable {sd : Bool} {p : Int}

theorem Grp.Good.at (hp : 0 ≤ p) {g : Grp} (h : g.Good sd p) : ∀ t, g.at p t ≠ [] ∧ Linked (RO sd) (g.at p t) ∧
    (g.u ≠ [] → (g.at p t).head? = g.u.head?) ∧ (g.d ≠ [] → (g.at p t).getLast? = g.d.getLast?)
  | 0 => ⟨h.ne, h.lH, fun e => (h.hu e).1, fun e => (h.hd e).1⟩
  | t + 1 => by
    obtain ⟨i1, i2, i3, i4⟩ := h.at hp t
    have m1 : (g.at p t).map (sh p) ≠ [] := by simpa using i1
    have m2 : Linked (RO sd) ((g.at p t).map (sh p)) := i2.map _ fun _ _ _ _ => RO.move hp
    refine ⟨by simp [Grp.at, i1], ?_, ?_, ?_⟩
    · refine linked_append (linked_append h.lu m2 ?_) h.ld ?_
      · intro x y hx hy
        have hu : g.u ≠ [] := by rintro e; rw [e] at hx; simp at hx
        rw [List.head?_map, i3 hu] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        exact (h.hu hu).2 x z hx hz
      · intro x y hx hy
        have hd : g.d ≠ [] := by rintro e; rw [e] at hy; simp at hy
        rw [last_append m1, List.getLast?_map, i4 hd] at hx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact (h.hd hd).2 z y hz hy
    · intro hu
      show (g.u ++ (g.at p t).map (sh p) ++ g.d).head? = _
      rw [List.append_assoc, head_append hu]
    · intro hd
      show (g.u ++ (g.at p t).map (sh p) ++ g.d).getLast? = _
      rw [last_append hd]

/-- the first element behind a group: of the low part, or of the next group -/
def firstOf : List Elem → List Grp → Option Elem
  | x :: _, _ => some x
  | [], [] => none
  | [], g :: _ => g.u.head?

/-- the conditions between the parts; `L` is the low part before the groups `r`; `b`: there is a group before `L` -/
def Joined (sd : Bool) : Bool → List Elem → List Grp → Prop
  | _, L, [] => Linked (Adj sd) L
  | b, L, g :: r => Linked (Adj sd) L ∧ (b = true ∨ L ≠ [] → g.u ≠ []) ∧
      (∀ x y, L.getLast? = some x → g.u.head? = some y → Adj sd x y) ∧
      (g.L ≠ [] ∨ r ≠ [] → g.d ≠ []) ∧
      (∀ x y, g.d.getLast? = some x → firstOf g.L r = some y → Adj sd x y) ∧ Joined sd true g.L r

theorem flat_cons (L : List Elem) (g : Grp) (r : List Grp) (t : Nat) :
    flat p L (g :: r) t = L ++ (g.at p t ++ flat p g.L r t) := by simp [flat]

theorem flat_first (hp : 0 ≤ p) (t : Nat) {L : List Elem} {r : List Grp} (hg : ∀ g ∈ r, g.Good sd p)
    (h : Joined sd true L r) : (flat p L r t).head? = firstOf L r := by
  cases L with
  | cons x L => rfl
  | nil =>
    cases r with
    | nil => rfl
    | cons g r =>
      obtain ⟨-, h2, -⟩ := h
      obtain ⟨i1, -, i3, -⟩ := (hg g (by simp)).at hp t
      rw [flat_cons, List.nil_append, head_append i1, i3 (h2 (Or.inl rfl))]; rfl

theorem flat_linked (hp : 0 ≤ p) (t : Nat) : ∀ {b : Bool} {L : List Elem} {r : List Grp}, (∀ g ∈ r, g.Good sd p) →
    Joined sd b L r → Linked (Adj sd) (flat p L r t)
  | _, L, [], _, h => by simpa [flat, Joined] using h
  | b, L, g :: r, hg, h => by
    obtain ⟨h1, h2, h2', h3, h3', h5⟩ := h
    obtain ⟨i1, i2, i3, i4⟩ := (hg g (by simp)).at hp t
    have hg' : ∀ g ∈ r, g.Good sd p := fun g hr => hg g (List.mem_cons_of_mem _ hr)
    have ih := flat_linked hp t hg' h5
    rw [flat_cons]
    refine linked_append h1 (linked_append (i2.imp fun _ _ h => h.1) ih ?_) ?_
    · intro x y hx hy
      have hd : g.d ≠ [] := by
        refine h3 ?_
        cases hL : g.L with
        | cons _ _ => exact Or.inl (by simp)
        | nil =>
          cases r with
          | nil => simp [flat, hL] at hy
          | cons _ _ => exact Or.inr (by simp)
      rw [i4 hd] at hx
      rw [flat_first hp t hg' h5] at hy
      exact h3' x y hx hy
    · intro x y hx hy
      have hL : L ≠ [] := by rintro e; simp [e] at hx
      rw [head_append i1, i3 (h2 (Or.inr hL))] at hy
      exact h2' x y hx hy

theorem flat_head {L : List Elem} (h : L ≠ []) (r : List Grp) (t : Nat) : (flat p L r t).head? = L.head? := by
  rw [flat, head_append h]

/-- the last low part -/
def lastL : List Elem → List Grp → List Elem
  | L, [] => L
  | _, g :: r => lastL g.L r

theorem flat_last (t : Nat) : ∀ {L : List Elem} {r : List Grp}, lastL L r ≠ [] →
    (flat p L r t).getLast? = (lastL L r).getLast?
  | L, [], _ => by simp [flat, lastL]
  | L, g :: r, h => by
    have ih := flat_last t (L := g.L) (r := r) h
    have : flat p g.L r t ≠ [] := by
      intro e; rw [e] at ih; exact h (List.getLast?_eq_none_iff.1 ih.symm)
    rw [flat_cons, ← List.append_assoc, last_append this, ih]; rfl

/-! ### Counting -/

/-- all low elements -/
def lows (L : List Elem) (r : List Grp) : List Elem := L ++ r.flatMap (·.L)
/-- all elements of the blocks -/
def blocks (r : List Grp) : List Elem := r.flatMap fun g => g.u ++ g.d
/-- all elements of the groups after t steps -/
def highs (p : Int) (r : List Grp) (t : Nat) : List Elem := r.flatMap fun g => g.at p t

theorem count_flat (L : List Elem) (r : List Grp) (t : Nat) (e : Elem) :
    (flat p L r t).count e = (lows L r).count e + (highs p r t).count e := by
  induction r generalizing L with
  | nil => simp [flat, lows, highs]
  | cons g r ih =>
    have := ih g.L
    simp only [flat_cons, List.count_append, this, lows, highs, List.flatMap_cons]
    omega

theorem count_highs_succ (r : List Grp) (t : Nat) (e : Elem) :
    (highs p r (t + 1)).count e = (blocks r).count e + ((highs p r t).map (sh p)).count e := by
  induction r with
  | nil => simp [highs, blocks]
  | cons g r ih =>
    simp only [highs, blocks, List.flatMap_cons, Grp.at, List.count_append, List.map_append] at *
    omega

theorem count_sh (hp : 0 ≤ p) (l : List Elem) (e : Elem) : (l.map (sh p)).count (sh p e) = l.count e := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases h : a = e
    · subst h; simp
    · have : sh p a ≠ sh p e := fun h' => h (sh_inj hp h')
      simp [h, this]

theorem count_sh_zero {l : List Elem} {e : Elem} (h : ∀ f, sh p f ≠ e) : (l.map (sh p)).count e = 0 := by
  rw [List.count_eq_zero]
  intro hm; obtain ⟨f, _, hf⟩ := List.mem_map.1 hm; exact h f hf

/-- a value is not of the form `sh p f` only if it is close to 0 -/
theorem sh_or (e : Elem) : (∃ f, sh p f = e) ∨ (-(2 * p) ≤ e.1 ∧ e.1 < 2 * p) := by
  by_cases h : e.1 < 2 * p
  · by_cases h' : -(2 * p) ≤ e.1
    · exact Or.inr ⟨h', h⟩
    · left; refine ⟨(e.1 + 2 * p, e.2), ?_⟩
      unfold sh; rw [if_pos (by simp only; omega)]; exact Prod.ext (by simp only; omega) rfl
  · left; refine ⟨(e.1 - 2 * p, e.2), ?_⟩
    unfold sh; rw [if_neg (by simp only; omega)]; exact Prod.ext (by simp only; omega) rfl

end

/-- `l` contains exactly the elements of the set, each of them once -/
def Exact (K : Kind) (a b : Int) (l : List Elem) : Prop :=
  ∀ e, (InSet K a b e → l.count e = 1) ∧ (¬ InSet K a b e → l.count e = 0)

theorem Exact.nodup {K a b l} (h : Exact K a b l) : l.Nodup := by
  rw [List.nodup_iff_count]
  intro e
  by_cases he : InSet K a b e
  · exact Nat.le_of_eq ((h e).1 he)
  · rw [(h e).2 he]; exact Nat.zero_le _

theorem Exact.mem {K a b l} (h : Exact K a b l) (e : Elem) : e ∈ l ↔ InSet K a b e := by
  by_cases he : InSet K a b e
  · exact ⟨fun _ => he, fun _ => List.count_pos_iff.1 (by rw [(h e).1 he]; exact Nat.one_pos)⟩
  · exact ⟨fun hm => absurd (List.count_pos_iff.2 hm) (by rw [(h e).2 he]; exact Nat.lt_irrefl 0), fun h => absurd h he⟩

theorem exact_iff {K a b} {l : List Elem} : Exact K a b l ↔ l.Nodup ∧ ∀ e, e ∈ l ↔ InSet K a b e := by
  constructor
  · exact fun h => ⟨h.nodup, h.mem⟩
  · rintro ⟨h1, h2⟩ e
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := List.nodup_iff_count.1 h1 e
      have b := List.count_pos_iff.2 ((h2 e).2 h)
      omega
    · exact List.count_eq_zero.2 fun hm => h ((h2 e).1 hm)

/-- kinds with α, β ≤ 1 and h ≤ 1 -/
def Kind.Ok (K : Kind) : Prop := K.h ≤ 1 ∧ K.α ≤ 1 ∧ K.β ≤ 1

section
variable {K : Kind} {a b p : Int}

theorem inSet_mono (hp : 0 ≤ p) {e : Elem} (h : InSet K a b e) : InSet K (a + p) (b + p) e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, by omega, by omega⟩

theorem inSet_sh (hK : K.Ok) (ha : 2 ≤ a) (hb : 1 ≤ b) (hp : 0 ≤ p) {e : Elem} (h0 : e.1 = 0 → K.cored = false) :
    InSet K (a + p) (b + p) (sh p e) ↔ InSet K a b e := by
  obtain ⟨k1, k2, k3⟩ := hK
  have c0 : ∀ v : Int, (v = 0 → K.cored = false) → (K.cored = true → v ≠ 0) := by
    intro v hv hc h; rw [hv h] at hc; cases hc
  obtain ⟨v, s⟩ := e
  have c0 := c0 v h0
  by_cases hv : v < 0
  · have e1 : sh p (v, s) = (v - 2 * p, s) := by unfold sh; rw [if_pos hv]
    rw [e1]; unfold InSet
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
      exact ⟨fun ⟨g1, g2, g3, g4, g5⟩ => ⟨by omega, g2, c0, by omega, by omega⟩,
        fun ⟨g1, g2, g3, g4, g5⟩ => ⟨by omega, g2, fun _ => by omega, by omega, by omega⟩⟩
  · have e1 : sh p (v, s) = (v + 2 * p, s) := by unfold sh; rw [if_neg hv]
    rw [e1]; unfold InSet
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
      exact ⟨fun ⟨g1, g2, g3, g4, g5⟩ => ⟨by omega, g2, c0, by omega, by omega⟩,
        fun ⟨g1, g2, g3, g4, g5⟩ => ⟨by omega, g2, fun hc => by have := c0 hc; omega, by omega, by omega⟩⟩

end

/-- **Pumping, sets.** `hs` is the only condition on the sets; it is checked on bit masks. -/
theorem flat_exact {K : Kind} {a b p : Int} (hK : K.Ok) (ha : 2 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p)
    {L : List Elem} {r : List Grp}
    (h1 : Exact K (a + p) (b + p) (flat p L r 1))
    (h0 : Exact K a b (flat p L r 0)) :
    ∀ t : Nat, Exact K (a + t * p) (b + t * p) (flat p L r t) := by
  have hp0 : 0 ≤ p := by omega
  have main : ∀ t : Nat, Exact K (a + t * p) (b + t * p) (flat p L r t) →
      Exact K (a + t * p + p) (b + t * p + p) (flat p L r (t + 1)) := by
    intro t ht e
    have htp : 0 ≤ (t : Int) * p := Int.mul_nonneg (Int.natCast_nonneg t) hp0
    have c1 := h1 e
    rw [count_flat, count_highs_succ] at c1 ⊢
    -- elements outside the set S_1 are neither low nor in a block
    rcases sh_or (p := p) e with ⟨f, rfl⟩ | hsmall
    · rw [count_sh hp0] at c1 ⊢
      have cf := ht f
      have cf0 := h0 f
      rw [count_flat] at cf cf0
      by_cases hz : f.1 = 0 ∧ K.cored = true
      · -- 0 is not in the set, and its image is no element of a pumped set part coming from 0
        have n0 : ¬ InSet K a b f := fun h => h.2.2.1 hz.2 hz.1
        have nt : ¬ InSet K (a + t * p) (b + t * p) f := fun h => h.2.2.1 hz.2 hz.1
        have cf := cf.2 nt
        have cf0 := cf0.2 n0
        have eq : (highs p r t).count f = (highs p r 0).count f := by omega
        rw [eq]
        have : InSet K (a + t * p + p) (b + t * p + p) (sh p f) ↔ InSet K (a + p) (b + p) (sh p f) := by
          have e1 : (sh p f).1 = 2 * p := by unfold sh; rw [if_neg (by omega)]; simp only; omega
          obtain ⟨k1, k2, k3⟩ := hK
          unfold InSet; rw [e1]
          constructor
          · rintro ⟨g1, g2, g3, g4, g5⟩; exact ⟨g1, g2, g3, by split <;> omega, by split <;> omega⟩
          · rintro ⟨g1, g2, g3, g4, g5⟩; exact ⟨g1, g2, g3, by split <;> omega, by split <;> omega⟩
        rw [this]; exact c1
      · have hz' : f.1 = 0 → K.cored = false := fun h => by
          cases hc : K.cored with
          | false => rfl
          | true => exact absurd ⟨h, hc⟩ hz
        have s1 := inSet_sh hK ha (by omega) hp0 (b := b) hz'
        have s2 := inSet_sh hK (a := a + t * p) (b := b + t * p) (by omega) (by omega) hp0 hz'
        have mono : InSet K a b f → InSet K (a + t * p) (b + t * p) f := inSet_mono htp
        rw [s1] at c1; rw [s2]
        by_cases i0 : InSet K a b f
        · have x1 := c1.1 i0; have x2 := cf0.1 i0; have x3 := cf.1 (mono i0)
          exact ⟨fun _ => by omega, fun h => absurd (mono i0) h⟩
        · have x1 := c1.2 i0; have x2 := cf0.2 i0
          refine ⟨fun i => ?_, fun i => ?_⟩
          · have := cf.1 i; omega
          · have := cf.2 i; omega
    · -- e is close to 0
      by_cases him : ∃ f, sh p f = e
      · -- only the value -2p; then f = 0 would be negative, which is impossible
        obtain ⟨f, rfl⟩ := him
        have := sh_neg hp0 f
        unfold sh at hsmall this
        split at hsmall <;> simp only at hsmall <;> omega
      · have him' : ∀ f, sh p f ≠ e := fun f h => him ⟨f, h⟩
        rw [count_sh_zero him'] at c1 ⊢
        have : InSet K (a + t * p + p) (b + t * p + p) e ↔ InSet K (a + p) (b + p) e := by
          obtain ⟨k1, k2, k3⟩ := hK
          unfold InSet
          constructor
          · rintro ⟨g1, g2, g3, g4, g5⟩; exact ⟨g1, g2, g3, by split <;> omega, by split <;> omega⟩
          · rintro ⟨g1, g2, g3, g4, g5⟩; exact ⟨g1, g2, g3, by split <;> omega, by split <;> omega⟩
        rw [this]; exact c1
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have := main t ih
    have e1 : a + ((t + 1 : Nat) : Int) * p = a + t * p + p := by rw [Int.natCast_succ, Int.add_mul]; omega
    have e2 : b + ((t + 1 : Nat) : Int) * p = b + t * p + p := by rw [Int.natCast_succ, Int.add_mul]; omega
    rw [e1, e2]; exact this

/-- **Lemma 8 (pumping).** From the conditions on the path and on its two smallest versions we get an object for every t. -/
theorem pump {K : Kind} {a b p : Int} (hK : K.Ok) (ha : 2 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p)
    {L : List Elem} {r : List Grp} (hg : ∀ g ∈ r, g.Good K.twoSided p) {b' : Bool} (hj : Joined K.twoSided b' L r)
    (h1 : Exact K (a + p) (b + p) (flat p L r 1)) (h0 : Exact K a b (flat p L r 0)) (t : Nat) :
    ∃ l : List Elem, Exact K (a + t * p) (b + t * p) l ∧ Linked (Adj K.twoSided) l ∧
      (L ≠ [] → l.head? = L.head?) ∧ (lastL L r ≠ [] → l.getLast? = (lastL L r).getLast?) :=
  ⟨flat p L r t, flat_exact hK ha hb hp h1 h0 t, flat_linked (by omega) t hg hj, fun h => flat_head h r t, flat_last t⟩

theorem hasObject_iff {K : Kind} {a b : Int} {p q : Elem} : HasObject K a b p q ↔
    ∃ l : List Elem, Exact K a b l ∧ Linked (Adj K.twoSided) l ∧ l.head? = some p ∧ l.getLast? = some q := by
  unfold HasObject
  refine exists_congr fun l => ?_
  rw [exact_iff, ← linked_iff_get]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2⟩, h3, h4, h5⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

end CubePlusC
