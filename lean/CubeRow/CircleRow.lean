import CubeRow.Induction
import CubeRow.CircleData
/-!
# Circles from the paths of size about `n / 64`

`x ↦ 64 x + c` on side `L`, `y ↦ 64 y - c` on side `R`.  Values of the family are doubled, so this is
`x ↦ 32 x + c`, `y ↦ 32 y - c`.  The image is the class of the numbers `≡ c` or `≡ -c` modulo 64.
Results are ordinary (not doubled) numbers.
-/
namespace CubeRow

/-- neighbours in the elementary sense -/
def CS (x y : Nat) : Prop := ∃ k, x + y = k ^ 3

theorem CS.symm (x y : Nat) (h : CS x y) : CS y x := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩

/-- `1, ..., n` in a circle: a row whose last and first entries also sum to a cube -/
def Circ (n : Nat) : Prop := ∃ l : List Nat, l.Perm (List.range' 1 n) ∧ Linked CS l ∧
  ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ CS b a

def emb (q : Nat) (x : El) : Nat := if x.2 then 32 * x.1 - q else 32 * x.1 + q

/-- the class of a number: its distance to the nearest multiple of 64 -/
def cl (y : Nat) : Nat := if y % 64 ≤ 32 then y % 64 else 64 - y % 64

/-- shift, kind and size (`m + needD - 1`) for the class `c`, when `n = 64 m + u` -/
def shiftC (c : Nat) : Nat := if c = 32 then 0 else c
def needK (c u : Nat) : Kind :=
  if c = 0 then .A else if c = 32 then .H else if c ≤ u ∧ u + c < 64 then .Z else .C
def needD (c u : Nat) : Nat :=
  if c = 0 then 1 else if c = 32 then (if u < 32 then 1 else 2) else if u < c then 0 else 1

theorem count_map_emb (q : Nat) (l : List El) (hl : ∀ x ∈ l, x.2 = true → q ≤ 32 * x.1) (y : Nat) :
    (l.map (emb q)).count y =
      (if q ≤ y ∧ (y - q) % 32 = 0 then l.count ((y - q) / 32, false) else 0)
      + (if (y + q) % 32 = 0 then l.count ((y + q) / 32, true) else 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hx := hl x List.mem_cons_self
    rw [List.map_cons, List.count_cons, ih]
    obtain ⟨v, s⟩ := x
    simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq] at *
    cases s
    · simp only [emb, Bool.false_eq_true, if_false, and_false, and_true, Nat.add_zero, reduceCtorEq]
      by_cases h : 32 * v + q = y
      · subst h
        have h1 : (32 * v + q - q) / 32 = v := by omega
        simp [h1]; omega
      · rw [if_neg h]
        by_cases h2 : q ≤ y ∧ (y - q) % 32 = 0
        · have : ¬ v = (y - q) / 32 := by intro h3; exact h (by omega)
          simp [h2, this]
        · simp [h2]
    · have hx := hx rfl
      simp only [emb, if_true, and_false, and_true, if_false, Nat.add_zero, reduceCtorEq]
      by_cases h : 32 * v - q = y
      · subst h
        have h1 : (32 * v - q + q) / 32 = v := by omega
        have h2 : (32 * v - q + q) % 32 = 0 := by omega
        simp [h1, h2]; omega
      · rw [if_neg h]
        by_cases h2 : (y + q) % 32 = 0
        · have : ¬ v = (y + q) / 32 := by intro h3; exact h (by omega)
          simp [h2, this]
        · simp [h2]

theorem ite_two {p g p' g' r : Prop} [Decidable p] [Decidable g] [Decidable p'] [Decidable g']
    [Decidable r] (h : (p ∧ g ∨ p' ∧ g') ↔ r) (hn : ¬ ((p ∧ g) ∧ (p' ∧ g'))) :
    (if p then (if g then 1 else 0) else 0) + (if p' then (if g' then 1 else 0) else 0)
      = if r then (1 : Nat) else 0 := by
  by_cases hp : p <;> by_cases hg : g <;> by_cases hp' : p' <;> by_cases hg' : g' <;>
    by_cases hr : r <;> simp_all

/-- the lifted path covers exactly the numbers of its class -/
theorem count_class {c u m : Nat} (hc : c ≤ 32) (hu : u < 64) (hm : 1 ≤ m) {a b : El} {l : List El}
    (h : IsPath (needK c u) (m + needD c u - 1) a b l) (y : Nat) :
    (l.map (emb (shiftC c))).count y = if cl y = c ∧ 1 ≤ y ∧ y ≤ 64 * m + u then 1 else 0 := by
  have hq : shiftC c ≤ 31 := by unfold shiftC; split <;> omega
  have hR : ∀ x ∈ l, x.2 = true → shiftC c ≤ 32 * x.1 := by
    intro x hx hs
    have := h.mem hx
    obtain ⟨v, s⟩ := x
    rw [inG_iff] at this
    simp at hs; subst hs
    have := lo_true_pos (needK c u)
    simp; omega
  rw [count_map_emb _ _ hR, h.count, h.count]
  have e1 := inG_iff (needK c u) (m + needD c u - 1) ((y - shiftC c) / 32) false
  have e2 := inG_iff (needK c u) (m + needD c u - 1) ((y + shiftC c) / 32) true
  unfold cl
  by_cases c0 : c = 0
  · subst c0
    simp only [needK, needD, shiftC, if_true, Kind.sided, Kind.lo, Kind.hi] at *
    refine ite_two ?_ ?_
    · rw [e1, e2]; simp; split <;> omega
    · rw [e1, e2]; simp
  by_cases c32 : c = 32
  · subst c32
    simp only [needK, needD, shiftC, if_true, Kind.sided, Kind.lo, Kind.hi] at *
    refine ite_two ?_ ?_
    · rw [e1, e2]; simp; split <;> split <;> omega
    · rw [e1, e2]; simp
  by_cases hz : c ≤ u ∧ u + c < 64
  · have h1 : needK c u = .Z := by simp [needK, c0, c32, hz]
    have h2 : needD c u = 1 := by unfold needD; rw [if_neg c0, if_neg c32, if_neg (by omega)]
    have h3 : shiftC c = c := by simp [shiftC, c32]
    rw [h1, h2, h3] at e1 e2 ⊢
    simp only [Kind.sided, Kind.lo, Kind.hi] at e1 e2
    refine ite_two ?_ ?_
    · rw [e1, e2]; simp; split <;> omega
    · rw [e1, e2]; simp; omega
  · have h1 : needK c u = .C := by simp only [needK, c0, c32, hz, if_false]
    have h3 : shiftC c = c := by simp [shiftC, c32]
    by_cases hlt : u < c
    · have h2 : needD c u = 0 := by unfold needD; rw [if_neg c0, if_neg c32, if_pos hlt]
      rw [h1, h2, h3] at e1 e2 ⊢
      simp only [Kind.sided, Kind.lo, Kind.hi] at e1 e2
      refine ite_two ?_ ?_
      · rw [e1, e2]; simp; split <;> omega
      · rw [e1, e2]; simp; omega
    · have h2 : needD c u = 1 := by unfold needD; rw [if_neg c0, if_neg c32, if_neg hlt]
      rw [h1, h2, h3] at e1 e2 ⊢
      simp only [Kind.sided, Kind.lo, Kind.hi] at e1 e2
      refine ite_two ?_ ?_
      · rw [e1, e2]; simp; split <;> omega
      · rw [e1, e2]; simp; omega

theorem linked_emb {K : Kind} {n q : Nat} {a b : El} {l : List El} (hq : q ≤ 31)
    (h0 : K.sided = false → q = 0) (h : IsPath K n a b l) : Linked CS (l.map (emb q)) := by
  refine Linked.map _ ?_ h.linked
  intro x y hx hy hxy
  obtain ⟨h1, k, hk⟩ := hxy
  refine ⟨4 * k, ?_⟩
  have e : (4 * k) ^ 3 = 32 * (2 * k ^ 3) := by rw [Nat.mul_pow]; omega
  rw [e, ← hk]
  have p : ∀ z ∈ l, z.2 = true → q ≤ 32 * z.1 := by
    intro z hz hs
    have := h.mem hz
    obtain ⟨v, s⟩ := z
    rw [inG_iff] at this
    simp at hs; subst hs
    have := lo_true_pos K
    simp; omega
  have p1 := p x hx
  have p2 := p y hy
  obtain ⟨v, s⟩ := x
  obtain ⟨w, s'⟩ := y
  simp only at h1 p1 p2 ⊢
  cases hK : K.sided with
  | true =>
    have h1 := h1 hK
    cases s <;> cases s' <;> simp [emb] at * <;> omega
  | false =>
    have := h0 hK; subst this
    cases s <;> cases s' <;> simp [emb] <;> omega

/-! ### Rows -/

abbrev CP := Nat × Nat × Bool

def CP.first (p : CP) : Nat := emb (shiftC p.1) (if p.2.2 then (mem p.2.1).2.2 else (mem p.2.1).2.1)
def CP.last (p : CP) : Nat := emb (shiftC p.1) (if p.2.2 then (mem p.2.1).2.1 else (mem p.2.1).2.2)

def cubeB (s : Nat) : Bool := (List.range 32).any fun k => s == k ^ 3

theorem cubeB_sound {x y : Nat} (h : cubeB (x + y) = true) : CS x y := by
  simp only [cubeB, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨k, _, hk⟩ := h; exact ⟨k, hk⟩

/-- all joints, the last piece being joined to the number `z` -/
def jointsC (z : Nat) : CP → List CP → Bool
  | p, [] => cubeB (CP.last p + z)
  | p, q :: l => cubeB (CP.last p + CP.first q) && jointsC z q l

def okC (u : Nat) (p : CP) : Bool :=
  decide (p.1 ≤ 32) && decide (p.2.1 < 45) && decide ((mem p.2.1).1 = needK p.1 u)

def rowC (u : Nat) : List CP → Bool
  | [] => false
  | p :: ps => (p :: ps).all (okC u) && jointsC (CP.first p) p ps &&
      (List.range 33).all fun c => sumN ((p :: ps).map fun q => if c = q.1 then 1 else 0) == 1

theorem piece_circ {u m : Nat} (hu : u < 64) (hm : 1 ≤ m) {p : CP} (hok : okC u p = true)
    (hav : Has p.2.1 (m + needD p.1 u - 1)) :
    ∃ l : List Nat, (∀ y, l.count y = if cl y = p.1 ∧ 1 ≤ y ∧ y ≤ 64 * m + u then 1 else 0) ∧
      Linked CS l ∧ l.head? = some (CP.first p) ∧ l.getLast? = some (CP.last p) := by
  obtain ⟨c, i, r⟩ := p
  obtain ⟨l, hl⟩ := hav
  simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok hl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hq : shiftC c ≤ 31 := by unfold shiftC; split <;> omega
  have h0 : (mem i).1.sided = false → shiftC c = 0 := by
    rw [h3]; intro h
    unfold needK at h; unfold shiftC
    by_cases c0 : c = 0
    · simp [c0]
    · by_cases c32 : c = 32
      · simp [c32]
      · rw [if_neg c0, if_neg c32] at h; split at h <;> cases h
  have k := linked_emb hq h0 hl
  have cnt := count_class h1 hu hm (h3 ▸ hl)
  have f : (l.map (emb (shiftC c))).head? = some (emb (shiftC c) (mem i).2.1) := by
    rw [List.head?_map, hl.first]; rfl
  have g : (l.map (emb (shiftC c))).getLast? = some (emb (shiftC c) (mem i).2.2) := by
    rw [List.getLast?_map, hl.last]; rfl
  cases r with
  | false => exact ⟨_, cnt, k, f, g⟩
  | true =>
    refine ⟨(l.map (emb (shiftC c))).reverse, ?_, k.reverse CS.symm, ?_, ?_⟩
    · intro y; rw [List.count_reverse]; exact cnt y
    · rw [List.head?_reverse]; exact g
    · rw [List.getLast?_reverse]; exact f

theorem glue_circ {u m : Nat} (hu : u < 64) (hm : 1 ≤ m) (z : Nat) : ∀ (ps : List CP) (p : CP),
    (∀ q ∈ p :: ps, okC u q = true) → (∀ q ∈ p :: ps, Has q.2.1 (m + needD q.1 u - 1)) →
    jointsC z p ps = true →
    ∃ l : List Nat, (∀ y, l.count y =
        sumN ((p :: ps).map fun q => if cl y = q.1 ∧ 1 ≤ y ∧ y ≤ 64 * m + u then 1 else 0)) ∧
      Linked CS l ∧ l.head? = some (CP.first p) ∧ ∃ b, l.getLast? = some b ∧ CS b z := by
  intro ps
  induction ps with
  | nil =>
    intro p hok hav hj
    obtain ⟨l, h1, h2, h3, h4⟩ := piece_circ hu hm (hok p (by simp)) (hav p (by simp))
    exact ⟨l, by intro y; simp [h1, sumN], h2, h3, _, h4, cubeB_sound hj⟩
  | cons p' ps ih =>
    intro p hok hav hj
    simp only [jointsC, Bool.and_eq_true] at hj
    obtain ⟨l, h1, h2, h3, h4⟩ := piece_circ hu hm (hok p (by simp)) (hav p (by simp))
    obtain ⟨l', h1', h2', h3', b, h4', h5'⟩ := ih p' (fun q hq => hok q (List.mem_cons_of_mem _ hq))
      (fun q hq => hav q (List.mem_cons_of_mem _ hq)) hj.2
    refine ⟨l ++ l', ?_, ?_, ?_, b, ?_, h5'⟩
    · intro y; rw [List.count_append, h1, h1']; simp [sumN]
    · refine linked_append h2 h2' ?_
      intro a b ha hb
      rw [h4] at ha; rw [h3'] at hb
      cases ha; cases hb
      exact cubeB_sound hj.1
    · simp [h3]
    · rw [List.getLast?_append, h4']; rfl

theorem cl_lt (y : Nat) : cl y < 33 := by unfold cl; split <;> omega

theorem sumN_zero {α : Type} (f : α → Nat) (l : List α) (h : ∀ x, f x = 0) : sumN (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumN, ih, h]

theorem circ_of_row {u m : Nat} (hu : u < 64) (hm : 1 ≤ m) {ps : List CP} (h : rowC u ps = true)
    (hav : ∀ q ∈ ps, Has q.2.1 (m + needD q.1 u - 1)) : Circ (64 * m + u) := by
  cases ps with
  | nil => simp [rowC] at h
  | cons p ps =>
    simp only [rowC, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [List.all_eq_true] at h1 h3
    obtain ⟨l, c, k, f, b, g, e⟩ := glue_circ hu hm _ ps p h1 hav h2
    refine ⟨l, ?_, k, _, b, f, g, e⟩
    rw [List.perm_iff_count]
    intro y
    rw [c, count_range']
    by_cases hy : 1 ≤ y ∧ y ≤ 64 * m + u
    · rw [if_pos (by omega)]
      have := h3 (cl y) (List.mem_range.2 (cl_lt y))
      rw [beq_iff_eq] at this
      refine Eq.trans (congrArg sumN ?_) this
      apply List.map_congr_left
      intro q _
      exact ite_congr' ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    · rw [if_neg (by omega)]
      exact sumN_zero _ _ fun q => if_neg fun h => hy h.2

/-- the finite check of all 64 rows, evaluated by the kernel -/
theorem circleRows_ok : ((List.range 64).all fun u => rowC u (circleRows.getD u [])) = true := by
  decide +kernel

/-- If the family has all sizes from 1000 on, then there is a circle for every `n ≥ 64031`. -/
theorem circ_large (hP : ∀ k, 1000 ≤ k → P k) (n : Nat) (hn : 64031 ≤ n) : Circ n := by
  have hu : n % 64 < 64 := Nat.mod_lt _ (by omega)
  have hr := circleRows_ok
  rw [List.all_eq_true] at hr
  have hr := hr (n % 64) (List.mem_range.2 hu)
  have e : 64 * (n / 64) + n % 64 = n := by omega
  rw [← e]
  refine circ_of_row hu (by omega) hr ?_
  intro q hq
  have hok : okC (n % 64) q = true := by
    cases hps : circleRows.getD (n % 64) [] with
    | nil => rw [hps] at hq; cases hq
    | cons p ps =>
      rw [hps] at hr hq
      simp only [rowC, Bool.and_eq_true, List.all_eq_true] at hr
      exact hr.1.1 q hq
  simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine hP _ ?_ _ hok.1.2
  unfold needD
  have := hok.1.1
  split <;> (try split) <;> (try split) <;> omega

end CubeRow
