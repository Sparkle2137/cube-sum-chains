/-
  Statements only.  Nothing is proved in this file: every theorem is written as a `Prop`.
  Planned status: everything except the base computation is to be checked in Lean.
  Numbers of Section 2 of the paper are stored doubled (v = 2x), so that all of them are integers.
-/
namespace CubePlusC

/-- 1, ..., n can be put in a row so that every two neighbours sum to k^3 + c, k ≥ 0. -/
def HasRow (c n : Nat) : Prop :=
  ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
    ∀ (i : Nat) (h : i + 1 < l.length), ∃ k : Nat, l[i] + l[i + 1] = k ^ 3 + c

/-- The threshold N(c) for c ≤ 89. -/
def N (c : Nat) : Nat := if c ≤ 40 then 385 else if c ≤ 77 then 295 else 217

/-- Kinds of Section 2: h, one- or two-sided, α, β, cored (0 removed) or not. -/
structure Kind where
  h : Nat
  twoSided : Bool
  α : Nat
  β : Nat
  cored : Bool
deriving DecidableEq

/-- An element: the doubled number and its side (false = L, true = R). -/
abbrev Elem := Int × Bool

/-- The set belonging to a kind and the parameters a, b. -/
def InSet (K : Kind) (a b : Int) (e : Elem) : Prop :=
  e.1 % 2 = K.h ∧ (e.2 = true → K.twoSided = true) ∧ (K.cored = true → e.1 ≠ 0) ∧
  -(2 * a + K.h) + (if e.2 then 2 * (K.α : Int) else 0) ≤ e.1 ∧
  e.1 ≤ 2 * b + K.h + (if e.2 then 2 * (K.β : Int) else 0)

/-- There is an object of this kind with the ends p and q. -/
def HasObject (K : Kind) (a b : Int) (p q : Elem) : Prop :=
  ∃ l : List Elem, l.Nodup ∧ (∀ e, e ∈ l ↔ InSet K a b e) ∧
    (∀ (i : Nat) (h : i + 1 < l.length),
      (∃ k : Nat, l[i].1 + l[i + 1].1 = 2 * (k : Int) ^ 3) ∧
      (K.twoSided = true → l[i].2 ≠ l[i + 1].2)) ∧
    l.head? = some p ∧ l.getLast? = some q

structure Member where
  kind : Kind
  p : Elem
  q : Elem

/-- One line of the base: this kind and a, all b with lo ≤ b ≤ hi, all listed members. -/
structure BaseLine where
  kind : Kind
  a : Int
  lo : Int
  hi : Int

/-- Data written from members.txt, members_top.txt and the reports in rep/. -/
structure BaseData where
  members : Int → List Member
  lines : List BaseLine
  membersTop : Int → List Member
  linesTop : List BaseLine

/-- The base computation, as one proposition: exactly the paths checked by check_base.cpp. -/
def BaseHoldsFor (D : BaseData) : Prop :=
  (∀ L ∈ D.lines, ∀ b, L.lo ≤ b → b ≤ L.hi → ∀ M ∈ D.members L.a, M.kind = L.kind →
    HasObject L.kind L.a b M.p M.q) ∧
  (∀ L ∈ D.linesTop, ∀ b, L.lo ≤ b → b ≤ L.hi → ∀ M ∈ D.membersTop L.a, M.kind = L.kind →
    HasObject L.kind L.a b M.p M.q)

-- In the final files `baseData` is a concrete list and `BaseHolds := BaseHoldsFor baseData`.
section
variable (BaseHolds : Prop)

/-- c ≥ 90, from the base. -/
def row_iff_of_base : Prop := BaseHolds → ∀ c n : Nat, 90 ≤ c → 2 ≤ n →
  (HasRow c n ↔ c ≤ n + 1)

/-- c ≤ 89, from the base. -/
def small_c_of_base : Prop := BaseHolds → ∀ c : Nat, c ≤ 89 →
  (∀ n, N c ≤ n → HasRow c n) ∧ ¬ HasRow c (N c - 1)
end

/-- No hypothesis. -/
def strip_row_iff : Prop := ∀ c n : Nat, 680 ≤ c → 2 ≤ n → n ≤ c + 46 →
  (HasRow c n ↔ c ≤ n + 1)

/-- No hypothesis. -/
def no_row_of_lt : Prop := ∀ c n : Nat, 2 ≤ n → n + 1 < c → ¬ HasRow c n

/-- No hypothesis; `freeRows` are the 35,552 pairs (c, n) of free_rows.txt. -/
def free_rows_ok (freeRows : List (Nat × Nat)) : Prop := ∀ x ∈ freeRows, HasRow x.1 x.2

/-- No hypothesis; `degreePairs` are the 17,851 pairs (c, n) of none_degree.txt: some number has no
    possible neighbour, or at least three numbers have at most one. -/
def no_row_degree (degreePairs : List (Nat × Nat)) : Prop := ∀ x ∈ degreePairs, ¬ HasRow x.1 x.2

end CubePlusC
