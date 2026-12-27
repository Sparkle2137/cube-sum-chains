import CubePlusC.Glue
/-!
# Gluing rows: the checker

A row is one number: the number of pieces (5 bits), then 16 bits for each piece: the key 4i + m (class i; m = 0: whole class, 1: without
zeros, 2: 0 on side L, 3: 0 on side R), one bit "backwards", one bit "sides exchanged", and the number of the member in its list.
-/
namespace CubePlusC

/-- the number of a kind in the list `kinds` -/
def kN (h : Nat) (two : Bool) (α β : Nat) (cored : Bool) : Nat :=
  match two with
  | false => (match h with | 0 => (match cored with | false => 0 | true => 1) | _ => 2)
  | true => (match h with | 0 => (match cored with | false => 3 | true => 7) | _ => 11) + (2 * α + β)

theorem kd_kN {h : Nat} {two : Bool} {α β : Nat} {cored : Bool} (h1 : h = 0 ∨ h = 1) (h2 : α ≤ 1) (h3 : β ≤ 1)
    (h4 : two = false → α = 0 ∧ β = 0) (h5 : cored = true → h = 0) : kd (kN h two α β cored) = ⟨h, two, α, β, cored⟩ := by
  have a : α = 0 ∨ α = 1 := by omega
  have b : β = 0 ∨ β = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> cases two <;> cases cored <;> simp at h4 h5 <;> rfl

theorem kd_std (k : Nat) : (kd k).Std := by
  have : ∀ K ∈ kinds, K.Std := by
    intro K hK
    simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> simp
  unfold kd
  rw [List.getD_eq_getElem?_getD]
  cases h : kinds[k]? with
  | none => constructor <;> simp
  | some K => exact this K (List.mem_of_getElem? h)

/-- `f n`; the kernel evaluates `n` first, so that values of `f` are computed only once for each n -/
noncomputable def frc {α : Type} (f : Nat → α) (n : Nat) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

theorem frc_eq {α : Type} (f : Nat → α) (n : Nat) : frc f n = f n := by cases n <;> rfl

/-- a list of pairs as one number, 32 bits for each pair -/
noncomputable def pk (l : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun e _ r => Nat.add (Nat.add e.1 (Nat.shiftLeft e.2 16)) (Nat.shiftLeft r 32)) l

section
variable (mm : Nat → Nat → List (Nat × Nat)) (K : Kind) (a1 t : Nat)

/-- kind number and a + 1 of the piece with class i, m = 0 or 1 -/
def kn0 (i : Nat) : Nat := kN (hO K.h i) (tO K i) (cA K i a1 - cA2 K i a1) (cB2 K i t - cB K i t) false
def kn1 (i : Nat) : Nat := match Nat.beq (cA K i a1) 1 with
  | true => kN 0 (tO K i) 0 (cB2 K i t - cB K i t) false
  | false => kN 0 (tO K i) (cA K i a1 - cA2 K i a1) (cB2 K i t - cB K i t) true

/-- kind number and a + 1 for a key 4i + m, m = 0 or 1 -/
def knO (key : Nat) : Nat := match Nat.beq (key % 4) 0 with | true => kn0 K a1 t (key / 4) | false => kn1 K a1 t (key / 4)
def anO (key : Nat) : Nat := match Nat.beq (key % 4) 0 with | true => cA K (key / 4) a1 | false => coA K (key / 4) a1

/-- the packed list of members for a key; for m = 2, 3 the only "member" is the zero with both ends equal -/
noncomputable def tabP (key : Nat) : Nat := match Nat.ble (key % 4) 1 with
  | true => frc (fun k => frc (fun a => pk (mm k a)) (anO K a1 key)) (knO K a1 t key)
  | false => match Nat.beq (key % 4) 2 with | true => 4194368 | false => 138414144

/-- sides may be exchanged in kinds with α = β = 0 -/
def swOk (key : Nat) : Bool := match Nat.ble (key % 4) 1 with
  | false => false
  | true => match kd (knO K a1 t key) with
    | ⟨_, two, α, β, _⟩ => match two with | true => Nat.beq (α + β) 0 | false => false

/-- constants for the lifted ends: value + 4096, plus 16384 on side R -/
def cL (i : Nat) : Nat := 3072 + 8 * hO K.h i + qO K.h i + (match K.twoSided && sO K.h i with | true => 16384 | false => 0)
def cR (i : Nat) : Nat := 3072 + 8 * hO K.h i - qO K.h i + (match K.twoSided && !sO K.h i with | true => 16384 | false => 0)
/-- the lifted end with the code c -/
noncomputable def lY (i c : Nat) : Nat := Bool.rec (Nat.add (Nat.mul 16 c) (cL K i)) (Nat.add (Nat.sub (Nat.mul 16 c) 32768) (cR K i)) (Nat.ble 2048 c)
/-- an end of the target -/
def tY (c : Nat) : Nat := match Nat.ble 2048 c with | true => 2 * c + 16256 + K.h | false => 2 * c + 3968 + K.h

/-- the bits 2k^3 + 8192, k < 16 -/
def cubes0 : Nat := (List.range 16).foldl (fun M k => M ||| (1 <<< (2 * k ^ 3 + 8192))) 0
def cubes1 : Nat := cubes0 <<< 16384
def cubesOf : Nat := match K.twoSided with | true => cubes1 | false => cubes0
noncomputable def cubeB (y : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight (cubesOf K) y) 2) 1

/-- the field that belongs to a class covered without zeros and by its zeros -/
def fC (i : Nat) : Nat := match valid K i with
  | false => 0
  | true => match hO K.h i, Nat.ble 1 (cA K i a1) with
    | 0, true => (match K.cored && Nat.beq i 0 with
      | true => 2
      | false => (match tO K i && Nat.ble 1 (cA2 K i a1) with | true => 14 | false => 6))
    | _, _ => 99
def fU (i : Nat) : Bool := valid K i && !(K.cored && Nat.beq i 0)
noncomputable def fOk (i f : Nat) : Bool := Bool.rec (Nat.beq f (fC K a1 i)) (fU K i) (Nat.beq f 1)

/-- all classes are covered; the keys in M are listed in `um` -/
noncomputable def covOk (um M : Nat) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Nat.beq (Nat.lor M um) um)
    (fOk K a1 0 (Nat.mod M 16))) (fOk K a1 1 (Nat.mod (Nat.shiftRight M 4) 16))) (fOk K a1 2 (Nat.mod (Nat.shiftRight M 8) 16)))
    (fOk K a1 3 (Nat.mod (Nat.shiftRight M 12) 16))) (fOk K a1 4 (Nat.mod (Nat.shiftRight M 16) 16)))
    (fOk K a1 5 (Nat.mod (Nat.shiftRight M 20) 16))) (fOk K a1 6 (Nat.mod (Nat.shiftRight M 24) 16)))
    (fOk K a1 7 (Nat.mod (Nat.shiftRight M 28) 16))

/-- one piece. `key`: 4i + m; `w`: the two ends, packed; `g`: goes on with the lifted ends -/
noncomputable def pc1 (i : Nat) (J : Nat → Bool) (ih : Nat → (Nat → Bool) → Nat → Nat → Bool) (W M' x y : Nat) : Bool :=
  Bool.rec false (Bool.rec false (ih W (fun z => cubeB K (Nat.add (lY K i y) z)) (lY K i y) M') (J (lY K i x))) (Nat.ble 1 (Nat.mod x 2048))

noncomputable def pc (key : Nat) (J : Nat → Bool) (ih : Nat → (Nat → Bool) → Nat → Nat → Bool) (W M s w : Nat) : Bool :=
  Bool.rec false
    (Bool.rec
      (Bool.rec false
        (Bool.rec (pc1 K (key / 4) J ih W (Nat.lor M (Nat.shiftLeft 1 key)) (Nat.xor (Nat.shiftRight w 16) 2048) (Nat.xor (Nat.mod w 65536) 2048))
          (pc1 K (key / 4) J ih W (Nat.lor M (Nat.shiftLeft 1 key)) (Nat.xor (Nat.mod w 65536) 2048) (Nat.xor (Nat.shiftRight w 16) 2048))
          (Nat.beq (Nat.land s 32) 0))
        (swOk K a1 t key))
      (Bool.rec (pc1 K (key / 4) J ih W (Nat.lor M (Nat.shiftLeft 1 key)) (Nat.shiftRight w 16) (Nat.mod w 65536))
        (pc1 K (key / 4) J ih W (Nat.lor M (Nat.shiftLeft 1 key)) (Nat.mod w 65536) (Nat.shiftRight w 16))
        (Nat.beq (Nat.land s 32) 0))
      (Nat.beq (Nat.land s 64) 0))
    (Nat.beq (Nat.land M (Nat.shiftLeft 1 key)) 0)

/-- walk through the pieces. `J`: test for the first end of the next piece; `Y`: last end so far; `M`: keys so far -/
noncomputable def rwk (um E n : Nat) : Nat → (Nat → Bool) → Nat → Nat → Bool :=
  Nat.rec (fun _ _ Y M => Bool.rec false (covOk K a1 um M) (Nat.beq Y E))
    (fun _ ih W J _ M => frc (fun key => pc K a1 t key J ih (Nat.shiftRight W 16) M (Nat.mod W 65536)
      (Nat.mod (Nat.shiftRight (tabP mm K a1 t key) (Nat.mul 32 (Nat.shiftRight (Nat.mod W 65536) 7))) 4294967296)) (Nat.mod W 32)) n

/-- the row W for the target with the ends M -/
noncomputable def rowChk (um : Nat) (M : Nat × Nat) (W : Nat) : Bool :=
  rwk mm K a1 t um (tY K M.2) (Nat.mod W 32) (Nat.shiftRight W 5) (fun y => Nat.beq y (tY K M.1)) 0 0

/-- one row for every target in the list -/
noncomputable def rowsChk (um : Nat) (T : List (Nat × Nat)) : List Nat → Bool :=
  List.rec (fun _ => true) (fun M _ ih l => List.rec false (fun W r _ => Bool.rec false (ih r) (rowChk mm K a1 t um M W)) l) T

end

/-- the rows for one kind, one a and one residue t; x = (kind number, a + 1, t, keys, rows) -/
noncomputable def grpChk (mm tg : Nat → Nat → List (Nat × Nat)) (x : Nat × Nat × Nat × Nat × List Nat) : Bool :=
  frc (fun k => frc (fun a1 => frc (fun t => frc (fun um => rowsChk mm (kd k) a1 t um (tg k a1) x.2.2.2.2) x.2.2.2.1) x.2.2.1) x.2.1) x.1

end CubePlusC
