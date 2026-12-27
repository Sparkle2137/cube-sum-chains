import Lean
import CubeRow.CircleSlices
/-!
# The commands `circle_starts K` and `circle_seg k`

`cert/c_<k>.bin` holds, for sizes `n0 .. n1`: u32 n0, u32 n1, the row of size `n0` (u16 each), then for every step
u16 (number of slices) and the slices (5 bytes each: u16 start, u16 length, u8 reversed).

* `circle_starts K` defines the packed rows `cs_k`, `csr_k` (`k = 0..K`) at the beginning of each file and proves
  `good_0 : GoodC 1000 cs_0 csr_0`;
* `circle_seg k` proves `seg_k : GoodC n0 cs_k csr_k → CovC n0 n1 cs_{k+1} csr_{k+1}`.

This file only builds terms and needs no trust: every declaration goes to the kernel, which evaluates the checks.
-/
open Lean Elab Command
namespace CubeRow.CircleCert

/-- `k` bytes, little endian, read in groups -/
def rdB (b : ByteArray) (p k : Nat) : Nat := Id.run do
  let mut r := 0
  let mut i := k
  while i > 0 do
    let g := if i % 256 = 0 then 256 else i % 256
    let mut x := 0
    for j in [0:g] do x := x <<< 8 + (b.get! (p + i - 1 - j)).toNat
    r := r <<< (8 * g) + x
    i := i - g
  return r

/-- the same `k` u16 in the reversed order -/
def revB (b : ByteArray) (p k : Nat) : ByteArray := Id.run do
  let mut r := ByteArray.empty
  for j in [0:k] do
    r := (r.push (b.get! (p + 2 * (k - 1 - j)))).push (b.get! (p + 2 * (k - 1 - j) + 1))
  return r

def compute (X Xr N2 k D : Nat) : Nat × Nat := Id.run do
  let mut D := D; let mut len := 0; let mut A := 0; let mut Ar := 0
  for _ in [0:k] do
    let a := D % 65536; let l := (D >>> 16) % 65536; let r := (D >>> 32) % 2
    let F := (X >>> (16 * a)) % 2 ^ (16 * l)
    let R := (Xr >>> (16 * (N2 - a - l))) % 2 ^ (16 * l)
    let (Y, Yr) := if r = 0 then (F, R) else (R, F)
    A := A + Y <<< (16 * len); Ar := Ar <<< (16 * l) + Yr
    len := len + l; D := D >>> 40
  return (A, Ar)

def nat (n : Nat) : Expr := mkRawNatLit n
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def nm (s : String) (k : Nat) : Name := Name.mkStr2 "CubeRow" s!"{s}_{k}"

def add (d : Declaration) : CommandElabM Unit := do liftCoreM (Lean.addDecl d)
def addNat (n : Name) (v : Nat) : CommandElabM Expr := do
  add (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := nat v, hints := .abbrev, safety := .safe })
  return mkConst n
def addThm (n : Name) (ty v : Expr) : CommandElabM Expr := do
  add (.thmDecl { name := n, levelParams := [], type := ty, value := v })
  return mkConst n

elab "circle_starts" K:num : command => do
  discard <| addNat `CubeRow.ctC (maskC 51)
  for k in [0 : K.getNat + 1] do
    let b ← IO.FS.readBinFile s!"cert/c_{k}.bin"
    let n0 := rdB b 0 4
    let eX ← addNat (nm "cs" k) (rdB b 8 (2 * n0))
    let eXr ← addNat (nm "csr" k) (rdB (revB b 8 n0) 0 (2 * n0))
    if k = 0 then
      let mut D := 0
      for j in [0:n0] do D := D <<< 40 + (rdB b (8 + 2 * (n0 - 1 - j)) 2 - 1 + 65536)
      discard <| addThm (nm "good" 0) (mkApp3 (mkConst ``GoodC) (nat n0) eX eXr)
        (mkAppN (mkConst ``goodC_init) #[mkConst `CubeRow.ctC, nat n0, nat D, eX, eXr, reflTrue, reflTrue])

elab "circle_seg" kk:num : command => do
  let k0 := kk.getNat
  let b ← IO.FS.readBinFile s!"cert/c_{k0}.bin"
  let n0 := rdB b 0 4
  let n1 := rdB b 4 4
  let s0 := mkConst (nm "cs" k0)
  let sr0 := mkConst (nm "csr" k0)
  let hyp := mkApp3 (mkConst ``GoodC) (nat n0) s0 sr0
  let cov := fun (n : Nat) (X Xr : Expr) =>
    mkForall `h .default hyp (mkAppN (mkConst ``CovC) #[nat n0, nat n, X, Xr])
  let nt := mkConst ``Nat
  let pr := mkApp2 (mkConst ``Prod [0, 0]) nt nt
  let mut X := rdB b 8 (2 * n0)
  let mut Xr := rdB (revB b 8 n0) 0 (2 * n0)
  let mut eX := s0
  let mut eXr := sr0
  let mut prev := mkLambda `h .default hyp (mkAppN (mkConst ``covC_start) #[nat n0, s0, sr0, mkBVar 0])
  let mut p := 8 + 2 * n0
  let mut n := n0
  let mut blk := 0
  while n < n1 do
    let a := n
    let mut st : Array (Nat × Nat) := #[]
    let mut w := 0
    while n < n1 && w < 30000000 do
      let k := rdB b p 2
      let D := rdB b (p + 2) (5 * k)
      p := p + 2 + 5 * k
      st := st.push (k, D)
      w := w + k * n    -- keeps the memory of one block small
      (X, Xr) := compute (X + (n + 1) <<< (16 * n)) (Xr <<< 16 + (n + 1)) (n + 1) k D
      n := n + 1
    let mut l := mkApp (mkConst ``List.nil [0]) pr
    for (k, D) in st.reverse do
      l := mkApp3 (mkConst ``List.cons [0]) pr
        (mkApp4 (mkConst ``Prod.mk [0, 0]) nt nt (nat k) (nat D)) l
    let last := n = n1
    let fX ← if last then pure (mkConst (nm "cs" (k0 + 1))) else addNat (nm s!"X{k0}" n) X
    let fXr ← if last then pure (mkConst (nm "csr" (k0 + 1))) else addNat (nm s!"Xr{k0}" n) Xr
    let pf := mkLambda `h .default hyp (mkAppN (mkConst ``covC_run)
      #[mkConst `CubeRow.ctC, nat n0, nat a, nat n, l, eX, eXr, fX, fXr, (mkApp prev (mkBVar 0)).headBeta,
        reflTrue, reflTrue, reflTrue, reflTrue])
    prev ← addThm (if last then nm "seg" k0 else nm s!"c{k0}" n) (cov n fX fXr) pf
    eX := fX; eXr := fXr; blk := blk + 1
  logInfo m!"seg_{k0}: sizes {n0}..{n1}, {blk} blocks"

end CubeRow.CircleCert
