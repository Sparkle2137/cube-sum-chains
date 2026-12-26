import Lean
import CubeRow.Steps
import CubeRow.Induction
/-!
# The command `cube_base i`

It reads `cert/seg_<i>.bin` and adds, for member `i` of the family, the theorems

  `c_i_k : Cov i n_k X_i_k Xr_i_k`      and at the end
  `base_i : ∀ j, 1000 ≤ j → j ≤ 8003 → Has i j`.

This file is only a term generator and needs no trust: every declaration is sent to the kernel with
a proof term `cov_init .. (Eq.refl true)` or `cov_run .. (Eq.refl true)`, and the kernel evaluates
the check itself.  (`compute` below predicts the packed path at the end of a block of steps;
if a prediction were wrong, the kernel would reject the theorem.)

File format: u32 N; N codes (u16) of the path of size 1000; then for n = 1000 .. 8002:
u16 k and k slices (u32: start + 2^15 * length + 2^30 * reversed).
-/
open Lean Elab Command
namespace CubeRow.Cert

def rd (b : ByteArray) (p k : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:k] do r := r <<< 8 + (b.get! (p + k - 1 - i)).toNat
  return r

/-- 4 * k bytes, in groups so that no long number is shifted byte by byte -/
def rdBig (b : ByteArray) (p k : Nat) : Nat := Id.run do
  let mut r := 0
  let mut i := k
  while i > 0 do
    let j := i - min i 32
    r := r <<< (32 * (i - j)) + rd b (p + 4 * j) (4 * (i - j))
    i := j
  return r

def compute (X Xr N2 k D : Nat) : Nat × Nat := Id.run do
  let mut D := D; let mut len := 0; let mut A := 0; let mut Ar := 0
  for _ in [0:k] do
    let a := D % 32768; let l := (D >>> 15) % 32768; let r := (D >>> 30) % 2
    let F := (X >>> (16 * a)) % 2 ^ (16 * l)
    let R := (Xr >>> (16 * (N2 - a - l))) % 2 ^ (16 * l)
    let (Y, Yr) := if r = 0 then (F, R) else (R, F)
    A := A + Y <<< (16 * len); Ar := Ar <<< (16 * l) + Yr
    len := len + l; D := D >>> 32
  return (A, Ar)

def nat (n : Nat) : Expr := mkRawNatLit n
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def add (d : Declaration) : CommandElabM Unit := do
  liftCoreM (Lean.addDecl d)

def addNat (n : Name) (v : Nat) : CommandElabM Expr := do
  add (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := nat v, hints := .abbrev, safety := .safe })
  return mkConst n
def addThm (n : Name) (ty v : Expr) : CommandElabM Expr := do
  add (.thmDecl { name := n, levelParams := [], type := ty, value := v })
  return mkConst n

/-- `cube_base i` or, for tests, `cube_base i upto n` -/
syntax "cube_base" num ("upto" num)? : command

elab_rules : command
  | `(cube_base $id $[upto $u]?) => do
    let i := id.getNat
    let top := (u.map (·.getNat)).getD 8003
    let b ← IO.FS.readBinFile s!"cert/seg_{i}.bin"
    let K := (mem i).1
    let nm := fun (s : String) (k : Nat) => Name.mkStr2 "CubeRow" s!"{s}_{i}_{k}"
    let cov := fun (n : Nat) (X Xr : Expr) => mkAppN (mkConst ``Cov) #[nat i, nat n, X, Xr]
    -- the path of size 1000, as a rearrangement of the canonical enumeration
    let N0 := rd b 0 4
    let mut pos : Std.HashMap Nat Nat := {}
    let mut Y := cX K 1000
    for j in [0:size K 1000] do pos := pos.insert (Y % 65536) j; Y := Y >>> 16
    let mut D0 := 0
    for j in [0:N0] do
      let j := N0 - 1 - j
      let c := rd b (4 + 2 * j) 2
      let c := if K.sided then c else c / 2
      D0 := D0 <<< 32 + (pos.getD c 0 + 32768)
    let mut (X, Xr) := compute (cX K 1000) (cXr K 1000) N0 N0 D0
    let mut eX ← addNat (nm "X" 1000) X
    let mut eXr ← addNat (nm "Xr" 1000) Xr
    let mut thm ← addThm (nm "c" 1000) (cov 1000 eX eXr)
      (mkAppN (mkConst ``cov_init) #[nat i, nat N0, nat D0, eX, eXr, reflTrue, reflTrue])
    -- blocks of steps
    let mut p := 4 + 2 * N0
    let mut n := 1000
    let mut N := N0
    let nt := mkConst ``Nat
    let pr := mkApp2 (mkConst ``Prod [0, 0]) nt nt
    while n < top do
      let n0 := n
      let mut st : Array (Nat × Nat) := #[]
      let mut w := 0
      while n < top && w < 40000000 do
        let k := rd b p 2
        let D := rdBig b (p + 2) k
        p := p + 2 + 4 * k
        st := st.push (k, D)
        w := w + k * N
        (X, Xr) := compute (X + newC K n <<< (16 * N)) (Xr <<< (16 * nn K) + newCr K n) (N + nn K) k D
        N := N + nn K
        n := n + 1
      let mut l := mkApp (mkConst ``List.nil [0]) pr
      for (k, D) in st.reverse do
        l := mkApp3 (mkConst ``List.cons [0]) pr
          (mkApp4 (mkConst ``Prod.mk [0, 0]) nt nt (nat k) (nat D)) l
      let fX ← addNat (nm "X" n) X
      let fXr ← addNat (nm "Xr" n) Xr
      thm ← addThm (nm "c" n) (cov n fX fXr)
        (mkAppN (mkConst ``cov_run) #[nat i, nat n0, nat n, l, eX, eXr, fX, fXr, thm,
          reflTrue, reflTrue, reflTrue, reflTrue])
      eX := fX; eXr := fXr
    if top = 8003 then
      let ty := mkForall `j .default nt (mkForall `h .default
        (mkApp4 (mkConst ``LE.le [0]) nt (mkConst ``instLENat) (mkNatLit 1000) (mkBVar 0)) (mkForall `h' .default
        (mkApp4 (mkConst ``LE.le [0]) nt (mkConst ``instLENat) (mkBVar 1) (mkNatLit 8003))
        (mkApp2 (mkConst ``Has) (nat i) (mkBVar 2))))
      let pf := mkApp3 (mkConst ``And.left)
        (mkForall `j .default nt (mkForall `h .default
          (mkApp4 (mkConst ``LE.le [0]) nt (mkConst ``instLENat) (mkNatLit 1000) (mkBVar 0)) (mkForall `h' .default
          (mkApp4 (mkConst ``LE.le [0]) nt (mkConst ``instLENat) (mkBVar 1) (nat 8003))
          (mkApp2 (mkConst ``Has) (nat i) (mkBVar 2)))))
        (mkAppN (mkConst ``Good) #[nat i, nat 8003, eX, eXr,
          mkApp2 (mkConst ``size) (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``Kind)
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``El) (mkConst ``El)) (mkApp (mkConst ``mem) (nat i))) (nat 8003)]) thm
      discard <| addThm (Name.mkStr2 "CubeRow" s!"base_{i}") ty pf

end CubeRow.Cert
