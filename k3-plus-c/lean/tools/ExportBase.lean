import CubePlusC.Base
/-! Prints the compiled constant `CubePlusC.baseData`, the one in `BaseHolds`, in the formats of the text files. -/
open CubePlusC
def kindS (K : Kind) : String := s!"{K.h} {K.twoSided.toNat} {K.α} {K.β} {K.cored.toNat}"
def endS (e : Elem) : String := s!"{e.1} {e.2.toNat}"
def memS (a : Int) (M : Member) : String := s!"{kindS M.kind} {a} {endS M.p} {endS M.q}"
def lineS (L : BaseLine) : String := s!"{kindS L.kind} {L.a} {L.lo} {L.hi}"
def aS (n : Nat) : List Int := (List.range n).map fun i => Int.ofNat i - 1
def main : List String → IO Unit
  | ["members"] => do   -- a = -1, ..., 44; every larger a up to 2000 must have the list of 44, and is printed if it has not
    for a in aS 46 do for M in baseData.members a do IO.println (memS a M)
    let l := (baseData.members 44).map (memS 44)
    for a in (aS 2002).drop 46 do if (baseData.members a).map (memS 44) != l then IO.println s!"members at a = {a} differ from a = 44"
  | ["members_top"] => do for a in aS 2002 do for M in baseData.membersTop a do IO.println (memS a M)
  | ["lines"] => do for L in baseData.lines do IO.println (lineS L)
  | ["lines_top"] => do for L in baseData.linesTop do IO.println (lineS L)
  | _ => throw (IO.userError "members | members_top | lines | lines_top")
