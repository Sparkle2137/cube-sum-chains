import CubePlusC.NoRowDegree
import CubePlusC.NoRowSearch
import CubePlusC.FreeRows
open CubePlusC
/-- prints the pairs (c, n) of a compiled constant -/
def main : List String → IO Unit
  | ["degree"] => put degreePairs
  | ["search"] => put searchPairs
  | ["free"] => put freeRows
  | _ => throw (IO.userError "degree | search | free")
where put (l : List (Nat × Nat)) : IO Unit := do for (c, n) in l do IO.println s!"{c} {n}"
