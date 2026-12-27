#!/usr/bin/env python3
"""usage: mkmembers.py members.txt members_top.txt outfile"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rowlib import *
M = load_members(sys.argv[1])
def lst(L): return '[' + ','.join('(%d,%d)' % e for e in L) + ']'
with open(sys.argv[3], 'w') as o:
    print('''import CubePlusC.Kinds
/-!
# The members

`memT` has a list for each of the 15 kinds and each a = -1, 0, ..., 43, 44 (44 stands for every a ≥ 44): the codes of the two ends.
Written by `tools/mkmembers.py` from members.txt and members_top.txt; `tools/compare.sh` compares the compiled table with these files.
-/
namespace CubePlusC
''', file=o)
    for k in range(15): print('def memT%02d : List (List (Nat × Nat)) := [\n  %s]\n' % (k, ',\n  '.join(map(lst, M[k]))), file=o)
    print('def memT : List (List (List (Nat × Nat))) := [%s]\n' % ', '.join('memT%02d' % k for k in range(15)), file=o)
    T = [tuple(map(int, l.split())) for l in open(sys.argv[2])]
    assert all(w[6:] == (2, 0, 4, 0) for w in T)
    print('/-- members_top.txt: (kind number, a + 1); the ends are always 1 and 2, codes 65 and 66 -/\ndef topT : List (Nat × Nat) := [%s]\n' % ', '.join('(%d,%d)' % (KI[w[:5]], w[5]+1) for w in T), file=o)
    print('''/-- the members of the kind number k for a = a1 - 1 -/
def mem (k a1 : Nat) : List (Nat × Nat) := (memT.getD k []).getD (min a1 45) []

/-- the members without the one that is left out for a = 248 -/
def mm (k a1 : Nat) : List (Nat × Nat) :=
  match Nat.beq a1 249 && Nat.beq k 10 with
  | true => (mem k a1).filter fun e => !(Nat.beq e.1 %d && Nat.beq e.2 %d)
  | false => mem k a1

end CubePlusC''' % STAR, file=o)
