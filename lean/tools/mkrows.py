import sys
rows=[l.split() for l in open(sys.argv[1]) if l[0]!='#']
s="""import CubeRow.Defs
/-!
# The 64 circle rows (generated from `data/circle_rows.txt`)

Row `u` is for `n = 64 m + u`.  An entry `(c, i, r)` is a piece: class `c` modulo 64, member `i` of the family, reversed or not.
-/
namespace CubeRow

def circleRows : List (List (Nat × Nat × Bool)) := [
"""
s+=",\n".join("  ["+", ".join("(%s, %s, %s)"%(p.split(':')[0],p.split(':')[1],'false' if p.split(':')[2]=='+' else 'true') for p in r[1:])+"]" for r in rows)
open(sys.argv[2],'w').write(s+"]\n\nend CubeRow\n")
