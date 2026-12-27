#!/usr/bin/env python3
"""usage: mksearch.py certificates.json outdir      writes Search00.lean ... and NoRowSearch.lean (certificates: output of findcert.py)"""
import sys, json
L = sorted((json.loads(l) for l in open(sys.argv[1])), key=lambda r: (r[0], r[1])); F = 8; B = 24
def term(t):
    if t[0] == 'B': return '.node %d %d (%s) (%s)' % (t[1], t[2], term(t[3]), term(t[4]))
    y, th, Z = t[1:4]; assert all(0 <= v + 128 < 256 for v in y + [th])
    Y = sum((v + 128) << 8*(i+1) for i, v in enumerate(y))
    return '.leaf 0x%x %d [%s]' % (Y, th + 128, ', '.join('(%d, 0x%x)' % (z, sum(1 << v for v in S)) for z, S in Z))
size = [len(json.dumps(r)) for r in L]; tot = sum(size); files = [[] for _ in range(F)]; s = 0
for r, z in zip(L, size): files[min(F-1, s*F//tot)].append(r); s += z
for i, f in enumerate(files):
    blocks = [f[j:j+B] for j in range(0, len(f), B)]
    with open('%s/Search%02d.lean' % (sys.argv[2], i), 'w') as o:
        print('import CubePlusC.SearchDef\n/-! Certificates (c, n, certificate) for "no row", c = %d, ..., %d.  Written by `tools/mksearch.py`. -/\nset_option maxRecDepth 100000\nnamespace CubePlusC.Search%02d\n' % (f[0][0], f[-1][0], i), file=o)
        for j, b in enumerate(blocks):
            print('def d%d : List (Nat × Nat × Cert) := [\n%s]' % (j, ',\n'.join('(%d, %d, %s)' % (c, n, term(t)) for c, n, t in b)), file=o)
            print('theorem o%d : allNo d%d = true := by decide +kernel\n' % (j, j), file=o)
        print('def data : List (List (Nat × Nat × Cert)) := [%s]' % ', '.join('d%d' % j for j in range(len(blocks))), file=o)
        print('theorem ok : ∀ d ∈ data, allNo d = true := by\n  intro d hd\n  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hd\n  rcases hd with %s' % ' | '.join(['rfl']*len(blocks)), file=o)
        for j in range(len(blocks)): print('  · exact o%d' % j, file=o)
        print('\nend CubePlusC.Search%02d' % i, file=o)
with open(sys.argv[2] + '/NoRowSearch.lean', 'w') as o:
    for i in range(F): print('import CubePlusC.Search%02d' % i, file=o)
    print('''/-! # No row for the pairs of `searchPairs` (no hypothesis).  Written by `tools/mksearch.py`. -/
namespace CubePlusC

/-- the certificates, in blocks -/
def searchData : List (List (Nat × Nat × Cert)) := %s

/-- the pairs (c, n) of Appendix A without a row that `degreePairs` does not contain -/
def searchPairs : List (Nat × Nat) := searchData.flatMap fun d => d.map fun x => (x.1, x.2.1)

theorem searchPairs_length : searchPairs.length = %d := by decide +kernel

theorem no_row_search : ∀ x ∈ searchPairs, ¬ HasRow x.1 x.2 := by
  intro x hx
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  refine allNo_sound (L := d) ?_ y hy
  simp only [searchData, List.mem_append, or_assoc] at hd
  rcases hd with %s''' % (' ++ '.join('Search%02d.data' % i for i in range(F)), len(L), ' | '.join(['h']*F)), file=o)
    for i in range(F): print('  · exact Search%02d.ok d h' % i, file=o)
    print('\nend CubePlusC', file=o)
