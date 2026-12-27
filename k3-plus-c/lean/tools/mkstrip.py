#!/usr/bin/env python3
"""usage: mkstrip.py datadir outdir i n      writes the data files Strip..lean whose number is i modulo n, and (i = 0) StripFree.lean, StripAll.lean
datadir: members.txt strip.txt strip_free.txt strip_start.txt.  Every path is pumped once, cut into parts and tested here as well (striplib.verify)."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from striplib import cut, verify
KIND = [(0,0,0,0,0),(0,0,0,0,1),(1,0,0,0,0),(0,1,0,0,0),(0,1,0,1,0),(0,1,1,0,0),(0,1,1,1,0),(0,1,0,0,1),(0,1,0,1,1),(0,1,1,0,1),(0,1,1,1,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,1,0,0),(1,1,1,1,0)]
code = lambda K, x: (x[0]-K[0])//2 + 64 + 2048*x[1]
mb = lambda K: min(K[2], K[3]) if K[1] else 0
def rev(out): return [({'U': 'D', 'D': 'U'}.get(t, t), l[::-1]) for t, l in out[::-1]]
def swap(out): return [(t, [(v, 1-s) for v, s in l]) for t, l in out]
def enc(K, a, out):
    """k0, groups, first index, digits"""
    z = a + K[0] + 1; P = [x for _, l in out for x in l]; D = 0
    for x, y in zip(reversed(P[:-1]), reversed(P[1:])):
        t = (x[0]+y[0])//2; k = round(t ** (1/3)); assert k**3 == t and k <= 7; D = D*8 + k
    q = list(out); k0 = 0; gs = []
    if q[0][0] == 'L': k0 = len(q.pop(0)[1])
    while q:
        g = []
        for t in 'UHDL': g.append(len(q.pop(0)[1]) if q and q[0][0] == t else 0)
        assert g[1]; gs.append(tuple(g))
    return k0, gs, (P[0][0]-K[0])//2 + z + 2048*P[0][1], D
if __name__ == '__main__':
    dd, od, ii, nn = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    F = [tuple(map(int, l.split())) for l in open(dd + '/members.txt')]; F = [(w[:5], (w[6],w[7]), (w[8],w[9])) for w in F if w[5] == 44]; assert len(F) == 55
    S = dict(tuple(map(int, l.split())) for l in open(dd + '/strip_start.txt'))
    lines = collections.defaultdict(list)
    for l in open(dd + '/strip.txt'):
        h, _, r = l.partition('|'); w = list(map(int, h[1:].split())); lines[w[0]].append((w, l))
    G = lambda g: '(%d,%d,%d,%d)' % g
    for i, (K, e, f) in enumerate(F):
        if i % nn != ii: continue
        fam = collections.defaultdict(dict)
        for w, l in lines[i]:
            assert tuple(w[1:6]) == K; c = cut(l); verify(c); _, a, b, p, _, out = c; mu = b - a + mb(K); s = S[mu]
            E = (out[0][1][0], out[-1][1][-1]); fl = lambda x: (x[0], 1-x[1])
            if set(E) != {e, f}: assert K[1:4] == (1,0,0) and {fl(x) for x in E} == {e, f}, (K, E, e, f); out = swap(out); E = (out[0][1][0], out[-1][1][-1])
            if E != (e, f): out = rev(out); E = (out[0][1][0], out[-1][1][-1])
            assert E == (e, f); verify((K, a, b, p, 0, out))
            k0, gs, x0, D = enc(K, a, out); assert x0 == code(K, e) + a + K[0] + 1 - 64
            r = (a - s) % p; assert a <= s + r + p and r not in fam[mu, p]; fam[mu, p][r] = (a, k0, gs, D)
        assert sorted(m for m, _ in fam) == list(range(6, 48))
        with open('%s/Strip%02d.lean' % (od, i), 'w') as o:
            print('import CubePlusC.StripFam\n/-! Strip paths for one member of the family.  Written by `tools/mkstrip.py`. -/\nnamespace CubePlusC.Strip%02d\n' % i, file=o)
            M = '(%d, %d, %d)' % (KIND.index(K), code(K, e), code(K, f)); T = []
            items = sorted(fam.items()); B = 6
            for j in range(B):
                it = items[j::B]; T.append('t%d' % j)
                print('def d%d : List (Nat × Nat × Nat × List SLine) := [' % j, file=o)
                print(',\n'.join('(%d,%d,%d,[\n%s])' % (mu, S[mu], p, ',\n'.join('(%d,%d,[%s],0x%x)' % (L[r][0], L[r][1], ','.join(map(G, L[r][2])), L[r][3]) for r in range(p))) for (mu, p), L in it) + ']', file=o)
                print('def t%d : List (Nat × Nat) := [%s]' % (j, ', '.join('(%d, %d)' % (mu, S[mu]) for (mu, p), L in it)), file=o)
                print('theorem o%d : ∀ x ∈ t%d, StripAll (kd %d) %d %d x :=\n  strip_block (M := %s) (l := d%d) (by decide +kernel) (by decide +kernel)\n' % ((j, j) + (KIND.index(K), code(K, e), code(K, f), M, j)), file=o)
            print('def tab : List (Nat × Nat) := %s' % ' ++ '.join(T), file=o)
            print('theorem ok : ∀ x ∈ tab, StripAll (kd %d) %d %d x := by\n  intro x hx\n  simp only [tab, List.mem_append, or_assoc] at hx' % (KIND.index(K), code(K, e), code(K, f)), file=o)
            print('  rcases hx with %s' % ' | '.join(['h']*B), file=o)
            for j in range(B): print('  · exact o%d x h' % j, file=o)
            print('\nend CubePlusC.Strip%02d' % i, file=o)
    if ii: sys.exit()
    fam = collections.defaultdict(dict)
    for l in open(dd + '/strip_free.txt'):
        c = cut(l); verify(c); K, a, b, p, _, out = c; r = (a - 136) % p
        if (K, b-a) not in fam or r not in fam[K, b-a]: fam[K, b-a][r] = (a, p, *enc(K, a, out))
    with open(od + '/StripFree.lean', 'w') as o:
        print('import CubePlusC.StripFam\n/-! Proposition 9 (2): strip paths without a condition on the ends, 2 ≤ b - a ≤ 5.  Written by `tools/mkstrip.py`. -/\nnamespace CubePlusC\n', file=o)
        for h in (0, 1):
            K = (h,0,0,0,0); print('def free%d : List (Nat × Nat × Nat × List (Nat × SLine)) := [' % h, file=o); L = []
            for m in range(2, 6):
                f = fam[K, m]; p = f[0][1]; assert sorted(f) == list(range(p)) and all(f[r][0] <= 136 + r + p for r in f)
                L.append('(%d,136,%d,[\n%s])' % (m, p, ',\n'.join('(%d,%d,%d,[%s],0x%x)' % (f[r][4], f[r][0], f[r][2], ','.join(map(G, f[r][3])), f[r][5]) for r in range(p))))
            print(',\n'.join(L) + ']', file=o)
            print('theorem free%d_ok : (free%d.all fun f => freeFamOk (kd %d) f) = true := by decide +kernel\ntheorem free%d_tab : free%d.map (fun f => (f.1, f.2.1)) = [(2, 136), (3, 136), (4, 136), (5, 136)] := by decide +kernel\n' % (h, h, KIND.index(K), h, h), file=o)
        print('''/-- Proposition 9 (2) -/
theorem strip_free {h m a : Nat} (hh : h ≤ 1) (h2 : 2 ≤ m) (h5 : m ≤ 5) (ha : 136 ≤ a) :
    HasPath ⟨h, false, 0, 0, false⟩ a (a + m) := by
  have hm : (m, 136) ∈ [(2, 136), (3, 136), (4, 136), (5, 136)] := by
    simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false]; omega
  have key : ∀ {K : Kind} {l : List (Nat × Nat × Nat × List (Nat × SLine))}, (l.all fun f => freeFamOk K f) = true →
      l.map (fun f => (f.1, f.2.1)) = [(2, 136), (3, 136), (4, 136), (5, 136)] → HasPath K a (a + m) := by
    intro K l h1 h2
    rw [← h2] at hm
    obtain ⟨f, hf, e⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact freeFamOk_sound (List.all_eq_true.1 h1 f hf) (by omega)
  rcases Nat.eq_zero_or_pos h with e | e
  · subst e; exact key free0_ok free0_tab
  · obtain rfl : h = 1 := by omega
    exact key free1_ok free1_tab

end CubePlusC''', file=o)
