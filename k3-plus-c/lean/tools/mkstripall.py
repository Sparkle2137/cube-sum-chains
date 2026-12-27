#!/usr/bin/env python3
"""usage: mkstripall.py members.txt outdir     writes Family.lean (Appendix B) and StripAll.lean (Proposition 9)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mkstrip import KIND, code
F = [tuple(map(int, l.split())) for l in open(sys.argv[1])]; F = [(w[:5], (w[6],w[7]), (w[8],w[9])) for w in F if w[5] == 44]
S = [186,191,203,213,207,202,223,223,239,240,224,228,235,231,234,252,240,252,253,271,269,270,250,277,299,299,311,308,298,311,305,306,295,302,333,302,303,321,314,338,339,336]
with open(sys.argv[2] + '/Family.lean', 'w') as o:
    print('import CubePlusC.Kinds\n/-! The family of Appendix B: (kind number, codes of the two ends).  Written by `tools/mkstripall.py`. -/\nnamespace CubePlusC\n', file=o)
    print('def famF : List (Nat × Nat × Nat) := [\n  ' + ',\n  '.join(', '.join('(%d, %d, %d)' % (KIND.index(K), code(K, e), code(K, f)) for K, e, f in F[i:i+6]) for i in range(0, 55, 6)) + ']\n', file=o)
    print('/-- S(6), ..., S(47): the numbers of strip_start.txt -/\ndef startS : List Nat := %s\n\n/-- (mu, S(mu)) -/\ndef startT : List (Nat × Nat) := (List.range\' 6 42).zip startS\n\nend CubePlusC' % S, file=o)
with open(sys.argv[2] + '/StripAll.lean', 'w') as o:
    print('import CubePlusC.Family', file=o)
    for i in range(55): print('import CubePlusC.Strip%02d' % i, file=o)
    print('''/-! # Proposition 9 (1): all members of the family, 6 ≤ mu ≤ 47 (no hypothesis).  Written by `tools/mkstripall.py`. -/
namespace CubePlusC
''', file=o)
    for i in range(55): print('theorem tab%02d : (startT.all fun x => Strip%02d.tab.contains x) = true := by decide +kernel' % (i, i), file=o)
    print('''
theorem tab_sub {T : List (Nat × Nat)} (h : (startT.all fun x => T.contains x) = true) {x : Nat × Nat} (hx : x ∈ startT) : x ∈ T :=
  List.contains_iff_mem.1 (List.all_eq_true.1 h x hx)

theorem strip_member : ∀ M ∈ famF, ∀ x ∈ startT, StripAll (kd M.1) M.2.1 M.2.2 x := by
  intro M hM x hx
  simp only [famF, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with %s''' % ' | '.join(['rfl']*55), file=o)
    for i in range(55): print('  · exact Strip%02d.ok x (tab_sub tab%02d hx)' % (i, i), file=o)
    print('''
/-- Proposition 9 (1) -/
theorem strip_family {M : Nat × Nat × Nat} (hM : M ∈ famF) {mu s a : Nat} (h : (mu, s) ∈ startT) (ha : s ≤ a) :
    HasObject (kd M.1) a ((a : Int) + mu - mb (kd M.1)) (en (kd M.1) M.2.1) (en (kd M.1) M.2.2) :=
  strip_member M hM (mu, s) h a ha

theorem startT_all : ∀ mu : Nat, 6 ≤ mu → mu ≤ 47 → ∃ s, (mu, s) ∈ startT ∧ s ≤ 339 := by
  have : ((List.range' 6 42).all fun mu => startT.any fun x => x.1 == mu && decide (x.2 ≤ 339)) = true := by decide +kernel
  intro mu h1 h2
  have := List.all_eq_true.1 this mu (by rw [List.mem_range'_1]; omega)
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨x.2, by rw [← h.1]; exact hx, h.2⟩

end CubePlusC''', file=o)
