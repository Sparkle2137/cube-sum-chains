# Lean proof: rows of 1..n with cube neighbour sums, for every n >= 1000

```lean
theorem CubeRow.cube_row (n : Nat) (hn : 1000 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      (∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ∧
      l.head? = some 10 ∧ l.getLast? = some 80
```

`List.range' 1 n` is `[1, 2, ..., n]`, so `l` contains each of 1..n exactly once.

Build: Lean 4.20.0 or 4.33.0 in PATH (no Mathlib, no other package), then `bash build.sh 4`
(4 = number of parallel jobs, 2-3 GB of memory each; about 25 minutes on 4 cores).
The last file prints the two theorems and the axioms they use. `build.log` is the log of a full build with 4.20.0;
`build-4.33.0.log` is the log of a second full build, on another machine.

There is no `sorry`, no added axiom and no `native_decide`: all finite checks are evaluated by the Lean kernel.

| file in `CubeRow/` | content | in the paper proof |
|---|---|---|
| `Defs` | the seven kinds, paths (all values doubled) | Section 2 |
| `Lift` | lifting, and what a lifted path covers | Lemmas 2, 3 |
| `Data` | 45 members, 360 rows (generated from `data/`) | Appendices A, B |
| `Row` | checker for rows, sound for all sizes at once | Remark 4, Lemma 5 |
| `Rows` | all 360 rows pass | Proposition 6 |
| `Induction` | induction; the theorem with the base range as a hypothesis | Theorem 8 |
| `Slices` | paths packed into big numbers, rearranged slice by slice; soundness | - |
| `Steps` | from size n to n + 1; the start at size 1000 | - |
| `Certificate` | the command `cube_base i`, a term generator; needs no trust | - |
| `Base00` .. `Base44` | member i, sizes 1000..8003 | Proposition 7 |
| `Final` | the unconditional theorem | Theorem 1 |

`cert/` holds the certificates of the base range: the path of size 1000, then for each n the path of size n + 1
as a sequence of slices of the path of size n. They were made from `../data/base` by `tools/mkseg.cpp`.
A wrong certificate cannot give a wrong theorem: the kernel rejects it (tried with three corrupted files).

Not in Lean: smaller n, the exact list of small n, the circle version.
