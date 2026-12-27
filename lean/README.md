# Lean proof: rows and circles of 1..n with cube neighbour sums

```lean
theorem CubeRow.cube_circle_iff (n : Nat) (hn : 1 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length] = k ^ 3) ↔ 473 ≤ n
```

`List.range' 1 n` is `[1, 2, ..., n]`, so `l` contains each of 1..n exactly once. The index `(i + 1) % l.length`
makes the list a circle: the neighbour of the last entry is the first one.

Also proved: `cube_row_473` (a row for every n ≥ 473) and `cube_row` (for n ≥ 1000 a row from 10 to 80).
Not in Lean: which n ≤ 472 have a row (Proposition 17 of the paper).

Build: Lean 4.33.0 in PATH (no Mathlib, no other package), then `bash build.sh 2`
(2 = number of parallel jobs, up to about 3 GB of memory each). The last file prints the main theorem and the axioms it uses.

There is no `sorry`, no added axiom and no `native_decide`: all finite checks are evaluated by the Lean kernel.

| file in `CubeRow/` | content | in the paper |
|---|---|---|
| `Defs` | the seven kinds, paths (all values doubled) | Section 2 |
| `Lift` | lifting, and what a lifted path covers | Lemmas 3, 4 |
| `Data` | 45 members, 360 rows (generated from `data/`) | Appendices A, B |
| `Row` | checker for rows, sound for all sizes at once | Remark 5, Lemma 6 |
| `Rows` | all 360 rows pass | Proposition 7 |
| `Induction` | induction; rows with the base range as a hypothesis | Theorem 9 |
| `Slices`, `Steps` | paths packed into big numbers, step from size n to n + 1; soundness | - |
| `Certificate` | the command `cube_base i`, a term generator; needs no trust | - |
| `Base00` .. `Base44` | member i, sizes 1000..8003 | Proposition 8 |
| `Final` | rows for every n ≥ 1000 | Section 5 |
| `CircleData` | the 64 cyclic rows (generated from `circles/circle_rows.txt`) | Appendix C |
| `CircleRow` | lifting with 64, classes, cyclic gluing: circles for n ≥ 64031 | Lemmas 10, 11, Proposition 12, Theorem 13 |
| `CircleSlices`, `CircleCert` | explicit circles, step from n to n + 1; the commands `circle_starts`, `circle_seg` | - |
| `CircleStart`, `Seg00` .. `Seg15` | the circles for n = 1000..64030 | Proposition 14 |
| `CircleFinal` | circles for every n ≥ 1000 | Section 7 |
| `SmallData`, `SmallCheck`, `Small0` .. `Small3` | F. Nouvier's circles for n = 473..999 | Proposition 15 |
| `CircleSmall` | no circle for n ≤ 472 | Proposition 16 |
| `CircleAll` | the complete statement | Theorem 1 |

`cert/seg_<i>.bin` are the certificates of the base paths (made from `../data/base` by `tools/mkseg.cpp`), `cert/c_<k>.bin` those of
the circles (cut by `tools/split.cpp`). A wrong certificate cannot give a wrong theorem: the kernel rejects it.

Logs: `build-4.33.0.log` covers every file. `build-4.20.0.log` is an earlier build of the part for n ≥ 1000 on another machine.
