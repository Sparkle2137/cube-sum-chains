# Lean proof: rows and circles of 1..n with cube neighbour sums

```lean
theorem CubeRow.cube_circle_iff (n : Nat) (hn : 1 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length] = k ^ 3) ↔ 473 ≤ n
```

```lean
theorem CubeRow.cube_row_iff (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ↔ n = 305 ∨ n = 333 ∨ 385 ≤ n
```

`List.range' 1 n` is `[1, 2, ..., n]`, so `l` contains each of 1..n exactly once. The index `(i + 1) % l.length`
makes the list a circle: the neighbour of the last entry is the first one. A row has no such last condition.

Also proved: `cube_row_473` (a row for every n ≥ 473) and `cube_row` (for n ≥ 1000 a row from 10 to 80).

Build: Lean 4.33.0 in PATH (no Mathlib, no other package), then `bash build.sh 2`
(2 = number of parallel jobs, up to about 3 GB of memory each). `CircleAll` and `RowAll` print the two main theorems and the axioms they use.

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
| `CircleAll` | the complete statement for circles | Theorem 1 |
| `SmallRowData`, `SmallRowCheck`, `SmallRows` | the 90 rows for n = 305, 333, 385..472 (from `../small-n/rows.txt`) | Proposition 17 |
| `NoRowDegree` | no row for 2..294 and 344..384: a number without a possible neighbour, or three numbers with at most one | Proposition 17 |
| `NoRowCut` | no row because of a cut; soundness | - |
| `NoRowData`, `NoRow295`, `NoRow306`, `NoRow319`, `NoRow334` | the cuts for 295..304, 306..332, 334..343 | Proposition 17 |
| `RowAll` | the complete statement for rows | Theorem 2 |

**Cuts.** Take away a set S of numbers. A row falls into at most |S| + 1 pieces. So if the other numbers fall into at least
|S| + 2 classes, with no possible neighbours in different classes, there is no row. This replaces the exhaustive search
(`../small-n/search_rows.cpp`, about 14 000 nodes) by 57 cuts: one for each size, except 5 for n = 303 and 7 for n = 335,
where three cases are distinguished a few times: a number v is not next to a, or not next to b, or next to nothing else.
`tools/mkprop17.py` finds the cuts by linear programming (needs scipy and networkx) and writes the two data files.

`cert/seg_<i>.bin` are the certificates of the base paths (made from `../data/base` by `tools/mkseg.cpp`), `cert/c_<k>.bin` those of
the circles (cut by `tools/split.cpp`). A wrong certificate cannot give a wrong theorem: the kernel rejects it.

Logs: `build-full-4.33.0.log` is one build of the whole folder from scratch. `build-4.33.0.log` is an earlier one, without the files for rows with n ≤ 472. `build-4.20.0.log` is an earlier build of the part for n ≥ 1000 on another machine.
