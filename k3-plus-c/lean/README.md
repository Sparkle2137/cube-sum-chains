# Lean files for the rows of 1, ..., n with neighbour sums k^3 + c

**Status: everything except the base computation is in Lean.**
The base computation (101 million paths) is not checked here. It is the hypothesis `BaseHolds` of the two theorems that need it.

Lean 4.33.0, no Mathlib, no `sorry`, no added axiom, no `native_decide`.

    bash build.sh 4              # about 15 to 20 minutes with 4 jobs (up to about 4 GB of memory per job; use `build.sh 1` with less than 8 GB): compiles all files, prints the statements with their axioms, compares the tables with the text files
    bash tools/compare_test.sh   # shows that the comparison stops at a changed, missing, extra or repeated line

The statements are those of `Statements.lean`, agreed on before the work began; `no_row_search` was added later, in the form of `no_row_degree`.

## With the hypothesis `BaseHolds` (Final.lean)

- `row_iff_of_base`: for c ≥ 90 and n ≥ 2 there is a row if and only if c ≤ n + 1.
- `small_c_of_base`: for c ≤ 89 there is a row for every n ≥ N(c), and none for n = N(c) - 1.

`BaseHolds` (Base.lean) is `BaseHoldsFor baseData`: for each line (kind, a, lo ≤ b ≤ hi) of the reports in rep/ and of complete_top.txt, every
listed pair of ends has a path. It covers the 101 million paths of the base in Proposition 11 and the 78,678 extra paths of Section 7. `tools/compare.sh` prints
`baseData` from the compiled constant and compares it with members.txt, members_top.txt, rep/ and complete_top.txt, line by line and with repetitions.

## Without hypothesis

- `no_row_of_lt` (Lower.lean): no row for 2 ≤ n, n + 1 < c.
- `no_row_degree` (NoRowDegree.lean): no row for each of the 17,851 pairs (c, n) of `degreePairs`.
- `no_row_search` (NoRowSearch.lean): no row for each of the 1,657 pairs (c, n) of `searchPairs`. Together with `degreePairs` these are the 19,508
  pairs of none.txt.
- `strip_row_iff` (StripRow.lean): for c ≥ 680, 2 ≤ n ≤ c + 46 there is a row if and only if c ≤ n + 1.
- `free_rows_ok` (FreeRows.lean): a row for each of the 35,552 pairs (c, n) of `freeRows`.

## Where the parts of the paper are

| Paper | Lean |
|---|---|
| Section 1, shift; Lemma 2 | Shift.lean (`row_of_path`, `row_zigzag`), Lower.lean |
| Lemmas 3, 4, 5 (lift and splitting) | Lift.lean (`lift`, `inSet_lift`), Split.lean |
| Lemma 6 (gluing) | Glue.lean (`glued_exact`), RowSound.lean, RowGlue.lean (`rowChk_sound`) |
| Proposition 7 (202,671 gluing rows) | Rows00 .. Rows47, RowsAll.lean (`rows_all`), RowsTop.lean |
| Lemma 8 (pumping) | Pump.lean (`pump`) |
| Proposition 9 (24,868 strip paths) | StripCheck.lean (`strip_sound`), Strip00 .. Strip54, StripAll.lean (`strip_family`), StripFree.lean (`strip_free`) |
| Theorem 10 | Induct.lean (`theorem_10`, with `BaseHolds`) |
| Proposition 11 (closure) | ClosDef.lean (`clOk_ok`), Clos00 .. Clos14, ClosAll.lean |
| Section 7 | Final.lean, Free00 .. Free15, NoRowDegree.lean |
| Appendix A, "no row" | 17,851 pairs in NoRowDegree.lean, 1,657 pairs in NoRowSearch.lean (SearchDef.lean, Search00 .. Search07) |

Lemma 8 has another form than in the paper: the periodic blocks that are inserted are given explicitly with each path, instead of
being described by the strand graph of a pattern. The stored paths are those of strip.txt, pumped once and cut into parts by
`tools/mkstrip.py`. The large a in the gluing rows and in the closure are treated through one line for each residue of a mod 8
(a = 1000, ..., 1007) and through own lines for a = 1980, ..., 1996, as in the paper.

The 1,657 pairs are not settled by the search trees of `small.cpp`, but by certificates (SearchDef.lean): weights for the numbers, and for some sets S
the fact that a row has at most |S| - 1 pairs of neighbours in S. For 1,609 pairs one certificate is enough; for the other 48 there is a case
distinction on a few pairs of neighbours first, with at most 9 cases. `tools/findcert.py` finds the certificates (it needs numpy and scipy).

The files with data were written by the programs in `tools/` from the text files of the paper. These programs are not part of the proof: the kernel
checks the data (`decide +kernel`) with checkers that are proved right.
