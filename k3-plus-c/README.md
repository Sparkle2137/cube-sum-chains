# Rows of 1, …, n with neighbour sums k³ + c

**Author:** Ahmet Ertürk, with Claude (Anthropic). **Contact:** ahmet.erturk@ug.bilkent.edu.tr

> Computer-assisted proof, not peer reviewed. Everything except the base computation (101 million paths, checked by C and C++ programs) is checked in Lean 4. The proof, the programs and the Lean code were produced largely with Claude (Anthropic); I chose the problem and directed the work. I found no earlier proof, but the search was not exhaustive.

For an integer `c ≥ 0`, can the numbers `1, 2, …, n` be put in a row so that every two neighbours sum to `k³ + c` for some `k ≥ 0`?

**Theorem.** Let `c ≥ 0` and `n ≥ 2`.

- If `c ≥ 90`, there is such a row **if and only if** `n ≥ c − 1`.
- If `c ≤ 89`, there is such a row for every `n ≥ N(c)` and none for `n = N(c) − 1`, where `N(c) = 385` for `c ≤ 40`, `N(c) = 295` for `41 ≤ c ≤ 77` and `N(c) = 217` for `78 ≤ c ≤ 89`. The smaller `n` that have a row are listed in Appendix A of the proof.

The case `c = 0` is the theorem on rows with cube neighbour sums in the [main folder](../README.md), which is completely proved in Lean 4. The full proof, with references, is in [`proof.pdf`](proof.pdf).

## Idea

Subtract `c/2` from every number. The sums become cubes, and `c` is left only in the ends of the interval. If `x + y = k³`, then `(8x + q) + (8y − q) = (2k)³`; as for `c = 0`, rows of small sets are lifted, joined and used in an induction. If `n − c` is small this does not work. There a path contains a periodic part, which can be repeated, so that finitely many paths settle all large `c` at once.

## Lean

The folder [`lean/`](lean/) uses Lean 4.33.0 without Mathlib. There is no `sorry` and no `native_decide`, and only the three standard axioms are used.

Without any hypothesis:

```lean
theorem no_row_of_lt (c n : Nat) (hn : 2 ≤ n) (h : n + 1 < c) : ¬ HasRow c n
theorem strip_row_iff (c n : Nat) (hc : 680 ≤ c) (hn : 2 ≤ n) (h : n ≤ c + 46) : HasRow c n ↔ c ≤ n + 1
theorem free_rows_ok : ∀ x ∈ freeRows, HasRow x.1 x.2           -- 35,552 pairs (c, n)
theorem no_row_degree : ∀ x ∈ degreePairs, ¬ HasRow x.1 x.2     -- 17,851 pairs (c, n)
theorem no_row_search : ∀ x ∈ searchPairs, ¬ HasRow x.1 x.2     -- the other 1,657 pairs without a row in Appendix A
```

With the base computation as a hypothesis:

```lean
theorem row_iff_of_base (base : BaseHolds) : ∀ c n : Nat, 90 ≤ c → 2 ≤ n → (HasRow c n ↔ c ≤ n + 1)
theorem small_c_of_base (base : BaseHolds) : ∀ c : Nat, c ≤ 89 → (∀ n, N c ≤ n → HasRow c n) ∧ ¬ HasRow c (N c - 1)
```

`HasRow c n` says that `1, …, n` can be put in a row whose neighbour sums are all of the form `k³ + c`. `BaseHolds` says that the 101 million paths of the base computation exist. It is checked by the C++ programs below, **not** in Lean, so the full theorem is not a Lean theorem. `lean/tools/compare.sh` confirms that the table inside `BaseHolds` is the same as the reports in `rep/`.

## Repeat the checks

Python 3 and a C++17 compiler are enough.

```sh
xz -dk rows.txt.xz strip.txt.xz strip_free.txt.xz
g++ -O2 -std=c++17 -o check_base check_base.cpp
g++ -O2 -march=native -std=c++17 -o gen_base gen_base.cpp
python3 check_rows.py members.txt rows.txt children.txt                      # Proposition 7, about 5 minutes
python3 check_rows.py members.txt rows_top.txt children_top.txt members_top.txt
./gen_base members_top.txt ranges_top.txt 0 1 | ./check_base members_top.txt ranges_top.txt complete_top.txt
python3 check_strip.py members.txt strip_free.txt.xz strip.txt.xz            # Proposition 9
python3 cover_strip.py members.txt strip_start.txt cov_*.txt
JOBS=4 bash run_base.sh                                                      # base, about 100 million paths, several CPU hours
python3 check_closure.py members.txt domain.txt children.txt strip_start.txt rep/r*.txt     # Proposition 11
python3 check_free.py members.txt domain.txt free_rows.txt.xz none.txt members_top.txt children_top.txt complete_top.txt
g++ -O2 -std=c++17 -o none2 none2.cpp && ./none2 none.txt 0 1 20000000       # no row for the 19,508 pairs in none.txt
g++ -O2 -std=c++17 -o small small.cpp && ./small 0 303 306 1000000           # the first search, for c = 0 and n = 303, ..., 306
python3 build.py 1000 5000                                                   # example: builds and checks one row
```

The first command prints one "missing row", for `a = 248`. This is the exception named in Section 4 of the proof: that member is left out of the list for `a = 248` and is not used there.

`rep/` holds the reports of the full base run (which sets are complete); `run_base.sh` writes them again. The base paths themselves are not stored, because they would take close to a terabyte; the generator is deterministic.

Second checkers, written separately:

```sh
python3 second-check/check_rows2.py                                          # all gluing rows
python3 second-check/check_closure2.py                                       # closure of the induction
python3 second-check/check_strip2.py 0 2; python3 second-check/check_strip2.py 1 2    # longer strip paths, built explicitly
python3 second-check/none_cpsat.py                                           # pairs without a row (needs: pip install ortools)
gcc -O3 -march=native -o check_base2 second-check/check_base2.c
./gen_base members.txt ranges.txt 5 48 | ./check_base2 members.txt part5.txt && cmp part5.txt rep/r5.txt    # one of the 48 parts of the base
```

Lean (about 1 hour of processor time):

```sh
cd lean && bash build.sh 2
```

Both `check_base` and `check_base2` were run on all 48 parts of the base, with identical reports.

Search programs, not part of the proof: `gen_base.cpp`, `tour.h`, `ham.h` and the folder `search/`.
