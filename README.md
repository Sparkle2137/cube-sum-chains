# Rows and circles of 1, …, n with cube neighbour sums

**Author:** Ahmet Ertürk, with Claude (Anthropic). **Contact:** ahmet.erturk@ug.bilkent.edu.tr

> Computer-assisted proof, not peer reviewed. Both theorems are checked in Lean 4. The proof, the programs and the Lean code were produced largely with Claude (Anthropic); I chose the problem and directed the work. I found no earlier proof, but the search was not exhaustive.

**Theorem 1 (circles).** For `n ≥ 3`, the numbers `1, 2, …, n` can be arranged in a circle so that every two neighbours sum to a perfect cube **if and only if `n ≥ 473`**.

**Theorem 2 (rows).** For `n ≥ 2`, they can be arranged in a row so that every two neighbours sum to a perfect cube **if and only if `n = 305`, `n = 333` or `n ≥ 385`**.

Berlekamp and Guy (2020) expected such rows and circles to exist for all sufficiently large `n` and gave no proof. Nouvier (2026) conjectured Theorem 1. The full proof is in [`proof.pdf`](proof.pdf).

**Extension.** The folder [`k3-plus-c/`](k3-plus-c/) treats neighbour sums `k³ + c` for every `c ≥ 0`. For `c ≥ 90` a row exists if and only if `n ≥ c − 1`. That proof is computer-assisted; everything in it except one large finite computation is checked in Lean 4.

## Idea

If `x + y = k³`, then `(8x + r) + (8y − r) = (2k)³`. So a row of small numbers gives rows on the residue classes modulo 8 of larger numbers. These pieces are joined end to end, and induction gives rows for every `n ≥ 1000`. For circles the same is done once with the factor 64.

There is no circle for `n ≤ 472` because some number then has at most one possible neighbour. For `296 ≤ n ≤ 472` this number is 256: its possible neighbours are 87 and 473.

For the difficult sizes without a row (295 to 343) there is a cut: a set `S` of numbers whose removal leaves at least `|S| + 2` classes with no possible neighbours in different classes. A row would leave at most `|S| + 1` pieces.

## What is proved, and how

| part | how it is known | in Lean |
|---|---|---|
| lifting, splitting, joining, induction | by hand, in `proof.pdf` | yes |
| 360 joining rows, 64 cyclic rows | finite check, valid for all sizes at once; printed in the PDF | yes |
| base cases: 315,180 paths (`1000 ≤ n ≤ 8003`), 63,031 circles (`1000 ≤ n ≤ 64030`) | explicit data, checked by computer | yes |
| circles for `473 ≤ n ≤ 999` | explicit data of F. Nouvier, checked by computer | yes |
| no circle for `n ≤ 472` | by hand, with six numbers | yes |
| rows for `n = 305, 333` and `385 ≤ n ≤ 472` | explicit data, checked by computer | yes |
| no row for the other `n ≤ 384` | counting and cuts, checked by computer; exhaustive search as a second check | yes |

## Lean

```lean
theorem CubeRow.cube_circle_iff (n : Nat) (hn : 1 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length] = k ^ 3) ↔ 473 ≤ n

theorem CubeRow.cube_row_iff (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i + 1 < l.length),
        ∃ k, l[i] + l[i + 1] = k ^ 3) ↔ n = 305 ∨ n = 333 ∨ 385 ≤ n
```

`List.range' 1 n` is `[1, 2, …, n]`, so `l` contains each of `1, …, n` exactly once, and `(i + 1) % l.length` makes the list a circle. (The proof that this index is in range is left out here.) There is no `sorry` and no `native_decide`; the Lean kernel evaluates all finite checks. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`). Mathlib is not used. See [`lean/`](lean/).

## Relation to earlier work

- **Squares.** R. Gerbicz proved the analogue for square neighbour sums in 2018 (rows for `n ≥ 25`, circles for `n ≥ 32`). The proof here has the same outline: multiply, shift, join, use induction.
- **Triangular and pentagonal numbers.** V. Jandhyala adapted this scheme and settled the questions of Berlekamp and Guy for these sums ([preprint, November 2026](https://doi.org/10.5281/zenodo.24397796)). In a closing remark he considers cubes with the factor 27, says that a complete proof needs a list of possible ends that reproduces itself, together with a base of rows, and leaves this open. The family of 45 end pairs used here is a list of this type, for the factor 8.
- **Cubes, single values.** A. Sahay found a row for `n = 386`; G. Resta found a row for `n = 305` and a circle for `n = 473` ([Puzzle 311](https://primepuzzles.net/puzzles/puzz_311.htm)). F. Nouvier published circles for every `n` from 473 to 10000, reported that none exists for `n < 473`, and conjectured them for every `n ≥ 473` ([power-sum-graphs](https://github.com/math-cafe/power-sum-graphs)). His circles for `473 ≤ n ≤ 999` are used here.
- **Cubes, all large n.** Nouvier's research note `doc/en/cube-necklaces.md` in [powercycle](https://github.com/math-cafe/powercycle) (version of 23 October 2026) studies how to carry Gerbicz's proof over to cubes, with the factors 125 and 1331. It says that nothing in it is a result yet.

What is different here: the factor 8 for rows, with chains of half-integers for the residue 4; two-sided chains, which replace the sign condition between two paths; and the factor 64, which closes the circles in one step. Section 10 of the PDF gives details.

## Repeat the checks

Python 3 and a C/C++ compiler are enough.

```sh
python3 check_tables.py                                   # the 360 joining rows
g++ -O2 -o check_base check_base.cpp
./check_base data/family.txt data/base 1000 8003          # the 315,180 base paths
python3 circles/check_circle_rows.py                      # the 64 cyclic rows
gcc -O2 -o check_circles circles/check_circles.c
./check_circles lean/cert                                 # the 63,031 circles
python3 small-n/check_small.py                            # rows and circles for n < 1000, no circle for n < 473
python3 small-n/check_cuts.py                             # no row for 295..343 except 305 and 333
g++ -O2 -o search_rows small-n/search_rows.cpp
./search_rows 2 472                                       # which n <= 472 have a row
python3 build.py 100000                                   # build and check one row
```

Second checkers for the first two, written separately:

```sh
python3 second-check/check_tables2.py data
gcc -O2 -o check_base2 second-check/check_base2.c
./check_base2 data
```

Lean (about 2 hours of processor time, up to about 3 GB of memory per job):

```sh
cd lean && bash build.sh 2
```

## Files

| file | content |
|---|---|
| `proof.pdf`, `paper/` | the proof and its Typst source |
| `lean/` | the Lean 4 proof; `lean/cert/` also holds the explicit circles for `1000 ≤ n ≤ 64030` |
| `data/` | the 45 pairs (kind, ends), the 360 joining rows, the base paths |
| `circles/` | the 64 cyclic rows and the checkers for circles |
| `small-n/` | explicit rows and circles for `n < 1000`, with checkers and the exhaustive search |
| `check_tables.py`, `check_base.cpp`, `build.py` | checkers for the row version |
| `second-check/` | second pair of checkers |
| `k3-plus-c/` | the extension to neighbour sums `k³ + c`: proof, data, checkers and Lean files |
| `search/` | programs that found the family, the rows and the paths; not part of the proof |

## References

- E. Berlekamp and R. Guy, *Fibonacci Plays Billiards*, 2020. [arXiv:2002.03705](https://arxiv.org/abs/2002.03705)
- R. Gerbicz, mersenneforum thread 22915, post 22, January 2018. I could not open the thread and rely on the descriptions by Nouvier and Jandhyala.
- V. Jandhyala, *Triangular and pentagonal chains: 1, …, n in a row with every neighbouring sum triangular*, preprint, 20 November 2026. [doi:10.5281/zenodo.24397796](https://doi.org/10.5281/zenodo.24397796)
- F. Nouvier, *power-sum-graphs* 1.1.0 and *powercycle*, GitHub, October 2026.

## License

Apache License 2.0, see `LICENSE`. The circles in `small-n/circles.txt` and `lean/CubeRow/SmallData.lean` are F. Nouvier's data, released by him under CC0.
