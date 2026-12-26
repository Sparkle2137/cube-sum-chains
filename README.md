# Orderings of 1, …, n with cube neighbour sums, for every n ≥ 1000

**Author:** Ahmet Ertürk

> Computer-assisted proof, checked in Lean 4, not peer reviewed. The proof, the programs and the Lean code were produced largely with Claude (Anthropic); I chose the problem and directed the work. I found no earlier proof, but the search was not exhaustive.

**Theorem.** For every integer `n ≥ 1000` the numbers `1, 2, …, n` can be arranged in a row so that every two neighbours sum to a perfect cube. The row can be chosen to start with `10` and end with `80`.

Berlekamp and Guy (2020) expected such rows to exist for all sufficiently large `n` and gave no proof. The full proof is in [`proof.pdf`](proof.pdf).

## Lean

The whole theorem, including the base case, is proved in Lean 4 in [`lean/`](lean/):

```lean
theorem CubeRow.cube_row (n : Nat) (hn : 1000 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      (∀ (i : Nat) (h : i + 1 < l.length), ∃ k, l[i] + l[i + 1] = k ^ 3) ∧
      l.head? = some 10 ∧ l.getLast? = some 80
```

`List.range' 1 n` is `[1, 2, …, n]`, so `l` contains each of `1, …, n` exactly once. There is no `sorry` and no `native_decide`; the Lean kernel evaluates all finite checks. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`). Mathlib is not used.

## Idea

If `x + y = k³`, then `(8x + r) + (8y − r) = (2k)³`. So a row of small numbers gives rows on the residue classes modulo 8 of larger numbers. These pieces are joined end to end, and induction does the rest.

## What is proved, and how

| part | how it is known (all three parts are also proved in Lean) |
|---|---|
| lifting, splitting modulo 8, joining rule, induction | by hand, in `proof.pdf` |
| 360 joining tables | computer check, valid for all sizes at once; also printed in the PDF |
| base case: 315,180 explicit paths for `n = 1000, …, 8003` | computer check, exact integer arithmetic |

Not proved here:

- closed circles for every large `n`
- anything for `n < 1000`

## Relation to earlier work

- **Squares.** R. Gerbicz proved the analogue for square neighbour sums in 2018 (rows for `n ≥ 25`, circles for `n ≥ 32`). The proof here has the same outline: multiply, shift, join, use induction.
- **Cubes, single values.** G. Resta found a row for `n = 305` and a circle for `n = 473` ([Puzzle 311](https://primepuzzles.net/puzzles/puzz_311.htm)). F. Nouvier reports circles for every `n` from 473 to 10000 and conjectures them for every `n ≥ 473` ([power-sum-graphs](https://github.com/math-cafe/power-sum-graphs)). If his data are right, then rows exist for every `n ≥ 473`. I did not check those data, and the proof does not use them.
- **Cubes, all large n.** Nouvier's research note `doc/en/cube-necklaces.md` in [powercycle](https://github.com/math-cafe/powercycle) (version of 23 October 2026) studies how to carry Gerbicz's proof over to cubes, with the factors 125 and 1331. It says that nothing in it is a result yet.

What is different here: the factor is 8, with chains of half-integers for the residue 4; two-sided chains replace the sign condition between two paths; and a family of 45 kinds and end pairs reproduces itself in the induction. Section 7 of the PDF gives details.

## Repeat the checks

Python 3 and a C/C++ compiler are enough.

```sh
python3 check_tables.py                                   # the 360 tables
g++ -O2 -o check_base check_base.cpp
./check_base data/family.txt data/base 1000 8003          # the 315,180 base paths
python3 build.py 100000                                   # build and check one ordering
```

Second checkers, written separately:

```sh
python3 second-check/check_tables2.py data
gcc -O2 -o check_base2 second-check/check_base2.c
./check_base2 data
```

Lean (about 100 minutes of processor time, 2–3 GB of memory per job):

```sh
cd lean && bash build.sh 4
```

## Files

| file | content |
|---|---|
| `proof.pdf`, `paper/` | the proof and its Typst source |
| `data/family.txt` | the 45 pairs (kind, ends) |
| `data/tables.txt` | the 360 joining tables in machine form |
| `data/base/` | the base paths, one file per pair |
| `check_tables.py`, `check_base.cpp`, `build.py` | checkers and end-to-end test |
| `second-check/` | second pair of checkers |
| `lean/` | the Lean 4 proof |
| `search/` | programs that found the family, tables and paths; not part of the proof |

## References

- E. Berlekamp and R. Guy, *Fibonacci Plays Billiards*, 2020. [arXiv:2002.03705](https://arxiv.org/abs/2002.03705)
- R. Gerbicz, mersenneforum thread 22915, post 22, January 2018. I could not open the thread and rely on Nouvier's description of the proof.
- F. Nouvier, *power-sum-graphs* 1.1.0 and *powercycle*, GitHub, October 2026.

## License

Apache License 2.0, see `LICENSE`.
