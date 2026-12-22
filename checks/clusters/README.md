# Five triangles for a seven-point cluster

From the repository root, run

```sh
make check-clusters
make replay-clusters
```

The first command needs Python 3.9 or later and a C++17 compiler. The second uses only the pinned Lean and mathlib installation. See the [theorem guide](../../THEOREMS.md#clusters) for the exact statements and their scope.

## Reproduce the score

[rank.py](rank.py) begins with two finite loops in [sieve.cpp](sieve.cpp). The first groups primitive right triangles by the squarefree part of their area. It produces 20,704 matches. The two choices of parameters in section 6 of the [paper](../../papers/clusters/paper.pdf) give 41,408 distinct points.

The second loop tries each unordered pair twice, once for each sign of one horizontal coordinate. It speeds up **only the sum test** by checking necessary conditions at 23 auxiliary primes. A square in the rationals reduces to a square at each prime where the input coordinates have invertible denominators. A prime dividing a denominator is skipped. The code checks primality and allows zero residues. Python then checks the sum length exactly and applies the ten tests from the paper to the reduced square of the difference length.

| Step | Count |
|---|---:|
| Signed pairs before exclusions | 1,714,581,056 |
| Nonparallel, unequal lengths, rational sum length | 29,155 |
| Pairs passing the ten tests and the triangle inequalities | 90 |
| Central shapes | 90 |
| Additional outer shapes | 317 |

No cluster data enters this calculation. The score is a sieve designed specifically for the construction. It costs more to prepare than ordering by diameter. The comparison in the paper concerns the number of shapes needed for recovery.

## Check the witnesses

Only after fixing the list does the program test the difference length exactly. Of the 90 pairs, 38 pass. Trying each pair and its reciprocal, checking all distances and determinants, and keeping one witness per ratio of extreme lengths gives the 36 records in [Data.lean](../../Clusters/Data.lean). The smaller list is obtained by filtering individual shapes on their longest side and recomputing the lookup indices.

The program compares the entire generated Lean source with the committed file byte for byte. To regenerate it intentionally, compile `sieve.cpp` and pass the executable path and `--write` to `rank.py`.

[extend.py](extend.py) separately reads only the primitive side triples. It tries every base and every later or equal attachment in every orientation. It tests the missing distance, looks for four mutually compatible extra points and excludes collinear and concyclic subsets. The two runs recover 14 and 36 different ratios of largest to smallest distance. Equal ratios alone could miss more classes.

[figures.py](figures.py) reconstructs the first example and its reciprocal using exact arithmetic. It checks the rounded coordinates in the TeX source, the hull edges, the five shapes, both primitive diameters and the twelve faces in the two diagrams.

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of every local declaration. [Replay.lean](Replay.lean) replays the library in a fresh kernel environment starting from mathlib. Neither check uses the search programs.
