# Cubical fixed-point theorem

The three Lean sources in this directory are adapted from
[harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838/FixedPointTheorems).
Copyright (c) 2026 harfe. The MIT license is reproduced in [LICENSE](LICENSE).

The local port uses namespace `Schedules.Harfe` and the matching import paths.
For Lean and mathlib v4.24.0 it qualifies `Nat.not_lt_zero`, uses
`Finite.injective_iff_surjective`, adapts one simplification of finset
membership, and specializes a convergence lemma at the available type.
The library only needs the fixed-point theorem on the unit cube.
