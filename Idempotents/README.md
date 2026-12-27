# Truncation and coherent idempotents

The proof uses the [HoTT kernel of Lean 2](https://github.com/leanprover/lean2/tree/8072fdf9a0b31abb9d43ab894d7a858639e20ed7/hott). Its identity types retain paths between paths. In Lean 4, equality takes values in a proof-irrelevant sort.

## Statements

The declarations below belong to `splitid`. In [Maps](Maps.hlean), `i` evaluates the sequence of [Shulman, Definition 9.1](https://lmcs.episciences.org/2027/pdf#page=22) at zero, `piQ` forgets the last coherence, and `extra X` means $1+X$. In [Truncation](Truncation.hlean) the index $n$ ranges over every truncation level starting with $-2$. The notation `n.+2` means the second successor.

| Declaration | Result |
| --- | --- |
| `pre_classification` | $\pi i_X$ is $n$-truncated precisely when $X$ is an $(n+2)$-type. |
| `quasi_upper` | If $X$ is an $(n+3)$-type, $i_X$ is $n$-truncated. |
| `separated.classification` | The converse holds for a map $X\to\mathbf 2$ with a specified section. |
| `quasi_classification` | $i_{1+X}$ is $n$-truncated precisely when $X$ is an $(n+3)$-type. |
| `forget_all` | For each $q$, the map from the fibre at $q$ to the fibre at $\pi q$ is nullhomotopic. |

[Answers](Answers.hlean) proves `answers.problem10_2` and `answers.problem10_3` on $Y=1+\mathbb S^3$. For these two deductions the only sphere result required is the library theorem [`sphere.not_is_trunc_sphere`](https://github.com/leanprover/lean2/blob/8072fdf9a0b31abb9d43ab894d7a858639e20ed7/hott/homotopy/sphere2.hlean#L77). Neither negative answer takes an external theorem as an argument.

## Connected counterexamples

[AllDegrees](AllDegrees.hlean) proves Theorem B. For each $n\geq-2$ take $X_n=\mathrm{BAut}(K(\mathbb Z,n+3))$. The type $X_n$ is connected and has truncation degree exactly $n+4$. The map $i_{X_n}$ is $n$-truncated. The least truncation degree of $i_{1+X_n}$ is $n+1$.

The proof uses $k=n+2$ to count iterations of the loop functor. In [Top](Top.hlean), `index k` is $k-2$ and `top k b` is $\Omega^{k+2}(X,b)$. At $k=0$ the zeroth loop map is the map itself.

| Declaration | Result |
| --- | --- |
| `theorem_B` | On a connected $(k+2)$-type, a loop acting by inversion on a top group without $2$-torsion suffices for $i_X$ to be $(k-2)$-truncated. |
| `components.before` | This bound holds on the specified universe component for every $k$. |
| `components.after` and `components.after_upper` | On adjoining a point, the bound fails and its successor holds. |
| `all_degrees` | For each truncation index $n$, a single witness in $\mathcal U_1$ satisfies all these conclusions. |

The earlier proofs of the equivalence and embedding cases remain in [Connected](Connected.hlean). The uniform proof uses the same loop space construction for every $k$.

## Proof

* **§2.** [Split](Split.hlean) proves the splitting theorem. [Fibres](Fibres.hlean) obtains the coherence of a splitting by cancellation. [Sharp](Sharp.hlean) proves preservation of the first witness. [Resplit](Resplit.hlean) derives the retraction by comparing splittings with equal pre-idempotents.
* **§3.** [Relative](Relative.hlean) proves the truncation bound for a section over a base. The proof uses the equivalence on the smaller fibre induced by the two maps. [Truncation](Truncation.hlean) applies this argument to the section $i_X$ and its retraction. To identify the section with the map from splittings, [Limit](Limit.hlean) and [Local](Local.hlean) interchange the two maps in the inverse sequence.
* **§4.** [Constant](Constant.hlean) and [Local](Local.hlean) reduce the calculation to splittings through the unit type. [Pre](Pre.hlean) proves the equivalence with double loops and gives its inverse. [Quasi](Quasi.hlean) computes transport along that inverse. The general formula for a prescribed coherence is `quasi_at_family` in [Sharp](Sharp.hlean).
* **§5.** [Diagonal](Diagonal.hlean) identifies the fibre over the constant family with a pointed mapping type. [Truncation](Truncation.hlean) proves the bounds in the converse direction. [Sharp](Sharp.hlean) handles equivalences separately by lifting arbitrary witnesses.
* **§§6–7.** [LiftWitness](LiftWitness.hlean) constructs a right inverse to restriction. [LocalSystem](LocalSystem.hlean) uses it to prove that the image of the other endpoint is both fixed and inverted. [AtWitness](AtWitness.hlean) identifies iterated loops at a path with iterated loops at its endpoint, naturally in maps.
* **§8.** [Variation](Variation.hlean) proves that each $k$-loop of the last coherence is obtained by varying the first witness. Its image in the total space contracts. [Detection](Detection.hlean) deduces the truncation bound on the section. [AllDegrees](AllDegrees.hlean) combines the two arguments.
* **§9.** [Components](Components.hlean) takes $A=\Omega\lVert\mathbb S^{k+2}\rVert_{k+2}$. The declarations `connectivity_Y`, `truncation_Y`, `degree` and `degree_add` give its Eilenberg–Mac Lane data. In [Shulman’s universe component](https://homotopytypetheory.org/2014/06/30/fibrations-with-em-fiber/) of $A$, evaluation at the unit identifies the top group with $\mathbb Z$. The declaration `reflection` computes the action of inversion.

## Replay

[Audit](Audit.hlean) prints the types and transitive axiom dependencies of 62 declarations. [The recorded run](checked.txt) lists the dependencies individually. Theorem A uses only function extensionality and univalence. Theorem B also uses the library rule for truncations. The abstract bound `relative.truncation` uses neither. The concrete counterexamples also use the rules for higher quotients in [init/hit.hlean](https://github.com/leanprover/lean2/blob/8072fdf9a0b31abb9d43ab894d7a858639e20ed7/hott/init/hit.hlean).

With the pinned Lean 2 executable and the HoTT library built, run from this directory

    LEAN=/absolute/path/to/lean2/bin/lean sh verify.sh

The checker copies only the proof sources into a fresh directory, rebuilds them and rechecks imports at trust level zero. The audit fails on an unexpected dependency.

To build the toolchain too, use Git, CMake, Clang, Python 3, Make, and the development headers and libraries for GMP and MPFR. On macOS with Apple Clang and both libraries supplied by Homebrew, a typical invocation is

    CMAKE_PREFIX_PATH="$(brew --prefix gmp):$(brew --prefix mpfr)" sh build.sh

The script retrieves [Lean 2 revision 8072fdf](https://github.com/leanprover/lean2/tree/8072fdf9a0b31abb9d43ab894d7a858639e20ed7) and runs the verification. To use a local Git checkout containing that revision, set `LEAN2_REPO` to its absolute path. The optional argument to `build.sh` selects a fresh build directory. Set `JOBS` to choose the number of compilation jobs.

Tested on Apple silicon with Apple Clang 21, CMake, Python 3, GMP 6.3.0 and MPFR 4.2.2. The replay used a fresh archive of the upstream commit. The compiler flag for delayed template parsing applies only to the linear programming utility directory. No edits to the Lean sources, kernel or HoTT library are required.
