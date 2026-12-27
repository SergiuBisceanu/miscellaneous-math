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

[Connected](Connected.hlean) concludes with `point_needed`, the negation of the proposed equivalence for all levels and all types in the universe $\mathcal U_1$. The two witnesses lie in that universe because they are components of the universe of small types.

| Type | Before adjoining a point | After adjoining a point |
| --- | --- | --- |
| [`circle_component.X`](CircleComponent.hlean) | `equivalence` and `not_one_type` | `extra_not_equiv` |
| [`three_component.X`](ThreeComponent.hlean) | `embedding` and `not_two_type` | `extra_not_embedding` |

Both types are connected. In the first, the double loop group is $\mathbb Z$. In the second, the triple loop group is $\mathbb Z$. In each case a loop acts on the group by inversion. The proofs use Shulman’s [universe components of Eilenberg–Mac Lane types](https://homotopytypetheory.org/2014/06/30/fibrations-with-em-fiber/). They establish failure at $n=-2$ and $n=-1$, respectively.

## Proof

* **§2.** [Split](Split.hlean) proves the splitting theorem. [Fibres](Fibres.hlean) obtains the coherence of a splitting by cancellation. [Sharp](Sharp.hlean) proves preservation of the first witness. [Resplit](Resplit.hlean) derives the retraction by comparing splittings with equal pre-idempotents.
* **§3.** [Relative](Relative.hlean) proves the truncation bound for a section over a base. The proof uses the equivalence on the smaller fibre induced by the two maps. [Truncation](Truncation.hlean) applies this argument to the section $i_X$ and its retraction. To identify the section with the map from splittings, [Limit](Limit.hlean) and [Local](Local.hlean) interchange the two maps in the inverse sequence.
* **§4.** [Constant](Constant.hlean) and [Local](Local.hlean) reduce the calculation to splittings through the unit type. [Pre](Pre.hlean) proves the equivalence with double loops and gives its inverse. [Quasi](Quasi.hlean) computes transport along that inverse. The general formula for a prescribed coherence is `quasi_at_family` in [Sharp](Sharp.hlean).
* **§5.** [Diagonal](Diagonal.hlean) identifies the fibre over the constant family with a pointed mapping type. [Truncation](Truncation.hlean) proves the bounds in the converse direction. [Sharp](Sharp.hlean) handles equivalences separately by lifting arbitrary witnesses.
* **§§6–7.** [LiftWitness](LiftWitness.hlean) proves that restriction on sections of the pulled-back family has a right inverse. [Monodromy](Monodromy.hlean) uses it to show that the induced map on the top loops of a section is trivial.
* **§8.** [Vertical](Vertical.hlean) computes transport of the last coherence. [SecondVertical](SecondVertical.hlean) computes the induced map on loops. [Reflection](Reflection.hlean) deduces an embedding from the vanishing of the vertical loops in the total space. The two conclusions of Theorem B are `equivalent_connected` and `embedding_connected` in [Monodromy](Monodromy.hlean).
* **§9.** [CircleComponent](CircleComponent.hlean) and [ThreeComponent](ThreeComponent.hlean) compute the top loop groups, the group laws and the action of reflection. [Connected](Connected.hlean) applies Theorems A and B.

## Replay

[Audit](Audit.hlean) prints the types and transitive axiom dependencies of 43 declarations. [The recorded run](checked.txt) lists the dependencies individually. Theorem A uses only function extensionality and univalence. Theorem B also uses the library rule for truncations. The abstract bound `relative.truncation` uses neither. The concrete counterexamples also use the rules for higher quotients in [init/hit.hlean](https://github.com/leanprover/lean2/blob/8072fdf9a0b31abb9d43ab894d7a858639e20ed7/hott/init/hit.hlean).

With the pinned Lean 2 executable and the HoTT library built, run from this directory

    LEAN=/absolute/path/to/lean2/bin/lean sh verify.sh

The checker copies only the proof sources into a fresh directory, rebuilds them and rechecks imports at trust level zero. The audit fails on an unexpected dependency.

To build the toolchain too, use Git, CMake, Clang, Python 3, Make, and the development headers and libraries for GMP and MPFR. On macOS with Apple Clang and both libraries supplied by Homebrew, a typical invocation is

    CMAKE_PREFIX_PATH="$(brew --prefix gmp):$(brew --prefix mpfr)" sh build.sh

The script retrieves [Lean 2 revision 8072fdf](https://github.com/leanprover/lean2/tree/8072fdf9a0b31abb9d43ab894d7a858639e20ed7) and runs the verification. To use a local Git checkout containing that revision, set `LEAN2_REPO` to its absolute path. The optional argument to `build.sh` selects a fresh build directory. Set `JOBS` to choose the number of compilation jobs.

Tested on Apple silicon with Apple Clang 21, CMake, Python 3, GMP 6.3.0 and MPFR 4.2.2. The replay used a fresh archive of the upstream commit. The compiler flag for delayed template parsing applies only to the linear programming utility directory. No edits to the Lean sources, kernel or HoTT library are required.
