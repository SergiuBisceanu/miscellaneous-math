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

[Examples](Examples.hlean) gives the two connected examples in §1. The proof of `examples.em_fibre` identifies the identity fibre on $K(G,3)$ with the underlying type of any small abelian group $G$. Then `examples.sawin` takes $G=\mathbb Z/2$ for Problem 10.2. Theorem `examples.sphere_two` answers Problem 10.3 on $\mathbb S^2$ using the necessity direction of Theorem A. Section 1 of the paper gives the shorter retract argument.

[Answers](Answers.hlean) proves `answers.problem10_2` and `answers.problem10_3` on $Y=1+\mathbb S^3$. For these two deductions the only sphere result required is the library theorem [`sphere.not_is_trunc_sphere`](https://github.com/leanprover/lean2/blob/8072fdf9a0b31abb9d43ab894d7a858639e20ed7/hott/homotopy/sphere2.hlean#L77). Neither negative answer takes an external theorem as an argument.

## Least degrees

[Degrees](Degrees.hlean) defines `Least f n` as a proof that $f$ is $n$-truncated together with a proof that every truncation bound on $f$ is at least $n$. Write $d(X)$ for the least degree of $i_X$ when it exists.

| Declaration | Result |
| --- | --- |
| `identity.quasi_fibre` | Over the identity with coherence $J$, the fibre is the path type $e=J$ in the space of sections of the double loops. |
| `identity_test` | If $i_X$ is $(k-2)$-truncated, the $(k+2)$-fold loop family has contractible type of sections. |
| `rank_one.classification` | For connected $(k+2)$-types with infinite cyclic top loop group, the converse holds. |
| `rank_one.lower`, `rank_one.higher`, `rank_one.after` | Contractibility gives least degree $k-2$. Its negation gives $k-1$. Adjoining a point gives $k-1$ in either case. |
| `components.integral` | For $X_n=\mathrm{BAut}(K(\mathbb Z,n+3))$ the least degrees are $n$ and $n+1$ for every $n\geq-2$. |
| `jump.divisible` | The double cover construction works for any nonzero abelian group with invertible doubling. |
| `jump.arbitrary_jumps` | For each $r\geq0$ there is a connected type $X$ of exact degree $r+2$ on which $i_X$ is an equivalence and $d(1+X)=r-1$. |

The two indices count different loops. In [Top](Top.hlean) `index k` means $k-2$ and `top k b` means $\Omega^{k+2}(X,b)$. Theorem B takes $k=m-2$. Theorem C uses $k=0$ in the variation lemma and $r=m-2$ in the double cover.

## The identity and 2-adjoint equivalences

[Adjoints](Adjoints.hlean) defines `two_adj f` from [Carranza, Chang, Kapulkin and Sandford, Definition 3.12](https://lmcs.episciences.org/7124/pdf#page=8). It includes the inverse, both homotopies, both triangles and both higher equations. Compare their [Lean 3 definition](https://github.com/gebner/hott3/blob/7ead7a8a2503049eacd45cbff6587802bae2add2/src/hott/types/2_adj/two_adj.lean#L219-L223) and [coherence maps](https://github.com/gebner/hott3/blob/7ead7a8a2503049eacd45cbff6587802bae2add2/src/hott/types/2_adj/two_adj.lean#L22-L35).

* `adjoints.identity_equiv` contracts three pairs in turn, leaving $\prod_x\Omega^3(X,x)$. This uses function extensionality alone. Equivalence induction gives their Theorem 3.13 for any equivalence in `adjoints.sections`.
* [Comparison](Comparison.hlean) proves `identity.comparison`, the equivalence of the canonical identity fibre of $i_X$ with $\mathsf{2adj}(\mathrm{id}_X)$. It also proves `identity.invertible_fibre` for the map to pre-idempotents with arbitrary witness and invertible underlying endomap.
* For $X=\mathrm{BAut}(K(\mathbb Z,2))$, `three_component.pi_three` identifies the third homotopy group as a type with $\mathbb Z$. [ThreeComponent](ThreeComponent.hlean) verifies addition on triple loops and the sign action. The theorem `three_component.counterexample` proves that $\pi_3 X$ is nontrivial and $\mathsf{2adj}(\mathrm{id}_X)$ contractible. This addresses the general inference [before Corollary 3.14](https://lmcs.episciences.org/7124/pdf#page=9). The statement about $\mathbb S^2$ in that corollary is separate.

## Proof

* **§2.** [Split](Split.hlean) proves the splitting theorem. [Fibres](Fibres.hlean) obtains the coherence of a splitting by cancellation. [Sharp](Sharp.hlean) proves preservation of the first witness. [Resplit](Resplit.hlean) derives the retraction by comparing splittings with equal pre-idempotents.
* **§3.** [Relative](Relative.hlean) proves the truncation bound for a section over a base. The proof uses the equivalence on the smaller fibre induced by the two maps. [Truncation](Truncation.hlean) applies this argument to the section $i_X$ and its retraction. To identify the section with the map from splittings, [Limit](Limit.hlean) and [Local](Local.hlean) interchange the two maps in the inverse sequence. For related proofs of the fibre retraction, see [Shulman’s Coq lemma](https://github.com/HoTT/Coq-HoTT/blob/87162471d24cac1e2fbad6c8d0877f8818f86f59/theories/Idempotents.v#L61-L82) and [Agda UniMath PR 2034](https://github.com/UniMath/agda-unimath/pull/2034).
* **§4.** [Constant](Constant.hlean) and [Local](Local.hlean) reduce the calculation to splittings through the unit type. [Pre](Pre.hlean) proves the equivalence with double loops and gives its inverse. [Quasi](Quasi.hlean) computes transport along that inverse. The general formula for a prescribed coherence is `quasi_at_family` in [Sharp](Sharp.hlean).
* **§5.** [Diagonal](Diagonal.hlean) identifies the fibre over the constant family with a pointed mapping type. [Truncation](Truncation.hlean) proves the bounds in the converse direction. [Sharp](Sharp.hlean) handles equivalences separately by lifting arbitrary witnesses.
* **§6.** [IdentityTest](IdentityTest.hlean) contracts the splittings and pre-idempotents with invertible underlying map. Their fibres determine the identity test. [Evaluation](Evaluation.hlean) takes the image of evaluation on iterated loops of the endomorphism space at the identity. At the top degree of an $m$-type these loop spaces are sets. For connected $X$, `gottlieb.fixed_iff` identifies the image with the invariant elements of $\pi_m X$. Theorem `gottlieb.criterion` expresses Theorem B as vanishing of the evaluation subgroup.
* **§7.** [Variation](Variation.hlean) obtains each $k$-loop of the last coherence by varying the first witness. [Detection](Detection.hlean) turns its contraction in the total space into a truncation bound.
* **§8.** [LiftWitness](LiftWitness.hlean) constructs a right inverse to restriction. [LocalSystem](LocalSystem.hlean) proves the inversion calculation for families of sets. [AtWitness](AtWitness.hlean) identifies iterated loops at a path with iterated loops at its endpoint. [Descent](Descent.hlean) proves the same argument for double loops using retractions on families of lifts.
* **§§9–10.** [Line](Line.hlean) extends fixed elements by connectedness and proves the double negation of a reversing loop when the section type is contractible. [Odd](Odd.hlean) constructs the section one degree lower using the odd elements. [RankOne](RankOne.hlean) gives Theorem B. The two conditional statements on least degrees require no decision of contractibility.
* **§11.** [Components](Components.hlean) computes the top group and the action of inversion in [Shulman’s universe component](https://homotopytypetheory.org/2014/06/30/fibrations-with-em-fiber/). [AllDegrees](AllDegrees.hlean) gives the upper bound. [Degrees](Degrees.hlean) proves optimality. The earlier special cases remain in [Connected](Connected.hlean).
* **§12.** [PairCover](PairCover.hlean) constructs the cover and the homotopy induced by exchanging its labels. [Average](Average.hlean) descends the pointed product over any two-element type. [Cover](Cover.hlean) deduces the equivalence on the base. [Thirds](Thirds.hlean) proves the square map is an equivalence on the relevant loop spaces and checks doubling on the group of order three. [Degrees](Degrees.hlean) proves Theorem C, including the optimal bound on adjoining a point.

The classical descriptions by a connecting homomorphism in §10 and by the norm in §12 are comparisons. Lean checks the direct parity and averaging arguments.

## Replay

[Audit](Audit.hlean) prints the types and transitive axiom dependencies of 105 declarations. [The recorded run](checked.txt) lists the dependencies individually. Theorem A and the identity test use only function extensionality and univalence. The rank-one criterion and the general cover argument also use the library truncation rule. The sphere and Eilenberg–Mac Lane calculations use the library rules for higher quotients in [init/hit.hlean](https://github.com/leanprover/lean2/blob/8072fdf9a0b31abb9d43ab894d7a858639e20ed7/hott/init/hit.hlean).

With the pinned Lean 2 executable and the HoTT library built, run from this directory

    LEAN=/absolute/path/to/lean2/bin/lean sh verify.sh

The checker copies only the proof sources into a fresh directory, rebuilds them and rechecks imports at trust level zero. The audit fails on an unexpected dependency.

To build the toolchain too, use Git, CMake, Clang, Python 3, Make, and the development headers and libraries for GMP and MPFR. On macOS with Apple Clang and both libraries supplied by Homebrew, a typical invocation is

    CMAKE_PREFIX_PATH="$(brew --prefix gmp):$(brew --prefix mpfr)" sh build.sh

The script retrieves [Lean 2 revision 8072fdf](https://github.com/leanprover/lean2/tree/8072fdf9a0b31abb9d43ab894d7a858639e20ed7) and runs the verification. To use a local Git checkout containing that revision, set `LEAN2_REPO` to its absolute path. The optional argument to `build.sh` selects a fresh build directory. Set `JOBS` to choose the number of compilation jobs.

Tested on Apple silicon with Apple Clang 21, CMake, Python 3, GMP 6.3.0 and MPFR 4.2.2. The replay used a fresh archive of the upstream commit. The compiler flag for delayed template parsing applies only to the linear programming utility directory. No edits to the Lean sources, kernel or HoTT library are required.
