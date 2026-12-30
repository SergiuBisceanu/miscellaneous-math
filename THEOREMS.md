# Theorem guide

## Reproduce the checks

The [idempotents paper](#idempotents) uses Lean 2 in HoTT mode and has a separate replay. For the Lean 4 papers use Lean and mathlib v4.24.0, pinned in this directory. From here run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads mathlib's compiled cache. The Lean 4 libraries use no Python, external solvers, added axioms, admissions or native decision procedures. The larger integer calculations use `decide +kernel`. [Audit.lean](Audit.lean) prints the main types, key structures of hypotheses and the axiom dependencies. It fails if a listed theorem depends on any axiom outside `propext`, `Classical.choice` or `Quot.sound`. A clean axiom report does not discharge a theorem's hypotheses.

Use `make audit` to repeat the build, audit and [degree 420 example](checks/WholeIdealCheck.lean). To typeset all papers run `make -B papers` with [Tectonic](https://tectonic-typesetting.github.io/). The torus PDF also needs pypdf 6.21.4 to attach its data tables. Set `PDF_PYTHON` to an interpreter with that package. The PDFs and vector figures are included.

Run `make check` with Python 3.9 or later, SymPy 1.14 and a C++17 compiler. The stable-ball, schedule, matrix and torus checks use only the standard library. To redraw the [figures](papers/two-icosahedra/figures) run `make figures` with NumPy and ReportLab installed as well. Set `PYTHON` to select an interpreter and leave Python optimisation off so the assertions run.

For the two triangular papers, `lake build FourteenCovers TriangularFiniteness` builds just their modules and dependencies. The audit checks 878 named theorems for the first paper and 499 for the second. For the main statements see [the square test](FourteenCovers/SquareTest.lean), [Theorem A](TriangularFiniteness/TheoremA.lean) and [Theorem B](TriangularFiniteness/TheoremB.lean). The guide distinguishes the permutation and algebraic results from their interpretation as complex covers.

Run `python3 -B checks/triangular.py` with Python 3.10 or later to repeat the 20 calculations and drawing scripts in a temporary directory. They compare the recorded output, regenerate six figures byte for byte and independently check the seventh-power diagram. The optional `make check-mixed` uses C++17 for 230,713,344 triple products over three additional finite rings. These finite tests are separate from the Lean proofs.

<a id="moving-legs"></a>
<a id="logarithm"></a>
## Fourier interpolation and the Whittaker model of geometric Satake in mixed characteristic

[Paper](papers/logarithm/paper.pdf) · [TeX](papers/logarithm/paper.tex) · [Interpolation](Interpolation.lean) · [Frobenius boundary](FrobeniusBoundary.lean) · [First audit](checks/interpolation/Audit.lean) · [Second audit](checks/frobenius-boundary/Audit.lean)

**Research draft.** For a split pinned reductive group over $\mathbb Z_p$, Theorem 11 proposes a rational Whittaker–Satake equivalence over $(\mathrm{Spd}\,\mathbb Z_p)^I$ for every finite $I$, including partial diagonals and vertical legs. The source consists of bounded flat perverse ULA Satake systems after rationalization and passage to summands. The target uses the full $L_DN$ character, bounded semi-infinite orbit support, lisse degree-zero orbit coefficients and the boundary vanishing test (16) after every base change. Sections 15 and 19 give the definitions.

Section 20 derives the representation description from the geometric source. It compares fusion on the integral base with fusion on the curve, using the same parity correction on both sides. Section 21 reconstructs the separate multiplicities at collisions and deduces the relative adjoint criterion from (16). The equivalence concerns ordinary categories with the stated support and coefficient conventions. No identification with a different completion of the Whittaker category is asserted. Section 22 exhibits a degree-two class on the diagonal for a torus, obstructing the naive derived comparison with the ambient twisted category.

The paper joins two constructions from [Lecture VII, p. 59](https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf#page=59). Example 8.5(iii) asks for a direct interpolation. Remark 8.6 states compatibility of the Whittaker constructions. Proposition 7 compares the torsors over the whole cyclotomic base on the $v$-site. Corollary 10 treats the translated multiplicity formula of [Iyengar–Lin–Zou, Conjecture 1.3](https://arxiv.org/pdf/2408.07953#page=5) in the split Witt setting of the paper. Its bounded convolution proof uses the ordinary row and transposes the multiplicity space by Verdier duality.

The geometric arguments await independent review. **There is no end-to-end Lean certification of Corollary 10 or Theorem 11.** Run `make replay-logarithm` to build both libraries with Lean 4.24 and audit the public declarations. Each certificate has the hypotheses in its statement.

### The divided logarithm and Fourier inversion

**Start with [Exact.lean](Interpolation/Exact.lean).** Under the stated ring and field hypotheses, `Exact.generic` and `Exact.special` each prove the group law, kernel description and surjectivity on geometric points. Neither assumes identities for the logarithm or exponential. For inversion, [Fourier.lean](Interpolation/Fourier.lean) makes the geometric inputs explicit.

Run `make replay-interpolation` to build the 17 modules, print the main hypotheses and audit the axiom dependencies. In the code, `t` or `l` denotes $\lambda$.

| Passage | Checked in Lean |
|---|---|
| §§1–2, equation (1) | [Coefficients](Interpolation/Coefficients.lean) constructs the integral coefficients, proves the exact divisibility law in mixed characteristic and reduces the entire power series to $X^p-X$. [Estimates](Interpolation/Estimates.lean) proves absolute convergence in a complete normed commutative ring for a map taking the integral ring into the unit ball. |
| §2, equation (2) | [Kummer](Interpolation/Kummer.lean) proves the factorization, derivative, group law after base change and cyclic torsor description on domain-valued points. [Exponential](Interpolation/Exponential.lean) proves convergence and reduction of the divided exponential. [Chart](Interpolation/Chart.lean) identifies both equations as identities of convergent sums. |
| §§2–3, analytic identities | [Binomial](Interpolation/Binomial.lean), [Product](Interpolation/Product.lean) and [Logarithm](Interpolation/Logarithm.lean) prove the logarithm identity used in §2 by passing to the limit in the binomial expansion. [SmallBall](Interpolation/SmallBall.lean) proves injectivity by strict contraction of the nonlinear terms. [Inverse](Interpolation/Inverse.lean) proves $\log(\exp a)=a$ on the small ball. |
| §§2–3, lifts and kernel | [Fibres](Interpolation/Fibres.lean) identifies the two series and reduces lifting to the analytic identities. [Kernel](Interpolation/Kernel.lean) proves a uniform contraction estimate for $p$th powers. [Exact](Interpolation/Exact.lean) supplies the analytic identities, proves exactness on geometric points and excludes the higher roots on the open meeting the special fibre. |
| §§4, 7, character lines | [Tower](Interpolation/Tower.lean) constructs the modules of equivariant functions for compatible equations in a commutative group. Restriction is an isomorphism whenever an earlier lift exists, and the maps satisfy the cocycle identity. [Change](Interpolation/Change.lean) proves functoriality under homomorphisms of the equations, including the character formula for integer powers. |
| §§5–6, inversion | [Fourier](Interpolation/Fourier.lean) works in ordinary categories. From a contraction and the projection formula it deduces fullness. Given the translation comparisons, the two sections force vanishing. Given the kernel calculus and an additive character, it computes the square as a natural isomorphism and deduces equivalence when the Thom object is invertible. See `Calculus.inversionOfTranslation` and `Calculus.cyclotomicEquivalence` in `Interpolation.Fourier`. |
| §8, equation (6) | [Whittaker](Interpolation/Whittaker.lean) proves the formula for the first superdiagonal of a product, the splitting of the phase on a convolution fibre and the equality locus over any commutative ring. For the two parameters in the example this locus is exactly $p=0$. |

**Scope.** The Lean certificate covers part of the paper. The passage from points to arc-sheaves, construction of the motivic line and verification of the categorical hypotheses in Berkovich motives are on paper. So are cyclotomic descent, the Breuil–Kisin coordinate, Corollary 5 and the integration and excision in (6). The coordinate calculation identifies both changes of basis in Corollary 8.4 of Scholze's notes.

### Principal parts and Whittaker sheaves

| Argument | Lean certificate |
| --- | --- |
| Theorem 6, (8) | [Boundary](FrobeniusBoundary/Boundary.lean) proves short exactness, the torsor law, functoriality, pullback under enlargement and the addition law on fibres. |
| Vertical comparison | [Vertical](FrobeniusBoundary/Vertical.lean) proves the truncation kernel and level transition for Witt vectors over perfect rings, the first coordinate and the lift calculation. [WittBoundary](FrobeniusBoundary/WittBoundary.lean) proves that the displayed map of extensions induces an isomorphism from the pushout. |
| Generic comparison | [Propagation](FrobeniusBoundary/Propagation.lean) proves the two recursions give the negative orbit sum, including translated finite families. [Comparison](FrobeniusBoundary/Comparison.lean) proves descent of the difference, equivariance, the pole formula and bijectivity on fibres from the stated hypotheses. In `orbit_fibre_bijective` the pole test must record all relevant poles on a fundamental domain. |
| §13, comparison with §8 | [SimplePole](FrobeniusBoundary/SimplePole.lean) imports the original [Whittaker phase](Interpolation/Whittaker.lean). `simple_pole_comparison` identifies the fractional phase after diagonal scaling with the phase on the divisor. The module checks independence of lifts, multiplication, the convolution identity before integration and the equality locus modulo $\xi_\varepsilon$. |
| Corollary 8 | [Orbit](FrobeniusBoundary/Orbit.lean) proves the abstract stabilizer criterion for a group character on a coset orbit and its compatibility with products and translation. |
| §§15–18 | [Digits](FrobeniusBoundary/Digits.lean) checks a supplementary construction of right-coset representatives from triangular coordinates and a chosen digit splitting. [Localization](FrobeniusBoundary/Localization.lean) proves the exact-sequence argument for a finite filtration with one surviving stratum. [Vacuum](FrobeniusBoundary/Vacuum.lean) proves composition of graded rank matrices and the saturation argument that isolates each irreducible. |
| §21, lattice calculation | [Lattice](FrobeniusBoundary/Lattice.lean) constructs the quotient isomorphism from $\alpha\beta=\varpi^k\mathrm{id}$ and the identification of $\varpi^k M_{n+k}$ with $M_n$ for a free lattice over a domain. |

**Scope.** The two rings of constants, analytic prolongation, $v$-descent, the mixed-base comparison and orbit geometry remain on paper. The filtration and matrix certificates take exactness, rank identities and extremal bounds as inputs. The lattice certificate establishes the module calculation once the two maps have been constructed. The line calculation (11), the geometric evaluation (12), the Satake action, the categorical decomposition (15), integral-base fusion, the construction and descent of lisse systems and the diagonal calculation in §22 are outside these certificates.

<a id="idempotents"></a>
## Truncation and coherent idempotents

[Paper](papers/idempotents/paper.pdf) · [TeX](papers/idempotents/paper.tex) · [Proof guide](Idempotents/README.md) · [Audit](Idempotents/Audit.hlean) · [Replay](Idempotents/checked.txt)

[Shulman’s Problems 10.2 and 10.3](https://lmcs.episciences.org/2027/pdf#page=23) ask whether the two forgetful maps are embeddings. [The connected examples](Idempotents/Examples.hlean) give negative answers on $K(\mathbb Z/2,3)$ and $\mathbb S^2$, respectively. [Both fail](Idempotents/Answers.hlean) on $1+\mathbb S^3$. For all $n\geq -2$, [the classification](Idempotents/Truncation.hlean) gives sharp truncation bounds. A retraction onto the two-point type suffices for the converse on $X$ itself. [The fibre calculation](Idempotents/Sharp.hlean) allows an arbitrary choice of the last coherence over the canonical constant pre-idempotent.

[The identity fibre](Idempotents/IdentityTest.hlean) gives a necessary condition in every degree. [Theorem B](Idempotents/RankOne.hlean) proves its sufficiency for connected types with infinite cyclic top homotopy group. The criterion is [vanishing of the top evaluation subgroup](Idempotents/Evaluation.hlean). [The parity argument](Idempotents/Odd.hlean) proves optimality. For $X_n=\mathrm{BAut}(K(\mathbb Z,n+3))$ the least degrees are $n$ on $X_n$ and $n+1$ on $1+X_n$.

[Carranza et al., Theorem 3.13](https://lmcs.episciences.org/7124/pdf#page=8) is proved from the definition of a [2-adjoint equivalence](Idempotents/Adjoints.hlean). The [comparison](Idempotents/Comparison.hlean) identifies those structures on the identity with the canonical identity fibre of $i_X$. For $X=\mathrm{BAut}(K(\mathbb Z,2))$ this fibre is contractible although $\pi_3 X\cong\mathbb Z$.

[Theorem C](Idempotents/Degrees.hlean) realizes the largest possible increase in every dimension $m\geq2$. For a connected type of exact degree $m$, the map can be an equivalence before adjoining the point and have least degree $m-3$ afterwards. The proof uses [averaging](Idempotents/Average.hlean) over a [double cover](Idempotents/PairCover.hlean). The final declarations are `components.integral` and `jump.arbitrary_jumps`.

Run `sh Idempotents/build.sh` to build the pinned Lean 2 HoTT kernel and replay the proof. With the toolchain already built, run `make replay-idempotents LEAN2=/absolute/path/to/lean2/bin/lean`. The [instructions](Idempotents/README.md#replay) give the prerequisites. The audit checks 105 declarations at trust level zero. Theorem A uses function extensionality and univalence. The rank-one criterion and the cover argument also use the library truncation rule. The concrete families use the library rules for higher quotients.

<a id="moore-pods"></a>
## Disjoint $m$-pods in the plane

[Paper](papers/moore-pods/paper.pdf) · [TeX](papers/moore-pods/paper.tex) · [Library](MoorePods.lean) · [Audit](checks/moore-pods/Audit.lean) · [Replay](checks/moore-pods/Replay.lean)

Run `make replay-moore-pods` to build the proof, check the axiom dependencies and replay all 132 declarations in a fresh kernel environment.

[`MoorePods.countable_pods`](MoorePods.lean#L38) proves countability for every pairwise disjoint family of planar $m$-pods with $m\ge 3$. [Moore’s triod theorem](MoorePods.lean#L53) is the specialization $m=3$. A [pod](MoorePods/Trim.lean#L18) consists of $m$ continuous injections of $[0,1]$ into the complex plane whose images meet only at their common initial point. Lean [chooses a rational disk](MoorePods/Disks.lean#L18) and [cuts each arm at its first contact with the circle](MoorePods/Trim.lean#L65).

Lean numbers the [first visits](MoorePods/Segments.lean#L37) starting at one, as in the paper. The [largest of these indices](MoorePods/Segments.lean#L42) equals the length $k(T)$ of the shortest prefix that visits them all. [Just before this index](MoorePods/Segments.lean#L57), exactly $m-1$ sectors have been visited.

The [proof of $k(T)\ne k(U)$](MoorePods/Segments.lean#L205) follows the two drawings on page 2. If the two indices agree, the [first segment](MoorePods/Segments.lean#L139) from $p_k$ to $p_1$ puts one pod, say $T$, in the last sector of $U$. The [segments from the earlier points to $U$](MoorePods/Segments.lean#L154) stop at first contact, possibly at their starting points. Together with $U$ they put all earlier points [in one sector of $T$](MoorePods/Segments.lean#L169), though [at least two were visited](MoorePods/Segments.lean#L186). The audit checks that `MoorePods.moore` uses both segment constructions and is independent of the [older covering argument](MoorePods/Question.lean#L121).

The paper uses the Jordan curve theorem. Lean constructs the [$m$ open sets](MoorePods/Sectors.lean#L60) directly. From a point off the pod, follow the angle between two arms as their parameters increase together from zero. The [continuous choice of angle](MoorePods/Lift.lean#L65) starts at zero and [cannot end at zero](MoorePods/Angles.lean#L45). Its [final sign](MoorePods/Side.lean#L42) is locally constant. Comparing one arm with each of the others gives $m$ distinct sign patterns at [$m$ boundary points](MoorePods/Boundary.lean#L124). Assigning these patterns distinct labels and any other patterns to one of the same labels gives the required partition. The proof does not need to show that the sets are themselves connected.

<a id="puthoff"></a>
## Three questions about charge and the vacuum

[Paper](papers/puthoff/paper.pdf) · [TeX](papers/puthoff/paper.tex) · [Library](Puthoff.lean) · [Audit](checks/puthoff/Audit.lean) · [Replay](checks/puthoff/Replay.lean)

Run `make check-puthoff` and `make replay-puthoff`. The latter builds the fourteen proof files and their root module, audits the transitive axiom dependencies and replays all 561 declarations (435 theorem declarations) in a fresh kernel environment over the external imports. The audit allows only `propext`, `Quot.sound` and `Classical.choice`. The verification below is modular. There is no single formalization of the full elliptic boundary value theory.

* **Conductors (§§2–15).** [Current](Puthoff/Current.lean) differentiates in arbitrary vector slots and traces the identities, including the two current formulas, the field equations in angular variables, the far-field coefficient from first-order limits, the normal derivative comparison and its integrated form. The last theorem about the surface flux assumes the flux equality and derivative bounds on the boundary. The logarithmic and reciprocal time-dependent identities are also checked. [Envelope](Puthoff/Envelope.lean) proves the real-variable minimization from derivatives through the exact transition and the unique interior minimizer. `Realization` isolates the continuum lower estimate and approximation of each candidate value. `transition` and `sharp_alternative` consume those two inputs. [Tuning](Puthoff/Tuning.lean) proves normalization, the intermediate-value argument for an exact match, the sharp limit given flux and capacity limits, and a uniform gap from the diameter estimate. The surface and volume identity for the capacity gap, the PDE maximum principles, flux integration, variational existence, regularity, Harnack estimate, thin-wire convergence and the small-ball construction for mass length at least charge length are paper arguments.
* **Terminals (§§3, 16–19).** [Incidence](Puthoff/Incidence.lean) proves the involution, its eigenvectors, the trace test and the central plane identity. [Terminals](Puthoff/Terminals.lean) proves the quadratic criterion, connected-space obstruction, affine reduction given weighted harmonic uniqueness, inverse quadrature, response on differentiable paths and the finite interval intersection test. The harmonic Dirichlet theory, multi-electrode saddle argument, harmonic measure identity and tilted-slab analysis are in the paper.
* **Hydrogen (§§20–21 and 26).** [Kepler](Puthoff/Kepler.lean) proves both radial inverse moments, the momentum fourth moment for the stated density and the exact tail penalty. `KeplerMotion.incompatible` starts with stationary differentiable vector-valued motion obeying the Coulomb equation and excludes simultaneous exact radial and momentum magnitude laws. `Balances.averaged` handles a measurable family of phase changes with probability weights. `DrivenMotion.gap` and `DrivenMotion.required_forcing` give the parameterized force test under the stated integrability hypotheses. The optimization of the unforced bound in §21, Fourier derivation of the momentum law, weak-limit argument and arbitrary-coupling tail asymptotic are in the paper. These results do not treat an unspecified stochastic radiation model.
* **Sharp fourth moment (§§22–25).** [Attain](Puthoff/Attain.lean) ends with `Sweep.Data.attain_integral`. Given the two analytic inputs below, it proves that the explicit integral is the greatest attainable fourth moment in the reduced orbit problem. It constructs the half-width probability and proves that it reproduces the required gamma law after the clock change. [Hinge](Puthoff/Hinge.lean) proves the signed radical inequality, the two equality formulas and the arcsine integrals. [Compare](Puthoff/Compare.lean), [Sharp](Puthoff/Sharp.lean) and [Rigidity](Puthoff/Rigidity.lean) prove comparison at every threshold, integration against the positive reciprocal kernel and almost sure membership of every maximizing mixture in the prescribed family. The competing mixture may live on an arbitrary probability space. Its radial data enter through first moments and signed radical tests.

The hypotheses `Data` in [Sweep](Puthoff/Sweep.lean) and `BoundaryData` in [Recovery](Puthoff/Recovery.lean) record the differential identities, exterior balance, limits and differentiability of the exterior integrals. The paper derives them for the root of (14). Lean deduces strict nesting, positivity and normalization, then reconstructs the radial law by [uniqueness of the transform](Puthoff/Stieltjes.lean). Neither hypothesis assumes optimality or the existence of an arcsine decomposition. The recurrence and orbital time change, verification of those analytic hypotheses, recovery of the centre law from threshold means, and the general convex order and angular momentum corollaries remain paper arguments. The numerical estimates are checked separately by [sharp.py](checks/puthoff/sharp.py).

The [checks](checks/puthoff) also include reproduction instructions for the plates. The scalar field model and the classical orbit problem have separate physical assumptions. The results are mathematical tests within those assumptions.

<a id="grid-tower"></a>
## A nine-point grid in eight automorphism towers

[Paper](papers/grid-tower/paper.pdf) · [Figures](papers/grid-tower/figures.tex) · [Lean](GridTower.lean) · [OEIS A331921](https://oeis.org/A331921) · [OEIS A364917](https://oeis.org/A364917)

Jianing Song conjectured the two chains and their last terms. Count the cyclic group itself as step zero. For $W=S_4\wr C_2$, put $T_q=\operatorname{Aut}(\mathrm{GL}_q(2))\times S_3\times W$. The involution in the wreath product interchanges the copies of $S_4$.

| Starting order | First fixed step | Group | Order |
|---|---:|---|---:|
| 344, 392, 516, 588 | 7 | $T_3$ | 2,322,432 |
| 1032, 1176 | 7 | $T_4$ | 278,691,840 |
| 1033, 2066 | 8 | $T_4$ | 278,691,840 |

**Theorem 1.** [`GridTower.eight`](GridTower.lean) proves [`Eight`](GridTower/Cyclic.lean) without hypotheses. [`StopsAt G i m T`](GridTower/Iteration.lean) iterates the full group `MulAut`. It rules out an isomorphism with the next group at every step before $i$. At step $i$ it proves that conjugation is bijective, the order is $m$ and the group is isomorphic to $T$. [`C n`](GridTower/Units.lean) is the additive group of integers modulo $n$ in multiplicative notation.

* [Units](GridTower/Units.lean) and [Primary](GridTower/Primary.lean) compute the first two steps for the six direct starts. Both longer towers go through $C_{1032}$.
* [Simplicity](GridTower/Simplicity.lean), [Transvections](GridTower/Transvections.lean), [Duality](GridTower/Duality.lean) and [Outer](GridTower/Outer.lean) give simplicity and the automorphism order of $\mathrm{GL}_q(2)$ for every $q\ge 3$. [Simple](GridTower/Simple.lean), [Three](GridTower/Three.lean) and [Product](GridTower/Product.lean) give the complete factor and its two independent binary characters.
* [Shears](GridTower/Shears.lean) and [Bridge](GridTower/Bridge.lean) put the characters into a binary matrix. [Affine](GridTower/Affine.lean) recovers a point fixed by a complement. [Grid](GridTower/Grid.lean) and [Square](GridTower/Square.lean) compute the three normalizers. [Planes](GridTower/Planes.lean) identifies the final affine group with $W$. [Factors](GridTower/Factors.lean) and [Tail](GridTower/Tail.lean) keep the other factors separate.

The paper uses the classical names $\mathrm{PGL}_2(7)$ and $S_8$ for the two groups $\operatorname{Aut}(\mathrm{GL}_q(2))$. These exceptional isomorphisms are cited in the paper. Lean uses the general linear groups directly. The Small Groups catalogue numbers are checked separately in [GAP](checks/grid-tower/square.g).

**Theorem 2.** [Carries](GridTower/Carries.lean) verifies the combinatorial part. Given the indices of the factors present, `firstStop_iff` finds the first missing index, `sharp_budget` gives the necessary and sufficient character count, and `small_spectrum` and `triangle_spectrum` give the table of heights in this model. The reduction for arbitrary finite complete $K$, the group constructions realizing the bounds and the minimum-order assertion are proved in the paper.

Run `make replay-grid-tower` to build the proof, [audit](checks/grid-tower/Audit.lean) all its declarations and [replay](checks/grid-tower/Replay.lean) them in a fresh kernel environment. Run `make check-grid-tower` with GAP and the Small Groups library for the catalogue and linear group checks. The Lean proof reads no GAP output. Run `make -B papers/grid-tower/paper.pdf` to typeset the paper and its four vector figures. The GAP check also identifies the six rulings of the saddle with the six bijections between the two nonzero vertex triples and checks both actions on the tetrahedra.

<a id="markov-traces"></a>
## Common extensions of Markov traces

[Paper](papers/markov-traces/paper.pdf) · [Lean](MarkovTraces.lean) · [Figure checks](checks/markov-traces/figures.py) · [Hoffman, Prakash and Chattopadhyay, Remark 4.10](https://traceinstitute.org/papers/foundational/2025-hoffman-et-al-traces-of-consciousness.pdf#page=44)

Run `make replay-traces` to build this library, [audit](checks/markov-traces/Audit.lean) every declaration and [replay](checks/markov-traces/Replay.lean) the proofs in a fresh Lean kernel environment over mathlib. Run `make check-traces` for the independent rational calculations behind the [drawings](papers/markov-traces/figures.tex). These use only the Python standard library.

We take the two trace identities in (A54) as the definition of a completion. States are labelled. The trace records the next visit after at least one step, retaining repeated visits. There is no prescribed initial law. In (A57) the blocks used to eliminate the first private set come from (A53), so the printed $C,B$ there read $C',B'$. An unrestricted completion can exist even when the candidate in (A59) fails. It can also coexist with that candidate.

* **Theorem 1.** [Inputs](MarkovTraces/Inputs.lean) proves positivity, detailed balance and equality of the two traces for $0<h<1$. [Stochastic](MarkovTraces/Stochastic.lean) identifies the first-return sums with the elimination formulas. [Scalar](MarkovTraces/Scalar.lean) and [Completion](MarkovTraces/Completion.lean) give the two coordinates and their inverse. The [threshold inequalities](MarkovTraces/Threshold.lean) yield `existence_iff`, `uniqueness_iff` and `positive_square` for stochastic matrices. The threshold is $h=\frac{1}{9}$. The separate example `separated_not_unique` has both a completion without direct crossings and one with them.
* **The join.** [Order](MarkovTraces/Order.lean) uses monotone operators on observables with values in $[0,1]$. Hitting is a least fixed point. The proofs cover tracing in stages, compression to the union, preservation of stochasticity on that union, and the equivalence of a join and a unique completion in a class closed under restrictions that return almost surely. The paper applies these facts to finite kernels. [Single](MarkovTraces/Single.lean) constructs an extension when just one state is shared and the two private resolvents exist.
* **Stationary mass and pair traces.** The [three records in (26)–(29)](https://traceinstitute.org/papers/foundational/2025-hoffman-et-al-traces-of-consciousness.pdf#page=15) have a join inside the traces of a fixed chain. Page 4 of the paper shows why the join depends on this restriction. [Stationary](MarkovTraces/Stationary.lean) proves restriction and gluing for stationary weights and verifies the mass formula. [Three](MarkovTraces/Three.lean) proves stochasticity, stationarity, the three first-return identities and injectivity throughout the parameter interval. [Green](MarkovTraces/Green.lean) verifies the grounded inverse calculation, its full one-parameter family for the specified pair data, the interval of nonnegativity, the skew-symmetric ambiguity and the recovery of an inverse from its small principal blocks. [Skew](MarkovTraces/Skew.lean) proves that fewer than $\binom{n-1}{2}$ two-column compressions on $n-1$ coordinates miss a common nonzero skew-symmetric perturbation.
* **Theorem 2.** [Blocks](MarkovTraces/Blocks.lean) proves the reconstruction, uniqueness at fixed exit matrices and the row sums for arbitrary finite block sizes with invertible input resolvents. [Exit](MarkovTraces/Exit.lean) proves the maximum principle and the first-exit series formula even for singular blocks. [Return](MarkovTraces/Return.lean) starts with the four series in `PathTraces`. For any nonnegative candidate with row sums at most one, `finite_return_test` proves equivalence to the finite equations and vanishing conditions, with no hypothesis about the overlap. For returning inputs, `path_traces_iff_assemble` and `path_extension_iff` give the explicit formula and the nonnegativity test. The singular reconstruction in terms of the two supplied hitting laws uses their first-step and common-trace identities in `reconstruction_with_returns`.
* **Theorem 3.** [Frontier](MarkovTraces/Frontier.lean) proves the quadratic test and reduces uniqueness to the maximal points and the two coordinate directions. [Components](MarkovTraces/Components.lean) counts connected components in the parameter plane. [Space](MarkovTraces/Space.lean) transports the count to matrices with their entrywise topology. For one nonabsorbing private state on each side, `completion_component_bound` gives the upper bound. [Gaps](MarkovTraces/Gaps.lean) proves `Gaps.completion_sharp` for strictly positive rational inputs for every $k\ge 1$.

The certificates use separate operator, matrix and series descriptions. The probabilistic identifications between them, the reducible three-state minimality argument, the potential interpretation of pair data, the perturbation argument for triples, the derivative version of the uniqueness test and the application of real quantifier elimination are given in the paper.

<a id="clusters"></a>
## Five triangles for a seven-point cluster

[Paper](papers/clusters/paper.pdf) · [Lean](Clusters.lean) · [Search and reproduction](checks/clusters) · [Original question, sections 9 and 12](https://epub.uni-bayreuth.de/id/eprint/1786/1/7-cluster_sjc.pdf#page=11)

Run `make replay-clusters` for Lean alone and `make check-clusters` for the independent computations. The latter needs Python 3.9 or later and a C++17 compiler. The question asks for a useful score with no prescribed optimum. The paper gives a finite lower bound on the number of recoverable classes, with no claim that any individual cluster is new.

* [Construction](Clusters/Construction.lean) proves the 21 difference formulas and rationality of the distances from the nine input lengths. [Star](Clusters/Star.lean) gives positive scale factors for all five triples and proves the exchange under reciprocation. These statements do not presume general position. [Seeds](Clusters/Seeds.lean) proves the equal-area identities, rational lengths, median and area calculations, and a converse before imposing the height bound.
* [Position](Clusters/Position.lean) translates ordinary general position into noncollinearity in all eight pictures. In [Chart](Clusters/Chart.lean) label 7 is infinity. A picture from a finite mark uses the reciprocal of the difference from it and sends the old infinity to zero. The coordinate stored at the omitted mark is irrelevant.
* [Count](Clusters/Count.lean) proves `Clusters.Hull.sum_degrees` for **any** eight marks in general position. The degree counts directed supporting edges with all other visible points strictly on the left, so each polygon edge contributes once. [Height](Clusters/Height.lean) orders the marks by distance to a generic center. [Tangent](Clusters/Tangent.lean) proves the two crossings at each intermediate mark, and `edge_cycle` in Chart accounts for the three ways to count a face.
* [Nine](Clusters/Nine.lean) identifies the seven finite entries with the construction. Its `views` gives the similarities for all eight choices of pole. The first four give the reciprocal picture and the last four the original. [Duality](Clusters/Duality.lean) proves general position for the reciprocal picture. Theorems `nine` and `not_similar` give the sum of nine and exclude both [direct and reflected similarities](Clusters/Similarity.lean). These results require no arithmetic hypotheses.
* [Outside](Clusters/Outside.lean) proves the equivalence for rational distances at an unmarked pole, allowing any nonzero complex factor. [Parameters](Clusters/Parameters.lean) shows that a finite collection of similarity classes accounts for only finitely many parameter pairs with `c = 1`. Neither statement settles the existence questions.
* [Score](Clusters/Score.lean) checks the arithmetic in the 90 supplied pairs, including the two right triangles for each point, reflection, the rational sum length and all ten residue tests. `Clusters.scored` proves that ranking those rows produces precisely the [ordered list](Clusters/Data.lean). [Library](Clusters/Library.lean) checks positivity, ordering, the triangle inequality, coprimality and the Heron identity with a positive integer area.
* [Witness](Clusters/Witness.lean) interprets all seven integer coordinate pairs in the Euclidean plane. `Valid` identifies actual distances with the integer table, proves distinctness, rules out real lines through triples and circles through quadruples, and verifies all five lookups with the central index first or tied. [Geometry](Clusters/Geometry.lean) proves the determinant implications. `separated_sound` excludes every relabeling and common positive scale, including reflected similarities.
* [Results](Clusters/Results.lean) proves `Clusters.triangle_selection`. The two ordered lists have 407 and 252 distinct primitive Heronian shapes and support 36 and 14 pairwise nonsimilar witnesses. [Pairs](Clusters/Pairs.lean) proves `Clusters.paired` for the 18 central indices printed in the paper. These use one-based indexing. The lookup fields in the witness records start at zero.

The proof of recoverability from the five lookups is the short argument in section 8 of the paper. Lean certifies the ordered attachments and the geometry. The external search regenerates the 90 rows and the intermediate enumeration counts. Lean does not prove exhaustiveness of the search over all right triangles or model the control flow of Algorithm 6.1. A separate [triangle-extension program](checks/clusters/extend.py) takes only the ordered sides and repeats the search without the generating pairs or the witness coordinates.

<a id="magnetic-torus"></a>
## Two magnetic fields determine a solid torus

[Paper](papers/magnetic-torus/paper.pdf) · [TeX](papers/magnetic-torus/paper.tex) · [Lean](MagneticTorus.lean) · [Audit](checks/magnetic-torus/Audit.lean) · [Kernel replay](checks/magnetic-torus/Replay.lean) · [Experiment](checks/magnetic-torus/README.md)

The main certificate is [`MagneticTorus.uniqueness_of_component`](MagneticTorus/Uniqueness.lean). It starts **after** the scalar readings have been continued from a patch to the outside of a sphere. On that region the two candidates give the same fixed component for each applied field, and the derivatives of the field differences are symmetric. With independent limits at infinity and [`ExteriorData`](MagneticTorus/Flow.lean) for each candidate, Lean proves equality of the two exteriors. Their periods may differ.

`ExteriorData` requires a connected regular open set containing all sufficiently distant points, analytic fields with the prescribed limits, a potential for every combination whose periods cancel, and continuous reversible trajectories for every combination, defined for all time and preserving the measure at time one. The measure is positive on open sets and finite on compact sets. For the two-field theorem each field has a single real period.

| Paper | Certified calculation |
|---|---|
| §§2, 8–10 | [Probe](MagneticTorus/Probe.lean) chooses an outward ray and proves constancy and decay along it. [Flow](MagneticTorus/Flow.lean) proves local agreement persists along trajectories, restricts the flow to a bounded open region, and integrates the bounded height there. A nonempty such region forces independent periods. In particular, `exterior_subset` works whenever the number of independent limits exceeds the dimension of the period space. |
| §§5–7, 11 | [Folds](MagneticTorus/Folds.lean) proves the cosine integral is zero, integrates the radial Jacobian, cancels the fold count at each meridian angle and inverts the round tube formula on the physical branch. |
| §7 | [Area](MagneticTorus/Area.lean) proves that $S_m-m\int L$ tends to zero for $H\ge 0$, $L>0$ almost everywhere and integrable $\sqrt H,L$. For a nonzero measure the areas increase without bound. If $H>0$ almost everywhere the increments increase strictly to $\int L$. Given the differentiability, sign and integrability hypotheses, `sweep_coefficient` computes this integral from the two extreme radii. |
| A.4 | [Sampling](MagneticTorus/Sampling.lean) derives all four Fourier zeros on the 42 sites from rotational covariance of the complex response. The two nonzero amplitudes come from the numerical solution. |
| A.5 | [Margin](MagneticTorus/Margin.lean) proves the necessary and sufficient condition for a strict least-squares win under bounded errors, including the worst choice of signs. [Grid](checks/magnetic-torus/Grid.lean) uses integer arithmetic on the stored decimal data. |

The paper supplies the harmonic continuation and maximum principle at the sphere, the topological interpretation of periods by Alexander and de Rham duality, and the existence, completeness and volume preservation of the physical flows. The wire field, its level surfaces, the jump and Stokes formulas, the surface metric and the numerical field solve also remain outside the certificate.

Run `make replay-torus` to build the library, audit all its declarations, replay them over mathlib and check the appendix. A [Python driver](checks/magnetic-torus/check_grid.py) translates the decimal vectors to exact scaled integers. Lean checks the resulting comparisons by `decide +kernel`. The translation and the identification of rows with physical probes are external to Lean. The check gives every single-pair winner and brackets the least scan tolerance between 0.4236488 and 0.4236489 µT. It applies to the 123 stored cases. For the independent data checks alone run `make check-torus` with standard Python.

<a id="rota-pairs"></a>

## Rota’s basis conjecture in dimension p+1 and characteristic p

[Paper](papers/rota-pairs/paper.pdf) · [TeX](papers/rota-pairs/paper.tex) · [Lean](RotaPairs.lean) · [Audit](checks/rota-pairs/Audit.lean) · [Kernel replay](checks/rota-pairs/Replay.lean)

Suppose that each basis has to be written down before we see the next. Can we still make every column a basis? For dimension $p+1$ in characteristic $p$, with $p$ an odd prime, the answer is yes. The first row may be prescribed. In the second row two marked vectors can go together in one of the pairs of any given perfect matching of the columns.

**What Lean proves.** [two_rows](RotaPairs/TwoRows.lean) proves (1) in every even order. It needs no assumption on the imbalance. With the denominator cleared the statement is

$$
(n!)^2 w(\pi)=A_n\,a(\pi).
$$

Here [alt](RotaPairs/Alternating.lean) counts two-colourings in which each arrow changes colour. Thus $a(\pi)$ vanishes if a cycle is odd, and otherwise each cycle supplies two choices. The proof of the factorial total is a bijection. The [uniqueness argument](RotaPairs/Uniqueness.lean) compares any two weights satisfying the same splitting rule.

**The external input.** [DriskoCongruence](RotaPairs/Latin.lean) states [Drisko’s theorem](https://doi.org/10.1006/aima.1997.1623) in the form $A_{p+1}=(-1)^{\frac{p+1}{2}}p^2+p^3t$ for some integer $t$. Lean takes this established result as a hypothesis. The unrestricted integer sum is written as a product of row signs times column determinants, summed over all placements of coordinate bases. A repeated symbol in a column makes its determinant zero. Otherwise the determinant is the sign of that column. This identifies the sum with the signed Latin square count in Drisko’s congruence. Lean proves the passage to the count with the first row fixed.

The paper derives (3) from the Plücker relation. [Plucker.lean](RotaPairs/Plucker.lean) checks that product calculation. The proof of [weight_split](RotaPairs/Shear.lean) works directly on the determinant sum. For a path $i\to j\to k$, replace the second-row copy of $i$ by $k$. There are now three copies of $k$ in the first two rows. Apply the shear $e_k\mapsto e_k+t e_i$. Its determinant is one, so the coefficient of $t$ vanishes. Two terms give the original completion sum and one gives the split permutation, whose sign is opposite. This proves (3) without assuming a coefficient extraction identity.

| Lean result | Content |
|---|---|
| [fixed_pair_weight](RotaPairs/TwoRows.lean) | In (4), fixing the pair as a set leaves two colours for its transposition and $(n-2)!$ alternating colourings counted over the remaining permutations. The certificate derives the same $2(n-2)!$ count by splitting cycles, then applies (1). |
| [signed_pair_images](RotaPairs/Sequential.lean) | The weight of a fibre in characteristic $p$ is the signed size of the intersection of the two pairs. |
| [matching_identity](RotaPairs/Identity.lean) | Equation (6) for an arbitrary nonsingular first matrix. The other matrices may be singular. |
| [sequential_pairs](RotaPairs/Sequential.lean) | The marked-pair theorem with the first basis in the given order. |
| [sequential_rota](RotaPairs/Sequential.lean) | The same conclusion without giving a matching or marks as input. |
| [sequential_regular](RotaPairs/Sequential.lean) | Any regular graph of degree $1$ through $p-1$ works. [regular_of_pair_weights](RotaPairs/Degrees.lean) proves the degree argument in the converse. |

In [Wins](RotaPairs/Placement.lean) the quantifiers alternate. For every nonsingular input there is a placement from which the remaining game can be won. At the empty list the condition is that every column determinant be nonzero. The distinct row indices exhaust the same finite set that indexes the coordinates and the columns.

Run `make replay-rota` to build this library, audit its declarations and replay them in a fresh kernel environment over mathlib. Run `make check-rota` separately to enumerate signed completions by cycle type at orders four and six and check the matching calculation also at order eight. The order-eight calculation uses (1) and the congruence. The [Python check](checks/rota-pairs/check_prime.py) uses only the standard library.

<a id="pseudogamma"></a>

## Log-convexity of Ulgenes’s pseudogamma function

[Paper](papers/pseudogamma/paper.pdf) · [TeX](papers/pseudogamma/paper.tex) · [Results](Pseudo/Results.lean) · [Statement checks](checks/pseudogamma/Statements.lean) · [Audit](checks/pseudogamma/Audit.lean) · [Kernel replay](checks/pseudogamma/Replay.lean)

In the caption to [Figure 3, p. 8](https://mapletransactions.org/index.php/maple/article/download/16090/17474/58719#page=8), Ulgenes suggests that the logarithm of his product is convex on the positive half-line and concave on the negative half-line. The theorem `Pseudo.figure_three` proves both assertions strictly. It takes no hypotheses. All the names below belong to `Pseudo`.

**Which function?** In [Results](Pseudo/Results.lean), `originalFactor` uses Ulgenes’s indices from equation (18). The product at index zero is empty. The polynomial in his footnote 5 supplies the values at removable singularities, and `gamma_ratio` proves the quotient identity wherever the denominator is regular. The theorem `reindex_factor` shifts both indices by one. Then `ulgenes_product` proves that the original product converges to `Lambda x` for every real $x$. The identity `L_eq` identifies its logarithm with the integral in (4).

| Paper | Proof |
|---|---|
| §1. The first two nonzero polynomials | [Examples](Pseudo/Examples.lean) proves their formulas, the positive second derivative of $P_2$ for $x>0$ and the negative second derivative of $P_3$ at $3$. |
| §2. Newton interpolation | [Newton](Pseudo/Newton.lean) proves the degree bound and evaluation formula. In [Results](Pseudo/Results.lean), `square_interpolation` identifies $Q_n$ with the interpolant at the squares. The theorem `finite_product` gives the exponential of $xQ_n(x^2)$ and `polynomial_nodes` checks both signs. |
| §2. Coefficients | In [Coeff](Pseudo/Coeff.lean), `basis_difference` gives the nodes $j(j+1)$. The proof of `coeff_eq` inverts the coefficient matrix by telescoping. This gives Ulgenes’s equation (22). [Comparison](Pseudo/Comparison.lean) checks the half-integer values in the footnote by evaluating the integral in Carneiro and Vaaler’s definition. |
| §§3–4. Which limit? | [Fourier](Pseudo/Fourier.lean) proves the moment identities. [Wave](Pseudo/Wave.lean) proves the sine expansion after cancellation by estimating the error in the differential equation. [Interpolate](Pseudo/Interpolate.lean) controls the tail by its eventual sign. In [Results](Pseudo/Results.lean), `newton_convergence` gives pointwise convergence to $L$ on the whole real line. |
| §§5–6. Curvature | [Derivatives](Pseudo/Derivatives.lean) justifies both differentiations. In [WeightRatio](Pseudo/WeightRatio.lean), `kernel_cross_factor` factors the difference of the two denominator products. Its sign compares the normalized means at two angles. [WeightAnti](Pseudo/WeightAnti.lean) and [Weight](Pseudo/Weight.lean) prove monotonicity and the endpoint limits. [Curvature](Pseudo/Curvature.lean) proves the integration by parts formula and strict bounds. The normalized density and boxed identity are `probability_density` and `curvature_integral` in [Results](Pseudo/Results.lean). The filter `cocompact ℝ` in `curvature_limit` means that the absolute value tends to infinity. |
| §7. Other data | In [Family](Pseudo/Family.lean), `Moments` starts with the second difference at $1$ and `Conclusion` gives convergence, the integer values, both strict bounds and the limit. The theorem `moment_criterion_on` needs only the conditions on the open unit interval stated in the paper. The proof constructs a measurable extension. The theorem `shifted_gamma` uses [Shift](Pseudo/Shift.lean) for all real $\beta \ge 1$. |

After fetching the mathlib cache, run

```sh
make replay-pseudogamma
make papers/pseudogamma/paper.pdf
```

The first command builds the library with warnings treated as errors, checks the axioms of every local declaration including private helpers, and follows the proof dependencies back to the product, coefficients and integral. [Statements](checks/pseudogamma/Statements.lean) applies the theorems to a separate transcription of the original product, the square nodes, the moment condition starting at $1$ and the shifted gamma data. The last step replays all local library declarations in a fresh Lean kernel environment with only mathlib imported.

<a id="matrix-convolution-in-a-double-groupoid"></a>

## Matrix convolution in a double groupoid

[Paper](papers/matrix-convolution/paper.pdf) · [TeX](papers/matrix-convolution/paper.tex) · [Lean imports](MatrixConvolution.lean) · [Calculations](checks/matrix-convolution)

[Ronnie Brown](https://mathoverflow.net/q/86617) singles out the finite problem on [page 2 of his note](https://groupoids.org.uk/pdffiles/convdbgpd.pdf#page=2). Two rows with the same product can have different neighbours. In (2) the common matrix index is the path along which two rows meet. In (3) the same table of coefficients serves for both directions of multiplication.

For the two main statements see [`Matrices.matrix_sandwich`](MatrixConvolution/Matrix.lean) and [`FrameTest.attainable`, `FrameTest.theorem_B`](MatrixConvolution/FrameTest.lean). Names below are relative to `MatrixConvolution.Plane` unless indicated otherwise. Lean's `Grid m n` has $m+1$ rows and $n+1$ columns, so the case $m=n=0$ is one square.

| Paper | Lean declaration | What to check |
|---|---|---|
| §2, (1) | [`interchange_all`](MatrixConvolution/Coordinates.lean), [`brownSum`](MatrixConvolution/Finite.lean) | The two-by-two law gives interchange on a whole composable array. The sum over rows tests every internal edge. |
| §2, Theorem A | [`Matrices.rowMatrix_entry`, `stack`, `matrix_sandwich`](MatrixConvolution/Matrix.lean) | The matrix of a row has the prescribed two path indices. Multiplication kills incompatible rows. Reading the coefficient at $w$ after multiplying by the column of ones gives (1). |
| §2, scalar matrices | [`Matrices.delta_mul`, `delta_mul_zero`, `delta_transpose`, `faithful`](MatrixConvolution/Matrix.lean) | The regular matrices multiply as point masses do. Transposition gives vertical inversion, and the column at the bottom identity recovers each coefficient. |
| §2, positivity | [`MatrixConvolution.Compression.total_nonneg`](MatrixConvolution/Compression.lean) | Entry summation over a unital $C^*$-algebra preserves positivity at every matrix level. The paper applies this general result to the regular representation. |
| §3, (3) | [`cut_formula`](MatrixConvolution/Cut.lean), [`Matrices.block_product`, `horizontal_product`, `horizontal_entry`](MatrixConvolution/BlockProduct.lean) | Cutting is inverse to joining. Both matrix identities hold, and transposition interchanges the path indices of the same coefficient table. |
| §4, upper bound | [`Profiles`](MatrixConvolution/Boundary.lean), [`table`](MatrixConvolution/Table.lean), [`Exterior.linear_test`](MatrixConvolution/Exterior.lean), [`FrameTest.attainable`](MatrixConvolution/FrameTest.lean) | The table sums weights over each attainable tuple. Any fixed exterior gives a single linear map from this table to the function on output squares. |
| §4, frame | [`Strips.top_unit`, `bottom_unit`](MatrixConvolution/Strips.lean), [`FrameTest.surround_frame`, `frame_value`, `read_output`](MatrixConvolution/FrameTest.lean) | The four strips form a permitted exterior. The coefficient of $w$ in Brown’s sum for the framed rectangle is exactly $c_P(w,T,B,L,R)$. |
| §4, Theorem B | [`Frames.onto`, `change_of_coordinates`](MatrixConvolution/Frames.lean), [`FrameTest.Works`, `theorem_B`](MatrixConvolution/FrameTest.lean) | Point masses give every coordinate vector. The resulting surjection gives the dimension bound. Equality is equivalent to a fixed linear change of coordinates. |
| §5 | [`MatrixConvolution.two_units`](MatrixConvolution/Frames.lean) | Everywhere-defined unital products satisfying interchange coincide and commute. The note applies the three arrays to the two convolutions and uses §1 for the obstruction. |

[Plane](MatrixConvolution/Coordinates.lean) records the boundary and interchange laws. Only products on matching pairs matter. [Vertical](MatrixConvolution/Rows.lean) supplies the groupoid laws used in the vertical calculation. Applying it to the [flipped plane](MatrixConvolution/Glue.lean) gives the horizontal laws. The algebraic proofs work over a field. In the paper the field is $\mathbb C$.

In [`Exterior.Surround`](MatrixConvolution/Exterior.lean) a larger rectangle is built by adjoining fixed strips. To describe any rectangular exterior, add the top and bottom strips and then the two full-height sides, omitting empty strips. Only the readout for each fixed exterior must be linear. The encoding may be nonlinear and the space $E$ may be infinite-dimensional.

Run `make replay-matrix` to check the [proof dependencies](checks/matrix-convolution/Dependencies.lean) and [replay](checks/matrix-convolution/Replay.lean) the declarations in a fresh kernel environment containing mathlib. Run `make check-matrix` with Python 3.9 or later for the [direct calculation](checks/matrix-convolution/check_matrices.py). It compares (1) with (2) and every two-block cut in (3) on seven examples. It also constructs the frame test matrix on one array for each attainable tuple and checks that it is the identity.

<a id="continuous-schedules-for-cubes"></a>

## Continuous schedules for cubes

[Paper](papers/continuous-schedules/paper.pdf) · [TeX](papers/continuous-schedules/paper.tex) · [Lean imports](Schedules.lean) · [Calculations](checks/continuous-schedules)

[Ronnie Brown](https://mathoverflow.net/q/325716) asked whether the Schedule Theorem of Dyer and Eilenberg extends from paths to cubes. Theorem A gives the choice for each positive dimension and recovers numerability from the constant cubes. Theorem B asks how many cuts continuity costs for the interval cover $[0,1)$, $(0,1]$.

For a square with Lipschitz constant at most two, look at [the drawing in §5](papers/continuous-schedules/figures/samples.tex). The four cuts at the thirds work for a fixed map. The nine points with coordinates $0,\frac{1}{2},1$ can take arbitrary values independently. They give the lower bound for a continuous choice. The matching construction uses a binary tree with eight divisions and one more cut.

All names in the table are in the namespace `Schedules`. To read the conclusions in the notation of the paper, start with [Theorem A](Schedules/TheoremA.lean), [Theorem B](Schedules/TheoremB.lean) and [the minimax formula](Schedules/Minimax.lean). The file [Simplex](Schedules/Simplex.lean) gives both fitting lifts in length coordinates.

| Paper | Lean declaration | What to check |
|---|---|---|
| §2, $S_n A$ and $q$ | [`Simplex.Arrays`, `Simplex.restore`, `Simplex.quotient`](Schedules/Simplex.lean) | Each label array has a product of length simplices. Partial sums recover the endpoints. Reduction is a quotient map. |
| §§2–3, Theorem A | [`theorem_A`, `schedule_lifts`](Schedules/TheoremA.lean), [`Simplex.lifts_A`](Schedules/Simplex.lean) | For $n\ge1$ a fitting choice exists exactly when the family is numerable. One choice has the same cuts on every axis and fitting lifts on a locally finite closed cover. |
| §3, $w_\sigma,W,p_\sigma$ | [`PaperWeights.score`, `peak_continuous`, `eligible_lf`, `weights_support`](Schedules/PaperWeights.lean) | The minimum uses the whole closed cell. The sets $2w_\sigma\ge W$ are locally finite and contain the closed supports of the normalised weights. |
| §3, (1) | [`Choice.piece_iff`, `piece_closed`, `piece_lf`, `in_piece`](Schedules/Glue.lean) | The sum is one precisely when all positive slots occur. The other two inequalities allow a singleton from an eligible grid. |
| §3, labels and continuity | [`Choice.owner_first`, `raw_fits`, `agree`, `continuous_select`](Schedules/Glue.lean) | The first contributing grid supplies the label. Every box fits before deletion. The reduced arrays agree on overlaps. |
| §§3, 8, subcubes | [`Chart.rawFits_iff`, `continuous_subcubeIn`, `ext_subcube`](Schedules/Affine.lean) | Affine restriction varies continuously even at collapse, with values in the indicated member of the cover. The surviving restrictions determine the cube. |
| §3, converse | [`Converse.continuous_volumes`](Schedules/Converse.lean), [`Converse.volumeCutoff_lf`, `necessary_cutoff`](Schedules/VolumeCutoff.lean) | Apply the choice to the constant cubes and normalise the volumes above half the maximum. |
| §5 | [`Lower.lower_bound`, `lower_on_ball`](Schedules/Lower.lean) | The lower bound holds for a choice defined only on the Lipschitz ball, without a lift hypothesis. |
| §6 | [`Upper.costly_below`, `no_common_optimum`](Schedules/AllScales.lean) | Each fixed choice costs at least $(k+1)^n$ at radii arbitrarily close to a positive integer $k$ from below. No choice attains all the optima. |
| §7, (2) | [`Upper.product_walls`](Schedules/Tree.lean), [`Upper.separator`, `full_routing`](Schedules/Routing.lean), [`Upper.prescribed_signs`](Schedules/TheoremB.lean), [`Lower.prescribed_lower`](Schedules/Lower.lean) | For a product grid with $M$ cells the sharp bounds are $M$ on the parameter cube and $M-1$ on its boundary. The latter lower bound holds on every coordinate slice. |
| §8 | [`Upper.prescribed_margin`, `closure_lift`](Schedules/Upper.lean), [`Upper.upper_bound`](Schedules/TheoremB.lean), [`Simplex.lifts_B`](Schedules/Simplex.lean) | The global extension preserves fitting. Even the boxes that collapse on a closed piece retain the required margin. |
| §2, Theorem B | [`theorem_B`](Schedules/TheoremB.lean), [`minimax`](Schedules/Minimax.lean) | In the maximum metric the least budget is $(\lfloor L\rfloor+1)^n$ for every $L\ge0$. The infimum of suprema is attained by a global choice with fitting lifts. |

### Which cuts count?

[Space](Schedules/Space.lean) names the intervals on each axis. [Ordered](Schedules/Ordered.lean) fixes their order on a finite closed refinement of each chart. In this order [the sum of the preceding lengths](Schedules/Length.lean) is exactly the left endpoint, even for an interval of length zero. The surviving labelled boxes recover the reduced lists by projection. A cut separating equal labels survives. [`Upper.cuts_card`](Schedules/AllScales.lean) counts the distinct positive left endpoints, once per axis.

### Comparing the proofs

In §3, $u_a(x)>0$ implies $x\in U_a$. This is the hypothesis in `Numerable`. The proof uses the dyadic minimum in the forward direction and the half-maximum cutoff on volumes in the converse. The metric partition argument in [Weights](Schedules/Weights.lean) gives an alternative construction.

In §5, [Lower](Schedules/Lower.lean) allows arbitrary pairs of endpoints as probes. Pairs with a reversed or collapsed interval join the zero set. A positive box lies as close to a collapsed box as to this larger set of degenerate probes. The dimension argument uses the Hausdorff dimension of a countable union of Lipschitz images. The paper gives the finite covering estimate directly. The Lean proof uses [a port of harfe’s cubical fixed-point theorem](Schedules/Harfe/README.md) under the [MIT licence](Schedules/Harfe/LICENSE).

In §7, [CutGrid](Schedules/CutGrid.lean) takes closures of fixed label patterns. These refine the closed sets of agreement on all positive boxes. In §8 put $d=\frac{m-L}{12m}$. [The extension](Schedules/Upper.lean) uses $r_0=\frac{L}{m}$ and $r_1=1-3d$. It bounds the denominator in $z_D$ below by $d$ to define an auxiliary map everywhere. The lemma `Upper.denominator_eq` shows that this leaves the formula unchanged wherever it is used. [Motions](Schedules/Motions.lean) checks the three stages of the sweep.

### Checking this paper

```sh
lake build Schedules
make replay-schedules
make check-schedules
make papers/continuous-schedules/paper.pdf
```

The main [audit](Audit.lean) checks the axiom dependencies of all declarations in the imported `Schedules` modules, including private lemmas. The target `make replay-schedules` first [traces the dependencies](checks/continuous-schedules/Dependencies.lean) of the statements in the table. For example, it checks that the proof of Theorem A actually uses the dyadic weights and the cutoff on volumes. [Replay](checks/continuous-schedules/Replay.lean) then sends the declarations to a fresh Lean kernel environment importing mathlib. The Python checks use the standard library and cover the illustrated examples, collapsed intervals, prescribed signs and the three stages of the extension. Tectonic typesets the [four drawings](papers/continuous-schedules/figures) with the text.

The Lean statements concern unit cubes. The comments on the printed path proof and its change of parameter for Moore paths in §4 are outside these statements.

<a id="fourteen-covers"></a>

## Fourteen covers from Klein’s icosahedron

[Paper](papers/fourteen-covers/paper.pdf) · [TeX](papers/fourteen-covers/paper.tex) · [Lean imports](FourteenCovers.lean) · [Calculations](checks/fourteen-covers)

Put two opposite vertices at the poles. In $I(z^7)$ there are two cycles of length $35$ and seventy of length five above the vertex value. Thus the third order is $35$. At a residue prime above seven it is only five. This is the distinction between the **whole ideal** condition after (1.5) in [Duque-Rosero and Voight](https://arxiv.org/pdf/2203.08593v2#page=3) and their [earlier Definition 2.8](https://arxiv.org/pdf/2203.08593v1#page=6). The counterexamples count covers over the ordered line. The paper does not claim that their underlying complex source curves are distinct.

For a concrete example start with [VoltageCover](FourteenCovers/VoltageCover.lean). Given only a prime $p>5$, `Voltage.family` constructs three permutations of $60p$ letters with product one, transitive action and orders $2,3,5p$. The cycles have lengths and multiplicities

$$
2^{30p},\qquad 3^{20p},\qquad 5^{10p}(5p)^2.
$$

Their counts sum to $60p+2$. This gives the sphere equation. [Voltage](FourteenCovers/Voltage.lean) checks the signed steps on the sixty flags. [VoltageKernel](FourteenCovers/VoltageKernel.lean) and [VoltageOrder](FourteenCovers/VoltageOrder.lean) identify the kernel on the flags with six independent translations. The monodromy group has order $60p^6$.

### Why the level matters

[WholeIdeal](FourteenCovers/WholeIdeal.lean) puts the arithmetic and the permutations in one statement. Write $z$ for the class of $X$ in $\mathbb Z[X]/(\Phi_{10p})$, $x=z+z^{-1}$ and $O=\mathbb Z[x]$. The level is $N=(\sqrt{pO})^2$. The explicit matrices in [CyclotomicReduction](FourteenCovers/CyclotomicReduction.lean) are

$$
R=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
T=\begin{pmatrix}z&1\\0&z^{-1}\end{pmatrix}.
$$

`CyclotomicSquare.whole` applies to every determinant-one pair over this cyclotomic ring with traces $0,x,-1$ for $R,T,RT$. The standard pair gives `CyclotomicSquare.unbounded` with no further hypotheses. For every bound it supplies a prime $p>5$ with degree $60p$ above that bound.

* The level is nonzero and proper. The discriminant factor $x^2-3$ is a unit modulo $N$.
* For every word in $R,T$, trivial permutation, congruence to a common sign, and congruence to a scalar are equivalent modulo $N$ in the order generated over $O$. The tests for $R,RT,T$ give orders $2,3,5p$. The middle branch generator has the order of $RT$ by the product relation.
* At every prime of $O$ over $p$, the least positive exponent making $T$ scalar is five. The proof also gives existence of such a prime. At $p=7$ the same matrices thus give order $35$ at the square and order five at every residue prime. The [worked example](checks/WholeIdealCheck.lean) checks degree $420$ and group order $7\,058\,940$.

| Step | Where the proof is checked |
|---|---|
| Identify the ideal | [CyclotomicIdeal](FourteenCovers/CyclotomicIdeal.lean) proves that the radical in the full ring is $(p,\Phi_{10}(z))$. Membership in its square is divisibility by $\Phi_{10}^2$ after reduction modulo $p$. [RealTrace](FourteenCovers/RealTrace.lean) proves contraction to $O$ for every power. |
| Read a word | [FlagTable](FourteenCovers/FlagTable.lean) and [FlagWords](FourteenCovers/FlagWords.lean) verify an integral table and its recursion. [FlagMatrices](FourteenCovers/FlagMatrices.lean) recovers the matrix from one flag, six translations and a sign. [FlagKernel](FourteenCovers/FlagKernel.lean) proves the converse. |
| Compare the images | [GoldenSquare](FourteenCovers/GoldenSquare.lean) gives an explicit quadratic algebra with a square-zero direction. [CyclotomicModel](FourteenCovers/CyclotomicModel.lean) interpolates the trace in this model. [ProjectiveImage](FourteenCovers/ProjectiveImage.lean) divides by the full center of the general linear group and constructs an isomorphism preserving every generator word. |
| Descend to the order | [OrderBasis](FourteenCovers/OrderBasis.lean) detects congruence on $1,R,T,RT$. [RealCongruence](FourteenCovers/RealCongruence.lean) uses sums of words with coefficients in the ideal. [PrimeOrders](FourteenCovers/PrimeOrders.lean) and `Lifts.residue_period` test every exponent at the residue primes. |

### From the polynomial to the marked action

[KleinMap](FourteenCovers/KleinMap.lean) treats $I(z^m)$ over an algebraically closed field of characteristic zero, for every positive integer $m$. Put $u=z^{5m}$, $V=u^2+11u-1$, $D=1728uV^5$ and $H=u^4-228u^3+494u^2+228u+1$. The equation over $t$ is $F_t=H^3+tD=0$. The two identities

$$
 Q^2=H^3+D,\qquad
 uV F_t'=(V+5uV')F_t+H^2 Q
$$

give the exceptional fibres and exclude repeated roots away from $0,1,\infty$. The prime denotes differentiation in $u$. In `Klein.passport`, the $20m$ points over zero have multiplicity three and the $30m$ points over one have multiplicity two. There are $10m$ poles of order five, and two poles of order $5m$. The degree difference accounts for infinity.

[KleinRoots](FourteenCovers/KleinRoots.lean) proves that the power map on an ordinary fibre is a torsor over each root downstairs. [KleinFlags](FourteenCovers/KleinFlags.lean) recovers the pointed flag table of any connected $(2,3,5)$ action of degree sixty. A nonidentity deck turn preserving the distinguished vertex cycle can preserve just one other cycle, the opposite one. Two lifts with the same peripheral translations differ by a translation on each fibre. [CyclicLift](FourteenCovers/CyclicLift.lean) proves this by applying the spherical triangle group bound to their difference.

The precise geometric input is [`Klein.Branches`](FourteenCovers/KleinMonodromy.lean). Supply branch permutations on the two ordinary polynomial fibres, their relations, connectedness downstairs, compatibility with the power map and deck symmetries, and a nonempty invariant set of exceptional vertices occupying at most two vertex cycles. No numbering of the sheets or choice of the antipodal cycles is required. `Branches.identify` gives the three marked permutations above. In [KleinArithmetic](FourteenCovers/KleinArithmetic.lean), `Branches.factor` and `Branches.congruence` identify the kernel at every depth and the word test in the integral order. Constructing the branch permutations by analytic continuation, and proving these inputs from that construction, remain outside Lean. The polynomial identities alone do not identify a dessin.

### Which subgroups give spheres?

The following results concern **the $5p$ trace order**, with $p>5$ prime. Let $\mathfrak m$ be the radical of $(p)$ and $P_i$ the kernel of reduction at $\mathfrak m^i$ in the image at depth $n\ge2$.

* [ArithmeticRing](FourteenCovers/ArithmeticRing.lean) and [ArithmeticResidue](FourteenCovers/ArithmeticResidue.lean) prove that $\mathfrak m$ is generated by $\lambda^2+\lambda-1$, where $\lambda=x^2-2$, and identify the residue algebra, including the split case. [ArithmeticPair](FourteenCovers/ArithmeticPair.lean) lifts the trace pair. [ArithmeticComparison](FourteenCovers/ArithmeticComparison.lean) proves `all_levels`. At each $1\le i\le n$, the scalar and common-sign tests on every integral word agree with the marked projective quotient, of order $60p^{6(i-1)}$.
* [CosetArithmetic](FourteenCovers/CosetArithmetic.lean) proves `Coset.arithmetic_iff` for **every** subgroup $H$ of that image. The genus on the left is computed from its marked coset permutations. It is zero precisely when $P_2\subseteq H$ and either $P_1\subseteq H$ or one kernel orbit meets an end of every surviving axis. [CosetTower](FourteenCovers/CosetTower.lean), [CosetPoles](FourteenCovers/CosetPoles.lean) and [CosetInertia](FourteenCovers/CosetInertia.lean) supply genus monotonicity, the fixed poles and the inertia test. The square diagram and its Euler identities are proved here.
* [CosetGap](FourteenCovers/CosetGap.lean) proves $2g\ge p-1$ for positive genus. Equality holds precisely when $P_2\subseteq H$, the translation quotient has rank one, four branch orbits survive and the effective rotation group has order two. If $P_2\not\subseteq H$, the stronger inequality $2g\ge 2+p(p-3)$ holds.
* [Supported](FourteenCovers/Supported.lean) starts at **any ideal $I$ with $p\in\sqrt I$**. Assume a transitive marked action obeys the signed word relations modulo $I$. If its cycles add to the degree plus two, `Coset.universal` proves unique factorization through the degree-$60p$ monodromy group. [SquareTest](FourteenCovers/SquareTest.lean) gives an equivalence at the square alone. In particular the third order divides $5p$, so an order $5k$ with $k>1$ forces $k=p$.

### From stable pairs to signed subsets

For a subgroup containing $P_2$, record the rotations $J$ and the subspace $W$ cut out by $H\cap P_1$ in the first coefficient space. [ArithmeticLifts](FourteenCovers/ArithmeticLifts.lean) constructs the subgroup for any stable pair and proves by averaging that conjugacy is exactly simultaneous rotation of the pair.

[ArithmeticSigns](FourteenCovers/ArithmeticSigns.lean) gives a finite description. Apart from the residual case, take a nonempty subset $S$ of the twelve ends containing no opposite pair. Its signed form is $1$ on $S$, $-1$ on $-S$ and zero elsewhere. The subspace $W$ is the kernel of that form. The rotations in $J$ preserve the unordered pair $\{S,-S\}$, and the orbit of a marked point of $S$ reaches all of $S$. Theorems `subset_iff`, `sphere_of_subset` and `subset_conjugate_iff` prove necessity, construction and the precise equivalence under rotation and sign reversal.

[SpheresCount](FourteenCovers/SpheresCount.lean) separately checks the fourteen rows of the explicit finite table. [SpheresSlopes](FourteenCovers/SpheresSlopes.lean) counts $\frac{7p-1}{2}$ slope parameters. The remaining enumeration step is to identify the abstract classes just described bijectively with the table, and to certify the nine residual subgroup classes. The certificate does not yet state that the total number of isomorphism classes is twenty-three.

### Why the Galois closure is the same

Consider a sphere on which $T^5$ moves a letter. For its stabilizer $H$, [CommonClosure](FourteenCovers/CommonClosure.lean) proves $\operatorname{core}(H)=P_2$ and identifies the image of **every marked word**. Here is a short way to see the key step of §13.

Suppose a nonzero rotation submodule lies in the signed hyperplane $\ker f$. Rotate a nonzero coordinate into the first position and sum over the five turns about that axis. In [ArithmeticAverage](FourteenCovers/ArithmeticAverage.lean) this gives a vector $a v_1+b\,t v_1$ with $a\ne0$, where $t$ is the scalar in the axis construction. [ArithmeticScalar](FourteenCovers/ArithmeticScalar.lean) proves that each rotation commutes with $t$. Rotating the relation therefore gives

$
 a f(v_i)+b f(t v_i)=0
$

on all six basis vectors. If $b=0$ the form vanishes. Otherwise $f$ is an eigenform, contradicting [the signed calculation](FourteenCovers/OrbitKernel.lean). [ArithmeticCore](FourteenCovers/ArithmeticCore.lean) then uses faithfulness of the rotation action to compute the entire core.

[SupportedClosure](FourteenCovers/SupportedClosure.lean) states the conclusion for the original permutation representation at any ideal supported over $p$. `Coset.exact_kernel` identifies its kernel on the free group, `supported_closure` gives the marked isomorphism with the voltage monodromy group, and `supported_order` gives image order $60p^6$ and third order $5p$. The proof works before enumerating the fourteen classes.

### Other levels and remaining inputs

[CosetInflation](FourteenCovers/CosetInflation.lean) treats a simultaneous finite image with a generating product-one triple projecting to the arithmetic triple. `mixed_iff` needs fixed-letter bounds when the projection kernel moves a letter. `mixed_blocks` uses the supported subgroups and sign correction. [CosetClasses](FourteenCovers/CosetClasses.lean) reduces the bounds to conjugacy-class estimates. [AllLevels](FourteenCovers/AllLevels.lean) and [Residual](FourteenCovers/Residual.lean) include the elimination argument and the boundary case $(25,13)$.

The passage from general triangle groups to these finite images, the ordinary-coordinate estimates and support, and the extension of this arithmetic construction to $5p^a$ with $a>1$ remain in the paper. So do the comparison with the full ring of integers, minimality among arbitrary ideals, fields of moduli and descent. The distinction between an arbitrary **depth** for $5p$ and a change of **signature** to $5p^a$ matters here.

<a id="triangular-finiteness"></a>

## Finiteness for two classes of triangular modular covers

[Paper](papers/triangular-finiteness/paper.pdf) · [TeX](papers/triangular-finiteness/paper.tex) · [Lean imports](TriangularFiniteness.lean) · [Calculations](checks/triangular-finiteness)

All names here are in `TriangularFiniteness`. The two results have separate hypotheses. A primewise order condition can hold without knowing the image at higher powers. A full product can contain a coordinate where an order drops.

### Theorem A and the recurring maps

[TheoremA](TriangularFiniteness/TheoremA.lean) starts with a connected action and a simultaneous determinant-one image over truncated discrete valuation rings. `Triple` asks for joint faithfulness, a common negative identity acting trivially, the lifted triangle relations up to sign, a hyperbolic signature, retention of the projective orders at each residue and the residue classification below. The genus is computed from permutation cycles. `Triple.hurwitz` proves the Riemann–Hurwitz identity for that integer.

**What follows without any moving or fixed-place estimates?** Outside the five marked actions of degrees $1,2,2,2,4$, the three permutation orders equal the prescribed orders. Relabelling the sheets therefore preserves the ordered signature. See `Triple.dichotomy`, `Triple.signature` and [Recurring](TriangularFiniteness/Recurring.lean). The existence of infinitely many maximal signatures realizing each exception remains in the paper.

**What else is needed for the degree bound?** The additional hypotheses appear in [`Arithmetic.LocalData`](TriangularFiniteness/RetainedProper.lean) and [`FixedPlace.Presentations`](TriangularFiniteness/FixedPlace.lean). Here is where each enters.

| Step | Derived in Lean | Input still required |
|---|---|---|
| Residues, §§7, 9, 15 | [RetainedPresentation](TriangularFiniteness/RetainedPresentation.lean) groups repeated kernels. [RetainedProjective](TriangularFiniteness/RetainedProjective.lean), [RetainedKlein](TriangularFiniteness/RetainedKlein.lean) and [RetainedLift](TriangularFiniteness/RetainedLift.lean) prove simplicity of the special projective image in the stated range, involution and Klein-four properties, filtration laws, square and parity. [RetainedEight](TriangularFiniteness/RetainedEight.lean) gives the raw quotient bound under the marked generation and visibility hypotheses. | Realize the arithmetic image. [Classified](TriangularFiniteness/RetainedDickson.lean) asks for $A_5$ or an embedding into a projective group over a field of size at least four containing its special image. |
| Moving blocks, §§8–10 | [RetainedBlocks](TriangularFiniteness/RetainedBlocks.lean) constructs the least visible normal subgroup, proves it perfect and proves support. [RetainedFamily](TriangularFiniteness/RetainedFamily.lean) selects the largest moving size or zero and proves the cutoff. [MovingOrbits](TriangularFiniteness/MovingOrbits.lean) builds the orbit partition, the uniform samples and the comparison with lines, conjugates and additive quotients. | The next two rows describe the local inputs for moving blocks of size at least $49$. |
| Proper stabilizer image | [RetainedProper](TriangularFiniteness/RetainedProper.lean) proves that the group generated by this image and the branch power misses the simple subgroup. It proves transitivity on the line and applies the class estimate to this subgroup. | `Dickson` supplies the order lower bound, a centralizer upper bound and the fixed-point or class-intersection alternatives for residue subgroups missing the simple subgroup. |
| Full stabilizer image | [RetainedNilpotent](TriangularFiniteness/RetainedNilpotent.lean) proves nilpotence of $N$. [RetainedSection](TriangularFiniteness/RetainedSection.lean) constructs $\frac{N}{[N,N]\,(N\cap J)}$, proves it nonzero and proves that the nontrivial stabilizer action descends to the simple image. | A moving linear section of this particular quotient, with the specified compatibility for fixed elements. |
| Fixed places, §§10–12 | [FixedPlace](TriangularFiniteness/FixedPlace.lean) extracts limits, differentiates commutators, clears denominators and passes from Haar measure to fixed letters. [Tangent](TriangularFiniteness/Tangent.lean) and [Layers](TriangularFiniteness/Layers.lean) supply the index argument. | Finitely many compact presentations for each cutoff, signature and proper word beyond bounded degree. Their construction includes the approximation laws, irreducibility on open subgroups and nontriviality of the word action. |

With just the moving inputs, `Triple.large_period` and `Triple.large_degree` give absolute error at most $\frac{7}{s-1}$, $g\ge2$ and $n\le45(g-1)$ for a period $s\ge50$ outside the five maps. Adding the fixed-place presentations, `TheoremA.asymptotic` proves that $\frac{2g-2}{n}$ differs from $1-\sum_i\frac{1}{s_i}$ by a quantity tending to zero. `degree_bound` and `finite_markings` bound the degree and give finitely many labelled triples in bounded genus. No fixed-letter decay assumption enters those statements.

[Limits](TriangularFiniteness/Limits.lean) separates the two possible slopes. For every $\epsilon>0$, in sufficiently large degree one has $n\le(84+\epsilon)(g-1)$, improving to $(48+\epsilon)(g-1)$ away from permutations of $(2,3,7)$. In the projective-line case with retained orders and defect $\frac{1}{42}$, `projective_bound` gives the finite estimate

$$
0\le n-84(g-1)\le170.
$$

This last estimate uses the two-fixed-point property on the line. Constructing the infinite arithmetic family attaining the limiting slope is a separate step.

### Theorem B from the local action to the genus

Start with [TheoremB](TriangularFiniteness/TheoremB.lean). The endpoints in `ProductAction.TheoremB` are `degree_bound`, `genus_bound` and `finite_marked_actions`. The quantifiers range over arbitrary finite families of discrete valuation rings with finite residue fields, positive truncation depths, generating triples with product one and nonempty transitive actions. The action may have a kernel.

[DVRTheorem](TriangularFiniteness/DVRTheorem.lean) gives the group hypothesis in `DVR.Data`. The map into the product of projective linear groups is injective. For each coordinate and each determinant-one matrix there is a group element with that projective class at this coordinate and the identity elsewhere. This is precisely where full product containment enters.

For a marked action let $c_i$ count all cycles of the $i$th permutation, including fixed letters. The genus in the statement is determined by

$$
2g+c_1+c_2+c_3=n+2.
$$

[CycleParity](TriangularFiniteness/CycleParity.lean) proves integrality from the product relation. [EulerBound](TriangularFiniteness/EulerBound.lean) proves nonnegativity by rational linear algebra and transitivity. Thus `genus_identity` proves that natural-number subtraction and division in the definition lose nothing. The identification with the genus of a complex cover uses classical Riemann–Hurwitz.

The uniform bounds are

$$
n\le\max\{2^{2^{226}},168(g-1)\},\qquad
2g-2\ge\frac{n}{42}-B_\epsilon n^{\frac{4}{5}+\epsilon}.
$$

Here $\epsilon>0$ and $B_\epsilon$ is independent of the group, the levels and the action. `markedActions g` is the finite set of labelled triples in genus at most $g$ with the presenting data quantified away. Since two permutations determine the third, `card_markedActions` bounds its size by the sum of $(n!)^2$ up to the displayed degree cutoff. This bound is too large for enumeration.

Three steps connect the concrete rings to the estimates below.

1. [DVRDepth](TriangularFiniteness/DVRDepth.lean) constructs the truncated valuations and ball counts. [MatrixQuotient](TriangularFiniteness/MatrixQuotient.lean) quotients by all scalar units. [FractionalLinear](TriangularFiniteness/FractionalLinear.lean) and [ResidueField](TriangularFiniteness/ResidueField.lean) construct the projective lines and verify their action laws.
2. [TestSize](TriangularFiniteness/TestSize.lean) and [TestImage](TriangularFiniteness/TestImage.lean) prove that the test images have more than sixty elements and contain two noncommuting commutators. [TriangleAlternative](TriangularFiniteness/TriangleAlternative.lean) proves hyperbolicity using [Spherical](TriangularFiniteness/Spherical.lean) for the finite coset counts and [Euclidean](TriangularFiniteness/Euclidean.lean) for the commuting translations. The test uses depth one for $q>5$, depth three for $q\le5$ and $e\ge3$, and no quotient test at smaller depths for $q\le5$.
3. [FullAction](TriangularFiniteness/FullAction.lean), [OrbitQuotient](TriangularFiniteness/OrbitQuotient.lean) and [SuccessiveOrbits](TriangularFiniteness/SuccessiveOrbits.lean) construct the orbit tower, bound the final degree by four and count at most $q^3$ steps of each residue size. [SpecialOrbit](TriangularFiniteness/SpecialOrbit.lean) and [OrbitRealization](TriangularFiniteness/OrbitRealization.lean) prove $2m\ge q+1$ at every retained step and construct the determinant-one actions on the fibres.

| Stage | What the proof checks |
|---|---|
| [Action](TriangularFiniteness/Action.lean) | `Local.Depth.Orbit.fixed_bound` starts with a transitive determinant-one action with a fixed origin and the twisting automorphism induced by $T$. It derives the sampling identity, the stabilizer index estimate, invariance of scalar depth and the bound $m\delta^5\le629856q^{7h}$. |
| [Success](TriangularFiniteness/Success.lean) and [Exclusions](TriangularFiniteness/Exclusions.lean) | Choose among three changes of basis, average over triangular translations, remove at most one class for $x$ and three for $z$ and count the surviving triples. |
| [Local](TriangularFiniteness/Local.lean), [LocalCount](TriangularFiniteness/LocalCount.lean) and [Average](TriangularFiniteness/Average.lean) | Multiply using the adjugate, recover the differences, bound the two root classes, count units at each available precision and sum the fibres. The truncated valuation and ball-size laws are listed in `Local.Depth`. |
| [Chain](TriangularFiniteness/Chain.lean) | Equivariant projections of finite sets give a product of degrees. The proof sums actual fixed-letter counts over fixed fibres. For a missed order with a fixed letter, `Realized` supplies an orbit with those counts, the residue size and the depth condition. Lean derives the local inequality. |
| [GlobalCycles](TriangularFiniteness/GlobalCycles.lean), [GlobalOrbits](TriangularFiniteness/GlobalOrbits.lean) and [Global](TriangularFiniteness/Global.lean) | Prove cycle averaging, the hyperbolic defect gap, the pair and orbit counting lemmas, multiplicative fixed-point decay, the weighted choice of three orders and both global bounds. |

The examples establishing sharpness and the genus-fourteen example remain in the paper. Theorem A has the separate arithmetic and compactness inputs listed above.

<a id="two-icosahedra-and-twenty-four-rotations"></a>

## Null sextics and Hitchin's icosahedron

[Paper](papers/two-icosahedra/paper.pdf) · [Source](papers/two-icosahedra/paper.tex) · [Face values](TwoIcosahedra/Faces.lean) · [Six contours](TwoIcosahedra.lean) · [Nine inverse pairs](TwoIcosahedra/Pencil.lean)

The most direct place to start is [`legendre_contour`](TwoIcosahedra/Contour.lean). It evaluates an actual complex circle integral. For an explicit example with no geometric inputs, see [`Example`](TwoIcosahedra/Example.lean). The general theorems below take hypotheses from the geometry of the paper. All names in this section belong to the namespace `TwoIcosahedra`.

### The faces, the plane and the contour

* **§1.** In [Faces](TwoIcosahedra/Faces.lean), `difference_sum` gives $\sum_{i<j}(c_i-c_j)^2=n\sum_i c_i^2$ for a zero-sum vector of length $n$. The five cubes give the geometric input $27F(d_{ij})^2=(c_i-c_j)^2$. Given this input, `face_formula` identifies $-\frac53\sum c_i^2$ with $-9\sum_d F(d)^2$. The pairing of opposite faces with pairs of cubes and the spinor normalization are proved in the note. With $4R_d=5F(d)$ from §3, `face_contours` gives the coefficient $-144/25$.
* **§§1–2.** In [Tangency](TwoIcosahedra/Tangency.lean), `five_cubic_tangency` takes the five cubics as vectors of sum zero, with diagonal pairing $1/6$ and a common off-diagonal pairing. For `common_cubic_tangency` the six evaluation maps must have a unique common zero up to scale in their span. Lean derives the off-diagonal entry, the factor $5/24$ and the equality of the span of the six images with a tangent plane precisely when the cubic is null. The quadric and its polarity are written in homogeneous coordinates.
* **§2.** In [Boundary](TwoIcosahedra/Boundary.lean), `AtRepeatedRoot` gives the frame components of a symmetric trace-free tensor with vanishing value and tangential derivative. Lean expands all 27 terms of the contraction and restricts the cubic to both tangents. The identity `conic_restriction` gives all seven coefficients on the conic. The conclusions `null_iff_line` and `null_iff_double_contact` give the line component test at a singular point and divisibility by the square of the local parameter on the other tangent. The choice of frame, Hitchin’s Chern number, his description of the boundary, and the geometric interpretation of these equations are supplied in the paper.
* **§3.** In [Contour](TwoIcosahedra/Contour.lean), `legendre_contour` takes a pole in the affine chart with derivative $2$, a positive radius excluding the other pole, and a unit vector $v$. The calculation removes the principal parts of orders four, three and two before applying Cauchy’s integral formula to the simple pole. It gives

$$
\frac{2}{2\pi i}\oint_{\Gamma_u} \frac{h_v(z)^3}{h_u(z)^4}\,dz
=\frac{5(u\cdot v)^3-3(u\cdot v)}{2}.
$$

The result `axis_pole_radius` supplies suitable radii. The paper’s generating integral and the formal cubic coefficient are also checked separately by `axis_pencil_circleIntegral` and `inverse_sqrt_coefficients`. The latter assumes the defining power series identity and constant term.

* **§4.** [`six_contours_iff_null`](TwoIcosahedra.lean) puts these integrals into the six-by-six matrix. The inputs are a nondegenerate symmetric form in dimension seven, unit axes, the harmonic evaluation formula and a common orthogonal line. Lean proves the determinant criterion. [`three_axis_det` and `twelve_axis_cubic_rank`](TwoIcosahedra/Tangency.lean) check the individual triple and the alternative rank test, respectively. Hitchin’s description of the cubics and their uniqueness, and the identification with the spinor contraction, enter through the paper.
* **§5.** [Example](TwoIcosahedra/Example.lean) specifies the golden ratio, rotation, cubic and all 27 tensor entries. Lean verifies vanishing on both sets, disjointness, symmetry, zero trace, the norm $5(4+t^2)/6$ and nullity at $t=2i$. In `six_simple_roots` a Bézout identity proves separability in the affine chart, and the reciprocal chart supplies the last simple root.

### The invariant and its factors

In [Invariant](TwoIcosahedra/Invariant.lean), `cancel_determinant_cube` derives divisibility by $D^3$ from the seven local weights. Alternation cancels repeated weights. The paired columns agree at the identity, so `three_columns` and `norm_order_six` put the normal and its norm in the third and sixth powers of the vanishing ideal. The quaternion reflection formula and its consequence for invariance are checked separately.

The combined theorem `norm_identification` in §§6–9 proves proportionality by a nonzero scalar, exact order six and irreducibility. Its hypotheses include the following.

1. Supply a polynomial normal with the stated exterior-product formula, the three column congruences, and a norm that is nonzero as a polynomial.
2. Supply membership in the weighted degree-24 invariant space, the relation $3f_{24}=D^2 f_{20}-f_{12}^2$, the local orders in `LeadingOrders` and $D\nmid f_{24}$. These use [Calvo, Huizenga and Szemberg, §5](https://arxiv.org/pdf/2507.11888#page=9). Lean enumerates the weighted monomials and proves uniqueness at order six.
3. Supply the factor data `RootFactors`, including a distinguished irreducible factor at each root, the degree bounds and local order, the equivariant action, and the reflection and mirror conditions. An invariant factor must admit a degree-24 invariant expansion after multiplication by a power of $D$. Lean proves the alternating group fixes the factors, that the factor through the identity is reflection invariant, and that the power of $D$ must be zero.

The construction of the icosahedral representation, the geometry of the Clebsch cubic, and the normalization of the tangent cone by Bring’s curve are arguments in the paper. In particular the local factor data depend on that last argument.

### The two intersection numbers

In [Pencil](TwoIcosahedra/Pencil.lean) take a three-by-four matrix $A$ of univariate complex polynomials. Its three rows are the moving conditions in orthonormal coordinates on the four-dimensional space of cubics. The theorem `gram_incidence` proves that a nonzero null vector belongs to the kernel precisely when $\det(AA^{\mathsf T})=0$, including at rank-deficient matrices.

| Theorem | Inputs | Conclusion |
|---|---|---|
| `general_pencil` | Row degrees at most four, no null incidence at infinity, separable determinant | 24 distinct parameters |
| `identity_pencil` | Same degree and infinity conditions, zero constant matrix, no null incidence for the linear coefficient matrix, separable residual determinant | Multiplicity six at zero and 18 distinct nonzero parameters |
| `nine_inverse_pairs` | The identity hypotheses, nonzero traceless direction, comparison with the six-axis determinant on nonsingular matrices, invertible residual solutions | Nine distinct orbits under negation, with the two matrices in each orbit projectively inverse |
| `parameter_integral` | Degree bound $d$, infinity and separability conditions, $a^2=h^3=0$ and $\int ah^2=2$ | The intersection number $\int(da+h)^3$ agrees with the number $6d$ of distinct parameters |

The matrix identity `clearedGram_adjugate` proves the symmetry by swapping the two triples. In `axisLine_even` the comparison on invertible matrices suffices to deduce evenness everywhere. The paper computes the top Chern class directly in §10. Its calculation only needs the degree of the determinant line. Lean uses a polynomial matrix for the same count and assumes bounds on the individual rows. The comparison with the rotation determinant, the Chow ring relations, generic transversality and avoidance of excluded rotations use the geometry of the paper.

To obtain quartic rows, write a general matrix pencil as $r\operatorname{diag}(s,t)l$ using its two rank-one members. The matrices $r,l$ are constant. For a general pencil through the identity take $r=l^{-1}$. In $\operatorname{Sym}^6(l)U$ choose sextics $p_i$ vanishing to orders $i,2-i$ at $Y=0,X=0$ respectively, for $i=0,1,2$. The Wronskian gives orders $0,1,2$ at a general point. At two general points the member vanishing twice at either misses the other. The member vanishing at both therefore has two simple zeros there. The three columns

$$
\operatorname{Sym}^6(r)\frac{p_i(sX,tY)}{s^{2-i}t^i}
$$

have degree four and remain independent at the two endpoints by their distinct surviving monomials. The exterior product of the columns is $\Theta$ up to scale, since the denominators multiply to $(st)^3$. Pairing the columns with the fixed four-dimensional space $W$ gives the rows in the certificate.

### The product on Bring’s curve

The paper proves the birational description in §9, the criterion with two triples in §11 and the classification in §12. These geometric arguments are outside the Lean certificate.

[The face product check](checks/face_product.py) verifies both examples in §11 and an identity on the whole curve. Use the frame of §11 with upward unit normals, put $e_5=\prod_i c_i$ and normalise the binary discriminant by $\delta(F_*)=2^6 5^5$. Then

$$
\delta(F)=2^5\left(3^{15}5^7\sqrt{5}\,P(F)-5^{10}e_5^2\right).
$$

The four basis cubics are $F_*,F_\infty$ and their images under $p\leftrightarrow q$. The script leaves their four coefficients free. A resultant multiplies the five face values in each orbit of the turn about the north pole. The Fourier expansion gives $\sum c_i=0$ automatically. Reducing the difference between the two sides modulo $\sum c_i^2=\sum c_i^3=0$ gives zero over the rationals.

### Reproducing the figures and checks

[The five coverings](papers/two-icosahedra/figures/rectangles.py) are paired with the five inscribed cubes. [The face calculation](checks/faces.py) constructs their cubics over $\mathbb Q(\sqrt{5})$ and checks every face normal. With four free coefficients it computes the binary invariant and the determinant in §11 independently. For the first three unnormalised vertex axes $a$ of [the example](checks/pencils.py), the rows $a\times\nabla F(a)$ have determinant $-\frac{25\phi^4}{6}\sum_i c_i^3$. The length-two argument, the interpretation on Bring’s curve and the pentagonal example are proved in the paper.

The [drawing of the two tangents](papers/two-icosahedra/figures/tangents.py) uses the projective frame $x a-2y a'+z b$. The conic is $z^2=4xy$, and the two cubics are $(x+d y)(xy+z^2)-y^3-\frac{13}{20} y^2z=0$, with $d=\frac{9}{5}$ and $0$. At $b$ the linear term in the chart $z=1$ is $x+d y$. It agrees with the tangent $x=0$ to the conic at $a'$ only in the second picture.

The [calculation of three line sections](checks/pencils.py) uses exact arithmetic over $\mathbb Q(\sqrt{5})$ to check that the 24, 24 and 18 residual roots are simple and avoid singular matrices and shared axes. The [plotting code](papers/two-icosahedra/figures/tracks.py) derives the section polynomial in both variables exactly, then follows the roots numerically at two step sizes. The three highlighted paths agree to within $10^{-8}$ at the common steps.

[The independent comparison](checks/chs_check.py) reconstructs the invariant from the published reflection generators. It checks which order of coordinates takes the 120 roots to unit quaternions preserving the vertex set of §5. In the published variables the quaternion coordinates read $(w,y,x,z)$. After clearing denominators the forms have degree 36. They agree up to scale on an interpolation simplex of 9,139 points over $\mathbb F_{10009}$. The proof over $\mathbb C$ is in §§6–7 of the paper.

## The volume of the stable ball in genus two

[Paper](papers/stable-ball/paper.pdf) · [Source](papers/stable-ball/paper.tex) · [Main theorem](StableBall/Stable.lean)

Lean proves a **conditional sharp lower bound**. The paper treats smooth genus-two metrics. To formalize this generality one still has to construct the geometric data and establish the analytic inputs in Lean.

[Stable.lean](StableBall/Stable.lean) contains the main results. For a loop system $C$ in a real four-dimensional inner product space, put

$$
 N_C(z)=\inf\left\{\sum_i |a_i|\,\ell(\gamma_i) \ \middle|\ \sum_i a_i[\gamma_i]=z\right\}.
$$

With the hypotheses below, `stable_ball_lower` proves

$$
 \frac{2\pi^2}{3}<A^2 \operatorname{vol}\{z:N_C(z)\le1\}.
$$

Here $\operatorname{vol}$ is Lebesgue measure. `stable_ball_gt_model` compares directly with the volume of $\{(z,w)\in\mathbb C^2: |z|+|w|\le\sqrt2\}$. The theorem `stable_ball_remainder` proves (6) with the stronger coefficients $0.00015$ on $p$ and $0.00029$ on $1-m$. None of these three statements assumes a bound on the ball's volume or requires a numerical enclosure from an external program.

### Geometric inputs

Read the declarations of [Surface](StableBall/Sharp.lean) and [Realization](StableBall/Stable.lean) together. The first stores the analytic data. The second relates the cost of the loops and the derivative of the angular map to those data. The following steps rely on arguments outside this library.

* **Periods and level curves (§2).** Supply the homology classes of loops, spanning, a uniform period bound and the identification of Hodge volume with lattice volume. [Fibers](StableBall/Cycles.lean) asks for scaled integral representatives on almost every level of approximating circle maps, with convergence of their mean masses. The construction by integration of integral forms, coarea and approximation is external. Lean takes the infimum and passes to the limit.
* **Canonical map and Hodge decomposition (§§2–3).** Supply canonical probability area, a normalized length density, the uniform evaluation law, the principal-frame projection formula and positive mass off the polar axis. One needs orthogonality, preservation of the norm of the remainder by reflection, and exactness of its sum with its reflection. These use properties of the canonical map and Hodge theory. [Forms](StableBall/Forms.lean) records the forms in a measurable complex frame.
* **Spherical harmonics (§6).** Supply the addition formula, nonnegative cosine expansion with its second moment, and Bessel bounds for the spectral tail in [PhaseSpectrum](StableBall/Phase.lean). The joint phase data include the two radial laws, the identity for the phase average, the identity for the mean weight, the cubic mode decomposition and its pointwise amplitude bound. Measurability and integrability are required where indicated. The spectral estimates, circle bounds and all scalar quadratures used for the sharp lower bound are proved.
* **Coordinates and differentiation (§7).** Supply the uniform angular law in [Frame](StableBall/Frame.lean), the radial matrix field and its chord bound in [Twist](StableBall/Twist.lean), continuity of the height and Jacobian, and the rotated block description of the derivative in [BlockData](StableBall/Determinant.lean). Lean verifies injectivity, expands the determinant and carries out the volume comparison.

For the neck construction, [Model](StableBall/Model.lean) checks the squared speed inequality in polar coordinates (`collar_speed_sq`). Given the induced bound on the stable norm, $1\le A\le2$ and $|t|\le 1/4$, `collar_defect` proves both the rational estimate in §5 and its upper bound $8(A-1+t^2)$.

The surface existence statements for pinched metrics, the full rigidity theorem, the intersection constant and the higher-genus estimates are outside the certificate. So is the application of Gromov's volume formula to the maximal abelian cover.

### Map of the proof

| Paper | Kernel-checked result | Source |
|---|---|---|
| §§1, 4–5 | Volume of the equal and unequal torus models, equality only at equal areas, upper estimate from pinching data | [Model](StableBall/Model.lean) |
| §2 | Harmonic polar mean below $1.33202$ from the Bolza moments | [Bolza](StableBall/Bolza.lean) |
| §§2–3 | Stable seminorm from cycles, correction identity, uniform cubic and projected energies | [Cycles](StableBall/Cycles.lean), [Forms](StableBall/Forms.lean), [Uniform](StableBall/Uniform.lean) |
| §4 | The model integral, the supporting inequality, Fubini, the two errors and completion of the square | [Axial](StableBall/Axial.lean), [Scalar](StableBall/Scalar.lean), [Comparison](StableBall/Comparison.lean) |
| §4 | Polar integration with a change of variables off the origin in real dimension four | [Polar](StableBall/Polar.lean) |
| §6 | Convolution tail, phase estimates, interval split and surface integral | [Phase](StableBall/Phase.lean), [Integration](StableBall/Integration.lean) |
| §§6, 10 | Circular majorant, all four inverse-mode integrals and the two cap estimates for arbitrary radial couplings | [PhaseCircle](StableBall/PhaseCircle.lean), [PhaseModes](StableBall/PhaseModes.lean), [Cap](StableBall/Cap.lean) |
| §§6, 10 | Five spectral quadratures, including the derivative energies | [SpectralChange](StableBall/SpectralChange.lean), [Spectral](StableBall/Spectral.lean), [ScalarMoments](StableBall/ScalarMoments.lean) |
| §7 | Contraction, block determinant, polynomial Jacobian, coefficient bounds and spherical gain | [Twist](StableBall/Twist.lean), [Determinant](StableBall/Determinant.lean), [Jacobian](StableBall/Jacobian.lean), [Frame](StableBall/Frame.lean) |
| §§7, 10 | Eight meridian integrals and the common polynomial remainder estimate | [Quadrature](StableBall/Quadrature.lean), [QuadratureKernel](StableBall/QuadratureKernel.lean) |
| (6), Theorem 1 | Assembly of the strict inequality and quantitative remainder | [Sharp](StableBall/Sharp.lean), [Stable](StableBall/Stable.lean) |

Both sets of Lean quadratures carry their integer coefficients in the project. Lean expands the polynomials, checks the residual bound, integrates every monomial and propagates rational endpoints. The proof in Lean uses the full Legendre expansion and the chord bound for the change of variables. The paper uses rotation on a single circle and the gradient of a strictly convex quartic. The letter $b$ in the Lean triangle coordinates $(b,c)$ corresponds to $\alpha$ in the paper and $c$ to $\beta$. Both arguments give the same sharp lower bound.

### Arithmetic in the paper

The [Python checks](checks/verify.py) follow the shorter argument. They run independently of Lean.

* [moments.py](checks/moments.py) checks the two quadratic moments, two energies, the mean square of the weight and the cap estimate. Lean uses the mean weight with a different large-amplitude estimate.
* [modes.py](checks/modes.py) verifies the four inverse-amplitude estimates and the circle identity. It also checks the two polynomial bounds in §8, which give $128000/108709>20/17$ for the intersection constant.
* [jacobian.py](checks/jacobian.py) encloses the eight remaining integrals and checks the 44 nonzero Bernstein coefficients of (11). The smallest exceeds $1/1000$. Both families of integrals use the same substitution and the residual bound in [polynomial.py](checks/polynomial.py).
* [verify.py](checks/verify.py) collects the estimates, checks the cancellation and final polynomial inequality for all genera, and compares the two calculations. Each denominator bound is verified by Bernstein coefficients before integration.

### A second calculation

[independent.py](checks/independent.py) starts from the profiles and the real Hessian of the quartic potential. It imports no other file from this project. For each of the thirteen integrals it expands the integrand in $R-1/2$, where $R=\sqrt{1-y^2}$. Cauchy's estimate on the disk of radius one bounds the tail after degree 80 by $10^8/2^{80}$. The integrals of powers of $R$ follow from the recurrence for powers of the sine.

Before averaging, the combined check compares the Hessian determinant divided by three with (10). Both expressions have degree at most four in the eigenvalue triangle and at most four in each squared angular coordinate. Equality at the 15 nodes of the degree-four triangle and a five-by-five grid in the angular variables proves the identity by interpolation.

For (11) the second calculation uses the 45 nodes of the degree-eight triangle, averages in azimuth over the twelfth roots of unity and solves for the Bernstein coefficients by interpolation. Both methods bound the coefficient of $\alpha^8$ strictly above $1/1000$ and strictly below all 43 other nonzero coefficients. The combined check requires each of the 13 integral intervals and all 44 nonzero coefficient intervals from the second calculation to lie inside those from the first.
