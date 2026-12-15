# Theorem guide

## Reproduce the checks

Use Lean and mathlib v4.24.0, pinned in this directory. From here run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads mathlib's compiled cache. The proofs use no Python, external solvers, added axioms, admissions or native decision procedures. The larger integer calculations use `decide +kernel`. [Audit.lean](Audit.lean) prints the main types, key structures of hypotheses and the axiom dependencies. It fails if a listed theorem depends on any axiom outside `propext`, `Classical.choice` or `Quot.sound`. A clean axiom report does not discharge a theorem's hypotheses.

Use `make audit` to repeat the build, audit and [degree 420 example](checks/WholeIdealCheck.lean). To typeset all papers run `make -B papers` with [Tectonic](https://tectonic-typesetting.github.io/). The PDFs and vector figures are included.

Run `make check` with Python 3 and SymPy 1.14. The stable-ball checks use only the standard library. To redraw the [figures](papers/two-icosahedra/figures) run `make figures` with NumPy and ReportLab installed as well. Set `PYTHON` to select an interpreter and leave Python optimisation off so the assertions run.

For the two triangular papers, `lake build FourteenCovers TriangularFiniteness` builds just their modules and dependencies. The audit checks 488 named theorems for the first paper and 359 for the second. For the main statements go directly to [the whole-ideal example](FourteenCovers/WholeIdeal.lean) and [Theorem B](TriangularFiniteness/TheoremB.lean). The guide distinguishes the permutation and algebraic results from their interpretation as complex covers.

Run `python3 -B checks/triangular.py` with Python 3.10 or later to repeat the 20 calculations and drawing scripts in a temporary directory. They compare the recorded output, regenerate six figures byte for byte and independently check the seventh-power diagram. The optional `make check-mixed` uses C++17 for 230,713,344 triple products over three additional finite rings. These finite tests are separate from the Lean proofs.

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

The paper identifies this trace model with the arithmetic triangle group and the permutation family with $I(z^p)$. The Lean statement is about the indicated integral order and marked action. Passage to the complex cover, the full ring of integers and the geometric interpretation of admissibility remain in the text.

### Arbitrary depth

[Congruence](FourteenCovers/Congruence.lean) constructs the filtration, coefficient maps, conjugation and commutator laws for matrix groups. `RingData.principal` works in a domain modulo a power of a nonzero parameter that does not divide two. [TraceSquare](FourteenCovers/TraceSquare.lean) gives the marked action at length two from the trace, quadratic residue and characteristic data. [ProjectiveLevels](FourteenCovers/ProjectiveLevels.lean) proves that at every depth $1\le i\le e$ the common-sign and full projective kernels agree and the image has order $60p^{6(i-1)}$. This uses the specified local coefficient ring, trace and residue data, generation by the two marked lifts and the reduction kernel at depth $i$.

`Congruence.sphere_iff` applies at finite depth at least two. The proof uses [MatrixLayer](FourteenCovers/MatrixLayer.lean) to calculate the fifth power, construct a basis of six conjugates and prove fullness of the first layer.

On the left of the equivalence is genus zero for the original stabilizer. On the right are three conditions.

1. Every ordinary block acts trivially.
2. The projected stabilizer contains the kernel $P_2$ of reduction to the square.
3. It contains $P_1$, or the first-layer quotient has rank one and two branch orbits survive.

The proof passes to the square by genus monotonicity and uses commutators to come back up. `factors` puts the square kernel in the kernel of the entire permutation action. Without an icosahedral block, `no_exception` forces the full stabilizer. In the paper, any shallower level can first be enlarged to include the square.

| Part | Checked in Lean | Supplied by the paper |
|---|---|---|
| §§4–6 | [WholeIdeal](FourteenCovers/WholeIdeal.lean) proves the family and both order tests. [FirstLayer](FourteenCovers/FirstLayer.lean) inverts the six columns. [AxisTable](FourteenCovers/AxisTable.lean) proves the signed matrix identity. | The comparison with the geometric triangle representation and Klein’s function. |
| §§7–12 | [SphereOrbits](FourteenCovers/SphereOrbits.lean) proves the sphere test by asking whether one kernel orbit reaches an end of every surviving axis. [SphereGeometry](FourteenCovers/SphereGeometry.lean) derives the gap $2g\ge p-1$ for the other nonresidual cases, with equality exactly for $r=1$, $b=4$, $d=2$. | The compatible signed and faithful linear actions, translation quotient with its marked inertia lines, two fixed base points per nonidentity rotation and two Riemann–Hurwitz identities. |
| §§10, 12 | [SpheresCount](FourteenCovers/SpheresCount.lean) checks the finite signed permutations, cyclic kernels, eligible supports, reversals and the fourteen rows by kernel reduction. [SpheresSlopes](FourteenCovers/SpheresSlopes.lean) counts the slope parameters for every prime $p\ge7$, giving $\frac{7p-1}{2}$. | The correspondence between covers up to isomorphism and these parameter sets, including the reduction to the candidate kernels. The table counts a specified model. |
| §§13–14 | [Congruence](FourteenCovers/Congruence.lean) constructs the filtration used in [Lifting](FourteenCovers/Lifting.lean) and [AllLevels](FourteenCovers/AllLevels.lean). [SphereCover](FourteenCovers/SphereCover.lean) proves the fixed-point bounds. `SignedAction.squareData` supplies the branch count and sphere criterion. | Local ring and lift data at general depth, the membership test in the first coefficient space and the geometric actions at the square. |
| §§15–17 | [AllLevels](FourteenCovers/AllLevels.lean) derives the cycle obstruction from fixed-letter bounds, eliminates the indicated blocks and accounts for the common sign. [Residual](FourteenCovers/Residual.lean) includes the equality case at $(q,r)=(25,13)$. | The arithmetic decomposition, existence of supported subgroups, the class and subgroup estimates, genus monotonicity and Klein’s residual sphere. |

For a shorter route to the example in §1, see [Powers](FourteenCovers/Powers.lean). With the full first layer obtained above and the commutator laws, `Lifting.Filtration.abelian_square` shows that every homomorphism from the principal group to an abelian group kills $P_2$. In characteristic $p$ on the coefficient ring, `prime_obstruction` forces the order of every nontrivial image element to be $p$. The paper explains why a congruence realization of $I(z^m)$ would supply such an element of order $m$.

Minimality among arbitrary ideals, the geometric identification of the fourteen maps, their fields of moduli and descent, and the interpretation of admissibility are proved or discussed in the text.

<a id="triangular-finiteness"></a>

## Finiteness for two classes of triangular modular covers

[Paper](papers/triangular-finiteness/paper.pdf) · [TeX](papers/triangular-finiteness/paper.tex) · [Lean imports](TriangularFiniteness.lean) · [Calculations](checks/triangular-finiteness)

All names here are in `TriangularFiniteness`. The two results have separate hypotheses. A primewise order condition can hold without knowing the image at higher powers. A full product can contain a coordinate where an order drops.

### Theorem A and the recurring maps

The strongest endpoints are [Moving](TriangularFiniteness/Moving.lean) and [Reduction](TriangularFiniteness/Reduction.lean). For a single action, `Reduction.Presentation.lost_power` proves that if even one branch order drops, the action is one of the five models of degrees $1,2,2,2,4$. `signature` proves equality of the ordered signatures of two presentations related by relabelling outside these models. [Recurring](TriangularFiniteness/Recurring.lean) supplies the classification up to conjugacy.

* **Residues and layers, §§7, 9 and 15.** Supply the projective residue maps with their retained orders, separated kernels, simple normal subgroups, centralizer and involution properties. Supply the common sign, the square of a simultaneous involution modulo the ordinary kernel, the parity alternative and the coefficient laws of the filtration. Lean isolates the required elements in the action kernel, adjusts all the residues at once and proves the exponent argument. [HalfTurns](TriangularFiniteness/HalfTurns.lean) checks the trace obstruction and the two adjoint matrices. Dickson’s classification, realization of the local data, and existence of infinitely many maximal signatures for each exceptional action remain in the paper.
* **Moving blocks, §§8–10.** `Moving.Model` supplies a presentation, a period bound at a residue killing the action kernel, and orbit decompositions with the tests in `Moving.Test`. These require the geometric projections, the class size and intersection estimates, or a nontrivial linear section. Lean proves the counting inequalities and sums over the orbits. `Moving.Model.large_period` gives an absolute error at most $\frac{7}{s-1}$ for a period $s\ge50$ outside the five maps. By keeping the exact weights in the cycle count, `Moving.Model.large_degree` also proves $g\ge2$ and $n\le45(g-1)$ in this range.
* **Fixed places, §§10–12.** [FixedPlace](TriangularFiniteness/FixedPlace.lean) uses finitely many compact presentations for each cutoff, signature and word beyond bounded degree. The arithmetic construction, congruence and scalar approximation laws, irreducibility on open subgroups and nontrivial action of the word are external. Lean extracts a compact limit, differentiates commutators, clears denominators and passes from Haar measure to fixed letters. The proof uses [Tangent](TriangularFiniteness/Tangent.lean) and [Layers](TriangularFiniteness/Layers.lean) to obtain the uniform index bound.

From `Moving.Model` and `FixedPlace.Presentations`, `Moving.inputs` proves all three estimates required by [Retained](TriangularFiniteness/Retained.lean). `Moving.asymptotic` gives convergence of the difference between $\frac{2g-2}{n}$ and the varying defect $1-\sum_i\frac{1}{s_i}$ to zero. `Moving.finite_markings` gives finiteness of the labelled triples in bounded genus. The inputs include the Riemann–Hurwitz identity. They contain no assumption that fixed-letter proportions tend to zero.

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

Both sets of Lean quadratures carry their integer coefficients in the project. Lean expands the polynomials, checks the residual bound, integrates every monomial and propagates rational endpoints. The proof in Lean uses the full Legendre expansion and the chord bound for the change of variables. The paper uses rotation on a single circle and a covering argument. The letter $b$ in the Lean triangle coordinates $(b,c)$ corresponds to $\alpha$ in the paper and $c$ to $\beta$. Both arguments give the same sharp lower bound.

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
