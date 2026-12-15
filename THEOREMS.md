# Theorem guide

## Reproduce the checks

Use Lean and mathlib v4.24.0, pinned in this directory. From here run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads mathlib's compiled cache. The proofs use no Python, external solvers, added axioms, admissions or native decision procedures. The larger integer calculations use `decide +kernel`. [Audit.lean](Audit.lean) prints the main types, key structures of hypotheses and the axiom dependencies. It fails if a listed theorem depends on any axiom outside `propext`, `Classical.choice` or `Quot.sound`. A clean axiom report does not discharge a theorem's hypotheses.

Use `make audit` to repeat the build and audit. To typeset all papers run `make -B papers` with [Tectonic](https://tectonic-typesetting.github.io/). The PDFs and vector figures are included.

Run `make check` with Python 3 and SymPy 1.14. The stable-ball checks use only the standard library. To redraw the [figures](papers/two-icosahedra/figures) run `make figures` with NumPy and ReportLab installed as well. Set `PYTHON` to select an interpreter and leave Python optimisation off so the assertions run.

For the two triangular papers, `lake build FourteenCovers TriangularFiniteness` builds just their modules and dependencies. The audit covers 65 named theorems for the first paper and 140 for the second. These are partial formalizations. The tables below distinguish conclusions checked by the kernel from inputs proved in the papers.

Run `python3 -B checks/triangular.py` with Python 3.10 or later to repeat the 20 calculations and drawing scripts in a temporary directory. They compare the recorded output, regenerate six figures byte for byte and independently check the seventh-power diagram. The optional `make check-mixed` uses C++17 for 230,713,344 triple products over three additional finite rings. These finite tests are separate from the Lean proofs.

<a id="fourteen-covers"></a>

## Fourteen covers from Klein’s icosahedron

[Paper](papers/fourteen-covers/paper.pdf) · [TeX](papers/fourteen-covers/paper.tex) · [Lean imports](FourteenCovers.lean) · [Calculations](checks/fourteen-covers)

Put two opposite vertices at the poles. In $I(z^7)$ there are two cycles of length $35$ and seventy of length five above the vertex value. Thus the third order is $35$. At a residue prime above seven it is only five. This is the distinction between the **whole ideal** condition after (1.5) in [Duque-Rosero and Voight](https://arxiv.org/pdf/2203.08593v2#page=3) and their [earlier Definition 2.8](https://arxiv.org/pdf/2203.08593v1#page=6). The counterexamples count covers over the ordered line. The paper does not claim that their underlying complex source curves are distinct.

Start with [§§14–17 in Lean](FourteenCovers/AllLevels.lean). In the namespace `FourteenCovers.AllLevels`, `sphere_iff` works at arbitrary finite depth at least two. On the left is genus zero for the original stabilizer. On the right are three conditions.

1. Every ordinary block acts trivially.
2. The projected stabilizer contains the kernel $P_2$ of reduction to the square.
3. It contains $P_1$, or the first-layer quotient has rank one and two branch orbits survive.

The proof passes to the square by genus monotonicity and uses commutators to come back up. `factors` puts the square kernel in the kernel of the entire permutation action. Without an icosahedral block, `no_exception` forces the full stabilizer. In the paper, any shallower level can first be enlarged to include the square.

| Part | Checked in Lean | Supplied by the paper |
|---|---|---|
| §§4–6 | [Residual](FourteenCovers/Residual.lean) derives the fifth power from the quadratic relation and the order $5p$ from the residual and fifth-power orders. | The order and trace fields, the local uniformizer, the actual reductions, the two characters and their identification with the six axes. |
| §§7–12 | [Spheres](FourteenCovers/Spheres.lean) proves the criterion $b=2$ in the nonresidual case and the gap $2g\ge p-1$ otherwise. Equality is characterized by $r=1$, $b=4$, $d=2$. | `SphereData` includes both Riemann–Hurwitz formulas, parity, fixed-point estimates, restrictions on the quotient group and the involution count. |
| §§10, 12 | [SpheresCount](FourteenCovers/SpheresCount.lean) checks the finite signed permutations, cyclic kernels, eligible supports, reversals and the fourteen rows by kernel reduction. [SpheresSlopes](FourteenCovers/SpheresSlopes.lean) counts the slope parameters for every prime $p\ge7$, giving $\frac{7p-1}{2}$. | The correspondence between covers up to isomorphism and these parameter sets, including the reduction to the candidate kernels. The table counts a specified model. |
| §§13–14 | [Lifting](FourteenCovers/Lifting.lean) and [AllLevels](FourteenCovers/AllLevels.lean) prove the signed non-eigenvector test, the bracket decomposition and the lifting argument. | `Axes`, `Filtration` and `SquareData` require the signed rotation representation, the first-layer basis, the coefficient laws and the branch data. Fullness of the first layer is an input. |
| §§15–17 | [AllLevels](FourteenCovers/AllLevels.lean) derives the cycle obstruction from fixed-letter bounds, eliminates the indicated blocks and accounts for the common sign. [Residual](FourteenCovers/Residual.lean) includes the equality case at $(q,r)=(25,13)$. | The arithmetic decomposition, existence of supported subgroups, the class and subgroup estimates, genus monotonicity and Klein’s residual sphere. |

For a shorter route to the example in §1, see [Powers](FourteenCovers/Powers.lean). Given a full first layer and the commutator laws, `Lifting.Filtration.abelian_square` shows that every homomorphism from the principal group to an abelian group kills $P_2$. In characteristic $p$ on the coefficient ring, `prime_obstruction` forces the order of every nontrivial image element to be $p$. The paper explains why a congruence realization of $I(z^m)$ would supply such an element of order $m$.

Minimality among arbitrary ideals, the geometric identification of the fourteen maps, their fields of moduli and descent, and the interpretation of admissibility are proved or discussed in the text. The Lean results do not construct the triangle group reductions from number fields.

<a id="triangular-finiteness"></a>

## Finiteness for two classes of triangular modular covers

[Paper](papers/triangular-finiteness/paper.pdf) · [TeX](papers/triangular-finiteness/paper.tex) · [Lean imports](TriangularFiniteness.lean) · [Calculations](checks/triangular-finiteness)

All names here are in `TriangularFiniteness`. The two results have separate hypotheses. A primewise order condition can hold without knowing the image at higher powers. A full product can contain a coordinate where an order drops.

### Theorem A and the recurring maps

[Retained](TriangularFiniteness/Retained.lean) starts with a family of finite permutation triples, their periods and Riemann–Hurwitz. `Retained.Inputs` requires three estimates from §§7–12.

* A sufficiently large moving block makes all the relevant nontrivial powers fix an arbitrarily small proportion.
* With the moving block sizes bounded, the signatures are bounded once the degrees are large enough.
* For a given block cutoff, signature, generator and power, the fixed proportion tends to zero with degree.

`uniform_powers` makes the last estimate uniform in the signature and exponent. `asymptotic` proves convergence of $\frac{2g-2}{n}$ to the varying defect $1-\sum_i\frac{1}{s_i}$ in the sense that their difference tends to zero. `degree_bound` and `finite_markings` bound the degree and prove finiteness of the labelled permutation triples in bounded genus.

Two supporting arguments for the third input have their own certificates. [Tangent](TriangularFiniteness/Tangent.lean) proves the translated commutator identity and derivative, the positive-measure thinning and open-stabilizer arguments, and `tangent_full_of_sequences` under the stated irreducibility, covariance and realization hypotheses. [Layers](TriangularFiniteness/Layers.lean) proves stabilization, saturation and propagation from one layer. `Coefficients.uniform_index` uses coefficient extraction, convergence of finite images and equality of rational spans expressed by clearing powers of the prime. The paper supplies the compact group and limiting subgroup, irreducibility of the projections and the passage from these lemmas to the arithmetic family. The moving-block and bounded-quotient arguments remain in the paper.

[Recurring](TriangularFiniteness/Recurring.lean) classifies transitive triples of involutions allowing the identity, with product one. `Triple.classification` gives a unique model up to relabelling. The five models have degrees $1,2,2,2,4$. Reduction to exponent two and realization for infinitely many maximal signatures use §15 of the paper. The genus-fourteen example in §16 concerns Theorem B.

### Theorem B from the local action to the genus

Start with [Chain](TriangularFiniteness/Chain.lean). `Chain.genus_bound` gives, uniformly in the chain, for each $\epsilon>0$ a constant $B>0$ such that

$$
2g-2\ge\frac{n}{42}-B n^{\frac{4}{5}+\epsilon}.
$$

`Chain.degree_bound` gives $n\le\max\{2^{2^{226}},168(g-1)\}$ and `Chain.finite_markings` gives finiteness in bounded genus. The effective constant is far too large for enumeration.

| Stage | What the proof checks |
|---|---|
| [Action](TriangularFiniteness/Action.lean) | `Local.Depth.Orbit.fixed_bound` starts with a transitive determinant-one action with a fixed origin and the twisting automorphism induced by $T$. It derives the sampling identity, the stabilizer index estimate, invariance of scalar depth and the bound $m\delta^5\le629856q^{7h}$. |
| [Success](TriangularFiniteness/Success.lean) and [Exclusions](TriangularFiniteness/Exclusions.lean) | Choose among three changes of basis, average over triangular translations, remove at most one class for $x$ and three for $z$ and count the surviving triples. |
| [Local](TriangularFiniteness/Local.lean), [LocalCount](TriangularFiniteness/LocalCount.lean) and [Average](TriangularFiniteness/Average.lean) | Multiply using the adjugate, recover the differences, bound the two root classes, count units at each available precision and sum the fibres. The truncated valuation and ball-size laws are listed in `Local.Depth`. |
| [Chain](TriangularFiniteness/Chain.lean) | Equivariant projections of finite sets give a product of degrees. The proof sums actual fixed-letter counts over fixed fibres. For a missed order with a fixed letter, `Realized` supplies an orbit with those counts, the residue size and the depth condition. Lean derives the local inequality. |
| [GlobalCycles](TriangularFiniteness/GlobalCycles.lean), [GlobalOrbits](TriangularFiniteness/GlobalOrbits.lean) and [Global](TriangularFiniteness/Global.lean) | Prove cycle averaging, the hyperbolic defect gap, the pair and orbit counting lemmas, multiplicative fixed-point decay, the weighted choice of three orders and both global bounds. |

The paper constructs the chain from the product inclusions. The chain takes the local realizations, uniform projection sizes, the last size at most four, the bounds on repeated residue sizes and orbit sizes, hyperbolicity at large steps and Riemann–Hurwitz as inputs. Instantiating these data and the valuation laws for the concrete groups remains outside the certificate. The examples establishing sharpness also belong to the paper.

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
