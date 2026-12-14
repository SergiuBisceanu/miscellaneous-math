# Miscellaneous mathematics

Sergiu Alexandru Bîsceanu · [@SergiuBisceanu](https://github.com/SergiuBisceanu) · [MathOverflow](https://mathoverflow.net/users/470548/sergiu-alexandru-b%c3%aesceanu)

## [Two icosahedra and twenty-four rotations](papers/two-icosahedra/paper.pdf)

Turn an icosahedron about a general axis. How often do its old and new positions determine a null spinor? Allowing complex angles, the answer is nine pairs of inverse rotations.

[Dunajski and Penrose](https://arxiv.org/pdf/1504.07998#page=8) asked how to see nullity in the geometry of the icosahedra. The first page gives a test by tangency. The rest of the note follows the common cubic as one icosahedron moves. Its squared norm gives the degree-24 invariant of [Calvo, Huizenga and Szemberg](https://arxiv.org/pdf/2507.11888#page=9). Where the two icosahedra coincide, the tangent cone recovers Bring’s curve.

[PDF](papers/two-icosahedra/paper.pdf) · [LaTeX](papers/two-icosahedra/paper.tex) · [Lean](THEOREMS.md#two-icosahedra-and-twenty-four-rotations) · [Illustrations](papers/two-icosahedra/figures) · [Line sections](checks/pencils.py) · [Invariant comparison](checks/chs_check.py)

## [The volume of the stable ball in genus two](papers/stable-ball/paper.pdf)

I used to picture a long thread winding through a jungle gym. If I kept track of its turns, with signs, how far could it get on a given length of thread? On a closed surface the turns give a homology class. Allow fractions of turns per unit length and the set of possible displacements becomes a convex body, the unit ball of the stable norm.

How small can that body be? In genus two, at area one, the sharp infimum is $2\pi^2/3$. The limiting picture is a pair of equal-area flat tori joined at a point. On each torus one measures ordinary Euclidean length. To use both handles one adds the lengths. The paper gives a sharp square-root estimate for how well this rule holds near the infimum.

[PDF](papers/stable-ball/paper.pdf) · [LaTeX](papers/stable-ball/paper.tex) · [Lean](THEOREMS.md#the-volume-of-the-stable-ball-in-genus-two) · [Rational estimates](checks/verify.py) · [Independent calculation](checks/independent.py)

## Checking the proofs

The [theorem guide](THEOREMS.md) records the inputs to each certificate. Lean evaluates the contour integral and checks the explicit example directly. The general rotation count assumes the geometric construction of the pencil and its genericity conditions. The stable-ball bound assumes the geometric and analytic data of the surface.

The project pins Lean and mathlib to 4.24.0. With [Elan](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the dependence of the listed results on Lean’s axioms and prints the main statements with their hypotheses.

## Reproducing the calculations

The PDFs and vector figures are included. Run `make -B papers` with [Tectonic](https://tectonic-typesetting.github.io/) to typeset both papers.

Run `make check` with Python 3 and SymPy 1.14. The first check works over $\mathbb Q(\sqrt{5})$ and the second over $\mathbb F_{10009}$. The stable-ball checks use only the Python standard library. To regenerate the figures run `make figures` with NumPy and ReportLab installed as well. Set `PYTHON` to choose an interpreter. The scripts use assertions, so leave Python optimisation off.
