# Miscellaneous mathematics

Sergiu Alexandru Bîsceanu · [@SergiuBisceanu](https://github.com/SergiuBisceanu)

## [Two icosahedra and twenty-four rotations](papers/two-icosahedra/paper.pdf)

Turn an icosahedron about a general axis. How often do its old and new positions determine a null spinor? If we allow complex angles, the answer is nine pairs of inverse rotations.

[Dunajski and Penrose](https://arxiv.org/pdf/1504.07998#page=8) asked how to see nullity in the geometry of the icosahedra. The first page gives a test by tangency. The rest of the note follows the common cubic as one icosahedron moves. Its squared norm gives the degree-24 invariant of [Calvo, Huizenga and Szemberg](https://arxiv.org/pdf/2507.11888#page=9). Where the two icosahedra coincide, the tangent cone recovers Bring’s curve.

[PDF](papers/two-icosahedra/paper.pdf) · [LaTeX](papers/two-icosahedra/paper.tex) · [Illustrations](papers/two-icosahedra/figures)

### Reproducing the examples

Run `make papers` with Tectonic to build the note. The two vector figures are included. To redraw them, run `make figures` with Python 3, SymPy, NumPy and ReportLab installed.

Run `make check` with Python 3 and SymPy (tested with 1.14). Set `PYTHON` to choose an interpreter. The scripts use assertions, so leave Python optimisation off.

* [Three line sections](checks/pencils.py) computes the determinant over $\mathbb Q(\sqrt{5})$ for each line in the last figure. It checks that the 24, 24 and 18 residual roots are simple, that every matrix is invertible there and that no two sets share an axis. The plotting code alone approximates these roots.
* [An independent comparison](checks/chs_check.py) reconstructs the invariant from the authors’ appendix and compares it with the determinant on a degree-36 interpolation simplex of 9,139 points. This check is over $\mathbb F_{10009}$. The proof over $\mathbb C$ is on pages 3 and 4.
