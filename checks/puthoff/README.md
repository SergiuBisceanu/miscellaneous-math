# Three questions about charge and the vacuum

[Paper and plates](../../papers/puthoff) · [Theorem guide](../../THEOREMS.md#puthoff)

From the repository root run

```sh
make check-puthoff
make replay-puthoff
```

The Python checks in the make target need only the standard library. They reproduce the transition, the sample angles, the ratios in the drawings, the quadric section, and selected integrals. These are consistency checks. The Lean replay checks the mathematical statements listed in the theorem guide.

The plates are already included. To redraw the orthographic projections run `python3 -B checks/puthoff/draw.py` with NumPy, SciPy, Matplotlib and a C++17 compiler. The script reuses the depth buffer in [mesh.cpp](../magnetic-torus/mesh.cpp). The build was tested with NumPy 2.5.5, SciPy 1.18.1 and Matplotlib 3.11.2. The conductor drawings illustrate shapes at independent scales. The quadric drawings use the two families of straight rulings. The red section corresponds to equal unit endpoint values of y and opposite potentials of magnitude 0.72.

The remaining figures are typeset directly in TikZ. Run `make -B papers/puthoff/paper.pdf` with Tectonic to rebuild the paper.

## The exact Kepler bound

Run `python3 -B checks/puthoff/sharp.py` with NumPy and SciPy to evaluate Theorem 4. The script changes the quadrature order and cutoff, integrates the objective both directly and by parts, and checks the mass, two moments and five Stieltjes transform values against the radial law. The common estimates are 4.765578612865 for the maximum fourth momentum moment and 0.302274554426 for the minimum mean squared angular momentum. The printed decimals are numerical estimates. The exact answer is the integral in the paper.

The old 0.0670642818 is the best deficit from the tail calculation alone. It remains in the first script as a check on the force inequality in §21.
