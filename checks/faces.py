"""Exact face values, sextic invariant and first variation for the five coverings."""

from itertools import combinations, permutations
from math import comb, prod

from sympy import I, Matrix, expand, eye, symbols

from pencils import axes, phi


x, y, z, t = symbols("x y z t")
X = Matrix([x, y, z])


def at(f, v):
    return expand(f.xreplace(dict(zip(X, v))))


# Rotate the three coordinate planes about the first vertex axis.
R = Matrix([[phi - 1, -phi, 1], [phi, 1, phi - 1], [-1, phi - 1, phi]]) / 2
assert (R.T * R).applyfunc(expand) == eye(3) and R.det().expand() == 1
assert (R * axes[0]).applyfunc(expand) == axes[0]
q, p = [], X
for _ in range(5):
    q.append(expand(prod(p)))
    p = (R.T * p).applyfunc(expand)
assert p == X and expand(sum(q)) == 0
assert all(at(f, a) == 0 for f in q for a in axes)

# Adjacent vertices have dot product phi. Dividing their sum by phi²
# gives a face normal of squared length three.
vertices = axes + [-a for a in axes]
faces = [
    ((2 - phi) * (a + b + c)).applyfunc(expand)
    for a, b, c in combinations(vertices, 3)
    if all(expand(u.dot(v) - phi) == 0 for u, v in [(a, b), (a, c), (b, c)])
]
assert len(faces) == 20 and all(expand(d.dot(d)) == 3 for d in faces)
rows = [tuple(at(f, d) for f in q) for d in faces]
E = eye(5)
assert set(rows) == {tuple(E.row(i) - E.row(j)) for i, j in permutations(range(5), 2)}

# Four free coefficients. Use the binomial convention for the binary sextic.
free = symbols("c0:4")
c = (*free, -sum(free))
F = expand(sum(u * f for u, f in zip(c, q)))
psi = at(F, [1 - t**2, I * (1 + t**2), 2 * t])
A = [psi.coeff(t, j) / comb(6, j) for j in range(7)]
invariant = 2 * A[0] * A[6] - 12 * A[1] * A[5] + 30 * A[2] * A[4] - 20 * A[3]**2
assert expand(3 * invariant + 5 * sum(u**2 for u in c)) == 0
# Both antipodes occur, and F(d/√3)² = F(d)²/27.
assert expand(invariant + 9 * sum(at(F, d)**2 for d in faces) / (2 * 27)) == 0

# Rows of the differential along the rotation group at the fixed icosahedron.
grad = [F.diff(xi) for xi in X]
J = Matrix([a.cross(Matrix([at(g, a) for g in grad])).T for a in axes[:3]])
assert expand(J.det() + (25 * phi**4 / 6) * sum(u**3 for u in c)) == 0
print("All 20 ordered pairs, both invariant formulas and the derivative verified.")
print("Determinant scale for the first three unnormalised axes: -25 φ⁴/6")
