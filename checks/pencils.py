"""Three exact line sections of the null surface. Requires SymPy."""

from sympy import Matrix, Poly, Rational, expand, eye, sqrt, symbols

phi = (1 + sqrt(5)) / 2
t = symbols("t")
axes = [Matrix(v) for s in (1, -1) for v in [(0, s, phi), (s, phi, 0), (phi, 0, s)]]
m = axes[0].dot(axes[0]).expand()
b = Matrix([1, 2, 3])
d = Matrix([2, -1, 1])


def poly(p):
    return Poly(p, t, extension=sqrt(5))


def line(e):
    """Use q = 1 + e*d + t*b. The columns of R are D times the rotated coordinate vectors."""
    v = e * d + t * b
    x, y, z = v
    D = (1 + v.dot(v)).expand()
    cross = Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    R = ((2 - D) * eye(3) + 2 * v * v.T + 2 * cross).applyfunc(expand)
    assert (R.T * R - D**2 * eye(3)).applyfunc(expand) == eye(3) * 0
    return R, D


def section(e):
    """Use the first three axes. Clear denominators before taking determinants."""
    R, D = line(e)
    U = Matrix.hstack(*axes[:3])

    # Each vector has squared length m. The common Gram factor is (2*m**3)^6.
    def kernel(E, norm):
        return E.applyfunc(
            lambda a: expand(5 * expand(a) ** 3 - 3 * m**2 * norm**2 * a)
        )

    A, B = kernel(U.T * U, 1), kernel(U.T * R * U, D)
    # Schur complement of the fixed block A. Its determinant is constant.
    M = (A.det() * D**6 * A - B.T * A.adjugate() * B).applyfunc(expand)
    numerator = poly(M.det(method="domain-ge"))
    residual = numerator.exquo(poly(D**6))
    assert residual.degree() == 24
    assert residual.gcd(poly(D)).degree() == 0
    if e == 0:
        residual = residual.exquo(poly(t**6))
        assert residual.eval(0) != 0
        assert all(k[0] % 2 == 0 for k, _ in residual.terms())
    assert residual.gcd(residual.diff()).degree() == 0
    # A shared axis would make the cross product zero at a parameter value.
    for a in axes:
        for u in axes:
            xyz = [poly(c) for c in a.cross(R * u)]
            common = xyz[0].gcd(xyz[1]).gcd(xyz[2])
            assert common.gcd(residual).degree() == 0
    return residual.monic()


if __name__ == "__main__":
    for e in [Rational(1, 4), Rational(1, 32), 0]:
        f = section(e)
        print(
            f"offset {e}, degree {f.degree()}, simple roots, no singular matrices or shared axes"
        )
