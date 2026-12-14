"""Small univariate polynomials over the rationals, coefficients in ascending order."""
from fractions import Fraction as F
from math import comb


class Poly(tuple):
    def __new__(cls, coeffs):
        if isinstance(coeffs, (int, F)):
            coeffs = [coeffs]
        a = list(map(F, coeffs))
        while len(a) > 1 and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def __add__(self, other):
        b = Poly(other)
        a = [F(0)] * max(len(self), len(b))
        for p in (self, b):
            for i, t in enumerate(p):
                a[i] += t
        return Poly(a)

    __radd__ = __add__

    def __neg__(self):
        return Poly(-t for t in self)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        b = Poly(other)
        a = [F(0)] * (len(self)+len(b)-1)
        for i, t in enumerate(self):
            for j, u in enumerate(b):
                a[i+j] += t*u
        return Poly(a)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = Poly(1)
        for _ in range(n):
            out = out * self
        return out

    def integral(self, x=1):
        return sum(t*x**(i+1)/(i+1) for i,t in enumerate(self))

    def affine(self, a, b):
        """Substitute a + b*x."""
        out = Poly(0)
        for t in reversed(self):
            out = out * Poly([a, b]) + t
        return out


X = Poly([0, 1])


def enclose(p, q, floor, scale, degree, error):
    """Mean of p/q on [0,1] given a proved positive lower bound for q.

    After x=(1+t)/2 approximate by a polynomial c/scale. The residual
    certifies the enclosure independently of any convergence estimate.
    """
    assert floor > 0
    # On [0,1] the Bernstein coefficients of q bound it from below.
    n = len(q)-1
    for i in range(n+1):
        assert sum(q[j]*F(comb(i,j), comb(n,j)) for j in range(i+1)) >= floor
    p, q = (f.affine(F(1,2), F(1,2)) for f in (p, q))
    c = []
    for i in range(degree+1):
        a = scale*p[i] if i < len(p) else F(0)
        a -= sum(q[j]*c[i-j] for j in range(1, min(i+1, len(q))))
        c.append(round(a/q[0]))
    residual = scale*p - q*Poly(c)
    assert sum(map(abs, residual)) <= error * scale * floor
    return sum(F(c[i], scale*(i+1)) for i in range(0, len(c), 2))
