"""Numerical evaluation of Theorem 4, not a proof of the decimal digits.

The inner rule integrates the left branch in the hyperbolic parameter.
The right branch is evaluated by the defining integrals of K_0 and K_1.
SciPy's kve removes their leading exponential. The outer rule integrates
the density and, independently, the survival function by parts.
"""
from functools import lru_cache

import numpy as np
from scipy.integrate import quad_vec
from scipy.optimize import brentq
from scipy.special import expi, kve, exp1

a0 = brentq(lambda a: a * expi(a) * np.exp(-a) - 1, 1, 2, xtol=1.e-15)


@lru_cache(None)
def nodes(n):
    x, weights = np.polynomial.legendre.leggauss(n)
    return (x + 1) / 2, weights / 2


def sweep(b, n):
    if b == 0:
        return a0, 0., 1., 0.
    k0, k1 = kve(0, b), kve(1, b)
    y, weights = nodes(n)

    def pieces(p):
        # t=arcosh(1+p/b). Subtracting cosh values loses accuracy near p=0.
        t = 2 * np.arcsinh(np.sqrt(p/(2*b)))
        x = p - 2*b * np.sinh(t*y/2)**2
        left = t * weights * np.exp(-x)
        right = np.exp(-2*b-p)
        return left @ x - right*((b+p)*k0 + b*k1), left.sum() - right*k0

    scale = np.exp(-b)
    p = scale * brentq(lambda z: pieces(z*scale)[0], 0, 6*(b+1)**.75, xtol=1.e-14)
    a = p+b
    _, W = pieces(p)
    k = np.sqrt(p*(p+2*b))
    u = (k/W - k*k)/b
    C = (a+k*k)*W - k
    return a, u, C, b*W*(1-u*u)


def verify(n, cutoff):
    s = np.array([.05, .5, 1., 3., 10.])

    def readings(b):
        a, u, C, w = sweep(b,n)
        assert b < a and 0 < u < 1 and w > 0
        # Mass, two moments, reciprocal, derivative of -1/a, L², transforms.
        return np.r_[w, a*w, w*(a*a+b*b/2), w/a, C*u/a**2,
                     w*(a*a-b*b)/4, w/np.sqrt((s+a)**2-b*b)]

    vals, _ = quad_vec(readings, 0, cutoff, epsabs=2e-11, epsrel=2e-11,
                       points=[.05,.5,1,2,4,8,12])
    np.testing.assert_allclose(vals[:3], [1,2,6], rtol=0, atol=3e-9)
    np.testing.assert_allclose(vals[6:], 1-s*np.exp(s)*exp1(s), rtol=0, atol=3e-10)
    assert abs(vals[3] - (1/a0-vals[4])) < 3e-11
    value = 8 - 6*vals[3]
    assert abs(value - 4.765578612865) < 3e-10
    print(f"order {n:3}, cutoff {cutoff}, max fourth moment {value:.12f}, "
          f"deficit {5-value:.12f}, min squared angular momentum {vals[5]:.12f}")


if __name__ == "__main__":
    print(f"initial centre {a0:.12f}")
    for order, limit in [(56, 20), (90, 22), (120, 24)]:
        verify(order, limit)
