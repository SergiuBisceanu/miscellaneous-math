"""Exact checks for The volume of the stable ball in genus two.
Use Python 3.8 or newer. No downloads or nonstandard libraries.
"""
if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked.")

from fractions import Fraction as F
import independent
import jacobian
import moments
import modes
from polynomial import X


def determinant_identity():
    # Check (10) before taking any averages. The determinant and its
    # expansion have total degree at most four in alpha,beta, and degree
    # at most four in z and v separately. The triangular lattice times
    # the two five-point grids therefore determines the polynomial.
    J = jacobian.J
    assert all(i+j <= 4 and k <= 4 and h <= 4 for i,j,k,h in J)
    grid = [F(i,4) for i in range(5)]
    for x in grid:
        for y in grid:
            if x+y > 1:
                continue
            lam = (y/3, x/2+y/3, 1-x/2-2*y/3)
            for z in grid:
                for v in grid:
                    value = sum(c*x**i*y**j*z**k*v**h for (i,j,k,h),c in J.items())
                    assert value == jacobian.L**4 * independent.jac(lam,z,v), (x,y,z,v)
    print("Jacobian identity verified by interpolation at 375 points.")


def compare():
    # The intervals from moments.py, substituted into the rotation bound.
    h, H = F('.008'), F('.009')
    w, W = F('.0239'), F('.025')
    radius2 = (F('.0043')-30*h*h)*(F('.179')-30*w*w)/16
    c = F(4,3)
    assert 0 < radius2 < (F('.0035')+F(15,2)*h*w)**2
    small = c-F('1.326')-F(15,2)*H*W
    assert small > 0 and radius2 < small**2
    assert (c+F('.0035'))**2-c**2 < F('.0094')
    assert c+F('.0035') < F('1.34')

    # Pointwise phase estimates, split at b^2 = 1/5.
    a = F(7,50)
    assert 2*F('.72')**2 >= 1
    assert F('.31')*(F('1.57')*F('2.78')+4*F('.06')) < F('1.43')
    assert F('1.43')*(2*F('1.34')+F('1.43')/5) < F(17,4)
    assert F('2.15')*(1+a*a/2+F(1,5)) < F('1.326')**2+F(17,20)
    assert F('2.15') < F(17,4)

    # Jacobian comparison at the three vertices and the fifth-root remainder.
    def axial(t, z):
        C = (1-2*t)*(1+t)+9*t*t*z
        return C*(C+6*t*(2-t)*z)

    # At -a/2 the product decreases throughout the interval. Check
    # the initial slope and quadratic term, as the factors move oppositely.
    t = -a/2
    assert 18*t*t+6*t*(2-t) < 0
    assert 9*t*t*(9*t*t+6*t*(2-t)) < 0
    assert axial(a, F(1,4)) < F('1.09')
    assert axial(-a/2, F(1,4)) > F('.91')
    assert F(91,109) > F(5,6)
    assert (5-F(1,6)-F(9,20)/36)/5 == F(1157,1200)
    assert F(1157,1200)**5 < F(5,6)
    print("Scalar comparisons verified.")


def all_genera():
    a = F(1,15)
    d = F(11,20)*a*a
    u = 2*a
    assert F(1,2)+u/3+u**2/(4*(1-u)) < F(11,20)
    assert a*a/(6*d) == F(10,33)
    log_upper = sum((-1)**(n+1)*(4*a)**n/n for n in range(1,6))
    assert 4*a-4*d-log_upper > F(1,50)
    assert F(10,33)**3*F(9,7)**2/(6*(1-2*a)**2) < F(31,3000)
    assert 12*d == F(11,375)
    g = X+2
    # Subtract 27/1000 - 1/(24g), clear 3000g(2g+1)(g+2)^3.
    num = ((-88*g+60-81*g+125)*(2*g+1)*(g+2)**3
           +400*g*(g-1)*(g+2)**3 - 31*g**3*(g-1)*(2*g+1))
    assert num == (1000, 1220, 2710, 1398, 204)
    print("All-genus estimate verified.")


if __name__ == "__main__":
    primary = moments.main()
    modes.check_modes()
    compare()
    determinant_identity()
    coefficients = jacobian.certify()
    modes.intersection()
    all_genera()
    J, err = jacobian.moments()
    primary.update({k: (mid-err, mid+err) for k, mid in J.items()})
    integrals, alternative = independent.verify()
    for outer, inner in ((primary, integrals), (coefficients, alternative)):
        assert outer.keys() == inner.keys()
        for key, (lo, hi) in inner.items():
            left, right = outer[key]
            assert left <= lo <= hi <= right, key
    print("All 13 integral and 44 coefficient enclosures agree.")
