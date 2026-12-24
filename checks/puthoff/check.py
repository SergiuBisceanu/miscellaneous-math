"""Reproduce the constants and check the drawings. Standard library only.
This script does not solve the elliptic problem or verify the limiting argument.
"""
from math import asin, cos, sin, sqrt, pi, isclose, exp, acosh, acos, cosh
from pathlib import Path


def check(value, target, atol=1e-10):
    if not isclose(value, target, abs_tol=atol, rel_tol=atol):
        raise AssertionError((value, target))


def root(f, left, right):
    assert f(left) <= 0 <= f(right)
    for _ in range(72):
        mid = (left + right) / 2
        if f(mid) > 0:
            right = mid
        else:
            left = mid
    return (left + right)/2


def minimum(q):
    def W(t):
        s, c = sin(t), cos(t)
        return 2*(s-q)*c*c*t - (1+s*s-2*q*s)*(c-t*s)
    a = asin(q)
    t = root(W, 0, a) if W(a) > 0 else a
    s, c = sin(t), cos(t)
    f = (1+s*s-2*q*s)/(t*c)
    # Reconstruct a unit-capacity match from the limiting near flux.
    b = 1/f
    m = (q-s)*b
    check(c*c*b-2*s*m, c*t)
    check(m+s*b, q*b)
    return t, f


def simpson(g, a, b, n=4096):
    dx = (b-a)/n
    return dx/3*(g(a)+g(b)+sum((2+2*(i%2))*g(a+dx*i) for i in range(1,n)))


def main():
    a = root(lambda t: t*sin(t)-cos(t), 0, pi/2)
    check(sin(a), .75806016669947)
    print("critical angle %.12f, critical ratio %.12f" % (a, sin(a)))
    for q in [.7, .75, .9, .95, .99]:
        t, value = minimum(q)
        alpha = asin(q)
        sphere = cos(alpha)/alpha
        if q <= sin(a):
            check(value, sphere)
        else:
            assert value < sphere
        print("q %.2f, theta %.10f, beta %.10f, minimum %.10f, sphere %.10f"
              % (q, t, sin(t), value, sphere))
        if q == .95:
            check(t, 1.04969366077293)
            check(sin(t), .867270759365)
            check(value, .1996726047586)
            check(sphere, .249154928088)
            check(t/alpha, .83758665, 1e-5)
            check(value/sphere, .80139938, 1e-4)
    for y0, y1, d in [(1, 1, 1.44), (1, 2, 1), (.5, 2, .5), (1, 2, 2.98)]:
        z = (y0*y0+y1*y1-d*d)/(2*y0*y1)
        def poly(t):
            return (1-t)*y0**2+t*y1**2-d*d*t*(1-t)
        K = simpson(lambda t: y0*y1/poly(t), 0, 1)
        v = (acos(z)/sqrt(1-z*z) if z < 1 else
             acosh(z)/sqrt(z*z-1) if z > 1 else 1)
        check(K, v)
    # Test the central section in the ruled quadric picture.
    d = .72
    for i in range(-20, 21):
        u = d*i/20
        y = sqrt(1-d*d+u*u)
        X, W, T = (2-d*d)/(2*y), u/y, d*d/(2*y)
        check(X**2+W**2-T**2, 1)
        check(T, d*d/(2-d*d)*X)
    for t in (.1,.6,1.3):
        check(simpson(lambda z:(cos(t*z)/cos(t))**2,0,1),
              (1+sin(2*t)/(2*t))/(2*cos(t)**2))
        check(simpson(lambda z:(cosh(t)/cosh(t*z))**2,0,1),
              (exp(2*t)-exp(-2*t))/(4*t))
    check(simpson(lambda r:4*r*r*exp(-2*r),2,30,16384),13*exp(-4))
    check(simpson(lambda r:4*(r-2)**2*exp(-2*r),2,30,16384),exp(-4))
    check(simpson(lambda x:32/pi*sin(x)**6,0,pi/2),5)
    # Load 1/2 in the slab plate, with one normal and two tangential roots.
    check(.4501836/cos(.4501836), .5, 1e-7)
    for t in (.5893878, 2.1267999):
        check(t/cosh(t), .5, 1e-7)
    # Optimize the one-parameter tail bound. Integrate the clipped radial mean and
    # square directly as a separate check on the two closed forms.
    lam = root(lambda t: t-(t+2)*exp(-4/t)-1, 1., 2.)
    check(lam, 1.07423454497449)
    cut = 2/lam
    mean = (simpson(lambda r: 4*lam*r*r*exp(-2*r), 0, cut)
            + simpson(lambda r: 8*r*exp(-2*r), cut, 35, 32768))
    tail = simpson(lambda r: 4*(lam*r-2)**2*exp(-2*r), cut, 35, 32768)
    check(mean, 1.)
    check(tail, lam**2*exp(-4/lam))
    deficit = 3*(tail-(lam-1)**2)
    check(deficit, .0670642818251474)
    assert deficit > 3*exp(-4)
    print("Coulomb tail bound optimized at %.10f, deficit %.10f" % (lam, deficit))
    folder=Path(__file__).resolve().parents[2]/'papers/puthoff'
    for name in ['figures/bodies.pdf','figures/incidence.pdf','paper.pdf']:
        assert (folder/name).read_bytes().startswith(b'%PDF')
    print("Terminal response, quadric, slabs and Coulomb integrals checked.")


if __name__ == '__main__':
    main()
