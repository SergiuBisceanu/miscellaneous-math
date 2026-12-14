"""Polynomial estimates for the reflected cubic and intersection (§§6, 8)."""
from fractions import Fraction as F
from polynomial import X as x

t = x**2
profiles = (4*t*(2-3*t)**2, 4*(1-t)*(1-3*t)**2,
            12*t*(1-t)**2, 12*t**2*(1-t))
root = F(99,70)


def check_modes():
    assert root**2 > 2
    chord = F(25,18)*(1-t) + F(50,57)*t
    for p in profiles:
        assert (root*p*chord).integral() < F('2.78')
    # For r <= 1 use A(1) = 4/pi < 1.28. For r >= 1 use reciprocity.
    r = 1+x
    assert 100*r*(1+F('.31')*r**2-r)-28 == (3*x-1)**2*(3*x+1)+4*x**3+2*(x-1)**2
    print("Inverse-amplitude integrals and circle identity verified.")


def intersection():
    f = F(3,5)*root*x*(1+t)   # upper bound only
    f2 = F(18,25)*t*(1+t)**2
    inv = 1-F(3,4)*t+F(1,4)*t**2
    assert (1+t)*inv == 1+F(1,4)*t*(1-t)**2
    lines = [(F(1,4), F(29,32), F(3,4)), (F(1,2), F(11,12), F(9,16))]
    for h, intercept, slope in lines:
        def head(p):
            return p.integral(h/2)

        def tail(p):
            return p.integral()-head(p)

        assert head((h*h+f2)*x)/h + tail(2*x*f) < intercept
        for p in profiles:
            assert head(x*p)/h + F(31,60)*root*tail(p*inv) < slope

    def majorant(s):
        return F(29,32)**2 + F(7,5)*s

    ends = [0, F(1,16), F(1,2)]
    for i, (_, intercept, slope) in enumerate(lines):
        for s in ends[i:i+2]:
            assert (intercept+slope*s)**2 <= majorant(s)
    assert (2*x*f2).integral() == F(51,50)
    assert F(51,50)+ends[-1] < majorant(ends[-1])
    assert F(1,5)**2/2 == F(1,50)
    assert majorant(F(1,50)) < F(17,20)
    print("Intersection estimate verified. KVol is at least", 1/majorant(F(1,50)))


if __name__ == "__main__":
    check_modes()
    intersection()
