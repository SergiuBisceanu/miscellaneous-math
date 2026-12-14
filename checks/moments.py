"""Spherical moments, energies and the polar cap. Sections 6 and 10."""
from fractions import Fraction as F
from polynomial import X as x, enclose


def meridian():
    # y = cos(4 arctan x) = Y/P^2, r = sin(4 arctan x) = R/P^2.
    P, S = 1+x**2, 1-x**2
    R, Y, T = 4*x*S, S**2-4*x**2, S+2*x
    L = 114*P**2-21*R
    U, V = 8208*P**4+441*R**2, 8208*P**4+4347*R**2
    return P, S, R, Y, T, L, U, V


def profiles():
    P, S, R, Y, T, L, U, V = meridian()
    D, Z = L-42*T**2, 3*Y**2-P**4
    W = 4*R*(441*V+4347*U)*T**2*L - 5*D*U*V
    # T >= 1, L >= 93 since R <= P^2. The two coefficients
    # each have a factor sqrt(2) removed.
    yield 8*x*S*T*L*Z, 400*P**10, 400
    yield 1600*x*S*U*V*Z, T**5*L**5, 93**5
    yield 16*x*S*Y**2*D**2, 160000*P**9*T**2, 160000
    yield 640000*x*S*Y**2*P**11*W**2, T**14*L**12, 93**12
    yield 2560000*x*S*P**11*U**2*V**2, T**10*L**10, 93**10


def cap():
    # Square w at the three endpoints of the secants. No square roots.
    for r,lim in [(0,'1.98'), (F(1,5),'1.55'), (1,'1.57')]:
        J = (F('.8208')+F('.0441')*r*r)*(F('.8208')+F('.4347')*r*r)
        h2 = F(1,2)*(1+r)*(F('1.14')-F('.21')*r)**2
        assert J*J < F(lim)**2*h2**5
    assert 2 - F('.2')**2 >= F('1.4')**2
    assert F('1.98')-F('1.57') <= F('.42')
    assert (F('1.98')-F('1.55'))*5*F('1.4') >= 3
    assert F('.42')**2/3 < F('.06')
    print("Polar cap and inverse-amplitude cost verified.")


def main():
    root = F('1.4142135'), F('1.4142136')
    assert root[0]**2 < 2 < root[1]**2
    bounds = [('-0.009','-0.008'), ('-0.025','-0.0239'), ('0','0.0043'),
              ('0','0.179'), ('0','2.15')]
    error = F(1,10**7)
    intervals = {}
    for i, (p,q,d) in enumerate(profiles()):
        m = enclose(p, q, d, 10**30, 356, error)
        factors = root if i in (0,1) else (1,)
        ends = [r*t for r in factors for t in (m-error,m+error)]
        lo, hi = map(F, bounds[i])
        assert lo < min(ends) <= max(ends) < hi
        key = ('h2','w2','Dh','Dw','w2mean')[i]
        intervals[key] = min(ends), max(ends)
        print(key, float(min(ends)), float(max(ends)))
    cap()
    return intervals


if __name__ == "__main__":
    main()
