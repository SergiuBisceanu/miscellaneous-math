"""Directed proof of the Jacobian estimate, in Python 3 (standard library).
Coefficients of a polynomial in b,c,z,v are kept as integers. z=y^2,
v=cos(theta)^2. Here b and c denote the triangle coordinates alpha and beta.
Only fractions, integers and exact comparisons are used.
"""
from fractions import Fraction as F
from math import comb
from polynomial import X as x, enclose
from collections import defaultdict

def add(*args):
    v = defaultdict(int)
    for p in args:
        for i, x in p.items():
            v[i] += x
    return {i:x for i,x in v.items() if x}

def scale(c, p):
    return {i:c*x for i,x in p.items()}

def mul(p, q):
    out = defaultdict(int)
    for (a,b,c,d), x in p.items():
        for (u,v,w,r), y in q.items():
            out[a+u,b+v,c+w,d+r] += x*y
    return {i:x for i,x in out.items() if x}

def sq(p):
    return mul(p, p)

one, b, c, z, v = [{tuple(int(i==j) for i in range(4)):1} for j in range(-1,4)]
D = [add(scale(-2,one),scale(2,c)),
     add(scale(-2,one),scale(3,b),scale(2,c)),
     add(scale(4,one),scale(-3,b),scale(-4,c))]
r = add(one,scale(-1,z))
ss = [mul(r,v), mul(r,add(one,scale(-1,v))), z]
X = add(*(mul(i,j) for i,j in zip(D,ss)))
Z = add(*(mul(sq(i),j) for i,j in zip(D,ss)))
d = mul(mul(D[0],D[1]),D[2])
tr = add(*(sq(i) for i in D))
assert all(x%3 == 0 for x in tr.values())
m = {i:2*x//3 for i,x in tr.items()}
# D above is 4 times D in the paper. Hence 7/200 in place of a.
L = 200
J = add(scale(L**4,one), scale(-14*L**3,X), scale(-3*49*L**2,m),
        scale(7**3*L,add(mul(add(scale(6,Z),scale(-3,m)),X),scale(4,d))),
        scale(7**4,add(scale(3,sq(Z)),scale(4,mul(X,d)))))
delta = {i:x for i,x in J.items() if i[0]+i[1]}
# Independent check of the axial specialization as polynomial in z.
UV = add(scale(93**2,one),scale(-21**2,z))
assert {i:x for i,x in J.items() if not (i[0]+i[1])} == scale(16,mul(UV,add(UV,scale(3906,r))))

def moments():
    from moments import meridian
    P, S, _, Y, T, L, U, V = meridian()
    # h = T L / (100 sqrt(2) P^3), J_* = UV / (10^8 P^8).
    # Even integrands, with |dy|/2 = 8x S / P^3 dx.
    q = T**4 * L**4 * U*V
    err = F(1, 10**11)
    I = {}
    for l in (1, 2):
        for k in range(2*l+1):
            p = 32*10**(8*l)*x*S*P**(1+8*l-4*k)*Y**(2*k)*(U*V)**(2-l)
            I[l,k] = enclose(p, q, 93**4 * 8208**2, 10**30, 356, err)
    return I, err

def certify():
    I, err = moments()
    P, radius = defaultdict(F), defaultdict(F)
    power = one
    # Average the azimuth first, then propagate the moment error with its sign.
    for l, factor in enumerate([1,-F(9,20)],1):
        power = mul(power, delta)
        avg = defaultdict(F)
        for (i,j,k,h), value in power.items():
            avg[i,j,k] += value*F(comb(2*h,h),4**h)
        for (i,j,k), value in avg.items():
            coeff = factor*value/L**(4*l)
            P[i,j] += coeff*I[l,k]
            radius[i,j] += abs(coeff)*err
    # Subtract 3K/2 + (p + 1 - m)/10000 from the mean in (11).
    cp = F(3,2)*F('.0094')+F(1,10000)
    cm = F(3,2)*F(17,8)*F(7,50)**2+F(1,10000)
    P[1,0] -= cp/2
    P[0,1] -= 2*cp/3
    P[0,0] -= cm
    for (i,j,k,h),x in m.items():
        P[i,j] += cm*x/16
    assert P[0,0] == 0
    n = 8
    assert max(i+j for i,j in P) <= n
    # Conversion uses only positive weights, so it transports both
    # centers and absolute error bounds without changing any signs.
    def bernstein(polynomial):
        return {(i, j): sum(value * F(comb(i,r)*comb(j,s),
                                      comb(n,r+s)*comb(r+s,r))
                            for (r,s),value in polynomial.items() if r<=i and s<=j)
                for i in range(n+1) for j in range(n+1-i)}

    center, error = bernstein(P), bernstein(radius)
    assert center.pop((0,0)) == error.pop((0,0)) == 0
    bounds = {k: (v-error[k], v+error[k]) for k,v in center.items()}
    assert len(bounds) == 44
    lo, hi = bounds[8,0]
    other = min(left for k,(left,_) in bounds.items() if k != (8,0))
    assert F(1,1000) < lo <= hi < other
    print("All 44 nonzero coefficients exceed 1/1000.")
    print("Unique minimum at (8,0) between", int(lo*10**10), "and",
          int(hi*10**10)+1, "in units of 10^-10.")
    return bounds


if __name__ == "__main__":
    certify()
