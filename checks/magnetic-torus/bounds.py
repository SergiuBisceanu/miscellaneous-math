"""Certify the plotted branch for M=9, epsilon=.28, 0<r<=.35.
All tests are strict interval comparisons with python-flint.
"""
from flint import arb, acb, ctx
ctx.prec = 144
one = arb(1)
r = arb(35)/100
lo, hi = one-r, one+r
u = r/lo.sqrt()

# At u=u_max, integrate F and L=-uF' against decreasing sqrt(1-s^2/4).
# The two positive measures have primitives 2(asinh(s/u)-v) and 2v^3,
# with v=s/sqrt(s^2+u^2). Right/left endpoints give lower/upper sums.
N = 1024
F0 = F1 = L0 = L1 = A = B = arb(0)
w = one
for j in range(1, N+1):
    s = 2*arb(j)/N
    v = s/(s*s+u*u).sqrt()
    a, b = 2*((s/u).asinh()-v), 2*v**3
    z = (one-s*s/4).sqrt()
    F0, F1 = F0+z*(a-A), F1+w*(a-A)
    L0, L1 = L0+z*(b-B), L1+w*(b-B)
    A, B, w = a, b, z
print("Riemann sums for F at u_max:", F0, F1)
print("Riemann sums for L at u_max:", L0, L1)
assert 2 < F0 and F1 < arb(201)/100
assert arb(171)/100 < L0 and L1 < 2

# Both F and L decrease with u (scale s=uv for L).
# rho<=1: (1-rho)F+(1+rho)L > 3.42. Bound 18 rho^(3/2)(1-rho).
# rho>=1: the only positive term of r Psi_r is <= r asinh(2 sqrt(hi)/r).
a = (2*hi.sqrt()/r).asinh()
assert 18*lo*lo.sqrt()*r < arb(331)/100
assert r*a < arb(91)/100
# On r=.35, Psi decreases with rho. Its maximum is at rho=lo.
assert (a+1)/lo.sqrt() < arb(446)/100 < 9*lo
upper = lo.sqrt()*arb(201)/100 - 9*lo**2/2
print("Upper bound for Psi at r=.35:", upper)
assert upper < -arb(28)/100

# Independent evaluation via complete elliptic integrals, parameter h.
d = (4+u*u).sqrt()
h = 4/(d*d)
K, E = acb(h).elliptic_k().real, acb(h).elliptic_e().real
F, L = d*((2-h)*K-2*E), d*((2-h)*E-2*(1-h)*K)
assert F0 < F < F1 and L0 < L < L1
print("Elliptic check of F, L:", F, L)
print("Maximum Psi at r=.35:", lo.sqrt()*F-9*lo**2/2)
