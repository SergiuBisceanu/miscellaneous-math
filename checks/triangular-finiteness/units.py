"""A stress test of the diagonal-unit averaging argument in §4.

Check square-root fibres and all relevant precision losses.  The uniform
coefficient is proved in the paper.  These checks do not prove the estimate.
"""
from fractions import Fraction
from itertools import product

def test(label, q, e, zero, one, elements, mul, neg, add, val):
    assert len(elements) == q**e
    units = [u for u in elements if not val(u)]
    assert len(units) == (q-1)*q**(e-1)
    assert val(zero) == e
    square = {u: mul(u,u) for u in units}
    # All pairs of units, all precisions, including a zero product
    largest = [0]*(e+1)
    for u in units:
        counts = [0]*(e+1)
        for v in units:
            diff = add(u,neg(v))
            plus = add(u,v)
            d = add(square[u],neg(square[v]))
            assert mul(diff,plus) == d
            assert val(d) == min(e,val(diff)+val(plus))
            assert 2*max(val(diff),val(plus)) >= val(d)
            counts[val(d)] += 1
        for tau in range(e,0,-1):
            largest[tau] = max(largest[tau], counts[tau])
            assert counts[tau] * q**((tau+1)//2) <= 4*len(units)
            counts[tau-1] += counts[tau]
    for h,v in product(range(e),range(e+1)):
        tau = min(v,e-h)
        assert h+tau <= min(e,3*h+v)
        assert min(e,3*h+v) <= 3*h+tau
    # Include tau=0, sum over all attainable positive tau.
    for k in range(1,e+1):
        factor = 2+sum(Fraction(2*largest[t]*q**t, len(units)*q**(k-1))
                       for t in range(1,min(2*(k-1),e)+1))
        assert factor < 30
    print(label, "unit count",len(units),"peak counts by precision",largest[1:])

def valuation(p,e,x):
    if not x:return e
    i=0
    while x%p==0: i+=1;x//=p
    return i

for p,e in [(2,9),(3,5),(5,4)]:
    N=p**e
    test(f"Z/{N}",p,e,0,1,range(N),lambda x,y:x*y%N,lambda x:(-x)%N,
         lambda x,y:(x+y)%N, lambda x:valuation(p,e,x))

# Both ramified and unramified quadratic dyadic quotients
for ram in [True, False]:
    n=16
    def mul(x,y):
        a,b=x;c,d=y
        if ram: return ((a*c+2*b*d)%n,(a*d+b*c)%n)
        return ((a*c-b*d)%n,(a*d+b*c-b*d)%n)
    def val(x):
        a,b=(valuation(2,4,t) for t in x)
        return min(2*a,2*b+1) if ram else min(a,b)
    test("Z2[sqrt(2)]/(16)" if ram else "GR(16,2)",2 if ram else 4,
         8 if ram else 4,(0,0),(1,0),list(product(range(n),repeat=2)),mul,
         lambda x:tuple(-t%n for t in x),
         lambda x,y:tuple((s+t)%n for s,t in zip(x,y)),val)

# A ring where many more square roots coalesce
def polys(x,y):
    out=0
    while y:
        if y&1:out ^= x
        x<<=1;y>>=1
    return out&511
test("F2[u]/(u^9)",2,9,0,1,range(512),polys,lambda x:x,lambda x,y:x^y,
     lambda x:valuation(2,9,x))

# The analytic uniform bound 2 + 8/(1-1/sqrt(2)) < 30
assert 2*20**2 > 28**2
assert 72*6**2*3**5 == 629856
assert 629856*5**14 < 2**53
assert 168**15 < 2**111 and 168**3 > 504*84
print("Unit and scalar precision tests passed.")
