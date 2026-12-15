"""Independent order and determinant test for the degree-four family."""
from math import isqrt
from itertools import count
from fractions import Fraction as F
def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def example(r,j):
    q=next(l for l in count(7) if l%8==[5,1][j] and l%r==[1,r-1][j] and prime(l))
    def mul(X,Y):
        a,b,c,d=X; l,m,n,o=Y
        return tuple(v%q for v in (a*l+b*n,a*m+b*o,c*l+d*n,c*m+d*o))
    def det(X): return (X[0]*X[3]-X[1]*X[2])%q
    def order(X):
        T=X
        for i in range(1,q+2):
            if T[1]==T[2]==0 and T[0]==T[3]: return i
            T=mul(T,X)
        raise ValueError(T)
    def nonsq(X):
        assert det(X)
        return int(pow(det(X),(q-1)//2,q)==q-1)
    # Choose representatives with trace 1 for projective orders 4 and 2r.
    d=pow(2,-1,q)
    B=(0,-d%q,1,1)
    e=next(y for y in range(1,q) if order((0,-y%q,1,1))==2*r)
    def candidates():
        for a in range(q):
            for c in range(q):
                X=(a,(d*c+a-1)%q,c,(1-a)%q)
                if det(X)==e:yield X
    C=next(candidates())
    A=mul(B,C)
    assert [order(x) for x in [A,B,C]]==[2,4,2*r] and order(mul(A,mul(B,C)))==1
    assert [nonsq(x) for x in (A,B,C)]==[[1,1,0],[1,0,1]][j]
    basis={}
    for v in [(1,0,0,1),B,C,A]:
        for i in range(4):
            if not v[i]: continue
            if i not in basis:
                basis[i]=[x*pow(v[i],-1,q)%q for x in v];break
            v=tuple((a-v[i]*b)%q for a,b in zip(v,basis[i]))
    assert len(basis)==4
    return q
for r in [7,11,13,17,19,23,29,31]:
    assert F(1,4)-F(1,2*r)<2*(F(1,6)-F(1,2*r))
    print("r =",r,"residue primes",example(r,0),example(r,1),"nonsquare columns 110,101")
for q in (29,43,71,113,127,197):
    assert prime(q) and q%14==1
    n=q*(q+1)//2
    f2=(q+1)//2; f3=int(q%3==1); f7=1
    g=1+(F(n,42)-F(f2,2)-F(2*f3,3)-F(6*f7,7))/2
    assert g.denominator==1 and F(n,42)-(2*g-2)>=F(q+1,4)
    print("Hurwitz pairs q =",q,"degree",n,"genus",g)
assert 72*36*3**5==629856 and 629856*5**14 < 2**53
assert 168**3>504*84
print('New density constant and cutoff checked.')
