"""Checks for §§14-17. All calculations use prime fields or rational arithmetic."""
from fractions import Fraction as F
from itertools import product,combinations,permutations
from math import gcd
from collections import Counter

def cross(x,y):
    # Coefficients of [[a,b],[c,-a]] in the (H,E,F) basis.
    a,b,c=x
    d,e,f=y
    return (b*f-c*e,2*(a*e-d*b),2*(c*d-a*f))

def rank(rows,p):
    piv={}
    for row in rows:
        a=[x%p for x in row]
        for j in range(len(a)):
            if not a[j]: continue
            if j in piv:
                a=[(x-a[j]*y)%p for x,y in zip(a,piv[j])]
            else:
                piv[j]=[x*pow(a[j],-1,p)%p for x in a]
                break
    return len(piv)

def plane(f,p):
    i=next(j for j,v in enumerate(f) if v)
    for j in range(len(f)):
        if j==i: continue
        x=[0]*len(f)
        x[j]=f[i]
        x[i]=-f[j]
        yield tuple(x)

for p in (7,11,13,19):
    standard=((1,0,0),(0,1,0),(0,0,1))
    planes=[(0,0,1)]+[(0,1,a) for a in range(p)]+[(1,a,b) for a,b in product(range(p),repeat=2)]
    for f in planes:
        assert rank((cross(x,y) for x in plane(f,p) for y in standard),p)==3
    print('p =',p,'planes with [plane, sl2] = sl2:',len(planes))
    if p==7:
        # Scalar multiples of either coordinate are immaterial to the rank.
        for f,g in product(planes,repeat=2):
            assert rank((cross(x[:3],y[:3])+cross(x[3:],y[3:]) for x,y in combinations(plane(f+g,p),2)),p)==6
        print('Mixed pairs in two copies:',len(planes)**2)

def orders(q):
    return [r for r in range(7,q+2) if gcd(r,30)==1
            and any(((q+a)//gcd(2,q-1))%r==0 for a in (-1,1))]
assert [orders(q) for q in (5,25,125)]==[[],[13],[7,31]]
assert F(13,3*48)<F(1,6)-F(1,25)
assert F(13,3*624)<F(1,6)-F(1,7)
assert F(13,3*124)<F(1,6)-F(1,31)

def order_count(n):
    def order(a):
        s=tuple(range(n))
        for j in range(1,121):
            s=tuple(a[k] for k in s)
            if s==tuple(range(n)): return j
    return Counter(order(a) for a in permutations(range(n)))
assert order_count(5)[2]==25 and order_count(5)[3]==20
def classes(q,r):
    size=q*(q*q-1)//2
    return tuple(size//((q-sign)//(1 if i==2 else 2)) for i in [2,3,r]
                 for sign in [1 if (q-1)%(2*i)==0 else -1])
assert classes(25,13)==(325,650,600)
assert classes(125,7)==(7875,15500,15500)
assert F(25,325)<=F(1,13) and F(20,650)<=F(1,30) and F(2,600)==F(1,300)
assert F(64,7875)<F(1,63) and F(20,15500)<F(1,125)
rows=[(125,7,63,125,125),(25,13,13,13,None),(25,13,13,30,300),(25,13,25,25,25)]
results=[F(1,6)-F(1,r)-F(1,2*u)-F(2,3*v)-(F(r-1,r*w) if w else 0)
         for q,r,u,v,w in rows]
assert results==[F(29,7875),0,F(76,2925),F(2,325)]
print("Four small-field lower bounds:",*results)
