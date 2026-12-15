"""Exact checks for selected calculations in Sections 3-6 and 13.
These are tests of the computations, not a verification of the full theorems.
"""
from fractions import Fraction as F
from itertools import product

def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h

def det(M):
    a,b,c,d=M
    return a*d-b*c

def adj(M):
    a,b,c,d=M
    return d,-b,-c,a

def comm(A,B):
    # Scaled by det(A) det(B).
    return mul(mul(A,B),mul(adj(A),adj(B)))

def u(z):
    return 1,z,0,1

def v(z):
    return 1,0,z,1

for b,l in product(range(1,151),repeat=2):
    hits=sum(a%l==0 for a in range(b))
    assert hits==(b+l-1)//l and l*hits>=b
    assert (l*hits==b)==(b%l==0)
assert 1-F(1,2)-F(1,3)-F(1,7)==F(1,42)
assert F(1,42)-F(3,252)==F(1,84)
print('Cycle inequality and equality criterion through 150. Riemann-Hurwitz constants agree.')

# The trace formula is polynomial after clearing denominators.
# Its degree in each of a,b,c,d,z is <=2, so the grid suffices by interpolation.
for a,b,c,d,z in product(range(-1,2),repeat=5):
    M=a,b,c,d
    H=comm(M,u(z))
    assert H[0]+H[3]==2*det(M)+c*c*z*z
h=comm(u(1),v(1))
assert h==(3,-1,1,0)
# The entries of [h,k] have degree at most four in z. Extract the linear term
# by the centered five-point formula, exact in these degrees.
samples=[comm(h,comm(u(1),v(z))) for z in range(-2,3)]
assert samples[2]==(1,0,0,1)
assert tuple(a-8*b+8*d-e for a,b,c,d,e in zip(*samples))==(12,-24,12,-12)
print('Trace identity and first noncentral coefficient of the double commutator verified.')

# Test the weighted choice in §6 on triples with competing orders.
# Scale weights so L=10. Use integer weights to include exact threshold ties.
from math import lcm
triples=[(2,3,7),(3,2,7),(2,3,8),(2,4,5),(3,3,4),(2,5,7)]
L=10
runs=exceptional=0
for js in product(triples, repeat=3):
    for weights in product((1,5,9,10,11,21),repeat=3):
        W=sum(weights)
        if W<=3*L: continue
        def discarded(i,a):
            return sum(w for j,w in zip(js,weights) if a%j[i])
        b=[next(a for a in range(1,lcm(*col)+1) if discarded(i,a)<L)
           for i,col in enumerate(zip(*js))]
        assert any(all(z%r==0 for z,r in zip(b,j)) for j in js)
        gap=1-sum(F(1,z) for z in b)
        special=sorted(b)==[2,3,7]
        assert gap==F(1,42) if special else gap>=F(1,24)
        for i,z in enumerate(b):
            for a in range(1,z):
                assert discarded(i,a)>=L
                if special: assert discarded(i,a)>W-L
        runs+=1
        exceptional+=special
print('Weighted cutoff examples:',runs,'including',exceptional,'at the least defect.')
