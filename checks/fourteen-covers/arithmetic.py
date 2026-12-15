"""Independent arithmetic checks using 2 by 2 matrices, Python 3.10+.
O_E/M^2 is modeled by B[e]/e^2 with u^2=u+1 in B and trace x=u+e.
Each element of B is a pair even when the polynomial splits. This checks
both residue characters together. We also verify the real cyclotomic modulus.
"""
from itertools import product
from collections import Counter

def pmul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return c

def check(p):
    # Phi_10p(z) = Phi_10(z^p)/Phi_10(z). Reduce mod p.
    cyclo=[1]
    for _ in range(p-1):
        cyclo=pmul(cyclo,[1,-1,1,-1,1],p)
    assert pmul(cyclo,[1,-1,1,-1,1],p)==[(-1)**(j//p)%p if j%p==0 else 0 for j in range(4*p+1)]
    # z^2 ((z+z^-1)^2-(z+z^-1)-1) = Phi_10(z).
    assert [(a-b)%p for a,b in zip(pmul([1,0,1],[1,0,1],p),[0,1,1,1,0])]==[1,p-1,1,p-1,1]
    roots=[a for a in range(p) if (a*a-a-1)%p==0]
    assert len(roots) in (0,2)

    # Work in B[e]/e^2. Coordinate order is 1,u,e,ue.
    z=(0,0,0,0)
    o=(1,0,0,0)
    x=(0,1,1,0)
    def add(*xs):
        return tuple(sum(t)%p for t in zip(*xs))
    def neg(a):
        return tuple(-t%p for t in a)
    def times(v,w):
        a,b,c,d=v
        r,s,t,h=w
        return ((a*r+b*s)%p,(a*s+b*r+b*s)%p,
                (a*t+b*h+c*r+d*s)%p,(a*h+b*t+b*h+c*s+d*r+d*s)%p)
    def norm(a):
        r,s=a[:2]
        return (r*r+r*s-s*s)%p
    def recip(a):
        r,s=a[:2]
        b=tuple(i*pow(norm(a),-1,p)%p for i in (r+s,-s,0,0))
        v=times(b,add(o,o,neg(times(a,b))))
        assert times(a,v)==o
        return v
    def sq(a): return times(a,a)
    lam=add(sq(x),neg(o),neg(o))
    pi=add(sq(lam),lam,neg(o))
    assert pi[:2]==(0,0) and norm((*pi[2:],0,0)) and sq(pi)==z
    assert norm(x) and norm(add(lam,neg(o)))

    # R=[a,b;c,-a], S=[0,-1;1,1], T=-(RS)^-1. Set c=x+b-a.
    # Solve det R=1 residually and use one exact Newton step to lift.
    def find():
        for r,s,t,h in product(range(p),repeat=4):
            a,b=(r,s,0,0),(t,h,0,0)
            f=add(sq(a),times(b,add(x,b,neg(a))),o)
            if f[:2]!=(0,0): continue
            da=add(a,a,neg(b))
            db=add(x,b,b,neg(a))
            if norm(da): a=add(a,neg(times(f,recip(da))))
            elif norm(db): b=add(b,neg(times(f,recip(db))))
            else: continue
            return a,b,add(x,b,neg(a)),neg(a)
        raise AssertionError('no solution')
    I=(o,z,z,o)
    R=find()
    S=(z,neg(o),o,o)
    def mul(g,h):
        a,b,c,d=g
        u,v,w,t=h
        return tuple(add(times(i,k),times(j,l)) for i,j in [(a,b),(c,d)] for k,l in [(u,w),(v,t)])
    def inv(g): return (g[3],neg(g[1]),neg(g[2]),g[0])
    def minus(g): return tuple(map(neg,g))
    def power(g,k):
        h=I
        for _ in range(k): h=mul(h,g)
        return h
    def res(g): return tuple(i[:2] for i in g)
    def trace(g): return add(g[0],g[3])
    T=minus(inv(mul(R,S)))
    assert mul(mul(R,S),T)==minus(I)
    assert [trace(h) for h in (R,S,T)]==[z,o,x]
    assert all(mul(h,inv(h))==I for h in (R,S,T))
    assert power(R,2)==power(S,3)==power(T,5*p)==minus(I)
    assert res(power(T,5))==res(minus(I))
    def scalar(g): return g[1]==g[2]==z and g[0]==g[3]
    assert all(not scalar(power(T,k)) for k in (1,5,p))
    if roots:
        for u in roots:
            def at(t): return (t[0]+u*t[1])%p,(t[2]+u*t[3])%p
            a,b,c,d=map(at,power(T,5))
            assert b!=(0,0) or c!=(0,0) or a!=d

    # Count the actual residual determinant-one group before taking signs.
    words=[I]
    seen={res(I)}
    for g in words:
        for h in (R,S):
            k=mul(g,h)
            if res(k) not in seen:
                seen.add(res(k))
                words.append(k)
                assert len(seen)<=120
    assert len(seen)==120
    scalars={res(g) for g in words if res(g)[1:3]==((0,0),(0,0)) and res(g)[0]==res(g)[3]}
    assert scalars=={res(I),res(minus(I))}
    def rank(rows):
        B=list(map(list,rows))
        k=0
        for j in range(len(B[0])):
            i=next((i for i in range(k,len(B)) if B[i][j]),None)
            if i is None: continue
            B[i],B[k]=B[k],B[i]
            B[k]=[a*pow(B[k][j],-1,p)%p for a in B[k]]
            for i in range(len(B)):
                if i!=k:
                    B[i]=[(a-B[i][j]*b)%p for a,b in zip(B[i],B[k])]
            k+=1
        return k
    # Check that the algebra maps onto the entire matrix algebra in each fibre.
    basis=[I,R,S,mul(R,S)]
    u=(0,1,0,0)
    assert rank([sum(res(tuple(times(a,b) for a in g)),()) for g in basis for b in (o,u)])==8
    v=minus(power(T,5))
    def tangent(g):
        assert res(g)==res(I) and trace(g)==add(o,o)
        return sum((a[2:] for a in g[:3]),())
    orbit=Counter(tangent(mul(mul(g,v),inv(g))) for g in words)
    assert len(orbit)==12 and set(orbit.values())=={10}
    assert all(neg(a) in orbit for a in orbit)
    assert rank(orbit)==6
    print(f'p={p:2d}  roots={str(roots):9s}  signed=120  projective=60  scalar signs=2  tangent rank=6  order(T)={5*p:3d}  |G|={60*p**6}')
    print('  R =',R)

if __name__=='__main__':
    for p in (7,11,13,19,29,31):
        check(p)
