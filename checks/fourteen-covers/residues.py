"""Independent finite-field check: generate (2,3,r) triples in the small fields and at wild primes."""
import itertools, collections, math
from fractions import Fraction
def field_from_poly(p,poly):
    # Constant coefficient first, omit the leading one.
    d=len(poly); q=p**d
    coords=[tuple(i//p**k%p for k in range(d)) for i in range(q)]
    def elt(vec): return sum(x%p*p**k for k,x in enumerate(vec))
    def mul(X,Y):
        Z=[0]*(2*d-1)
        for i,x in enumerate(X):
            for j,y in enumerate(Y): Z[i+j]+=x*y
        for i in range(2*d-2,d-1,-1):
            for j,c in enumerate(poly): Z[i-d+j]-=c*Z[i]
        return elt(Z[:d])
    add=[[elt(a+b for a,b in zip(X,Y)) for X in coords] for Y in coords]
    mult=[[mul(X,Y) for X in coords] for Y in coords]
    neg=[row.index(0) for row in add]; inv=[None]+[row.index(1) for row in mult[1:]]
    return q,add,mult,neg,inv

def test(p,poly,r):
    q,A,M,N,V=field_from_poly(p,poly)
    Identity=(1,0,0,1); minus=(N[1],0,0,N[1])
    S=(0,N[1],1,1)
    def mul(X,Y):
        a,b,c,d=X; e,f,g,h=Y
        return (A[M[a][e]][M[b][g]],A[M[a][f]][M[b][h]],A[M[c][e]][M[d][g]],A[M[c][f]][M[d][h]])
    def order(X):
        Y=X
        for i in range(1,q+2):
            if Y==Identity or Y==minus: return i,Y
            Y=mul(X,Y)
        assert False
    def pairs(x):
        for u in range(q):
            for v in range(q):
                w=A[A[v][x]][N[u]]
                if A[M[u][u]][M[v][w]]==N[1]:
                    R=(u,v,w,N[u])
                    D=mul(R,S)
                    T=(N[D[3]],D[1],D[2],N[D[0]])
                    assert mul(D,T)==minus
                    assert A[T[0]][T[3]]==x and order(T)==(r,minus)
                    assert order(R)==(2,minus) and order(S)==(3,minus)
                    return R,T
        assert False
    def perm(X):
        a,b,c,d=X
        def divide(t,u): return M[t][V[u]] if u!=0 else q
        return [divide(A[M[a][z]][b], A[M[c][z]][d]) for z in range(q)]+[divide(a,c)]
    def cert(R):
        pp=perm(R),perm(S)
        frontier=[(q,0)]
        seen=bytearray((q+1)**2);seen[q*(q+1)]=1
        count=1
        while frontier:
            i,j=frontier.pop()
            for h in pp:
                u,v=h[i],h[j]
                k=u*(q+1)+v
                if not seen[k]:
                    seen[k]=1;count+=1;frontier.append((u,v))
        assert count==q*(q+1)
        # A word of maximal split-torus order fixes two points. Orbit-stabilizer certifies S.
        wanted=(q-1)//math.gcd(q-1,2)
        words=[Identity];seen={Identity}
        for X in words:
            if order(X)[0]==wanted:
                assert sum(i==j for i,j in enumerate(perm(X)))==2
                return count*wanted
            for Y in (mul(X,R),mul(X,S)):
                if Y not in seen:seen.add(Y);words.append(Y)
        assert False
    def cycles(X):
        pi=perm(X)
        todo=set(range(q+1)); lengths=[]
        while todo:
            i=todo.pop(); j=pi[i]; d=1
            while j!=i:
                todo.remove(j); d+=1; j=pi[j]
            lengths.append(d)
        return len(lengths),collections.Counter(lengths)
    xs=[x for x in range(q) if order((0,N[1],1,x))==(r,minus)]
    assert len(xs)==sum(math.gcd(i,r)==1 for i in range(r))//2
    for x in xs[:1] if q>125 else xs:
        R,T=pairs(x)
        n=cert(R)
        cs=[cycles(g) for g in (R,S,T)]
        g=Fraction(2+q+1-sum(row[0] for row in cs),2)
        if x==xs[0]: print(f'char={p} q={q} r={r} tested traces={len(xs) if q<=125 else 1} image order={n} point genus={g} cycles={[dict(row[1]) for row in cs]}')
        if q in (25,125):
            # Enumerate determinant-one matrices by trace via bc=ad-1.
            cat=[]
            for Z in (R,S,T):
                tau=A[Z[0]][Z[3]]
                size=0
                for tr in {tau,N[tau]}:
                    for a in range(q):
                        d=A[tr][N[a]]
                        size+=2*q-1 if M[a][d]==1 else q-1
                cat.append(size//2)
            assert cat=={25:[325,650,600],125:[7875,15500,15750 if r==31 else 15500]}[q]
            if x==xs[0]:print('  independent class sizes',cat)
test(5,[2,0],13)
test(5,[1,1,0],7)
test(5,[1,1,0],31)
test(7,[1,0],25)
test(2,[1,1,0,0,0,0],65)
test(3,[2,1,0,0,0,0],365)
