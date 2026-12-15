"""Matrix test in B[u]/u^4, B=Fp[t]/(t^2+t-1) at split and inert primes.
X=1+t+u is a lift of the tenth-root trace.  Its cyclotomic first-order
parameter is invertible up to the factor u, so this is a valid local coordinate.
"""
from functools import lru_cache
from itertools import product,combinations

def test(p):
    def elt(a,b): return a%p+(b%p)*p
    coords=[(t%p,t//p) for t in range(p*p)]
    P=[[elt(a+c,b+d) for c,d in coords] for a,b in coords]
    M=[[elt(a*c+b*d,a*d+b*c-b*d) for c,d in coords] for a,b in coords]
    N=[elt(-a,-b) for a,b in coords]
    Z=(0,)*4
    O=(1,0,0,0)
    X=(1+p,1,0,0)
    def neg(a):return tuple(N[i] for i in a)
    def add(a,b):return tuple(P[i][j] for i,j in zip(a,b))
    def mul(a,b):
        i,j,k,l=a;w,x,y,z=b
        return M[i][w],P[M[i][x]][M[j][w]],P[P[M[i][y]][M[j][x]]][M[k][w]],P[P[M[i][z]][M[j][y]]][P[M[k][x]][M[l][w]]]
    I=(O,Z,Z,O)
    NI=(neg(O),Z,Z,neg(O))
    @lru_cache(maxsize=2048)
    def prod(A,B):
        a,b,c,d=A;e,f,g,h=B
        return (add(mul(a,e),mul(b,g)),add(mul(a,f),mul(b,h)),add(mul(c,e),mul(d,g)),add(mul(c,f),mul(d,h)))
    def inv(A): a,b,c,d=A;return d,neg(b),neg(c),a
    def conj(A,B):return prod(prod(A,B),inv(A))
    def comm(A,B):return prod(conj(A,B),inv(B))
    def power(A,n):
        out=I
        for i in range(n):out=prod(out,A)
        return out
    def find():
        for i,j in product(range(p*p),repeat=2):
            c=P[j][P[X[0]][N[i]]]
            if P[M[j][c]][M[i][i]]!=N[1] or 1 not in M[P[j][c]]:continue
            a=(i,0,0,0);b=(j,0,0,0)
            for e in range(1,4):
                for v in range(p*p):
                    b=b[:e]+(v,)+b[e+1:]
                    C=add(add(b,X),neg(a))
                    if not mul(b,C)[e]:break
                else: assert False
            return a,b,C,neg(a)
    R=find();S=(Z,neg(O),O,O);T=prod(NI,inv(prod(R,S)))
    assert prod(R,inv(R))==I and add(T[0],T[3])==X
    assert power(R,2)==power(S,3)==prod(prod(R,S),T)==power(T,5*p)==NI
    def layer(A,e=1):
        assert all(a[:e]==b[:e] for a,b in zip(A,I))
        return tuple(v for a in A for v in coords[a[e]])
    def rank(A):
        Piv={}
        for L in A:
            for j in range(len(L)):
                if not L[j]:continue
                if j not in Piv:
                    Piv[j]=tuple(a*pow(L[j],-1,p)%p for a in L)
                    break
                L=tuple((a-L[j]*b)%p for a,b in zip(L,Piv[j]))
        return len(Piv)
    E=[prod(NI,power(T,5))];allE={layer(E[0])}
    for A in E:
        for B in (conj(R,A),conj(S,A)):
            if layer(B) not in allE:
                E.append(B)
                allE.add(layer(B))
    assert len(E)==12
    axes=[A for A in E if layer(A)<layer(inv(A))]
    assert len(axes)==rank(map(layer,axes))==6
    cnt=0
    for f in product([0,1,-1],repeat=6):
        if 6-f.count(0) not in (1,2,3,5):continue
        i=next(i for i,v in enumerate(f) if v)
        if f[i]<0:continue
        W=[X if f[j]==0 else prod(X,inv(axes[i]) if f[j]>0 else axes[i]) for j,X in enumerate(axes) if i!=j]
        assert rank(map(layer,W))==5
        WW=[comm(A,B) for A,B in combinations(W,2)]
        assert rank(layer(A,2) for A in WW)==6
        assert rank(layer(comm(A,B),3) for A,B in product(W,WW))==6
        cnt+=1
    print(f'p={p} {"split" if any(not (a*a+a-1)%p for a in range(p)) else "inert"} signed orbit=12 rank=6, {cnt} hyperplanes generate ranks 6,6 at u²,u³')
test(7)
test(11)
test(13)
test(19)
