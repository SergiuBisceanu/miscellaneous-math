"""Independent check of all intermediate genera at p=7 in the signed group.
Python 3.10+ standard library. No data or code from the manuscript checks.
All subspaces for nontrivial projected subgroups are obtained by invariant
factor enumeration. With trivial projection, count by inclusion-exclusion.
"""
from collections import Counter
from itertools import product, combinations
from functools import lru_cache
from math import prod, comb
from fractions import Fraction as Q
p = 7
def pm(x):
    return min(x,tuple(-a%5 for a in x))
vec = sorted({pm(x) for x in product(range(5),repeat=2) if any(x)})
def opposite(x):
    return pm(tuple(2*a%5 for a in x))
axis = [x for x in vec if x<opposite(x)]
oriented = axis+[opposite(x) for x in axis]
assert len(vec)==12 and len(axis)==6
def permutation(a,b,c,d):
    return tuple(oriented.index(pm(((a*x+b*y)%5,(c*x+d*y)%5))) for x,y in oriented)
group=sorted({permutation(a,b,c,d) for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5==1})
N=len(group)
assert N==60 and group[0]==tuple(range(12))
allG = frozenset(range(N))
mul = [[group.index(tuple(g[i] for i in h)) for h in group] for g in group]
inv = [t.index(0) for t in mul]
def grow(H,g):
    s=set(H)
    stack=[g]
    while stack:
        x=stack.pop()
        if x not in s:
            s.add(x)
            stack.extend(mul[y][x] for y in (*H,g))
    return frozenset(s)
def conjugate(H,g):
    return frozenset(mul[mul[g][x]][inv[g]] for x in H)
groups=[frozenset([0])]
for H in groups:
    for g in allG-H:
        K=grow(H,g)
        if K not in groups: groups.append(K)
assert len(groups)==59
order=[len(grow(groups[0],x)) for x in range(N)]
assert Counter(order)=={1:1,2:15,3:20,5:24}
def kind(H):
    return {1:'1',2:'C2',3:'C3',4:'V4',5:'C5',6:'S3',10:'D10',12:'A4',60:'A5'}[len(H)]

I = tuple(tuple(int(i==j) for j in range(6)) for i in range(6))
def act(x,v):
    return tuple(v[i] if i<6 else -v[i-6]%p for i in group[inv[x]][:6])
def echelon(A,n=6):
    rows=[list(r) for r in A]
    b=0
    for i in range(n):
        pos=next((k for k in range(b,len(rows)) if rows[k][i]%p),None)
        if pos is None: continue
        rows[b],rows[pos]=rows[pos],rows[b]
        scale=pow(rows[b][i],-1,p)
        rows[b]=[(a*scale)%p for a in rows[b]]
        for k,r in enumerate(rows):
            if k!=b and r[i]%p:
                rows[k]=[(a-r[i]*c)%p for a,c in zip(r,rows[b])]
        b+=1
    return tuple(map(tuple,rows[:b]))
def kernel(A):
    B=echelon(A)
    piv=[next(i for i,a in enumerate(r) if a) for r in B]
    rows=[]
    for j in set(range(6))-set(piv):
        row=list(I[j])
        for i,v in zip(piv,B): row[i]=-v[j]%p
        rows.append(row)
    return echelon(rows)
def move(x,W):
    return echelon(act(x,v) for v in W)
def gaussian(n,k):
    if k<0 or k>n: return 0
    return prod(p**n-p**i for i in range(k))//prod(p**k-p**i for i in range(k))
def spaces(B):
    # All subspaces specified by their unique RREF in the given basis.
    m=len(B)
    for k in range(m+1):
        for P in combinations(range(m),k):
            free=[(i,j) for i in range(k) for j in range(P[i]+1,m) if j not in P]
            for values in product(range(p),repeat=len(free)):
                rows=[list(B[c]) for c in P]
                for (i,j),a in zip(free,values):
                    rows[i]=[(b+a*t)%p for b,t in zip(rows[i],B[j])]
                yield echelon(rows)
@lru_cache(None)
def component(x,t):
    return kernel([[(a-t*b)%p for a,b in zip(act(inv[x],v),v)] for v in I])
def fixed_spaces(x):
    pieces=[component(x,t) for t in range(1,p) if pow(t,order[x],p)==1]
    factors=[list(spaces(B)) for B in pieces]
    if order[x]==5:
        # 7 has order four modulo five. The four-dimensional complement is simple.
        assert [len(B) for B in pieces]==[2] and pow(p,2,5)==4
        factors.append([(),kernel(pieces[0])])
    else:
        assert sum(map(len,pieces))==6
    for parts in product(*factors): yield echelon(sum(parts,()))
def generators(H,x):
    seq=[x]
    L=grow(groups[0],x)
    while L!=H:
        y=min(H-L)
        seq.append(y)
        L=grow(L,y)
    return seq
@lru_cache(None)
def images(x):
    return tuple(tuple((i-j)%p for i,j in zip(act(x,v),v)) for v in I)
def fixed_dimension(x,W):
    # dim U^x equals dim V/(W+(x-1)V) by rank-nullity.
    return 6-len(echelon(W+images(x)))
def axis_index(x):
    ids=[i for i,j in enumerate(group[x][:6]) if i==j]
    assert len(ids)==1
    return ids[0]

def genus(H,W):
    k=len(W)
    n=60*p**(6-k)//len(H)
    dead=set(i for i in range(6) if I[i] in W)
    terms=Counter()
    for x in H-{0}:
        f=p**fixed_dimension(x,W)
        terms[order[x]]+=f
        if order[x]==5 and axis_index(x) in dead: terms[5*p]+=f
    # Number of fixed cosets from averaging over conjugate elements in H.
    # Two order-five classes have the same fixed counts by taking powers.
    f2=Q(4*terms[2],len(H))
    f3=Q(3*terms[3],len(H))
    f5=Q(5*terms[5],2*len(H))
    fp=Q(n*len(dead),6)
    f5p=Q(5*terms[5*p],2*len(H))
    assert all(f.denominator==1 for f in (f2,f3,f5,fp,f5p))
    c2=(n+f2)/2
    c3=(n+2*f3)/3
    c5p=(n+(p-1)*fp+4*f5+4*(p-1)*f5p)/(5*p)
    g=(n+2-c2-c3-c5p)/2
    assert all(f.denominator==1 for f in (c2,c3,c5p,g)) and g>=0
    return int(g)

def trivial():
    # z of the six coordinate lines belong to W. Enforce the remaining
    # noncontainments by inclusion-exclusion. Burnside then removes rotations.
    def g(k,z):
        n = 60*p**(6-k)
        v = 1+Q(n,2)*(1-Q(1,2)-Q(1,3)-Q(1,5*p)-Q((p-1)*z,30*p))
        assert v.denominator==1 and v>=0
        return int(v)
    histogram=Counter()
    for k in range(7):
        total=0
        for z in range(k+1):
            t=comb(6,z)*sum((-1)**i*comb(6-z,i)*gaussian(6-z-i,k-z-i)
                              for i in range(k-z+1))
            assert t>=0
            if t: histogram[k,g(k,z)]+=t
            total+=t
        assert total==gaussian(6,k)
    spaces_count=sum(histogram.values())
    for d in (2,3,5):
        h=order.index(d)
        # All cyclic subgroups of a fixed prime order are conjugate.
        for W in fixed_spaces(h):
            k,z=len(W),sum(e in W for e in I)
            histogram[k,g(k,z)]+=order.count(d)
    assert all(v%60==0 for v in histogram.values())
    return spaces_count,Counter({a:b//60 for a,b in histogram.items() if b})

def nontrivial(H,normalizer):
    x=next(x for d in (5,3,2) for x in H if order[x]==d)
    more=generators(H,x)[1:]
    reducer=generators(normalizer,x)
    todo={W for W in fixed_spaces(x) if all(move(h,W)==W for h in more)}
    total=len(todo)
    histogram=Counter()
    while todo:
        W=todo.pop()
        assert move(x,W)==W
        visited={W}
        queue=[W]
        for Y in queue:
            for a in reducer:
                Z=move(a,Y)
                if Z not in visited:
                    todo.remove(Z)
                    queue.append(Z)
                    visited.add(Z)
        g=genus(H,W)
        if g<=3:
            assert all(genus(H,Y)==g for Y in visited)
        histogram[len(W),g]+=1
    return total,histogram

def main():
    seen=set()
    rows=Counter()
    total=0
    print('PSL2(5) on nonzero vectors modulo sign. p =',p)
    print('J   stable W    orbits    residual   new g=0    g=1    g=2    g=3   least positive')
    for J in sorted(groups,key=len):
        if J in seen: continue
        seen.update(conjugate(J,x) for x in allG)
        normalizer=frozenset(x for x in allG if conjugate(J,x)==J)
        s,counts=trivial() if len(J)==1 else nontrivial(J,normalizer)
        def number(g): return sum(t for (k,y),t in counts.items() if y==g and k<6)
        assert counts[6,0]==1
        for (k,g),v in counts.items():
            n=60*p**(6-k)//len(J)
            if k<6 and g<=3: rows[g,n]+=v
        least=min((g for k,g in counts if g>0),default='-')
        print(f'{kind(J):4s} {s:8d} {sum(counts.values()):9d} {counts[6,0]:11d} {number(0):9d} {number(1):6d} {number(2):6d} {number(3):6d} {least!s}')
        total+=sum(counts.values())
    assert len(seen)==59
    print('All conjugacy classes, including residual:',total)
    for g in range(4):
        ans = {n:s for (h,n),s in sorted(rows.items()) if h==g}
        print(f'Nonresidual genus {g}: {sum(ans.values())} covers. Degree -> count: {ans}')
    assert sum(c for (g,n),c in rows.items() if g==0)==14
    assert not any(c for (g,n),c in rows.items() if g in (1,2))
    assert rows[3,210]>0
if __name__=='__main__': main()
