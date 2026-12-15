"""Check the equality counts and orbit spans over six fields. Run beside independent.py.
Search ALL invariant hyperplanes for nontrivial projected subgroups.
The trivial projection is handled analytically (see §§7–8).
Use cycle counts and compute orbit spans without using signed adjacency.
"""
from itertools import product
from collections import Counter
import independent as a

def normalize(v,p):
    scale=pow(next(z for z in v if z),-1,p)
    return tuple(z*scale%p for z in v)

def lines(B,p):
    for i,v in enumerate(B):
        for coeffs in product(range(p),repeat=len(B)-i-1):
            yield tuple((b+sum(k*w[j] for k,w in zip(coeffs,B[i+1:])))%p
                        for j,b in enumerate(v))

def test(p):
    a.p=p
    a.component.cache_clear()
    a.images.cache_clear()
    def fline(h,v):
        return normalize(a.act(h,v),p)
    def span(v):
        return len(a.echelon(a.act(h,v) for h in a.allG))
    # For J=1 the third permutation has 2z cycles of length 5p and
    # (12-2z)p of length 5, where z is the number of surviving axes.
    for z in range(1,7):
        assert (60*p+2-30*p-20*p-2*z-(12-2*z)*p)//2==(z-1)*(p-1)
    assert span(a.I[0])==6
    seen=set()
    zero=Counter({60:1})
    low=Counter()
    for J in sorted(a.groups,key=len):
        if len(J)==1 or J in seen: continue
        seen.update(a.conjugate(J,h) for h in a.allG)
        normalizer=[h for h in a.allG if a.conjugate(J,h)==J]
        x=next(x for d in (5,3,2) for x in J if a.order[x]==d)
        more=a.generators(J,x)[1:]
        Ngen=a.generators(frozenset(normalizer),x)
        todo=set()
        for t in range(1,p):
            if pow(t,a.order[x],p)!=1: continue
            B=a.component(x,t)
            for v in lines(B,p):
                if all(fline(h,v)==v for h in more): todo.add(v)
        while todo:
            v=todo.pop()
            q=[v]
            visited={v}
            for w in q:
                for h in Ngen:
                    u=fline(h,w)
                    if u not in visited:
                        todo.remove(u)
                        visited.add(u)
                        q.append(u)
            g=a.genus(J,a.kernel((v,)))
            if g==0:
                assert span(v)==6
                assert sum(bool(t) for t in v) in [1,2,3,5]
                assert set(v)<={0,1,p-1}
                zero[60//len(J)]+=1
            else:
                assert g>=(p-1)//2
                if g==(p-1)//2:
                    low[60//len(J)]+=1
    assert zero=={60:1,30:3,20:2,15:2,12:2,10:2,6:2}
    assert low=={30:(p+5)//2,15:p-1,10:p-1,6:p-1}
    assert sum(low.values())==(7*p-1)//2
    print(f'p={p:2d}  genus zero: 14 full spans   genus {(p-1)//2:2d}: {sum(low.values()):3d}   degree/p -> count: {dict(sorted(low.items()))}')
if __name__=='__main__':
    for p in (7,11,13,19,29,31): test(p)
