"""Branch permutations for the fourteen covers and the sign change in §9.

The order-2 and order-3 lifts are solved for in the split signed permutation
module. We impose T^5=e_0. Any two solutions differ by a cocycle factoring
through the spherical (2,3,5) group and thus by a change of origin (averaging).
Only the 60p sheets above the hyperplane are ever needed.
"""
from collections import Counter
from itertools import product
from check_orbits import G, one, mul, inv, act, axes, opp, image, pairs, rotate

p = 7
t = (1, 2, 3, 4, 0)
r = next(x for x in G if x != one and mul[x][x] == one
         and mul[mul[x][inv[t]]][mul[x][inv[t]]] == inv[mul[x][inv[t]]])
s = mul[r][inv[t]]
assert s != one and mul[mul[s][s]][s] == one and mul[mul[r][s]][t] == one

# V consists of odd functions on the twelve vertices.
def move(g, v):
    return tuple(v[i] for i in act[inv[g]])


def sub(v, w):
    return tuple((a-b) % p for a,b in zip(v,w))


zero = (0,)*12
basis = [tuple((int(i==a)-int(i==b)) % p for i in range(12)) for a,b in axes]
assert move(t,basis[0]) == basis[0]


def fifth(v):
    u = zero
    for _ in range(5):
        u = sub(move(t,u), move(t,v))
    return u


def lift():
    # R=(x,r), S=(0,s), T=(-t.x,t), x in (1-r)V.
    directions = [sub(e,move(r,e)) for e in basis]
    for v,w in product(directions, repeat=2):
        for i,j in product(range(p),repeat=2):
            x = tuple((i*a+j*b) % p for a,b in zip(v,w))
            if fifth(x) == basis[0]:
                assert move(r,x) == sub(zero,x)
                return ((x,r), (zero,s), (sub(zero,move(t,x)),t))
    raise AssertionError('No lift')


lifts = lift()


def cycles(a):
    pending = set(range(len(a)))
    assert set(a) == pending
    c = Counter()
    while pending:
        i = next(iter(pending))
        n = 0
        while i in pending:
            n += 1
            pending.remove(i)
            i = a[i]
        c[n] += 1
    return c


def cover(S,J):
    # On W\G the two labels are a coordinate modulo W and a rotation.
    # Left multiplication by J changes the first label at most by sign.
    sign = {h:(1 if image(act[h],S)==S else -1) for h in J}
    assert all(image(act[h],S) in (S,image(opp,S)) for h in J)
    index, sheets = {}, []
    for g,z in product(G,range(p)):
        if (g,z) not in index:
            for h in J:
                index[mul[h][g],z*sign[h] % p] = len(sheets)
            sheets.append((g,z))
    n = len(sheets)
    assert n*len(J)==60*p
    def permutation(v,h):
        out = []
        delta = {g:sum(move(g,v)[i] for i in S) for g in G}
        for g,z in sheets:
            out.append(index[mul[g][h],(z+delta[g]) % p])
        return out
    a,b,c = (permutation(*x) for x in lifts)
    assert all(c[b[a[i]]]==i for i in range(n))
    seen = {0}
    queue = [0]
    for i in queue:
        for j in (a[i],b[i]):
            if j not in seen:
                queue.append(j)
                seen.add(j)
    assert len(queue) == n
    types = [cycles(u) for u in (a,b,c)]
    defect = n+2-sum(sum(C.values()) for C in types)
    assert defect >= 0 and defect%2==0
    return n,defect//2,' / '.join(' '.join(f'{d}^{C[d]}' for d in sorted(C)) for C in types)


def main():
    remaining = dict(pairs())
    rows = []
    example = None
    while remaining:
        S,J = next(iter(remaining))
        order = remaining[S,J]
        n,g,types = cover(S,J)
        assert g==0
        rows.append((len(S),order,len(J),n,g,types))
        if len(S)==2 and len(J)==2:
            example = (S,J)
        for key in {rotate(x,S,J) for x in G}:
            del remaining[key]
    assert len(rows)==14
    print('p = 7.   |S| |J0| |J| degree genus   cycles over 0 / 1 / infinity')
    for k,j0,j,n,g,types in sorted(rows):
        print(f'{k:12}{j0:5}{j:4}{n:7}{g:6}   {types}')
    (u,v),J = example
    plus = cover((u,v),J)
    minus = cover(tuple(sorted((u,opp[v]))),J)
    assert plus[:2]==(210,0) and minus[:2]==(210,3)
    print('Same half-turn and axes. The sign switch works for either chord length.')
    print('plus ',plus)
    print('minus',minus)


if __name__ == '__main__':
    main()
