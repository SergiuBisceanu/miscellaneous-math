"""Finite checks for Power maps before the icosahedral quotient. Python 3.8+.

Work in F_p[x]/(x^2-x-1)^2, with lambda=x^2-2 and
pi=lambda^2+lambda-1=2x(x^2-x-1). This works in the split and inert cases.
We enumerate only the residual group and the 60p cosets, never the level group.
"""

from collections import Counter


def cycles(perm):
    assert set(perm) == set(range(len(perm)))
    unseen = set(perm)
    counts = Counter()
    while unseen:
        j = next(iter(unseen))
        size = 0
        while j in unseen:
            unseen.remove(j)
            size += 1
            j = perm[j]
        counts[size] += 1
    return counts


def check(p):
    # Polynomials are in ascending order, with x^4 = 2x^3+x^2-2x-1.
    zero, one, x = (0,0,0,0), (1,0,0,0), (0,1,0,0)
    half = (p+1)//2

    def add(*terms):
        return tuple(sum(row) % p for row in zip(*terms))

    def neg(a):
        return tuple(-v % p for v in a)

    def mul(a,b):
        c = [0]*7
        for i,v in enumerate(a):
            for j,w in enumerate(b):
                c[i+j] += v*w
        for j in (6,5,4):
            for i,v in enumerate((-1,-2,1,2)):
                c[j-4+i] += v*c[j]
        return tuple(v % p for v in c[:4])

    def residue(a):
        r,s,t,u = a
        return ((r+t+u) % p, (s+t+2*u) % p)

    def divide_pi(a):
        assert residue(a) == (0,0)
        # a = (-a[0]+a[3] x)(x^2-x-1); 1/x = x-1 in the residue ring.
        q = ((a[3]+a[0])*half % p, -a[0]*half % p)
        assert mul(pi,q) == a
        return q

    lam = add(mul(x,x),neg(one),neg(one))
    pi = add(mul(lam,lam),lam,neg(one))
    assert mul(pi,pi) == zero and pi != zero
    assert residue(lam) == (p-1,1)
    roots = [r for r in range(p) if (r*r-r-1) % p == 0]
    assert len(roots) == (2 if p % 5 in (1,4) else 0)

    # Coordinates in I,S,T,ST. S^2=S-I, T^2=xT-I, TS=-ST+xS+T-xI.
    I,S,T,R = [tuple(one if j == i else zero for j in range(4)) for i in range(4)]

    def times_S(g):
        a,b,c,d = g
        xc = mul(x,c)
        return neg(add(b,xc,mul(x,d))), add(a,b,xc), add(c,d), neg(c)

    def times_T(g):
        a,b,c,d = g
        return neg(c), neg(d), add(a,mul(x,c)), add(b,mul(x,d))

    def times(g,h):
        basis = (g,times_S(g),times_T(g),times_T(times_S(g)))
        return tuple(add(*(mul(v,w) for v,w in zip(h,col))) for col in zip(*basis))

    def minus(g):
        return tuple(map(neg,g))

    def inv(g):
        a,b,c,d = g
        return add(a,b,mul(x,c)), neg(b), neg(c), neg(d)

    def power(g,n):
        z = I
        while n:
            if n % 2:
                z = times(z,g)
            n //= 2
            g = times(g,g)
        return z

    def key(g):
        # The binary residual image has order 120. Quotient by simultaneous sign.
        r = sum(map(residue,g),())
        return min(r,neg(r))

    def tangent(g):
        # A determinant-one lift of a projective kernel element reduces to +/-I.
        assert key(g) == key(I)
        if residue(g[0]) != (1,0):
            g = minus(g)
        a,b,c,d = g
        a = add(a,neg(one))
        assert add(a,a,b,mul(x,c)) == zero  # trace of g-I
        return sum(map(divide_pi,(b,c,d)),())

    assert times(S,T) == R and power(R,2) == power(S,3) == minus(I)
    v = power(T,5)
    assert v == (neg(mul(x,lam)),zero,pi,zero)
    assert power(v,p) == minus(I) and key(v) == key(I) != key(T)
    assert tangent(v) == (0,0,p-1,0,0,0)
    reps = {key(I):I}
    queue = [I]
    for g in queue:
        assert times(g,inv(g)) == I
        for h in (times_S(g),times_T(g)):
            if key(h) not in reps:
                reps[key(h)] = h
                queue.append(h)
                assert len(queue) <= 60
    assert len(queue) == 60
    for r in roots:
        # Either individual split factor already sees the whole residual group.
        images = set()
        for g in queue:
            row = tuple((s+r*t) % p for s,t in map(residue,g))
            images.add(min(row,neg(row)))
        assert len(images) == 60

    # Check the orbit and its signed pairing. Invert the six axis vectors
    # to read off the one coordinate surviving the hyperplane quotient.
    orbit = Counter(tangent(times(times(g,v),inv(g))) for g in queue)
    assert len(orbit) == 12 and set(orbit.values()) == {5}
    assert all(neg(w) in orbit for w in orbit)
    axes = list(dict.fromkeys(min(w,neg(w)) for w in orbit))
    assert len(axes) == 6 and axes[0] == neg(tangent(v))
    rows = [list(row)+[int(i == 0)] for i,row in enumerate(axes)]
    for j in range(6):
        idx = next(i for i in range(j,6) if rows[i][j])
        rows[j],rows[idx] = rows[idx],rows[j]
        f = pow(rows[j][j],-1,p)
        rows[j] = [f*a % p for a in rows[j]]
        for i in range(6):
            if i != j:
                rows[i] = [(a-rows[i][j]*b) % p for a,b in zip(rows[i],rows[j])]
    projection = [row[-1] for row in rows]
    assert [sum(a*b for a,b in zip(w,projection)) % p for w in axes] == [1,0,0,0,0,0]

    # H\G consists of a translation modulo the hyperplane H, then a residual lift.
    ids = {key(g):i for i,g in enumerate(queue)}

    def action(generator):
        result = []
        for g in queue:
            h = times(g,generator)
            j = ids[key(h)]
            vector = tangent(times(h,inv(queue[j])))
            offset = sum(a*b for a,b in zip(vector,projection))
            result.extend(j*p+(z+offset) % p for z in range(p))
        return result

    a,b,c = map(action,(R,S,T))
    assert all(c[b[a[i]]] == i for i in range(60*p))
    assert cycles(a) == {2:30*p} and cycles(b) == {3:20*p}
    assert cycles(c) == {5:10*p,5*p:2}
    assert sum(sum(cycles(g).values()) for g in (a,b,c)) == 60*p+2
    print(f"{p:2d}  {'split' if roots else 'inert'}   60    12     6   {60*p:4d}   5^{10*p} ({5*p})^2")


def klein_identity():
    # Coefficients in ascending powers of u.
    def mul(a,b):
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return c

    H = [1,228,494,-228,1]
    T = [1,-522,-10005,0,-10005,522,1]
    D = [0,1728]
    for _ in range(5):
        D = mul(D,[-1,11,1])
    assert [a-b for a,b in zip(mul(T,T),mul(mul(H,H),H))] == D+[0]
    print("Klein invariant identity verified over the integers.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active.")
    klein_identity()
    print(" p  type   |A5|  orbit  rank  deg   last cycles")
    for prime in (7,11,13,17,19,23,29,31,37,41,43,47):
        check(prime)
