#!/usr/bin/env python3
"""Independent checks for the three-conjugate fixed point bound. Python 3.8+.

Run python3 check_product.py. The identities are checked in Z[a,b,c,d,x,y,z].
The finite tests count fibres by direct matrix multiplication, including
nonreduced rings of characteristic two. They are test cases for the proof,
not an enumeration of all actions or a proof of the general estimates.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")


class Poly(dict):
    """A monomial is a sorted string of letters, the empty string is one."""
    def __init__(self, x):
        if isinstance(x, str):
            super().__init__({x: 1})
        else:
            super().__init__((k, v) for k, v in x.items() if v)

    def __add__(self, other):
        out = Counter(self)
        out.update(other)
        return Poly(out)

    def __neg__(self):
        return Poly({m: -n for m, n in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = Counter()
        for u, i in self.items():
            for v, j in other.items():
                out["".join(sorted(u + v))] += i*j
        return Poly(out)


def exact():
    a, b, c, d, x, y, z = map(Poly, "abcdxyz")
    one, zero = Poly(""), Poly({})

    def mul(X, Y):
        i, j, k, l = X
        p, q, r, s = Y
        return i*p+j*r, i*q+j*s, k*p+l*r, k*q+l*s

    def adj(X):
        i, j, k, l = X
        return l, -j, -k, i

    def conj(X, Y):
        return mul(mul(X, Y), adj(X))

    def M(t):
        return conj((one, t, zero, one), (a, b, c, d))

    assert M(x) == (a+c*x, b+(d-a)*x-c*x*x, c, d-c*x)
    assert conj((zero, -one, one, zero), (a, b, c, d))[2] == -b
    assert conj((one, zero, one, one), (a, b, c, d))[2] == c+a-d-b
    # Clear the denominator using adj(M(y)), so the computed entries are det(A) F.
    f11, _, f21, f22 = mul(mul(M(x), adj(M(y))), M(z))
    r, s, det = x-y, z-y, a*d-b*c
    D = det + c*c*r*s  # det(A) times the paper's D
    assert f21 == c*D
    assert f11 == a*D+c*(x*D+s*det)
    assert f22 == d*D-c*(z*D+r*det)
    assert f11+f22 == (a+d)*D+c*c*c*r*s*(r-s)
    print("Integral polynomial identities passed.")


def finite(p, e, equal_char=False):
    """Z/p^e, or F_2[u]/u^e with coefficients stored as bits."""
    n = p**e
    elems = range(n)
    if equal_char:
        assert p == 2
        name = f"F2[u]/u^{e}"

        def multiply(a, b):
            out = 0
            for i in range(e):
                if b & (1 << i):
                    out ^= a << i
            return out % n

        add = [[a ^ b for b in elems] for a in elems]
        times = [[multiply(a, b) for b in elems] for a in elems]
        neg = list(elems)
    else:
        name = f"Z/{n}"
        add = [[(a+b) % n for b in elems] for a in elems]
        times = [[a*b % n for b in elems] for a in elems]
        neg = [(-a) % n for a in elems]
    val = [sum(a % p**j == 0 for j in range(1, e+1)) for a in elems]
    sub = [[add[a][neg[b]] for b in elems] for a in elems]
    for a in elems:
        assert times[a].count(0) == p**val[a]

    def mul(X, Y):
        a, b, c, d = X
        i, j, k, l = Y
        return (add[times[a][i]][times[b][k]], add[times[a][j]][times[b][l]],
                add[times[c][i]][times[d][k]], add[times[c][j]][times[d][l]])

    def adj(X):
        a, b, c, d = X
        return d, neg[b], neg[c], a

    def det(X):
        a, b, c, d = X
        return sub[times[a][d]][times[b][c]]

    def conj(X, Y):
        return mul(mul(X, Y), adj(X))

    U = [(1, i, 0, 1) for i in elems]
    multipliers = [U[0], (0, neg[1], 1, 0), (1, 0, 1, 1)]
    if e >= 2:
        def bracket(X, Y):
            return mul(conj(X, Y), adj(Y))
        H = bracket(U[1], multipliers[2])
        K = bracket(U[1], (1, 0, p, 1))
        leading = (add[1][p], neg[add[p][p]], p, sub[1][p])
        assert all(val[sub[i][j]] >= 2 for i, j in zip(bracket(H, K), leading))
        assert val[bracket(H, K)[2]] == 1
    if n <= 8:
        matrices = [A for A in product(elems, repeat=4) if not val[det(A)]]
        # The projective line has representatives (1,y) or (x,1) with x nonunit.
        line = [(1, y) for y in elems] + [(x, 1) for x in elems if val[x]]
        SL = [A for A in matrices if det(A) == 1]
        assert len(SL) == n**3 - n**3//(p*p)
        for T in (U[1], U[p**(e-1)], (1, 1, 0, neg[1])):
            fixed = 0
            for x, y in line:
                i, _, j, _ = mul(T, (x, 0, y, 0))
                fixed += times[x][j] == times[y][i]
            # Stabilizer of (1,0). T fixes this origin.
            successes = sum(mul(conj(X, T), adj(T))[2] == 0 for X in SL)
            assert fixed * len(SL) == successes * len(line)
    else:
        # Larger rings exercise the nontrivial density cutoff at every depth.
        matrices = [(1, 1, 1, 0), (0, neg[1], 1, 0)]
        matrices += [(1, 0, p**j % n, 1) for j in range(e+1)]

    tested = retained = 0
    Z = {i for i in elems if i % 3 != 1}
    depths = set()
    for A in matrices:
        a, b, c, d = A
        h = min(val[b], val[c], val[sub[a][d]])
        assert min(val[conj(g, A)[2]] for g in multipliers) == h
        if val[c] != h:
            continue
        tested += 1
        depths.add(h)
        M = [conj(X, A) for X in U]
        # Count by the smallest k for which the triple survives. Only the
        # three observed entries are used as keys, never the missing entry.
        buckets = [Counter() for _ in range(e+2)]
        subset = [0] * (e+2)
        for x, y in product(elems, repeat=2):
            r = sub[x][y]
            left = mul(M[x], adj(M[y]))
            for z in elems:
                s = sub[z][y]
                P = times[r][s]
                D = add[det(A)][times[times[c][c]][P]]
                k = 1 + max(val[r], val[s], val[add[r][s]], val[D])
                if k <= e:
                    assert val[P] + val[D] <= 2*(k-1)
                    i, _, j, l = mul(left, M[z])
                    buckets[k][i, j, l] += 1
                    if x in Z and y in Z and z in Z:
                        subset[k] += 1
        counts = Counter()
        for k in range(1, e+1):
            counts.update(buckets[k])
            assert max(counts.values(), default=0) <= 2*p**(7*h+3*(k-1))
            if p**k >= 6:
                assert 4*sum(counts.values()) >= n**3  # Z is the whole ring
            if p**k * len(Z) >= 6*n:
                assert 4*sum(subset[:k+1]) >= len(Z)**3
        retained += sum(counts.values())
    assert depths == set(range(e+1))
    print(f"{name}: {tested} matrices with v(c)=h, {retained} retained triples.")


def constants():
    # eta = delta/3. The lower bound is (5/12) eta^3, the upper factor is 30.
    coefficient = 72 * 6**2 * 3**5
    assert coefficient == 629856
    assert coefficient * 5**14 < 2**53
    bound = coefficient * 252**5
    for q in (2, 3, 4, 5, 7, 11, 25, 49):
        for delta in (Fraction(1), Fraction(1, 2), Fraction(1, 252)):
            k = 1
            while q**k * delta < 18:
                k += 1
            assert q**(2*(k-1)) < (18/delta)**2
            assert 72*(3/delta)**3*q**(2*(k-1)) <= coefficient/delta**5
    print(f"At delta >= 1/252, m <= {bound} q^(7h).")
    assert 168**15 < 2**111
    assert 2+53*2**220+54*111 < 2**226
    assert Fraction(504,168**3)<Fraction(1,84)
    assert Fraction(1, 24) - Fraction(3, 168) == Fraction(1, 42)
    print("Depth-three commutator and product estimate constants passed.")


if __name__ == "__main__":
    exact()
    for p, e, eq in [(2, 1, False), (2, 2, False), (2, 3, True), (3, 1, False),
                     (2, 5, True), (2, 5, False), (3, 3, False)]:
        finite(p, e, eq)
    constants()
