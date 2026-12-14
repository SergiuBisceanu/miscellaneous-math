"""Cross-check the rotation determinant against arXiv:2507.11888, Appendix.

Run with Python 3.9+. Exact arithmetic in F_10009, never floating point.
All projective identities checked here are only certificates modulo that prime.
"""

from itertools import product
from math import factorial, prod

P = 10009
assert all(P % n for n in range(2, 101))
assert 4070**2 % P == 5


def inv(x):
    return pow(x, -1, P)


phi = (1 + 4070) * inv(2) % P
A = [(0, 1, phi), (1, phi, 0), (phi, 0, 1)]
VERTICES = {
    (x * s % P, y * t % P, z * u % P)
    for x, y, z in A
    for s, t, u in product((-1, 1), repeat=3)
}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % P


def rotate(q, v):
    """Vector part of q (0, v) conjugate(q), divided by D."""
    w, x, y, z = q
    a, b, c = v
    cross = (y * c - z * b, z * a - x * c, x * b - y * a)
    d = dot(q, q)
    e = 2 * dot(q[1:], v)
    r = inv(d)
    return tuple(
        ((2 * w * w - d) * s + e * t + 2 * w * u) * r % P
        for s, t, u in zip(v, q[1:], cross)
    )


def chs_orbit():
    """Orbit of e1 under right multiplication by CHS's four generators in xyzw."""
    a = phi
    half = inv(2)
    roots = {(1, 0, 0, 0)}
    todo = list(roots)
    while todo:
        x, y, z, w = todo.pop()
        for v in [
            (-x, y, z, w),
            (x, -y, z, w),
            (
                (a * x + (a - 1) * y - z) * half,
                ((a - 1) * x + y + a * z) * half,
                (-x + a * y + (1 - a) * z) * half,
                w,
            ),
            (z, -w, -x, y),
        ]:
            v = tuple(t % P for t in v)
            if v not in roots:
                roots.add(v)
                todo.append(v)
            assert len(roots) <= 120
    assert len(roots) == 120 and all(dot(v, v) == 1 for v in roots)
    return roots


def quaternion_roots():
    raw = chs_orbit()
    for order in [(3, 0, 1, 2), (3, 1, 0, 2)]:
        roots = {tuple(v[i] for i in order) for v in raw}
        if all(rotate(q, v) in VERTICES for q in roots for v in VERTICES):
            print(
                "CHS coordinates forming (w, x, y, z):",
                "".join("xyzw"[i] for i in order),
            )
            return roots
    raise AssertionError("Mismatched handedness")


# Only even exponents occur. Index polynomials by half the exponents.
def compositions(d):
    for i in range(d + 1):
        for j in range(d + 1 - i):
            for k in range(d + 1 - i - j):
                yield (i, j, k, d - i - j - k)


def multinomial(d, e):
    return factorial(d) // prod(factorial(i) for i in e)


def laplacian(f):
    g = {}
    for e, c in f.items():
        for i, k in enumerate(e):
            if k:
                a = list(e)
                a[i] -= 1
                a = tuple(a)
                g[a] = (g.get(a, 0) + 2 * k * (2 * k - 1) * c) % P
    return g


def invariant_data(roots):
    # The Reynolds sum in the Appendix is over all 14400 elements,
    # hence each of 120 roots occurs 120 times.
    for i in range(4):
        assert all(q[:i] + (-q[i] % P,) + q[i + 1 :] in roots for q in roots)
    f12 = {}
    for e in compositions(6):
        E = tuple(2 * i for i in e)
        s = sum(prod(pow(x, i, P) for x, i in zip(q, E)) for q in roots)
        g12 = 64 * 120 * inv(29925) * multinomial(12, E) * s % P
        f12[e] = 19 * inv(4) * (multinomial(6, e) - g12) % P
    assert f12[6, 0, 0, 0] == 0 and f12[5, 1, 0, 0] == 1
    assert [f12[6 - i, i, 0, 0] for i in range(7)] == [0, 1, P - 3, 7, P - 3, 1, 0]
    square = {}
    for a, c in f12.items():
        for b, d in f12.items():
            e = tuple(i + j for i, j in zip(a, b))
            square[e] = (square.get(e, 0) + c * d) % P
    g20 = {e: c * inv(120) % P for e, c in laplacian(laplacian(square)).items()}
    assert g20[10, 0, 0, 0] == 1
    return f12, g20


def evaluate(f, powers):
    a, b, c, d = powers
    return sum(t * a[i] * b[j] * c[k] * d[l] for (i, j, k, l), t in f.items()) % P


def chs24(q, data):
    d = dot(q, q)
    powers = [[pow(x, 2 * i, P) for i in range(11)] for x in q]
    f12, g20 = [evaluate(f, powers) for f in data]
    f20 = 5 * inv(968) * (-3 * pow(d, 10, P) - 224 * pow(d, 4, P) * f12 + 3 * g20) % P
    return (d * d * f20 - f12 * f12) * inv(3) % P


def det(m):
    n = len(m)
    t = 1
    for j in range(n):
        k = next((i for i in range(j, n) if m[i][j]), None)
        if k is None:
            return 0
        if k != j:
            t = -t
            m[j], m[k] = m[k], m[j]
        p = m[j][j]
        t = t * p % P
        for i in range(j + 1, n):
            c = m[i][j] * inv(p) % P
            m[i] = [(x - c * y) % P for x, y in zip(m[i], m[j])]
    return t


def determinant24(q):
    # Same norm for each vector. No square roots needed.
    v = A + [rotate(q, a) for a in A]
    r = inv(dot(A[0], A[0]))

    def entry(a, b):
        x = dot(a, b) * r % P
        return (5 * x**3 - 3 * x) * inv(2) % P

    return pow(dot(q, q), 12, P) * det([[entry(a, b) for a in v] for b in v]) % P


def main():
    roots = quaternion_roots()
    data = invariant_data(roots)
    assert all(chs24(q, data) == determinant24(q) == 0 for q in roots)
    base = (1, 1, 0, 0)
    assert chs24(base, data) == 1
    ratio = determinant24(base) * inv(chs24(base, data)) % P
    # Within our triple every off-diagonal entry is -1/sqrt(5).
    single = (2 * inv(5) * (1 - inv(4070))) % P
    assert ratio == 1728 * single**2 % P
    print("D^12 det / f24 =", ratio, "mod", P)
    print(
        "After division by both single-triple determinants", ratio * inv(single**2) % P
    )
    # D^18 clears the denominators of the six cross entries in a
    # determinant term. Compare degree-36 forms on an interpolation
    # simplex, using w=1. Here D lies between 1 and 1+36^2 < P.
    total = zero = 0
    for x, y, z, _ in compositions(36):
        q = (1, x, y, z)
        f = chs24(q, data)
        g = determinant24(q)
        assert (g - ratio * f) % P == 0, (q, g, f)
        total += 1
        zero += f == 0
    print(total, "simplex points verified,", zero, "common zeros")


if __name__ == "__main__":
    main()
