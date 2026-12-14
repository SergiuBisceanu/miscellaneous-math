"""Independent check of the thirteen integrals and (11), using only Python.
Run with Python 3.8+ and enabled assertions. The comparisons use rationals.
Displayed approximations are rounded for readability.

Work in x=R-1/2, R=sin(theta), y=cos(theta). On the complex disk |x|<=1,
|1+R|>=1/2 and |1+R|<=5/2. For k=sqrt((1+R)/2), 1/2<=|k|<9/8.
With l=1.14-.21R this gives .4<|h|<2, |h'|<1. The minimum real
parts of the factors of J* exceed .77 and .38 as |Im R|<=1. Thus
.29<|J*|<2, |J*'|<2, |w|<200 and |w'|<2700. Since |y^2|<4,
all 13 analytic integrands are bounded by 10^8. Cauchy's estimate
bounds the tail beyond degree n on |x|<=1/2 by 10^8/2^n.

Integrate powers of R by the sine integral recurrence. Rational bounds
for pi come from Machin's identity. No polynomial tables or input data.
"""

from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
n = 80
a = F(7, 50)
K = 10**60


def atan_bounds(d):
    # Consecutive odd and even truncations bound arctan(1/d).
    t = sum(F((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(50))
    return t, t + F(1, 101 * d**101)


lo, hi = atan_bounds(5)
s, t = atan_bounds(239)
pi = (16 * lo - 4 * t, 16 * hi - 4 * s)
root = isqrt(3 * K * K)
sqrt3 = (F(root, K), F(root + 1, K))
assert sqrt3[0] ** 2 < 3 < sqrt3[1] ** 2
assert 3 < pi[0] < pi[1] < F(22, 7)
assert pi[1] - pi[0] < F(1, K)


# Truncated rational power series, retaining one extra term for derivatives.
class Jet(tuple):
    def __new__(cls, data):
        if isinstance(data, (int, F)):
            data = [data]
        result = [F(v) for v in data][: n + 2]
        while len(result) > 1 and not result[-1]:
            result.pop()
        return tuple.__new__(cls, result)

    def at(self, i):
        return self[i] if i < len(self) else F(0)

    def __add__(self, other):
        b = Jet(other)
        return Jet(self.at(i) + b.at(i) for i in range(max(len(self), len(b))))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-v for v in self)

    def __sub__(self, other):
        return self + (-Jet(other))

    def __rsub__(self, other):
        return Jet(other) + (-self)

    def __mul__(self, other):
        b = Jet(other)
        out = [F(0)] * min(n + 2, len(self) + len(b) - 1)
        for i, v in enumerate(self):
            for j in range(min(len(b), len(out) - i)):
                out[i + j] += v * b[j]
        return Jet(out)

    __rmul__ = __mul__

    def __truediv__(self, other):
        den = Jet(other)
        q = []
        for i in range(n + 2):
            q.append(
                (
                    self.at(i)
                    - sum(den[j] * q[i - j] for j in range(1, min(i + 1, len(den))))
                )
                / den[0]
            )
        return Jet(q)

    def __pow__(self, p):
        assert p >= 0
        out = Jet(1)
        for _ in range(p):
            out = out * self
        return out

    def diff(self):
        return Jet([i * v for i, v in enumerate(self) if i] or [0])


mom = [F(1), F(1, 4)]  # odd moments are multiples of pi
for k in range(2, n + 1):
    mom.append(F(k, k + 1) * mom[-2])


def average(f, irr=False):
    # Integral of the Taylor polynomial = b0 + b1*pi, times sqrt(3) if needed.
    b = [F(0), F(0)]
    for j, c in enumerate(f[: n + 1]):
        for i in range(j + 1):
            b[i % 2] += c * comb(j, i) * F(-1, 2) ** (j - i) * mom[i]
    values = [(b[0] + b[1] * p) * q for p in pi for q in (sqrt3 if irr else [1])]
    err = F(10**8, 2**n)
    return min(values) - err, max(values) + err


def integral_bounds():
    R = Jet([F(1, 2), 1])
    y2 = 1 - R**2
    # h and w are represented after division by sqrt(3).
    # k = sqrt(1+2x/3)/2. Check the square as a formal Taylor series.
    k = [F(1, 2)]
    for i in range(1, n + 2):
        k.append(k[-1] * F(3 - 2 * i, 3 * i))
    assert 3 * Jet(k) ** 2 == F(1, 2) * (1 + R)
    h = Jet(k) * (1 + a - F(3, 2) * a * R)
    C = (1 - 2 * a) * (1 + a) + F(9, 4) * a * a * R**2
    J = C * (C + F(3, 2) * a * (2 - a) * R**2)
    w = J / (27 * h**5)
    L = F(1, 2) * (3 * y2 - 1)
    results = {
        "h2": average(L * h, True),
        "w2": average(L * w, True),
        "Dh": average(3 * y2 * h.diff() ** 2),
        "Dw": average(3 * y2 * w.diff() ** 2),
        "w2mean": average(3 * w**2),
    }
    for ell in (1, 2):
        for j in range(2 * ell + 1):
            results[ell, j] = average(y2**j / (9 * h**4 * J ** (ell - 1)))
    for key, (lo, hi) in results.items():
        assert hi - lo < F(1, 10**15)
        print(f"{key!s:>7}  {float((lo + hi) / 2):.14f}   width < 1e-15")
    return results


# Independent determinant from the real Hessian of the quartic potential.
# Rotate to (1,0) with tangent axes e_theta, e_phi. In these coordinates
# (e_i.sigma)u are the last two unit vectors and the radial unit vector.
# Use the Leibniz formula directly. Radicals are kept as squared arguments.
perms = []
for p in permutations(range(4)):
    sign = (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
    perms.append((p, sign))


def det4(H):
    result = 0
    for p, sgn in perms:
        c, r = sgn, F(1)
        for i, j in enumerate(p):
            x = H[i][j]
            if isinstance(x, tuple):
                c *= x[0]
                r *= x[1]
            else:
                c *= x
        if c:
            sq = F(isqrt(r.numerator), isqrt(r.denominator))
            assert sq * sq == r
            result += c * sq
    return result


def jac(lam, z, v):
    # z=cos(theta)^2, v=cos(phi)^2. Only products with even
    # multiplicities of each radical contribute to the determinant.
    l1, l2, l3 = lam
    A = l1 * v + l2 * (1 - v)
    C = l1 * (1 - v) + l2 * v
    x = (1 - z) * A + z * l3
    h = z * A + (1 - z) * l3
    base = 1 - a / 2
    k = 3 * a / 2
    d = base + k * x
    m = base - k * x
    u, r = k * (A - l3), z * (1 - z)
    w, s = k * (l2 - l1), (1 - z) * v * (1 - v)
    b = (2 * w, z * v * (1 - v))
    H = [
        [3 * d, 0, (3 * u, r), (3 * w, s)],
        [0, d, (-w, s), (u, r)],
        [(3 * u, r), (-w, s), m + 2 * k * h, b],
        [(3 * w, s), (u, r), b, m + 2 * k * C],
    ]
    return det4(H) / 3


# In a determinant term the half-powers of z, 1-z, v and 1-v cancel
# in pairs (inspect the off-diagonal entries of H). The degree in each
# variable is at most four. On a 5 by 5 grid we verify it is actually
# at most two in each, before squaring. Thus Delta^2 has azimuthal
# frequencies at most eight, integrated exactly by the 12th roots of unity.
# The resulting v weights are 1,2,0,2,1 divided by six.
def moment_weights(alpha, beta):
    # Return the coefficients of the eight meridian integrals, followed by
    # the constant term in (11), at one point of the eigenvalue triangle.
    lam = [beta / 3, alpha / 2 + beta / 3, 1 - alpha / 2 - 2 * beta / 3]
    assert sum(lam) == 1 and min(lam) >= 0
    result = [F(0)] * 8
    grid = []
    for jv, mul in enumerate([1, 2, 0, 2, 1]):
        v = F(jv, 4)
        vals = []
        for i in range(5):
            z = F(i, 4)
            axial = jac((0, 0, 1), z, v)
            C = (1 - 2 * a) * (1 + a) + F(9, 4) * a * a * (1 - z)
            assert axial == C * (C + F(3, 2) * a * (2 - a) * (1 - z))
            vals.append(jac(lam, z, v) - axial)
        grid.append(vals)
        d0 = vals[0]
        d2 = 2 * (vals[4] - 2 * vals[2] + vals[0])
        d1 = vals[4] - d2 - d0
        assert all(
            d0 + d1 * F(i, 4) + d2 * F(i, 4) ** 2 == v0 for i, v0 in enumerate(vals)
        )
        # Accumulate Delta and -9 Delta^2 / 20 in ascending powers of z.
        for i, x in enumerate((d0, d1, d2)):
            result[i] += x * mul / 6
            for j, y in enumerate((d0, d1, d2)):
                result[3 + i + j] -= F(9, 20) * x * y * mul / 6
    for col in zip(*grid):
        assert len(col) == 5
        for i in [0, 1]:
            assert col[i + 3] - 3 * col[i + 2] + 3 * col[i + 1] - col[i] == 0
    m = (3 * sum(t * t for t in lam) - 1) / 2
    p = 1 - max(lam)
    cost = F(94, 10000) * p + F(17, 8) * a * a * (1 - m)
    return result + [-F(3, 2) * cost - (p + 1 - m) / 10000]


def solve(A, B):
    # Solve Bernstein collocation equations with 9 simultaneous right sides.
    rows = [x + y for x, y in zip(A, B)]
    m = len(rows)
    for k in range(m):
        j = next(j for j in range(k, m) if rows[j][k])
        rows[k], rows[j] = rows[j], rows[k]
        lead = rows[k][k]
        rows[k] = [x / lead for x in rows[k]]
        for j in range(m):
            if k != j and rows[j][k]:
                scale = rows[j][k]
                rows[j] = [x - scale * y for x, y in zip(rows[j], rows[k])]
    result = [row[m:] for row in rows]
    for lhs, rhs in zip(A, B):
        assert [sum(t * u for t, u in zip(lhs, col)) for col in zip(*result)] == rhs
    return result


def check_bernstein(I):
    idx = [(i, j) for i in range(9) for j in range(9 - i)]
    # A holds the degree-eight Bernstein basis evaluated at the 45 nodes.
    # B holds data from the Hessian, independent of the expanded quartic.
    A, B = [], []
    for i, j in idx:
        x, y = F(i, 8), F(j, 8)
        row = [
            comb(8, k) * comb(8 - k, b) * x**k * y**b * (1 - x - y) ** (8 - k - b)
            for k, b in idx
        ]
        assert sum(row) == 1
        A.append(row)
        B.append(moment_weights(x, y))
    coefs = solve(A, B)
    intervals = [I[ell, k] for ell in (1, 2) for k in range(2 * ell + 1)] + [(1, 1)]
    bounds = {}
    for pair, row in zip(idx, coefs):
        bounds[pair] = tuple(
            sum(op(c * x, c * y) for c, (x, y) in zip(row, intervals))
            for op in (min, max)
        )
    assert bounds.pop((0, 0)) == (0, 0)
    lo, hi = bounds[8, 0]
    assert len(bounds) == 44
    assert F(1, 1000) < lo <= hi < min(t[0] for k, t in bounds.items() if k != (8, 0))
    assert hi - lo < F(1, 10**15)
    print(
        "All 44 lower bounds exceed 1/1000. Unique smallest at (8,0):",
        f"{float((lo + hi) / 2):.14f} (width < 1e-15)",
    )
    return bounds


def verify():
    I = integral_bounds()
    for name, lower, upper in [
        ("h2", "-.009", "-.008"),
        ("w2", "-.025", "-.0239"),
        ("Dh", "0", ".0043"),
        ("Dw", "0", ".179"),
        ("w2mean", "0", "2.15"),
    ]:
        assert F(lower) < I[name][0] <= I[name][1] < F(upper)
    return I, check_bernstein(I)


if __name__ == "__main__":
    verify()
