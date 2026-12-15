"""Exact face products and the binary discriminant on Bring's curve."""

from sympy import (
    I, QQ, Poly, discriminant, expand, groebner, prod, radsimp, resultant,
    simplify, sqrt, symbols,
)

# Use p = x + iy, q = x - iy, z. The north pole is (0,0,√5) and
# the five upper vertices are (2r,2/r,1) with r^5 = 1, plus antipodes.
p, q, z, r, t = symbols("p q z r t")
s = sqrt(5)
phi = (1 + s) / 2
# Sum the upper vertices at angles ±144° with the pole or with (-2,-2,-1).
# These are representatives of the two fivefold orbits of upward normals.
normals = [(-2 * phi, 2 + s), (-2 * phi - 2, 1)]
norm2 = 15 + 6 * s
assert all(expand(x**2 + h**2 - norm2) == 0 for x, h in normals)


def fibre(F, weight, expected_sextic):
    assert 4 * F.diff(p, q) + F.diff(z, 2) == 0
    assert F.subs({p: 0, q: 0}) == 0
    # Rotation acts by r^weight, so one upper vertex suffices.
    assert F.subs({p: 2, q: 2, z: 1}) == 0
    assert all((i - j - weight) % 5 == 0 for i, j, k in Poly(F, p, q, z).monoms())
    psi = expand(F.subs({p: -2 * t**2, q: 2, z: 2 * t}))
    assert psi == expected_sextic
    # The product of the five character values is 1. Normalise both
    # normals to unit length before taking the fifth power.
    pair = prod(F.subs({p: x, q: x, z: h}) for x, h in normals)
    product = expand(simplify(pair / norm2**3) ** 5)
    # Move infinity to a finite point before taking the discriminant.
    f = Poly(expand(t**6 * psi.subs(t, 1 + 1 / t)), t)
    assert f.degree() == 6
    return product, f.discriminant()


F = (2 * p**2 * z - q**3) / 8
G = p * (p * q - 4 * z**2) / 40
P, D = fibre(F, 2, 2 * t**5 - 1)
assert D == 2**6 * 5**5
assert simplify(P / D * 2**6 * 3**15 * 5**7 * s) == 1
P0, D0 = fibre(G, 1, t**4)
assert D0 == 0 and P0 == -P / 5**10

# For a primitive fifth root r, use q_j = cover(r^(-j)p, r^j q, z).
# Fourier inversion gives (i/√5) r^(2j) for F, (i/(5√5)) r^j for G.
x, y = (p + q) / 2, (p - q) / (2 * I)
cover = y * (x + phi * z) * (phi * x - z) / (1 + phi**2)
H = F + 5 * G
assert simplify(I * s * cover - H + H.xreplace({p: q, q: p})) == 0

# A second check, now with four free coefficients. The other two cubics
# are obtained from F and G by swapping p and q. The Fourier coefficients
# of the general cubic are (i/√5) h(r), as r runs over the fifth roots.
a, b, c, d = symbols("a b c d")
h = a * r**2 + b * r / 5 - c * r**3 - d * r**4 / 5
sextic = a * (2 * t**5 - 1) + b * t**4 + c * (2 * t + t**6) - d * t**2
assert expand(
    (a * F + b * G + (c * F + d * G).xreplace({p: q, q: p})).subs(
        {p: -2 * t**2, q: 2, z: 2 * t}
    ) - sextic
) == 0


def power_sum(j):
    # Sum h(r)^j using the orthogonality of fifth roots of unity.
    return 5 * sum(k for (n,), k in Poly(h**j, r).terms() if n % 5 == 0)


bring = groebner([power_sum(2), power_sum(3)], a, b, c, d, order="grevlex", domain=QQ)
e5_squared = -resultant(r**5 - 1, h, r) ** 2 / 5**5
# Each orbit product is a resultant. Compute once over Q before substitution.
orbit = resultant(r**5 - 1, a * r**2 + b * r + c * r**3 + d * r**4, r)


def orbit_product(x, height):
    u, v = (expand(f.subs({p: x, q: x, z: height})) for f in (F, G))
    return expand(orbit.xreplace({a: a * u, b: b * v, c: c * u, d: d * v}))


# At ten normals, cubic homogeneity contributes norm2^(-15).
weighted_product = expand(
    prod(orbit_product(*n) for n in normals) * expand(s * radsimp(1 / norm2) ** 15)
)
relation = expand(
    discriminant(sextic, t) / 32 + 5**10 * e5_squared
    - 3**15 * 5**7 * weighted_product
)
assert bring.reduce(relation)[1] == 0
print("Two test fibres and the discriminant identity on Bring's curve verified.")
