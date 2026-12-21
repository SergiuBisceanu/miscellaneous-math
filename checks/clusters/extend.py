"""Replay triangle extension using only the ordered integer side triples."""
from ast import literal_eval
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd, isqrt, lcm
from pathlib import Path


def placements(t):
    """Third points over the directed edge from 0 to 1."""
    a, b, c = t
    h = isqrt((a+b+c)*(a+b-c)*(a-b+c)*(b+c-a))
    for e, u, v in sorted(set(permutations(t))):
        for y in (h, -h):
            yield e*e+u*u-v*v, y, 2*e*e


def attach(t, p, q):
    x, y, d = t
    u, v = q[0]-p[0], q[1]-p[1]
    a, b = p[0]*d+u*x-v*y, p[1]*d+v*x+u*y
    k = gcd(a, b, d)
    return a//k, b//k, d//k


def compatible(p, q):
    a, b, c = p
    x, y, d = q
    n = (a*d-x*c)**2+(b*d-y*c)**2
    return n > 0 and isqrt(n)**2 == n


def scaled(points):
    k = lcm(*(d for x, y, d in points))
    return [(x*(k//d), y*(k//d)) for x, y, d in points]


def project(a, b, c):
    x, y = b[0]-a[0], b[1]-a[1]
    u, v = c[0]-a[0], c[1]-a[1]
    return x*u+y*v, x*v-y*u


def sq(a, b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2


def general(pts):
    if any(project(*t)[1] == 0 for t in combinations(pts, 3)):
        return False
    for a, b, c, d in combinations(pts, 4):
        x, y = project(a, b, c)
        u, v = project(a, b, d)
        # Compare the signed cotangents at c and d subtended by ab.
        if y*(sq(a, d)-u) == v*(sq(a, c)-x):
            return False
    return True


def extend(base, options):
    a, b, c = next(placements(base))
    vertices = [(0, 0), (c, 0), (a, b)]
    root = [(x, y, 1) for x, y in vertices]
    extra = set()
    for i, opposite in enumerate(root):
        for family in options:
            for t in family:
                p = attach(t, vertices[i-2], vertices[i-1])
                if compatible(opposite, p) and general(scaled(root+[p])):
                    extra.add(p)
    pts = sorted(extra)
    later = [set() for _ in pts]
    for i, j in combinations(range(len(pts)), 2):
        if compatible(pts[i], pts[j]):
            later[i].add(j)
    for i, js in enumerate(later):
        for j in js:
            common = js & later[j]
            for k in common:
                for m in common & later[k]:
                    out = scaled(root+[pts[t] for t in (i, j, k, m)])
                    if general(out):
                        lengths = [sq(p, q) for p, q in combinations(out, 2)]
                        assert all(isqrt(x)**2 == x for x in lengths)
                        yield Fraction(isqrt(max(lengths)), isqrt(min(lengths)))


def replay(lib, lower):
    options = [list(placements(t)) for t in lib]
    ratios = set()
    for i, base in enumerate(lib):
        ratios.update(extend(base, options[i:]))
    print(len(lib), "shapes yield", len(ratios), "distinct ratios of extremes")
    if len(ratios) < lower:
        raise ValueError("Too few triangle extensions")


if __name__ == "__main__":
    source = (Path(__file__).resolve().parents[2] / "Clusters" / "Data.lean").read_text()
    triples = literal_eval(source.split("def library : List Shape := ")[1].split("]")[0]+"]")
    replay([t for t in triples if t[-1] <= 6_000_000], 14)
    replay(triples, 36)
