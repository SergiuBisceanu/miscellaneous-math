"""Reconstruct the first-page example and the two halves of its face diagram."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd
import re

from rank import (ROOT, TRIPLES, det, general, inv, lattice, mul, norm2, root,
                  shape, sub)

TEX = (ROOT / 'papers/clusters/paper.tex').read_text()
LABELS = 'OUPVWQRX'  # X denotes infinity.


def edges(points):
    for i, j in permutations(points, 2):
        a, b = points[i], points[j]
        if all(det(sub(b, a), sub(p, a)) > 0
               for k, p in points.items() if k != i and k != j):
            yield i+j


def faces(points):
    counts = Counter()
    for p in LABELS:
        if p == 'X':
            view = points
        else:
            view = {j: inv(sub(q, points[p])) for j, q in points.items() if j != p}
            view['X'] = (0, 0)
        for edge in edges(view):
            counts[frozenset(p+edge)] += 1
    assert len(counts) == 12 and set(counts.values()) == {3}
    return set(counts)


def caps():
    # The common boundary is OUWV. Read each cap's interior edges from the TeX.
    triples = set()
    for paths in re.findall(r'\\draw\[black!60,[^\]]+\] ([^;]+);', TEX):
        graph = {frozenset(e) for e in ('OU', 'UW', 'WV', 'VO')}
        for path in paths.split():
            letters = re.findall(r'\(([A-Z])\)', path)
            graph.update(frozenset(e) for e in zip(letters, letters[1:]))
        assert len(graph) == 11
        for tri in combinations(LABELS, 3):
            if all(frozenset(e) in graph for e in combinations(tri, 2)):
                triples.add(frozenset(tri))
    return triples


def pair(s):
    return tuple(map(F, s.strip('()').split(',')))


def check(pts, drawing, diameter, expected):
    assert general(pts)
    n = {i: mul(z, inv(pts[1])) for i, z in zip(LABELS, pts)}
    assert n['P'] == (F(378, 625), -F(96, 625))
    for label in 'OUP':
        assert n[label] == pair(re.search(r'\\coordinate \(' + label +
                                          r'\) at (\([^)]+\));', TEX)[1])
    v, w, q, r, path = re.findall(r'\{([^{}]+)\}', drawing)
    for label, point in zip('VWQR', [v, w, q, r]):
        assert all(abs(d) <= F(1, 2_000_000) for d in sub(n[label], pair(point)))
    rim = re.findall(r'\(([A-Z])\)', path)
    assert {frozenset(e) for e in edges(n)} == {
        frozenset(e) for e in zip(rim, rim[1:]+rim[:1])}
    d = {(i, j): root(norm2(sub(pts[i], pts[j]))) for i, j in combinations(range(7), 2)}
    assert all(d.values()) and max(d.values()) == diameter*gcd(*d.values())
    assert [shape(d[i, j], d[i, k], d[j, k]) for i, j, k in TRIPLES] == expected
    return n


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable the checks.")
    a = F(15, 195), F(112, 195)
    b = F(2035, 8405), F(7392, 8405)
    shapes = [(53, 78, 125), (119, 156, 205), (106, 119, 195),
              (119, 156, 187), (106, 113, 119)]
    first, second = re.findall(r'^\\clusterpicture.*', TEX, re.M)
    left = check(lattice(a, b), first, 662_026_750, shapes)
    check(lattice(inv(a), inv(b)), second, 47_570_250, shapes[:1]+shapes[3:]+shapes[1:3])
    assert faces(left) == caps()
    print("Both drawings verified, including primitive diameters, shapes, hulls and all 12 faces.")


if __name__ == '__main__':
    main()
