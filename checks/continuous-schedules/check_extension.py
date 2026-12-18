"""Exact checks for Section 8. Uses the independent Section 7 implementation.

Raw lists may have arbitrary signs at repeated cuts. Check that refinement
and clipping agree on deletion, even at both endpoints. Separately test
all ternary vertex data on a 2 by 2 mesh with cell oscillation below one.
"""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

from check_prescribed import Schedule, prescribed

counts = Counter()


def indices(edges):
    return product(*(range(len(axis) - 1) for axis in edges))


def at(s, point):
    return tuple(bisect_right(e, x) - 1 for e, x in zip(s.edges, point))


def padded(s, rng):
    """Add repeated internal cuts and repeated endpoints, with bogus signs."""
    edges = tuple(tuple(sorted(e + (e[0], e[-1], rng.choice(e)))) for e in s.edges)
    labels = {}
    for box in indices(edges):
        lo = tuple(e[i] for i, e in zip(box, edges))
        if all(e[i] < e[i + 1] for i, e in zip(box, edges)):
            labels[box] = s.labels[at(s, lo)]
        else:
            labels[box] = rng.choice((-1, 1))
    return Schedule(edges, labels)


def sample(n, rng):
    edges = tuple(
        tuple(sorted({Q(0), Q(1), Q(rng.randrange(9), 8), Q(rng.randrange(9), 8)}))
        for _ in range(n)
    )
    return Schedule(edges, {i: rng.choice((-1, 1)) for i in indices(edges)})


def stage(s, u, step, t):
    """s supplies the unmodified grid in the first step, u in the last."""
    if step == 2:
        return stage(u, s, 0, 1 - t)
    if step == 0:
        first = s.edges[0]
    else:
        first = tuple(min(x, t) for x in u.edges[0]) + tuple(
            max(x, t) for x in s.edges[0]
        )
    edges = [tuple(sorted(set(first)))]
    for a, b in zip(s.edges[1:], u.edges[1:]):
        # A copy of 1 moves even when there is no internal cut.
        extra = (t * c for c in b[1:]) if step == 0 else b
        edges.append(tuple(sorted(set(a).union(extra))))
    edges = tuple(edges)
    labels = {}
    for box in indices(edges):
        mid = tuple((e[i] + e[i + 1]) / 2 for e, i in zip(edges, box))
        parent = u if step == 1 and mid[0] < t else s
        cell = at(parent, mid)
        assert all(
            a[k] <= e[i] < e[i + 1] <= a[k + 1]
            for k, i, a, e in zip(cell, box, parent.edges, edges)
        )
        labels[box] = parent.labels[cell]
        counts["parent containments"] += 1
    return Schedule(edges, labels)


def test_seams():
    rng = Random(817)
    for n in (1, 2, 3):
        for _ in range(24):
            s, u = sample(n, rng), sample(n, rng)
            a, b = padded(s, rng), padded(u, rng)
            for k in range(3):
                for t in (Q(0), Q(1, 4), Q(1, 2), Q(2, 3), Q(1)):
                    assert stage(s, u, k, t) == stage(a, b, k, t)
                    counts["deletion comparisons"] += 1
            assert stage(a, b, 0, Q(0)) == s
            assert stage(a, b, 0, Q(1)) == stage(a, b, 1, Q(0))
            assert stage(a, b, 1, Q(1)) == stage(a, b, 2, Q(0))
            assert stage(a, b, 2, Q(1)) == u
            counts["seams and ends"] += 4


def test_margin():
    cells = tuple(product(range(2), repeat=2))
    vertices = [[(i + x) * 3 + j + y for x, y in cells] for i, j in cells]
    bank = {}
    for v in product((Q(0), Q(1, 2), Q(1)), repeat=9):
        # Multilinear interpolation has its extrema at cell vertices.
        vals = [[v[i] for i in ids] for ids in vertices]
        extrema = [(min(w), max(w)) for w in vals]
        r = max(b - a for a, b in extrema)
        if r == 1:
            counts["excluded oscillation one"] += 1
            continue
        delta = (1 - r) / 3
        z = []
        for low, high in extrema:
            a, b = max(0, 1 - high - delta), max(0, low - delta)
            assert a + b >= delta > 0
            z.append((b - a) / (a + b))
        key = tuple(z)
        if key not in bank:
            bank[key] = prescribed((2, 2), key)
        s = bank[key]
        assert s.cuts <= 4
        for box, sign in s.labels.items():
            hits = 0
            for cell, (low, high) in zip(cells, extrema):
                if all(
                    e[i] < Q(j + 1, 2) and e[i + 1] > Q(j, 2)
                    for e, i, j in zip(s.edges, box, cell)
                ):
                    assert high <= 1 - delta if sign == -1 else low >= delta
                    hits += 1
            assert hits > 0
            counts["margin checks"] += hits
        counts["maps"] += 1
    assert counts["maps"] + counts["excluded oscillation one"] == 3**9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    test_seams()
    test_margin()
    print(dict(counts))
