"""Exact checks for the decision tree of Schedules/Routing.lean.

prescribed(shape, z) takes one parameter per elementary cell in lexicographic
order. It returns a reduced full grid. Each separator is a cut of the whole
cube, including separators in unused branches. Only coincidences with other
cuts or the two endpoints can reduce the cost.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
from time import perf_counter
from typing import NamedTuple


class Schedule(NamedTuple):
    edges: tuple  # one sorted tuple per axis, including both endpoints
    labels: dict  # indexed by tuples of interval numbers

    @property
    def cuts(self):
        return sum(len(e) - 2 for e in self.edges)


class Test(NamedTuple):
    axis: int
    cut: Q
    left: object
    right: object


class Leaf(NamedTuple):
    sign: int
    strength: Q
    threshold: Q


UNIT = (Q(0), Q(1))
checks = Counter()


def gate(amplitude, threshold):
    return min(Q(1), max(Q(0), 2 * amplitude / threshold - 1))


def split(shape, offset):
    """Bisect the first nonsingleton direction at an original mesh wall."""
    i = next(i for i, size in enumerate(shape) if size > 1)
    k = shape[i] // 2
    left = shape[:i] + (k,) + shape[i + 1 :]
    right = shape[:i] + (shape[i] - k,) + shape[i + 1 :]
    origin = offset[:i] + (offset[i] + k,) + offset[i + 1 :]
    return i, left, right, origin


def routing(shape, z):
    """Build the complete tree before evaluating a single spatial point."""
    assert shape and min(shape) >= 1 and prod(shape) == len(z)
    amplitude = max(map(abs, z))
    assert amplitude <= 1

    def visit(size, offset, block, d):
        if len(block) == 1:
            return Leaf(1 if block[0] > 0 else -1, abs(block[0]), d)
        i, left, right, origin = split(size, offset)
        c = Q(origin[i], shape[i])  # physical position, no rescaling
        p, q = block[: prod(left)], block[prod(left) :]
        a = gate(max(map(abs, p)), d)
        b = gate(max(map(abs, q)), d)
        cut = c * a + (1 - c) * (1 - b)
        return Test(
            i, cut, visit(left, offset, p, d / 2), visit(right, origin, q, d / 2)
        )

    tree = visit(shape, (0,) * len(shape), z, Q(1, 2))
    return Test(0, 1 - gate(amplitude, Q(1)), Leaf(1, Q(1), Q(1)), tree)


def planes(tree):
    if isinstance(tree, Test):
        yield tree.axis, tree.cut
        yield from planes(tree.left)
        yield from planes(tree.right)


def grid(n, tree):
    walls = [set(UNIT) for _ in range(n)]
    for i, cut in planes(tree):
        walls[i].add(cut)
    edges = tuple(tuple(sorted(w)) for w in walls)
    labels = {}
    for box in product(*(range(len(e) - 1) for e in edges)):
        x = tuple((e[j] + e[j + 1]) / 2 for e, j in zip(edges, box))
        node = tree
        while isinstance(node, Test):
            node = node.left if x[node.axis] < node.cut else node.right
        labels[box] = node.sign
    return Schedule(edges, labels)


def prescribed(shape, z):
    shape = tuple(shape)
    return grid(len(shape), routing(shape, tuple(map(Q, z))))


def check_routes(s, tree):
    """Independently clip the cube along paths, without sampling midpoints."""
    reached = {}

    def walk(node, ranges):
        if isinstance(node, Leaf):
            # The halved thresholds must keep every reached leaf away from zero.
            assert node.strength >= node.threshold > 0
            indices = [
                range(e.index(lo), e.index(hi)) for e, (lo, hi) in zip(s.edges, ranges)
            ]
            for box in product(*indices):
                assert box not in reached
                reached[box] = node.sign
            return
        i, cut, left, right = node
        lo, hi = ranges[i]
        if lo < cut:
            walk(left, ranges[:i] + ((lo, min(hi, cut)),) + ranges[i + 1 :])
        if cut < hi:
            walk(right, ranges[:i] + ((max(lo, cut), hi),) + ranges[i + 1 :])

    walk(tree, (UNIT,) * len(s.edges))
    assert reached == s.labels
    checks["routed boxes"] += len(reached)


def verify(shape, z):
    z = tuple(map(Q, z))
    tree = routing(shape, z)
    s = grid(len(shape), tree)
    tests = tuple(planes(tree))
    assert len(tests) == len(z)
    assert all(0 <= cut <= 1 for _, cut in tests)
    assert len(s.edges) == len(shape)
    for e in s.edges:
        assert e[0] == 0 and e[-1] == 1
        assert all(e[i] < e[i + 1] for i in range(len(e) - 1))
    # Include every test in this comparison, independently of reachability.
    active = {(axis, cut) for axis, cut in tests if 0 < cut < 1}
    assert {(i, c) for i, e in enumerate(s.edges) for c in e[1:-1]} == active
    assert s.cuts == len(active) <= len(z) - (max(map(abs, z)) == 1)
    assert set(s.labels.values()) <= {-1, 1}
    check_routes(s, tree)

    # In mesh units the elementary intervals have integral endpoints.
    axes = [tuple(x * size for x in e) for size, e in zip(shape, s.edges)]
    for cell, sign in zip(product(*map(range, shape)), z):
        if abs(sign) != 1:
            continue
        overlaps = [
            [i for i in range(len(e) - 1) if e[i] < j + 1 and e[i + 1] > j]
            for e, j in zip(axes, cell)
        ]
        assert all(overlaps)
        for box in product(*overlaps):
            assert s.labels[box] == sign, (shape, z, cell, box, s)
            checks["forced intersections"] += 1
    checks["inputs"] += 1
    return s


def witnesses(shape):
    """Shift each wall a different, small distance to the right."""
    ranks = iter(range(1, prod(shape)))
    denominator = 2 * prod(shape) * max(shape)

    def visit(size, offset, d, amplitude):
        if prod(size) == 1:
            return (amplitude,)
        _, left, right, origin = split(size, offset)
        # The right gate is 1-epsilon. Its subtree is still strong at d/2.
        epsilon = Q(next(ranks), denominator)
        return visit(left, offset, d / 2, amplitude) + visit(
            right, origin, d / 2, d * (1 - epsilon / 2)
        )

    z = visit(shape, (0,) * len(shape), Q(1, 2), Q(1))
    # With maximum 3/4 the extra test contributes a new cut at 1/2.
    return z, (Q(3, 4),) + z[1:]


def check_unused():
    # The second row of parameters cannot be reached. Its separator still
    # crosses the first row, and moves even though every label stays +.
    for r, wall in [
        (Q(3, 16), Q(1, 4)),
        (Q(5, 32), Q(3, 8)),
        (Q(1, 8), Q(1, 2)),
        (Q(1, 4), Q(0)),
    ]:
        s = verify((2, 2), (1, 1, Q(-1, 32), -r))
        assert s.edges == (UNIT, tuple(sorted({*UNIT, Q(1, 2), wall})))
        assert set(s.labels.values()) == {1}
        checks["unused branch tests"] += 1
    # Even the entire tree may be bypassed by the initial positive leaf.
    s = verify((2, 3), (0,) * 6)
    assert s.edges == ((0, Q(1, 2), 1), (0, Q(1, 3), Q(2, 3), 1))
    assert set(s.labels.values()) == {1}
    checks["unused branch tests"] += 1


def check_limit(shape, z, direction):
    """Move nearby walls to their exact limits and delete collapsed strips."""
    eps = Q(1, 2**20)
    nearby = tuple((1 - eps) * x + eps * y for x, y in zip(z, direction))
    source = routing(shape, nearby)
    target = routing(shape, z)
    before, after = grid(len(shape), source), grid(len(shape), target)
    limits = [{x: x for x in UNIT} for _ in shape]
    for (i, near), (j, end) in zip(planes(source), planes(target)):
        assert i == j
        assert limits[i].setdefault(near, end) == end
    keep = []
    for i, e in enumerate(before.edges):
        projected = tuple(limits[i][x] for x in e)
        assert tuple(sorted(projected)) == projected
        assert tuple(sorted(set(projected))) == after.edges[i]
        keep.append([j for j in range(len(e) - 1) if projected[j] < projected[j + 1]])
    reduced = {
        box: before.labels[tuple(k[j] for k, j in zip(keep, box))]
        for box in product(*(range(len(k)) for k in keep))
    }
    assert reduced == after.labels
    checks["limit comparisons"] += 1
    checks["collapsed strips"] += before.cuts - after.cuts


def samples(shape):
    m = prod(shape)
    yield from product((-1, 0, 1), repeat=m)
    # Include gate endpoints and midpoints at every possible split depth.
    levels = sum((size - 1).bit_length() for size in shape)
    sizes = [Q(0), Q(1)]
    for level in range(levels + 1):
        sizes.extend([Q(3, 4 * 2**level), Q(1, 2 ** (level + 1))])
    rng = Random(31)
    for word in product((-1, 1), repeat=m):
        yield tuple(x * rng.choice(sizes) for x in word)
    signs = tuple((-1) ** i for i in range(m))
    for r in sizes:
        for i in range(m):
            z = tuple(Q(x) if j < i else x * r for j, x in enumerate(signs))
            check_limit(shape, z, tuple(rng.choice((-1, 0, 1)) for _ in signs))
            yield z


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    start = perf_counter()
    check_unused()
    for shape in [(1,), (2,), (3,), (1, 3), (2, 2), (3, 2), (2, 2, 2), (3, 3)]:
        m = prod(shape)
        count = checks["inputs"]
        for z in samples(shape):
            verify(shape, z)
        boundary, interior = witnesses(shape)
        assert verify(shape, boundary).cuts == m - 1
        assert verify(shape, interior).cuts == m
        print(
            f"{shape}: {checks['inputs'] - count} cases, attained {m - 1} boundary and {m} total cuts"
        )
    print(dict(checks))
    print(f"Passed in {perf_counter() - start:.2f} seconds")


if __name__ == "__main__":
    main()
