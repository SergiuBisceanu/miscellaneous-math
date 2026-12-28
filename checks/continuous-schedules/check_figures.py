"""Reproduce the cuts and labels in the four drawings with rational coordinates."""

from fractions import Fraction as Q
from itertools import product

from check_prescribed import prescribed


def subdivision():
    # The two grids in §1 have weights u and 1-u. Intersect the second
    # grid with its share [u,1] before testing for positive length.
    for u, edges, rows in [
        (0, (0, 34, 68), ("bc", "de")),
        (17, (0, 17, 34, 68), ("aaa", "abc", "ade")),
        (34, (0, 34, 68), ("aa", "ae")),
        (51, (0, 51, 68), ("aa", "ae")),
        (68, (0, 68), ("a",)),
    ]:
        clipped = [(0, u), (u, 34), (max(u, 34), 68)]
        assert tuple((a, b) for a, b in clipped if a < b) == tuple(zip(edges, edges[1:]))
        assert len(rows) == len(edges) - 1 and all(len(row) == len(rows) for row in rows)
        for i, row in enumerate(rows):
            for j, letter in enumerate(row):
                x, y = edges[j], edges[i]
                wanted = "a" if min(x, y) < u else ("bc", "de")[y // 34][x // 34]
                assert wanted == letter


def samples():
    # The metric square is 72 points on a side in samples.tex.
    vertices = tuple(product((0, 36, 72), repeat=2))
    for a, b in product(vertices, repeat=2):
        if a != b:
            assert 2 * max(abs(x - y) for x, y in zip(a, b)) >= 72
    for x, y in product((0, 24, 48), repeat=2):
        assert 2 * 24 < 72
        assert sum(x <= i <= x + 24 and y <= j <= y + 24 for i, j in vertices) == 1


def compare(s, x, y, rows):
    # The first axis runs rightwards, the second downwards.
    assert tuple(tuple(68 * v for v in axis[1:-1]) for axis in s.edges) == (x, y)
    assert len(rows) == len(y) + 1 and all(len(row) == len(x) + 1 for row in rows)
    assert s.labels == {
        (j, i): 1 if sign == "+" else -1
        for i, row in enumerate(rows)
        for j, sign in enumerate(row)
    }


def halves():
    # Interpolate the crimson graph in halves.tex, including the stretch
    # on the boundary where the separator no longer cuts the interval.
    vertices = [(-1, Q(1, 2)), (Q(-1, 2), Q(1, 2)), (Q(-1, 4), 1),
                (Q(1, 4), 1), (Q(1, 2), Q(1, 2)), (1, Q(1, 2))]
    for (a, u), (b, v) in zip(vertices, vertices[1:]):
        for j in range(17):
            y, x = a+(b-a)*Q(j, 16), u+(v-u)*Q(j, 16)
            cuts = () if x == 1 else (68*x,)
            row = "+" if not cuts else ("+-" if y < 0 else "++")
            compare(prescribed((2, 1), (1, y)), cuts, (), (row,))

    for y, cuts, row in [
        (-1, (34,), "+-"),
        (Q(-3, 8), (51,), "+-"),
        (0, (), "+"),
        (Q(3, 8), (51,), "++"),
        (1, (34,), "++"),
    ]:
        compare(prescribed((2, 1), (1, y)), cuts, (), (row,))


def quarters():
    for y, xcuts, ycuts, rows in [
        (1, (34,), (34,), ("++", "-+")),
        (Q(3, 8), (51,), (34,), ("++", "-+")),
        (Q(3, 16), (), (34, 51), ("+", "-", "-")),
        (0, (), (34,), ("+", "-")),
        (-1, (34,), (34,), ("+-", "--")),
    ]:
        compare(prescribed((2, 2), (1, -1, y, 0)), xcuts, ycuts, rows)


def thresholds():
    # Include the exact transition values as well as both open sides.
    for j in range(-32, 33):
        y = Q(j, 32)
        half = prescribed((2, 1), (1, y))
        square = prescribed((2, 2), (1, -1, y, 0))
        assert (len(half.edges[0]) == 2) == (abs(y) <= Q(1, 4))
        assert square.edges[0] == half.edges[0]
        assert (len(square.edges[1]) == 4) == (Q(1, 8) < abs(y) < Q(1, 4))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    subdivision()
    samples()
    halves()
    quarters()
    thresholds()
    print("All 11 panels, the cut graph and 65 threshold samples agree with the paper.")
