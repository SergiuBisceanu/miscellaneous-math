"""Reproduce the cuts and labels in the four drawings with rational coordinates."""

from fractions import Fraction as Q
from itertools import product

from check_prescribed import prescribed


def subdivision():
    # Coordinates are in the 84-point square of subdivision.tex.
    for u, edges, rows in [
        (0, (0, 42, 84), ("bc", "de")),
        (14, (0, 14, 42, 84), ("aaa", "abc", "ade")),
        (28, (0, 28, 42, 84), ("aaa", "abc", "ade")),
        (42, (0, 42, 84), ("aa", "ae")),
    ]:
        assert tuple(sorted({0, u, 42, 84})) == edges
        for i, row in enumerate(rows):
            for j, letter in enumerate(row):
                x, y = edges[j], edges[i]
                wanted = "a" if min(x, y) < u else ("bc", "de")[y // 42][x // 42]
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


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    subdivision()
    samples()
    halves()
    quarters()
    print("All 15 panels agree with the cuts, samples and labels in the paper.")
