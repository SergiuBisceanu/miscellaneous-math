"""Direct tests of (2), (3) and the frame in Theorem B, using Python 3.9+.

All test weights are Gaussian integers of small absolute value. Every product
and intermediate sum is exactly representable. Tables below store the
coefficient of each square in each matrix entry. Missing entries mean zero.
"""

from collections import Counter, namedtuple
from functools import reduce
from itertools import permutations, product
from math import prod
from operator import xor

Square = namedtuple("Square", "top bottom left right label", defaults=[0])
Profile = namedtuple("Profile", "square top bottom left right")


class DoubleGroupoid:
    def __init__(self, squares, horizontal, vertical):
        self.squares = tuple(squares)
        self.h, self.v = horizontal, vertical
        # The idempotents of either groupoid are its units.
        self.hu = {
            x.left: x
            for x in self.squares
            if x.left == x.right and horizontal(x, x) == x
        }
        self.vu = {
            x.top: x for x in self.squares if x.top == x.bottom and vertical(x, x) == x
        }

    def profile(self, rows):
        """Read a whole grid directly. Reject any broken seam."""
        cols = list(zip(*rows))
        if any(a.right != b.left for r in rows for a, b in zip(r, r[1:])):
            return None
        if any(a.bottom != b.top for c in cols for a, b in zip(c, c[1:])):
            return None
        w = reduce(self.v, (reduce(self.h, r) for r in rows))
        assert w == reduce(self.h, (reduce(self.v, c) for c in cols))
        return Profile(
            w,
            tuple(x.top for x in rows[0]),
            tuple(x.bottom for x in rows[-1]),
            tuple(r[0].left for r in rows),
            tuple(r[-1].right for r in rows),
        )

    def test_context(self, p, rows):
        """Place unit strips for p around a possibly different grid."""
        above = [self.vu[a] for a in p.top]
        below = [self.vu[a] for a in p.bottom]
        left = [above[0].left, *p.left, below[0].left]
        right = [above[-1].right, *p.right, below[-1].right]
        grid = [
            (self.hu[l], *row, self.hu[r])
            for l, row, r in zip(left, [above, *rows, below], right)
        ]
        framed = self.profile(grid)
        return framed is not None and framed.square == p.square


def product_example(edges, multiply, allow, kernel):
    """Parallel opposite edges, with an optional central C2 label."""
    squares = (
        Square(a, a, b, b, k)
        for a, b in product(edges, repeat=2)
        if allow(a, b)
        for k in range(kernel)
    )

    def horizontal(x, y):
        a = multiply(x.top, y.top)
        return Square(a, a, x.left, x.left, x.label ^ y.label)

    def vertical(x, y):
        b = multiply(x.left, y.left)
        return Square(x.top, x.top, b, b, x.label ^ y.label)

    return DoubleGroupoid(squares, horizontal, vertical)


def rectangles():
    """Three objects of the pair groupoid grid, missing one corner."""

    def square(i, j, k, l):
        a, b, c, d = (i, k), (i, l), (j, k), (j, l)
        return Square((a, b), (c, d), (a, c), (b, d))

    squares = (
        square(i, j, k, l)
        for i, j, k, l in product(range(2), repeat=4)
        if not (max(i, j) and max(k, l))
    )

    def join(a, b):
        return a[0], b[1]

    return DoubleGroupoid(
        squares,
        lambda x, y: Square(
            join(x.top, y.top), join(x.bottom, y.bottom), x.left, y.right
        ),
        lambda x, y: Square(
            x.top, y.bottom, join(x.left, y.left), join(x.right, y.right)
        ),
    )


def check(d, m, n):
    counts["shapes"] += 1
    weights = [
        {
            x: complex((7 * i + 3 * j + i * j) % 11 - 5, (3 * i * j + i + j) % 5 - 2)
            for j, x in enumerate(d.squares)
        }
        for i in range(m * n)
    ]

    representatives = {}

    def table(top, bottom, left, right):
        ids = [i * n + j for i in range(top, bottom) for j in range(left, right)]
        total = Counter()
        for cells in product(d.squares, repeat=len(ids)):
            rows = [
                cells[i : i + right - left] for i in range(0, len(ids), right - left)
            ]
            s = d.profile(rows)
            if s is not None:
                if (top, bottom, left, right) == (0, m, 0, n):
                    representatives.setdefault(s, rows)
                total[s] += prod(weights[i][x] for i, x in zip(ids, cells))
        return total

    whole = table(0, m, 0, n)
    counts["arrays tested"] += len(d.squares) ** (m * n)
    counts["tuples"] += len(whole)
    # All rows and columns of the frame test matrix, one grid per tuple.
    assert representatives.keys() == whole.keys()
    for p in representatives:
        for q, rows in representatives.items():
            assert d.test_context(p, rows) == (p == q)
    counts["frame tests"] += len(representatives) ** 2
    matrices = []
    for i in range(m):
        M = Counter()
        for s, weight in table(i, i + 1, 0, n).items():
            M[s.top, s.bottom, s.square] += weight
        matrices.append(M)
    acc = matrices[0]
    for M in matrices[1:]:
        result = Counter()
        for (t, c, u), a in acc.items():
            for (p, b, v), z in M.items():
                if c == p:
                    assert u.bottom == v.top
                    result[t, b, d.v(u, v)] += a * z
        acc = result
    expected, total = Counter(), Counter()
    for s, a in whole.items():
        expected[s.square] += a
    for (_, _, w), a in acc.items():
        total[w] += a
    assert all(total[w] == expected[w] for w in d.squares)

    def verify(product_table):
        assert set(product_table) == set(whole)
        assert all(product_table[s] == whole[s] for s in whole)
        counts["two-block cuts"] += 1

    for i in range(1, m):
        top, bottom = table(0, i, 0, n), table(i, m, 0, n)
        result = Counter()
        for (u, t, c, l, r), a in top.items():
            for (v, p, b, j, k), z in bottom.items():
                if c == p:
                    assert u.bottom == v.top
                    result[Profile(d.v(u, v), t, b, l + j, r + k)] += a * z
        verify(result)
    for j in range(1, n):
        left, right = table(0, m, 0, j), table(0, m, j, n)
        result = Counter()
        for (u, t, b, l, c), a in left.items():
            for (v, i, k, p, r), z in right.items():
                if c == p:
                    assert u.right == v.left
                    result[Profile(d.h(u, v), t + i, b + k, l, r)] += a * z
        verify(result)
    return len(whole)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    counts = Counter()
    print("C2 sides, identity squares only")
    D = product_example(range(2), xor, lambda a, b: not (a and b), 1)
    # The two rows of §1 have the same composite and incompatible paths.
    first, second = (D.vu[1], D.vu[1]), (D.vu[0], D.vu[0])
    for row in (first, second):
        assert D.profile([row]).square == D.vu[0]
        assert D.profile([row, row]).square == D.vu[0]
    assert D.profile([first, second]) is None
    assert D.profile([second, first]) is None
    for m, n in product(range(1, 4), repeat=2):
        assert check(D, m, n) == 2**m + 2**n - 1

    print("C2 sides and C2 kernel")
    D = product_example(range(2), xor, lambda a, b: True, 2)
    for m, n in [(1, 1), (2, 2), (2, 3), (3, 2)]:
        assert check(D, m, n) == 2 ** (m + n + 1)

    print("Three-object rectangles")
    D = rectangles()
    for m, n in [(1, 2), (2, 1), (2, 2), (2, 3), (3, 2)]:
        assert check(D, m, n) == 2 ** (m + 1) + 2 ** (n + 1) - 1

    print("Commutative squares in C2")
    squares = (
        Square(t, b, l, r)
        for t, b, l, r in product(range(2), repeat=4)
        if t ^ r == l ^ b
    )
    D = DoubleGroupoid(
        squares,
        lambda x, y: Square(x.top ^ y.top, x.bottom ^ y.bottom, x.left, y.right),
        lambda x, y: Square(x.top, y.bottom, x.left ^ y.left, x.right ^ y.right),
    )
    assert check(D, 2, 2) == 128

    print("S3 sides, identity squares only")
    e = tuple(range(3))
    D = product_example(
        tuple(permutations(e)),
        lambda a, b: tuple(b[i] for i in a),
        lambda a, b: a == e or b == e,
        1,
    )
    assert check(D, 2, 2) == 71

    print("Inversion action of C2 on C3")
    squares = (
        Square(a, (-a if c else a) % 3, c, c) for a, c in product(range(3), range(2))
    )
    D = DoubleGroupoid(
        squares,
        lambda x, y: Square(
            (x.top + y.top) % 3, (x.bottom + y.bottom) % 3, x.left, y.right
        ),
        lambda x, y: Square(x.top, y.bottom, x.left ^ y.left, x.right ^ y.right),
    )
    for m, n in [(2, 2), (2, 3), (3, 2)]:
        assert check(D, m, n) == (3**n) * (2**m)

    print("Pair groupoid with vertical classes of sizes 1 and 2")
    # Vertical arrows stay in one of {0} and {1,2}. Horizontal arrows are unrestricted.
    # A vertex rectangle determines a unique square. The number of fillers of
    # a compatible top-left corner is 1 or 2 according to the top-right vertex.
    cols = [(a, b) for a, b in product(range(3), repeat=2) if (a == 0) == (b == 0)]
    squares = [
        Square((a, b), (c, d), (a, c), (b, d))
        for (a, c), (b, d) in product(cols, repeat=2)
    ]

    def pair_prod(a, b):
        return a[0], b[1]

    D = DoubleGroupoid(
        squares,
        lambda x, y: Square(
            pair_prod(x.top, y.top), pair_prod(x.bottom, y.bottom), x.left, y.right
        ),
        lambda x, y: Square(
            x.top, y.bottom, pair_prod(x.left, y.left), pair_prod(x.right, y.right)
        ),
    )
    assert set(Counter((s.top, s.left) for s in squares).values()) == {1, 2}
    assert check(D, 2, 2) == (1 + 2**3) ** 2 * (1 + 2**2)
    print(dict(counts))
