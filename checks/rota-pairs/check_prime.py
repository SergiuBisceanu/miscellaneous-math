"""Check the two-row sign formula and pair restrictions in the paper.

Run with Python 3.8 or later. This check enumerates completions from scratch
at orders four and six. At order eight it checks the pair calculation only,
using the multiplier in (1) reduced by Drisko's congruence.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial


def cycles(pi):
    seen = set()
    sizes = []
    for i in range(len(pi)):
        if i not in seen:
            length = 0
            while i not in seen:
                seen.add(i)
                length += 1
                i = pi[i]
            sizes.append(length)
    return tuple(sorted(sizes))


def sign(pi):
    inversions = sum(a > b for j, a in enumerate(pi) for b in pi[j+1:])
    return (-1) ** inversions


def colourings(shape):
    return 0 if any(k % 2 for k in shape) else 2 ** len(shape)


def latin_counts(n):
    """Signed completions for one representative of each cycle type."""
    orders = [(pi, sign(pi)) for pi in permutations(range(n))]
    full = (1 << n) - 1

    def extend(columns, row, row_sign):
        nxt = []
        parity = 0
        for used, x in zip(columns, row):
            if used & (1 << x):
                return 0
            parity += bin(used >> (x+1)).count("1")
            nxt.append(used | (1 << x))
        return row_sign * (-1)**parity * finish(tuple(nxt))

    @lru_cache(maxsize=None)
    def finish(columns):
        if columns[0] == full:
            return 1
        return sum(extend(columns, pi, sgn) for pi, sgn in orders)

    first = tuple(1 << x for x in range(n))
    result = {}
    for pi, sgn in orders:
        shape = cycles(pi)
        if shape not in result:
            result[shape] = extend(first, pi, sgn)
    return result


def verify(n):
    p = n - 1
    m = n // 2
    if n <= 6:
        counts = latin_counts(n)
        mu = sum(counts[cycles(pi)] for pi in permutations(range(n)))
        for shape, weight in counts.items():
            assert factorial(n) * weight == colourings(shape) * mu
        assert (factorial(n)*mu - (-1)**m * p**2) % p**3 == 0
        print("order", n, "nonzero signed counts",
              {s: w for s, w in counts.items() if w})
    else:
        # A_n / (n!)^2 is (-1)^m mod p by Drisko and Wilson.
        counts = None
    pair = frozenset((0, 1))
    matching = [frozenset((2*i, 2*i+1)) for i in range(m)]
    images = Counter()
    by_targets = Counter()
    for pi in permutations(range(n)):
        shape = cycles(pi)
        w = counts[shape] if counts else (-1)**m * colourings(shape)
        images[frozenset(pi[:2])] += w
        for s in matching:
            by_targets[frozenset(pi[i] for i in s)] += w
    for target in map(frozenset, combinations(range(n), 2)):
        d = len(target & pair)
        if counts:
            numer, denom = [(2, n*(n-3)), (1, n*(n-1)), (2, n*(n-1))][d]
            assert images[target] * denom == mu * numer
        assert images[target] % p == d * (-1)**(m+1) % p
        assert by_targets[target] % p == 2 * (-1)**(m+1) % p
    print("order", n, "matching multiplier", by_targets[pair] % p, "mod", p)


if __name__ == "__main__":
    for order in (4, 6, 8):
        verify(order)
