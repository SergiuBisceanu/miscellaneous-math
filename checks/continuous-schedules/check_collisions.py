"""Check grid ownership before and after the collapses in §3."""

from collections import Counter
from itertools import combinations_with_replacement, product


def check_endpoints():
    cnt = Counter()
    # Units of 1/8; letters in increasing level order. Include all interval
    # endpoint ambiguities, including a zero-length letter on a dyadic boundary.
    for levels in combinations_with_replacement(range(4), 3):
        widths = [8 >> k for k in levels]
        for edges in combinations_with_replacement(range(9), 2):
            ends = (0,) + edges + (8,)
            choices = []
            for i, d in enumerate(widths):
                a, b = ends[i : i + 2]
                opts = []
                for j in range(0, 8, d):
                    if not j <= a <= j + d:
                        continue
                    for last in range(j, 8, d):
                        if not last <= b <= last + d:
                            continue
                        opts.append(
                            [
                                (max(a, m), min(b, m + d), i, m)
                                for m in range(j, last + 1, d)
                            ]
                        )
                choices.append(opts)
            direct = sorted(
                set(ends).union(
                    *(
                        set(range(0, 9, d)).intersection(
                            range(ends[i], ends[i + 1] + 1)
                        )
                        for i, d in enumerate(widths)
                    )
                )
            )
            for parts in product(*choices):
                slots = [entry for group in parts for entry in group]
                assert [(a, b) for a, b, i, m in slots if a < b] == [
                    (direct[k], direct[k + 1]) for k in range(len(direct) - 1)
                ]
                cnt["charts"] += 1
                for box in product(slots, repeat=3):
                    owner = min(c[2] for c in box)
                    w = widths[owner]
                    for a, b, i, m in box:
                        q = (m // w) * w
                        assert q <= a <= b <= q + w
                        if a < b:
                            assert (a + b) // (2 * w) == q // w
                    if any(a == b for a, b, i, m in box):
                        cnt["collapsed"] += 1
                    else:
                        # Independent check that the first contributing letter
                        # at each interior midpoint yields the same array entry.
                        assert owner == min(
                            next(
                                k
                                for k in range(3)
                                if 2 * ends[k] < a + b < 2 * ends[k + 1]
                            )
                            for a, b, i, m in box
                        )
                        cnt["positive"] += 1
    print(cnt)


def indexed_lengths(widths, ends):
    """Section 3. Use integer coordinates on [0,64], retaining indexed zeros."""
    values = {}
    for i, width in enumerate(widths):
        start, stop = ends[i : i + 2]
        for j in range(0, 64, width):
            values[i, j] = max(0, min(stop, j + width) - max(start, j))
    assert sum(values.values()) == 64
    return values


def check_closures():
    counts = Counter()
    for levels in combinations_with_replacement(range(4), 3):
        widths = [64 >> k for k in levels]
        for a, b in combinations_with_replacement(range(0, 65, 8), 2):
            end = (0, a, b, 64)
            lengths = indexed_lengths(widths, end)
            expected = [(index, size) for index, size in lengths.items() if size]
            # Approach the same limiting endpoint pair along each nearby
            # direction, including along walls or with one letter constant.
            patterns = set()
            for da, db in product(range(-2, 3), repeat=2):
                if not 0 <= a + da <= b + db <= 64:
                    continue
                near = indexed_lengths(widths, (0, a + da, b + db, 64))
                pattern = tuple(index for index, size in near.items() if size)
                patterns.add(pattern)
            for pattern in patterns:
                # Replay the limiting lengths in the approaching fixed array.
                start = 0
                reduced = []
                for i, j in pattern:
                    size = lengths[i, j]
                    stop = start + size
                    assert end[i] <= start <= stop <= end[i + 1]
                    assert j <= start <= stop <= j + widths[i]
                    if size:
                        reduced.append(((i, j), size))
                    else:
                        counts["collapsed intervals"] += 1
                    start = stop
                assert start == 64 and reduced == expected
                counts["closure patterns"] += 1
            counts["endpoint pairs by level triple"] += 1
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    check_endpoints()
    check_closures()
