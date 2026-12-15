"""Galois orbits at the square level. Run with Python 3.8+ and assertions on.

Enumerate the two rank-one strata characterized in the paper (one or two
pairs of opposite J0-orbits). Check each genus independently by permutation
cycles. Compute the Galois permutation and the dimension in the geometric
Galois closure directly from the twelve vertices. No external files.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations


identity = tuple(range(12))


def signed(first):
    """Vertices are the pole 0, A_0,...,A_4, then their antipodes."""
    return tuple(first) + tuple((i + 6) % 12 for i in first)


def mul(g, h):
    return tuple(g[i] for i in h)


@lru_cache(None)
def inv(g):
    return tuple(g.index(i) for i in identity)


def group(generators):
    reached = {identity}
    todo = [identity]
    for h in todo:
        for g in generators:
            k = mul(g, h)
            if k not in reached:
                reached.add(k)
                todo.append(k)
    return frozenset(reached)


def conjugate(g, J):
    return frozenset(mul(mul(g, j), inv(g)) for j in J)


r = signed([1, 0, 5, 9, 10, 2])   # half-turn about the edge 0,A_0
t = signed([0, 2, 3, 4, 5, 1])   # fifth-turn about the poles
s = mul(r, inv(t))
sigma = signed([0, 7, 9, 11, 8, 10])   # zeta_5 -> zeta_5^2
rotations = group((r, t))
assert len(rotations) == 60 and conjugate(sigma, rotations) == rotations
assert mul(s, mul(s, s)) == identity and mul(r, mul(s, t)) == identity
edges = {(g[0], g[1]) for g in rotations}
assert len(edges) == 60 and all((sigma[i], sigma[j]) not in edges for i, j in edges)
C = tuple(tuple(0 if i == j else 1 if (i, j) in edges else -1
                for j in range(6)) for i in range(6))


def all_subgroups():
    """Extend every subgroup by one more generator until closed."""
    trivial = group(())
    basis = {trivial: ()}
    todo = [trivial]
    for H in todo:
        for g in rotations - H:
            generators = basis[H] + (g,)
            K = group(generators)
            if K not in basis:
                todo.append(K)
                basis[K] = generators
    assert len(todo) == 59
    return todo


subgroups = all_subgroups()


def orbit_pairs(J0):
    """Keep one orbit per antipodal pair. Discard self-opposite orbits."""
    orbits = {tuple(sorted({h[i] for h in J0})) for i in identity}
    return sorted(O for O in orbits if min(O) < min((i + 6) % 12 for i in O))


def normalized(values, p):
    a = pow(next(x for x in values if x % p), -1, p)
    return tuple(x * a % p for x in values)


def candidates(p):
    """Pairs (J,f) with f projective, antisymmetric on the twelve ends."""
    result = set()
    for J in subgroups:
        for J0 in subgroups:
            if not (J0 <= J and len(J) in (len(J0), 2 * len(J0))):
                continue
            pairs = orbit_pairs(J0)
            choices = [(O, (), 0) for O in pairs]
            if J0 != J:
                choices.extend((O, P, a) for O, P in combinations(pairs, 2)
                               for a in range(1, p))
            for O, P, a in choices:
                f = [0] * 12
                for i in O + P:
                    f[i] = 1 if i in O else a
                    f[(i + 6) % 12] = -f[i]
                if all((f[h[i]] - (1 if h in J0 else -1) * f[i]) % p == 0
                       for h in J for i in identity):
                    result.add((J, normalized(f, p)))
    return result


def transport(g, pair, p):
    J, f = pair
    return conjugate(g, J), normalized(tuple(f[i] for i in inv(g)), p)


def dual_rank(f, p):
    """Dimension of the span of all rotated forms over F_p."""
    pivots = {}
    for g in rotations:
        row = tuple(f[i] for i in g[:6])
        for k in range(6):
            x = row[k]
            if x:
                if k not in pivots:
                    pivots[k] = normalized(row, p)
                    break
                row = tuple((a - x * b) % p for a, b in zip(row, pivots[k]))
    rank = len(pivots)
    Cf = tuple(sum(a * b for a, b in zip(row, f)) for row in C)
    assert rank in (3, 6) and (rank == 3) == (normalized(Cf, p) == f[:6])
    return rank


def cycles(perm):
    seen = set()
    count = 0
    for i in range(len(perm)):
        if i not in seen:
            count += 1
            while i not in seen:
                seen.add(i)
                i = perm[i]
    return count


def genus(J, f, p):
    """Use actual affine branch permutations in V semidirect A5.

    The three lifts (v,h) below satisfy R^2=S^3=RST=1 and T^5=5e_0,
    whose rotations span V. The left coset of (b,h) above hJ has sheet
    coordinate f(h^-1 b) once h is the chosen representative.
    """
    reps = []
    coset = {}
    for h in sorted(rotations):
        if h not in coset:
            for j in J:
                coset[mul(h, j)] = (len(reps), j)
            reps.append(h)
    axis = f.index(1)

    def lift(v, a):
        perm = []
        for h in reps:
            k, j = coset[mul(a, h)]
            factor = f[j[axis]]
            shift = sum(x * f[i] for x, i in zip(v, inv(reps[k])))
            perm.extend(p * k + (factor * x + shift) % p for x in range(p))
        return tuple(perm)

    R = lift((0, 0, 1, 0, -1, -1), r)
    S = lift((0, -1, 1, 0, -1, -1), s)
    T = lift((1, 0, 0, 0, 0, 0), t)
    n = len(T)
    unit = tuple(range(n))
    assert mul(R, R) == mul(S, mul(S, S)) == mul(R, mul(S, T)) == unit
    twice = n + 2 - sum(map(cycles, (R, S, T)))
    assert twice in (0, p - 1)
    return twice // 2


def check(p):
    todo = candidates(p)
    label = {}
    rows = []
    while todo:
        pair = min(todo, key=lambda x: (tuple(sorted(x[0])), x[1]))
        orbit = {transport(g, pair, p) for g in rotations}
        assert orbit <= todo
        todo -= orbit
        for member in orbit:
            label[member] = len(rows)
        J, f = pair
        rows.append((pair, genus(J, f, p), 60 // len(J), dual_rank(f, p)))
    action = [label[transport(sigma, pair, p)] for pair, *_ in rows]
    counts = Counter()
    for i, (_, g, degree, rank) in enumerate(rows):
        j = action[i]
        assert action[j] == i and rows[i][1:] == rows[j][1:]
        counts[g, degree, rank, i == j] += 1

    expected = Counter()
    for degree in (60, 30, 12, 12, 6, 6):
        expected[0, degree, 6, True] += 1
    for degree in (30, 15, 20, 10):
        expected[0, degree, 6, False] += 2
    split = any(a * a % p == 5 for a in range(p))
    h = (p - 1) // 2
    for degree, fixed in ((6, 0), (10, 2), (15, 2), (30, 1)):
        total = p - 1 if degree != 30 else (p + 5) // 2
        if p % 4 != 1:
            fixed = 0
        exceptional = 2 if split and degree != 30 else 0
        expected[h, degree, 6, True] += fixed
        expected[h, degree, 3, False] += exceptional
        expected[h, degree, 6, False] += total - fixed - exceptional
    assert counts == +expected, (p, counts, expected)

    def summary(g):
        fixed = sum(1 for i, row in enumerate(rows) if row[1] == g and action[i] == i)
        pairs = sum(1 for i, row in enumerate(rows) if row[1] == g and action[i] > i)
        return fixed, pairs

    small = sum(rank == 3 for _, _, _, rank in rows)
    print(f"{p:2d} {h:2d}       %2d %2d           %2d %2d          %2d"
          % (*summary(0), *summary(h), small))


if __name__ == "__main__":
    print("Fixed classes and conjugate pairs, excluding residual covers")
    print(" p  h        g=0             g=h      rank-3 classes")
    for prime in (7, 11, 13, 17, 19, 29, 31, 41):
        check(prime)
