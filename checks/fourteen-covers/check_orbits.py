"""Enumerate the icosahedral pairs (S,J) up to rotation and S ~ -S.

Python 3, standard library only. Multiplicity counts pairs with the sign
already forgotten, before dividing by A5. The final column counts both signs.
"""
from itertools import permutations, product


def even(g):
    return sum(a > b for i, a in enumerate(g) for b in g[i+1:]) % 2 == 0


G = tuple(filter(even, permutations(range(5))))
one = G[0]
mul = {g: {h: tuple(g[i] for i in h) for h in G} for g in G}
inv = {g: next(h for h in G if mul[g][h] == one) for g in G}


def extend(H, x):
    """Generate <H,x> by closing under right multiplication."""
    todo = list(H)
    found = set(H)
    for g in todo:
        for h in (*H, x):
            gh = mul[g][h]
            if gh not in found:
                found.add(gh)
                todo.append(gh)
    return frozenset(found)


def all_subgroups():
    todo = [frozenset([one])]
    found = set(todo)
    for H in todo:
        for x in G:
            if x not in H:
                J = extend(H, x)
                if J not in found:
                    found.add(J)
                    todo.append(J)
    return found


# Vertex gC5 is represented by the least permutation in its left coset.
C5 = extend({one}, (1, 2, 3, 4, 0))
flip = (0, 4, 3, 2, 1)  # i -> -i in Z/5, inverting C5
coset = {g: min(mul[g][h] for h in C5) for g in G}
vertices = sorted(set(coset.values()))
vertex = {g: vertices.index(coset[g]) for g in G}
act = {g: [vertex[mul[g][h]] for h in vertices] for g in G}
opp = [vertex[mul[h][flip]] for h in vertices]
axes = [(i, j) for i, j in enumerate(opp) if i < j]
assert len(vertices) == 12 and len(axes) == 6
assert all(opp[opp[i]] == i for i in range(12))
assert all(a[opp[i]] == opp[a[i]] for a in act.values() for i in range(12))


def image(a, S):
    return tuple(sorted(a[i] for i in S))


def unsigned(S):
    return min(S, image(opp, S))


def pairs():
    subgroups = all_subgroups()
    assert len(subgroups) == 59
    for choice in product(*[(None, i, j) for i, j in axes]):
        S = tuple(sorted(i for i in choice if i is not None))
        if not S or S != unsigned(S):
            continue
        fixed = {g for g in G if image(act[g], S) == S}
        both = fixed | {g for g in G if image(act[g], S) == image(opp, S)}
        for J in subgroups:
            if J <= both:
                J0 = J & fixed
                if len({act[g][S[0]] for g in J0}) == len(S):
                    yield (S, J), len(J0)


def rotate(g, S, J):
    return (unsigned(image(act[g], S)),
            frozenset(mul[mul[g][h]][inv[g]] for h in J))


def main():
    remaining = dict(pairs())
    total = len(remaining)
    rows = []
    while remaining:
        S, J = next(iter(remaining))
        order = remaining[S, J]
        orbit = {rotate(g, S, J) for g in G}
        # For each pair here, reversing all signs is also realized by
        # a rotation normalizing J. Thus there are 14 signed A5-orbits too.
        assert any(image(act[g], S) == image(opp, S) and rotate(g, S, J)[1] == J
                   for g in G)
        representative = min(T for T, _ in orbit)
        for pair in orbit:
            assert remaining[pair] == order
            del remaining[pair]
        rows.append((len(S), representative, order, len(J), len(orbit)))
    assert len(rows) == 14 and total == 160
    print(" |S|  support         |J0|   |J|  multiplicity  both signs")
    for k, S, order, size, count in sorted(rows):
        print(f"{k:4}  {str(S):16} {order:4} {size:5} {count:13} {2*count:11}")
    print(f"{len(rows)} classes, {total} unsigned pairs, {2*total} signed pairs")


if __name__ == "__main__":
    main()
