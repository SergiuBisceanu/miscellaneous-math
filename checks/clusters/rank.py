"""Generate the triangle list, then independently check extension witnesses."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PRIMES = (101, 103, 107, 109, 113, 127, 131, 137, 139, 149)
RESIDUES = {p: {k*k % p for k in range(p)} for p in PRIMES}
CAP = 6_000_000
TRIPLES = ((0, 1, 2), (0, 2, 3), (0, 2, 4), (0, 1, 5), (0, 1, 6))


def root(n):
    k = isqrt(n)
    return k if k*k == n else None


def shape(a, b, c):
    g = gcd(a, b, c)
    return tuple(sorted((a//g, b//g, c//g)))


def area(t):
    a, b, c = t
    assert 0 < a <= b <= c < a+b and gcd(*t) == 1
    h = root((a+b+c)*(a+b-c)*(a-b+c)*(b+c-a))
    assert h and h % 4 == 0
    return h//4


def recipe(p, q, r, s, turn):
    raw = p, q, r, s, turn
    if turn:
        r, s = r+s, r-s
    A, B = sorted((p*r-q*s, q*r+p*s), reverse=True)
    u, v = p*r+q*s, abs(q*r-p*s)
    X = u*v
    Y = root(A*A*B*B-X*X)
    assert Y is not None
    if A == B or X*Y == 0:
        return None
    common = gcd(X, Y, A*A)
    x, y, d = X//common, Y//common, A*A//common
    a = root(x*x+y*y)
    f = root((d+x)**2+y*y)
    g = root((d-x)**2+y*y)
    assert a*A == d*B and f*A == d*(u+v) and g*A == d*(u-v)
    return raw + (x, y, d, a, f, g)


def table(collisions):
    points = {}
    for p, q, r, s in collisions:
        for turn in (False, True):
            row = recipe(p, q, r, s, turn)
            if row:
                points.setdefault(row[5:8], row)
    return sorted(points.values(), key=lambda t: (max(t[0], t[2]), t[5:8]))


def select(seeds, candidates):
    marks, rows = {}, []
    count = 0
    for i, j, sign in candidates:
        left, right = seeds[i], seeds[j]
        x, y, d, a, f, g = left[5:]
        u, v, e, b, h, k = right[5:]
        if sign == -1:
            u, h, k = -u, k, h
        if x*v == y*u or a*e == b*d:
            continue
        length = root((x*e+u*d)**2+(y*e+v*d)**2)
        if length is None:
            continue
        count += 1
        n = (x*e-u*d)**2+(y*e-v*d)**2
        m = (d*e)**2
        t = n*m // gcd(n, m)**2
        if any(t % p not in RESIDUES[p] for p in PRIMES):
            continue
        star = (shape(2*length, f*h, g*k),
                shape(h, 2*e, k), shape(f, 2*d, g),
                shape(2*b, h, k), shape(2*a, f, g))
        if any(a+b <= c for a, b, c in star):
            continue
        rows.append((left, right, sign == -1, length))
        for index, triangle in enumerate(star):
            marks[triangle] = max(marks.get(triangle, 0), 2 if index == 0 else 1)
    lib = sorted(marks, key=lambda s: (-marks[s], *s[::-1]))
    print(count, "rational sums after exclusions,", len(rows), "rows,",
          sum(m == 2 for m in marks.values()), "central shapes,", len(lib), "total shapes")
    return rows, lib


# Nothing above this line constructs a cluster or tests the missing length exactly.
def add(p, q):
    return p[0]+q[0], p[1]+q[1]


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def mul(p, q):
    return p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0]


def norm2(p):
    return p[0]**2+p[1]**2


def inv(p):
    return Fraction(p[0], norm2(p)), Fraction(-p[1], norm2(p))


def det(p, q):
    return p[0]*q[1]-p[1]*q[0]


def lattice(a, b):
    c = (1, 0)
    u, v, w = add(a, b), add(a, c), add(b, c)
    p = mul(mul(v, w), inv(add(c, c)))
    q = mul(mul(u, w), inv(add(b, b)))
    r = mul(mul(u, v), inv(add(a, a)))
    pts = [(0, 0), u, p, v, w, q, r]
    scale = lcm(*(x.denominator for pair in pts for x in pair))
    return [(int(x*scale), int(y*scale)) for x, y in pts]


def general(pts):
    for p, q, r in combinations(pts, 3):
        if not det(sub(q, p), sub(r, p)):
            return False
    for p, q, r, s in combinations(pts, 4):
        a, b, c = sub(q, p), sub(r, p), sub(s, p)
        if not (det(a, b)*norm2(c)-det(a, c)*norm2(b)+det(b, c)*norm2(a)):
            return False
    return True


def verify(rows, lib):
    results = {}
    exact = good = 0
    for left, right, flip, _ in rows:
        x, y, d = left[5:8]
        u, v, e = right[5:8]
        if flip:
            u = -u
        if root((x*e-u*d)**2+(y*e-v*d)**2) is None:
            continue
        exact += 1
        z = Fraction(x, d), Fraction(y, d)
        w = Fraction(u, e), Fraction(v, e)
        for a, b in ((z, w), (inv(z), inv(w))):
            pts = lattice(a, b)
            dist = [[root(norm2(sub(p, q))) for q in pts] for p in pts]
            ds = [dist[i][j] for i, j in combinations(range(7), 2)]
            assert all(ds)
            if not general(pts):
                continue
            good += 1
            idx = [lib.index(shape(dist[i][j], dist[i][k], dist[j][k]))
                   for i, j, k in TRIPLES]
            assert min(idx) == idx[0]
            key = Fraction(max(ds), min(ds))
            if key not in results or max(idx) < max(results[key][-1]):
                results[key] = pts, dist, min(ds), max(ds), idx
    print(exact, "exact differences,", good, "valid occurrences,",
          len(results), "distinct ratios of extremes")
    return sorted(results.values(), key=lambda w: (max(w[-1]), w[-1]))


def data(rows, lib, witnesses):
    def record(values):
        return "⟨" + ", ".join(str(x).lower() for x in values) + "⟩"

    def array(name, kind, entries):
        return f"def {name} : List {kind} := [\n  " + ",\n  ".join(entries) + "]\n"

    def row(l, r, flip, length):
        return f"⟨{record(l)},\n   {record(r)}, {str(flip).lower()}, {length}⟩"

    lines = ["import Clusters.Score\n",
             "-- Generated by checks/clusters/rank.py. All entries are checked in Results.lean.",
             "namespace Clusters\n",
             array("inputs", "PairRow", (row(*r) for r in rows)),
             array("library", "Shape", map(str, lib)),
             array("areas", "ℕ", (str(area(t)) for t in lib)),
             "def shortList : List Shape := library.filter fun t => t.2.2 ≤ 6000000\n"]
    names, short = [], []
    small = [s for s in lib if s[2] <= CAP]
    for k, (pts, dist, lo, hi, idx) in enumerate(witnesses):
        name = f"example{k:02}"
        points = ", ".join(map(record, pts))
        matrix = ",\n      ".join("!" + str(row) for row in dist)
        lines.append(f"def {name} : Witness :=\n  ⟨![{points}],\n   ![{matrix}],\n"
                     f"   {lo}, {hi}, !{idx}⟩\n")
        names.append(name)
        if all(lib[j] in small for j in idx):
            positions = [small.index(lib[j]) for j in idx]
            short.append(f"{{ {name} with idx := !{positions} }}")
    lines += [array("examples", "Witness", names),
              array("shortExamples", "Witness", short), "end Clusters\n"]
    print(len(small), "bounded shapes,", len(short), "witnesses")
    return "\n".join(lines)


def parse(text):
    return [tuple(map(int, line.split())) for line in text.splitlines()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sieve", type=Path, help="compiled sieve.cpp")
    parser.add_argument("--write", action="store_true", help="replace Clusters/Data.lean")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run Python without -O so the cross-checks are enabled.")
    exe = args.sieve.resolve()
    collisions = parse(subprocess.check_output([exe, "collisions"]))
    seeds = table(collisions)
    print(len(collisions), "collisions,", len(seeds), "points")
    text = "".join(f"{r[5]} {r[6]} {r[7]}\n" for r in seeds)
    candidates = parse(subprocess.check_output([exe, "sums"], input=text.encode()))
    rows, lib = select(seeds, candidates)
    witnesses = verify(rows, lib)
    source = data(rows, lib, witnesses).encode()
    target = ROOT / "Clusters" / "Data.lean"
    if args.write:
        target.write_bytes(source)
    elif target.read_bytes() != source:
        raise SystemExit("Data.lean differs from the computed certificate.")
    else:
        print("Data.lean reproduced byte for byte.")


if __name__ == "__main__":
    main()
