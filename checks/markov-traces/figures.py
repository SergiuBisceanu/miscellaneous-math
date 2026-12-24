"""Exact checks for the examples and plots in the Markov traces paper."""
from fractions import Fraction as F
from itertools import product


def erase(P, i):
    """Sum the geometric series for each possible passage through state i."""
    keep = [k for k in range(len(P)) if k != i]
    if P[i][i] == 1:  # Paths entering an absorbing state never return.
        return [[P[a][b] for b in keep] for a in keep]
    return [[P[a][b] + P[a][i] * P[i][b] / (1 - P[i][i])
             for b in keep] for a in keep]


def stochastic(P, strict=False):
    for row in P:
        assert len(row) == len(P) and sum(row) == 1
        assert min(row) > 0 if strict else min(row) >= 0


def record(T, c, u, a):
    return [[t - c[i]*p for t, p in zip(row, u)] + [c[i]]
            for i, row in enumerate(T)] + [[(1-a)*p for p in u] + [a]]


def complete(T, c, f, u, v, h, r, s):
    p = [(a-s*b)/(1-r*s) for a, b in zip(c, f)]
    q = [(b-r*a)/(1-r*s) for a, b in zip(c, f)]
    rate = (1-h)/(1-r*s)
    rows = [[t-p[i]*a-q[i]*b for t, a, b in zip(row, u, v)] + [p[i], q[i]]
            for i, row in enumerate(T)]
    rows.append([rate*(a-r*b) for a, b in zip(u, v)] + [1-rate, rate*r])
    rows.append([rate*(b-s*a) for a, b in zip(u, v)] + [rate*s, 1-rate])
    return rows


def threshold():
    for path in ("1xxy2y1yx2yx2", "1xyx2y1yx2yx2"):
        assert path.replace("y", "") == "1xx21x2x2"
        assert path.replace("x", "") == "1y2y1y2y2"
        assert path.replace("x", "").replace("y", "") == "12122"
    W = [[2, 0, 5, 1], [0, 2, 1, 5], [5, 1, 0, 3], [1, 5, 3, 0]]
    star = [[F(w, sum(row)) for w in row] for row in W]
    for i, j in ((2, 3), (3, 2)):
        trace = erase(star, j)
        assert trace[0][1] == star[0][j]*star[j][1] == F(5, 72)
        assert trace[2][2] == star[i][j]*star[j][i] == F(1, 9)
    T = [[F(17, 24), F(7, 24)], [F(7, 24), F(17, 24)]]
    u = [F(2, 3), F(1, 3)]
    v = u[::-1]
    assert complete(T, u, v, u, v, F(1, 9), F(1, 3), F(1, 3)) == star
    counts = []
    for h in (F(1, 16), F(1, 9), F(3, 20)):
        K, L = record(T, u, u, h), record(T, v, v, h)
        assert K[:2] == [[F(19,72), F(5,72), u[0]], [F(5,72), F(43,72), u[1]]]
        assert L[:2] == [[F(43,72), F(5,72), v[0]], [F(5,72), F(19,72), v[1]]]
        for P in (K, L):
            stochastic(P, strict=True)
            assert erase(P, 2) == T
        count = 0
        for r, s in product((F(i, 60) for i in range(31)), repeat=2):
            M = complete(T, u, v, u, v, h, r, s)
            z = r*s
            outline = 32*min(r,s) + 8*max(r,s) >= 11 + 21*z
            assert (min(map(min, M[:2])) >= 0) == outline
            assert M[2][2] == M[3][3] == (h-z)/(1-z)
            assert (min(map(min, M)) >= 0) == (outline and z <= h)
            if outline and z <= h:
                stochastic(M)
                assert erase(M, 3) == K and erase(M, 2) == L
                if h == F(1, 9):
                    assert M == star
                count += 1
        counts.append(count)
    assert counts[:2] == [0, 1] and counts[2] > 1
    # On z = 3/20 the two boundary arcs meet the cut at swapped pairs.
    # On the half r <= s, multiplying the boundary slack by r gives
    # a quadratic strictly increasing from r = 2h up to r = sqrt(h).
    h, tol = F(3, 20), F(1, 10**17)
    r, s = F(".32778229806895864"), F(".4576208077241654")
    lo, hi = max(r-tol, h/(s+tol)), min(r+tol, h/(s-tol))
    assert 2*h < lo < hi and hi**2 < h and 64*(2*h) > 11 + 21*h
    assert 32*lo**2-(11+21*h)*lo+8*h < 0 < 32*hi**2-(11+21*h)*hi+8*h
    print("Both paths, weighted graph, loop surface and threshold cuts verified.")


def closed_class():
    # Both chains have o -> x. The proposed exits solve the linear equations
    # in both, but R = 1 is spurious when x and y are absorbing.
    to_x, to_y = [F(0), F(1), F(0)], [F(0), F(0), F(1)]
    target = [[0, 1], [0, 1]]
    for M, S in (([to_x, to_x, to_y], 0), ([to_x, to_y, to_x], 1)):
        stochastic(M)
        P, Q = 1-M[1][1], 1-M[2][2]
        p, q, R = M[0][1], M[0][2], 1
        assert P*R == M[1][2] and Q*S == M[2][1]
        assert P*(1-R*S) == Q*(1-S*R) == 0
        assert p+q*S == q+p*R == 1
        assert erase(M, 2) == target
        assert erase(M, 1) == (target if S else [[0, 0], [0, 1]])
    print("Spurious and actual exit laws distinguished by erasure.")


def inverse2(A):
    (a, b), (c, d) = A
    det = a*d - b*c
    assert det
    return [[d/det, -b/det], [-c/det, a/det]]


def three_records():
    """Equations (26)–(29), the weighted circulation and the grounded inverse."""
    w = [F(1), F(2), F(1)]
    for t in (F(i, 20) for i in range(-10, 11)):
        d = 4 + 2*t*t
        M = [[entry/d for entry in row] for row in [
            [1+2*t*t, 2*(1+t), 1-2*t],
            [1-t, 2+2*t*t, 1+t],
            [1+2*t, 2*(1-t), 1+2*t*t]]]
        stochastic(M, strict=abs(t) < F(1, 2))
        if not t:
            assert M == [[F(1, 4), F(1, 2), F(1, 4)]]*3
        for i in range(3):
            assert sum(w[j]*M[j][i] for j in range(3)) == w[i]
            j = (i+1) % 3
            assert w[i]*M[i][j] - w[j]*M[j][i] == 4*t/d
            assert erase(M, i) == [[w[k]/(4-w[i]) for k in range(3) if k != i]]*2
            a, b = [w[i]/(w[i]+w[k]) for k in range(3) if k != i]
            assert a*b/(a+b-a*b) == w[i]/4
        H = [[w[i]*((i == j)-M[i][j]) for j in range(3)] for i in range(3)]
        G = inverse2([row[:2] for row in H[:2]])
        assert G == [[2, 1+t], [1-t, F(3, 2)]]
        assert G[0][0]+G[1][1]-G[0][1]-G[1][0] == F(3, 2)
    print("Three pair traces, overlap mass, circulation and inverse verified.")


def gaps():
    k, w, eps = 2, F(11,10), F(1,2500)
    m = F(1,4)
    d = (1+w*w)/2
    x, y = [d, d*w**4], [1/d, w*w/d]
    z = [w**i/2 for i in range(4)]
    v = [F(1,k)] * k
    u = [a/k for a in y]
    W = [[(x[i]+y[j]-2*z[k*i+j]-eps)*v[j]/(1-m) for j in range(k)]
         for i in range(k)]
    c = [1/sum(row) for row in W]
    f = [a*b for a,b in zip(c,x)]
    T = [[c[i]*a for a in row] for i,row in enumerate(W)]
    K, L = record(T, c, u, m), record(T, f, v, m)
    for P in (K, L):
        stochastic(P, strict=True)
        assert erase(P, 2) == T
    R, S = min(x+y), 1/max(x+y)
    for i, j in product(range(k), repeat=2):
        for t, P in ((x[i], K), (y[j], L)):
            value = (t-z[k*i+j])**2-eps*t
            assert t >= R and value > 0
            assert (1-m)*P[i][j]*t == c[i]*v[j]*value
    assert abs(m/S-F(".404457625")) < F(1,10**9)
    assert abs(R-F(".904977376")) < F(1,10**9)
    delta = F(1,50)
    assert m/S < z[0]-delta and z[-1]+delta < R < 1
    assert all(b-a > 2*delta for a,b in zip(z,z[1:]))
    for r in [m/S, R] + [(a+b)/2 for a,b in zip(z,z[1:])] + z:
        M = complete(T, c, f, u, v, m, r, m/r)
        for i,j in product(range(k),repeat=2):
            assert M[i][j]*(1-m)*r == c[i]*v[j]*((r-z[k*i+j])**2-eps*r)
        if r in z:
            assert min(map(min, M)) < 0
        else:
            stochastic(M)
            assert erase(M, 3) == K and erase(M, 2) == L
    print("Four disjoint gaps and a rational completion in each of five intervals verified.")


if __name__ == "__main__":
    threshold()
    closed_class()
    three_records()
    gaps()
