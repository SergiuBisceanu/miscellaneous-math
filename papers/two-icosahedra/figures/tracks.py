"""Follow the three conjugate pairs that disappear at the identity.

The section polynomial is constructed over Q(sqrt(5)) in both variables.
Only the drawing uses approximate roots. The three displayed sections are
checked independently by pencils.py and sections.py.
"""

import json
from itertools import permutations
from pathlib import Path

import numpy as np
from sympy import QQ, sqrt
from sympy.polys.rings import ring


def surface():
    K = QQ.algebraic_field(sqrt(5))
    R, e, t = ring("e,t", K)
    phi = R(K.from_sympy((1 + sqrt(5)) / 2))
    m = 1 + phi**2
    D = 1 + (2 * e + t) ** 2 + (2 * t - e) ** 2 + (e + 3 * t) ** 2
    v = [2 * e + t, 2 * t - e, e + 3 * t]
    axes = [(0, 1, phi), (1, phi, 0), (phi, 0, 1)]

    def dot(u, w):
        return sum(a * b for a, b in zip(u, w))

    def rotate(u):
        return [
            (2 - D) * u[i]
            + 2 * dot(u, v) * v[i]
            + 2 * (v[i - 2] * u[i - 1] - v[i - 1] * u[i - 2])
            for i in range(3)
        ]

    def kernel(u, w, d):
        h = dot(u, w)
        return 5 * h**3 - 3 * m**2 * d**2 * h

    # Eliminate the constant first block, whose off-diagonals all equal b.
    a, b = [kernel(axes[0], x, 1) for x in axes[:2]]
    B = [[kernel(u, rotate(w), D) for u in axes] for w in axes]
    M = [
        [
            (a - b) * (a + 2 * b) * (a if i == j else b) * D**6
            - (a + 2 * b) * dot(u, w)
            + b * sum(u) * sum(w)
            for j, w in enumerate(B)
        ]
        for i, u in enumerate(B)
    ]
    det = sum(
        (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        * M[0][p[0]]
        * M[1][p[1]]
        * M[2][p[2]]
        for p in permutations(range(3))
    )
    f = det.exquo(D**6)
    assert max(i + j for i, j in f) == 24 and min(i + j for i, j in f) == 6
    coefficients = np.zeros((25, 25))
    for (i, j), c in f.items():
        coefficients[i, j] = float(K.to_sympy(c))
    return coefficients


def trace(coef, samples):
    steps = np.linspace(0, 0.25, samples + 1)
    panels = list(reversed(json.loads(Path("points.json").read_text())))
    initial = [complex(x, y) for x, y in panels[0] if y > 0] + [0j] * 3
    paths = [np.array(initial)]
    for k, e in enumerate(steps[1:], 1):
        poly = np.polynomial.polynomial.polyval(e, coef)
        z = np.polynomial.polynomial.polyroots(poly)
        z = z[z.imag > 0]
        assert len(z) == 12
        if k in (samples // 8, samples):
            expected = [
                complex(x, y) for x, y in panels[1 if k == samples // 8 else 2] if y > 0
            ]
            assert max(min(abs(z - r)) for r in expected) < 1e-8
        pred = paths[-1] if k == 1 else 2 * paths[-1] - paths[-2]
        cost = abs(pred[:, None] - z[None, :])
        # Each successive root has a unique nearest extrapolation except
        # at the triple coincidence in the upper-half-plane picture.
        if k == 1:
            ix = list(cost[:9].argmin(axis=1))
            ix.extend(sorted(set(range(12)) - set(ix)))
        else:
            ix = cost.argmin(axis=1)
        assert len(set(ix)) == 12, (k, e)
        paths.append(z[ix])
    return np.array(paths)


if __name__ == "__main__":
    c = surface()
    z = trace(c, 512)
    zz = trace(c, 1024)[::2]
    assert np.max(abs(z - zz)) < 1e-8
    # Retain the three highlighted trajectories at the plotting resolution.
    lines = [
        [[round(x.real, 10), round(x.imag, 10)] for x in track]
        for track in z[::4, -3:].T
    ]
    Path("tracks.json").write_text(json.dumps(lines, indent=2) + "\n")
    print(z[64, -3:], z[-1, -3:])
