"""Orthographic projections of the five coverings in the note."""

from itertools import combinations, permutations, product

import numpy as np
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

phi = (1 + np.sqrt(5)) / 2
V = np.array(
    [
        np.roll([0.0, a, phi * b], k)
        for k in range(3)
        for a, b in product([-1, 1], repeat=2)
    ]
)
# Map a face to every oriented face and keep the five distinct partitions
# of the vertices into rectangles in three perpendicular planes.
tri = next(
    [i, j, k]
    for i, j, k in combinations(range(12), 3)
    if max(np.linalg.norm(V[m] - V[n]) for m, n in combinations((i, j, k), 2)) < 2.01
)

groups = []
for t in permutations(range(12), 3):
    R = V[t, :].T @ np.linalg.inv(V[tri, :].T)
    if np.linalg.det(R) < 0 or not np.allclose(R.T @ R, np.eye(3)):
        continue
    ix = np.argmin(np.linalg.norm((V @ R.T)[:, None] - V[None, :], axis=-1), axis=1)
    group = sorted([sorted(ix[4 * k : 4 * k + 4]) for k in range(3)])
    if group not in groups:
        groups.append(group)
assert len(groups) == 5


def camera(d):
    d = np.array(d) / np.linalg.norm(d)
    u = np.cross([0, 0, 1.0], d)
    u /= np.linalg.norm(u)
    w = np.cross(d, u)
    return np.array([u, w, d])


def poly(c, points, stroke, width=0.5, fill=None, opacity=1, cl=True):
    c.saveState()
    c.setLineJoin(1)
    c.setLineCap(1)
    p = c.beginPath()
    p.moveTo(*points[0])
    for pt in points[1:]:
        p.lineTo(*pt)
    if cl:
        p.close()
    if fill:
        c.setFillColor(HexColor(fill))
        c.setFillAlpha(opacity)
    if stroke:
        c.setLineWidth(width)
        c.setStrokeColor(HexColor(stroke))
    c.drawPath(p, stroke=bool(stroke), fill=bool(fill))
    c.restoreState()


colors = ["#06736F", "#C17521", "#93425A"]
ink = "#1E2937"


def icosahedra(d=(1, 1, 1)):
    c = Canvas("rectangles.pdf", pagesize=(430, 85), invariant=True)
    view = camera(d)
    P = V @ view.T
    for i, group in enumerate(groups):
        c.saveState()
        c.translate(43 + 86 * i, 42.5)
        U = P[:, :2] * 20.5
        for a, b in combinations(range(12), 2):
            if np.linalg.norm(V[a] - V[b]) > 2.01:
                continue
            poly(
                c,
                U[[a, b]],
                "#B7BFC6" if P[a, 2] + P[b, 2] > 0 else "#D4D9DD",
                0.43,
                cl=False,
            )
        for k, r in enumerate(group):
            ordered = sorted(r, key=lambda j: np.arctan2(*U[j, ::-1]))
            poly(c, U[ordered], None, fill=colors[k], opacity=0.12)
        for k, r in enumerate(group):
            ordered = sorted(r, key=lambda j: np.arctan2(*U[j, ::-1]))
            poly(c, U[ordered], colors[k], 0.91)
        c.setLineWidth(0.38)
        c.setStrokeColorRGB(1, 1, 1)
        c.setFillColor(HexColor(ink))
        for x, y in U:
            c.circle(x, y, 1.57, fill=1)
        c.restoreState()
    c.save()


if __name__ == "__main__":
    icosahedra()
