"""Orthographic projections of the five coverings and their dual cubes in the note."""

from itertools import combinations, permutations, product

import numpy as np
from palette import CRIMSON, GRAPHITE, SLATE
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


def icosahedra(d=(1.1635, 0.1702, 0.2865)):
    """Select the rectangle through a fixed diameter, vertices 0 and 3."""
    c = Canvas("rectangles.pdf", pagesize=(430, 162), invariant=True)
    view = camera(d)
    P = V @ view.T
    U = P[:, :2] * 20.2
    edges = [
        (i, j)
        for i, j in combinations(range(12), 2)
        if np.linalg.norm(V[i] - V[j]) < 2.01
    ]
    assert len(edges) == 30
    faces = [
        list(f)
        for f in combinations(range(12), 3)
        if all(e in edges for e in combinations(f, 2))
    ]
    assert len(faces) == 20
    # Cycle the five choices around the same fixed vertex.
    c.setLineCap(1)
    c.setLineJoin(1)

    def angle(g):
        v = next(V[j] for j in g[0] if j not in (0, 3) and V[0] @ V[j] > 0)
        return np.arctan2(*(camera(V[0]) @ v)[:2][::-1])

    order = sorted(groups, key=angle)
    start = order.index(groups[0])
    order = order[start:] + order[:start]

    # Dual vertices are unit face normals. In each frame the eight that
    # miss all three coordinate planes form the inscribed cube.
    D = np.array([np.sum(V[f], axis=0) for f in faces])
    D /= np.linalg.norm(D, axis=1)[:, None]
    cubes = []
    for group in order:
        frame = np.array([np.linalg.svd(V[r])[2][-1] for r in group])
        cube = np.where(np.abs(D @ frame.T).min(axis=1) > 0.1)[0].tolist()
        assert len(cube) == 8
        assert np.allclose((D[cube] @ frame.T) ** 2, 1 / 3)
        cubes.append(cube)
    assert all(sum(j in cube for cube in cubes) == 2 for j in range(20))
    for a, b in combinations(cubes, 2):
        j, k = set(a).intersection(b)
        assert np.allclose(D[j], -D[k])

    dual = D @ view.T
    xy = dual[:, :2] * 38.5
    dual_edges = [(j, k) for j, k in combinations(range(20), 2)
                  if len(set(faces[j]).intersection(faces[k])) == 2]
    assert len(dual_edges) == 30
    mark = max(cubes[0], key=lambda j: dual[j, 2])
    for i, group in enumerate(order):
        assert 0 in group[0] and 3 in group[0]
        c.saveState()
        c.translate(43 + 86 * i, 122)
        for f in faces:
            normal = np.mean(P[f], axis=0)
            if normal[2] > 0:
                poly(
                    c,
                    U[f],
                    None,
                    fill=SLATE,
                    opacity=0.035 + 0.11 * (1 - normal[1] / 1.6),
                )
        for a, b in edges:
            c.setDash([] if P[a, 2] + P[b, 2] > 0 else [1.05, 1.65])
            poly(
                c,
                U[[a, b]],
                "#A6A7A9" if P[a, 2] + P[b, 2] > 0 else "#C6C7C9",
                0.40,
                cl=False,
            )
        c.setDash([])
        for k, r in reversed(list(enumerate(group))):
            corners = sorted(r, key=lambda j: np.arctan2(*U[j, ::-1]))
            color = [CRIMSON, "#626568", "#8B8D90"][k]
            poly(c, U[corners], None, fill=color, opacity=[0.135, 0.070, 0.075][k])
            for a, b in zip(corners, corners[1:] + corners[:1]):
                front = P[a, 2] + P[b, 2] > 0
                c.setDash([] if front else [2.4, 1.2])
                poly(c, U[[a, b]], color, [1.12, 0.67, 0.67][k], cl=False)
        c.setDash([])
        c.setLineWidth(0.48)
        c.setStrokeColorRGB(1, 1, 1)
        for j, (x, y) in enumerate(U):
            color = CRIMSON if j in group[0] else GRAPHITE if P[j, 2] > 0 else SLATE
            c.setFillColor(HexColor(color))
            c.circle(
                x, y, 2.1 if j in (0, 3) else 1.53 if j in group[0] else 1.26, fill=1
            )
        c.restoreState()

        c.saveState()
        c.translate(43 + 86 * i, 40)
        cube = cubes[i]
        accent = CRIMSON if mark in cube else "#53565A"
        for a, b in dual_edges:
            front = dual[a, 2] + dual[b, 2] > 0
            c.setDash([] if front else [1, 1.6])
            poly(c, xy[[a, b]], "#AAAEB2" if front else "#C6C9CC", 0.43, cl=False)
        c.setDash([])
        sides = [(a, b) for a, b in combinations(cube, 2)
                 if np.isclose(D[a] @ D[b], 1 / 3)]
        assert len(sides) == 12
        for f in combinations(cube, 4):
            if sum(e in sides for e in combinations(f, 2)) != 4:
                continue
            centre = dual[list(f)].mean(axis=0)
            if centre[2] <= 0:
                continue
            pts = sorted(f, key=lambda j: np.arctan2(*(dual[j] - centre)[1::-1]))
            poly(c, xy[pts], None, fill=accent, opacity=0.105 - 0.11 * centre[1])
        for a, b in sides:
            front = dual[a, 2] + dual[b, 2] > 0
            c.setDash([] if front else [2.4, 1.4])
            poly(c, xy[[a, b]], accent, 1.02 if front else 0.74, cl=False)
        c.setDash([])
        c.setStrokeColorRGB(1, 1, 1)
        c.setLineWidth(0.5)
        for j in cube:
            c.setFillColor(HexColor(accent))
            c.circle(*xy[j], 1.46, fill=1)
        c.setLineWidth(0.8)
        c.setFillColor(HexColor(CRIMSON))
        c.circle(*xy[mark], 2.45, fill=1)
        c.restoreState()
    c.save()


if __name__ == "__main__":
    icosahedra()
