"""Cayley disk snapshots. Only the trajectories ending at the identity are accented."""

from json import loads
from math import sqrt
from pathlib import Path

from palette import CRIMSON, GRAPHITE, SLATE
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def cayley(z):
    a = 1j * sqrt(14) * z
    return (1 + a) / (1 - a)


def draw():
    panels = loads(Path("points.json").read_text())
    lines = [
        [cayley(complex(*p)) for p in path]
        for path in loads(Path("tracks.json").read_text())
    ]
    c = Canvas("sections.pdf", pagesize=(432, 135), invariant=True)
    c.setLineJoin(1)
    c.setLineCap(1)
    r = 61
    for k, roots in enumerate(panels):
        c.saveState()
        c.translate(72 + 144 * k, 67.5)
        c.setLineWidth(0.48)
        c.setStrokeColor(HexColor(SLATE))
        c.setFillColor(HexColor(SLATE))
        c.setFillAlpha(0.048)
        c.circle(0, 0, r, fill=1)
        c.setFillAlpha(1)
        c.setLineWidth(0.36)
        c.setStrokeColor(HexColor("#BABABC"))
        c.line(-r, 0, r, 0)
        c.line(0, -r, 0, r)
        c.setStrokeColor(HexColor(CRIMSON))
        c.setLineWidth(0.95)
        mark = [128, 16, 0][k]
        # The solid part has already been traversed. Dots show the rest.
        for path in lines:
            for a, b, complete in [(0, mark, False), (mark, 128, True)]:
                if a == b:
                    continue
                c.setStrokeAlpha(0.65 if complete else 0.48)
                c.setDash([] if complete else [1, 2.1])
                p = c.beginPath()
                p.moveTo(r * path[a].real, r * path[a].imag)
                for z in path[a + 1 : b + 1]:
                    p.lineTo(r * z.real, r * z.imag)
                c.drawPath(p, stroke=1)
        c.setDash([])
        c.setStrokeAlpha(1)
        highlighted = 0
        for x, y in roots:
            if y <= 0:
                continue
            z = cayley(complex(x, y))
            accent = min(abs(line[mark] - z) for line in lines) < 1e-7
            highlighted += accent
            c.setLineWidth(0.62)
            c.setFillColor(HexColor(CRIMSON if accent else GRAPHITE))
            c.setStrokeColorRGB(1, 1, 1)
            c.circle(r * z.real, r * z.imag, 3.05 if accent else 2.29, fill=1)
        assert highlighted == (3 if k < 2 else 0)
        c.setStrokeColor(HexColor(CRIMSON))
        c.setLineWidth(1.05)
        c.setFillColorRGB(1, 1, 1)
        c.circle(r, 0, 3.2 if k == 2 else 2.05, fill=1)
        if k == 2:
            c.setFillColor(HexColor(CRIMSON))
            c.circle(r, 0, 1.35, fill=1, stroke=0)
        c.restoreState()
    c.save()


if __name__ == "__main__":
    draw()
