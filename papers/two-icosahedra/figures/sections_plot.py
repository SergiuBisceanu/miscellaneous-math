"""Draw the upper-half-plane roots after a common Cayley transformation."""

from json import loads
from math import sqrt
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

panels = loads(Path("points.json").read_text())
c = Canvas("sections.pdf", pagesize=(432, 130), invariant=True)
for k, roots in enumerate(panels):
    c.saveState()
    c.translate(72 + 144 * k, 65)
    c.scale(58, 58)
    c.setLineWidth(0.48 / 58)
    c.setStrokeColor(HexColor("#79908E"))
    c.setFillColor(HexColor("#F8FAF9"))
    c.circle(0, 0, 1, fill=1)
    c.setLineWidth(0.35 / 58)
    c.setStrokeColor(HexColor("#A1B3B2"))
    c.line(-1, 0, 1, 0)
    c.line(0, -1, 0, 1)
    c.setFillColor(HexColor("#066862"))
    c.setLineWidth(0.55 / 58)
    c.setStrokeColor(HexColor("#FFFFFF"))
    for x, y in roots:
        if y <= 0:
            continue
        a = 1j * sqrt(14) * complex(x, y)
        z = (1 + a) / (1 - a)
        c.circle(z.real, z.imag, 2.45 / 58, fill=1)
    if k == 2:
        c.setStrokeColor(HexColor("#9A4436"))
        c.setFillColor(HexColor("#FFFFFF"))
        c.setLineWidth(1 / 58)
        c.circle(1, 0, 3.2 / 58, fill=1)
    c.restoreState()
c.save()
