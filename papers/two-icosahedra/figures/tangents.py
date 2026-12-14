"""Two exact members of the family in §2, in the same affine chart.

Barycentric coordinates (x,y,z) on the triangle a,a',b give the vector
x a - 2 y a' + z b. The conic has equation z²=4xy. The cubics
(x+d y)(xy+z²)−y³+e y²z are harmonic. At b the tangent is x+d y=0.
"""
import numpy as np
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from palette import CRIMSON, GRAPHITE, SLATE


def branches(d):
    # Project from a. The two roots of the quadratic in x stay real.
    # Rationalise the small root to keep both branches stable near y=0.
    t = np.linspace(0, np.pi, 1025)
    y, z = np.sin(t), np.cos(t)
    e = -.65
    h = z*z + d*y*y
    r = np.sqrt((z*z - d*y*y)**2 + 4*y**3*(y-e*z))
    x = 2*y*(y*y-d*z*z-e*y*z)/(h+r)
    for X, Y, Z in [(x, y, z), (-(h+r), 2*y*y, 2*z*y)]:
        assert np.max(np.abs((X+d*Y)*(X*Y+Z*Z)-Y**3+e*Y*Y*Z)) < 1e-12
        w = X+Y+Z
        with np.errstate(divide='ignore', invalid='ignore'):
            yield (Y-X)/w, Z/w


def panel(c, centre, d):
    c.saveState()
    c.translate(centre, 28)
    def xy(x, y):
        return 72*x, 79*y

    def trace(x, y, colour, weight):
        p = c.beginPath()
        draw = False
        for u, v in zip(x, y):
            if abs(u) < 1.36 and -.32 < v < 1.32:
                (p.lineTo if draw else p.moveTo)(*xy(u, v))
                draw = True
            else:
                draw = False
        c.setStrokeColor(HexColor(colour))
        c.setLineWidth(weight)
        c.drawPath(p)

    c.setLineCap(1)
    c.setLineJoin(1)
    c.setStrokeColor(HexColor(SLATE))
    c.setStrokeAlpha(.70)
    c.setLineWidth(.8)
    for s in [-1, 1]:
        c.line(*xy(s*1.28,-.28), *xy(-s*.27,1.27))
    c.setStrokeAlpha(1)
    x = np.linspace(-1.28, 1.28, 300)
    trace(x, (1-x*x)/2, GRAPHITE, 1.15)
    for x, y in branches(d):
        trace(x, y, CRIMSON, 1.45)
    c.setFillColor(HexColor(GRAPHITE))
    for x, y in [(-1, 0), (1, 0), (0, 1)]:
        X,Y = xy(x,y)
        c.setFillColor(HexColor("#ffffff"))
        c.circle(X,Y,3.55,stroke=0,fill=1)
        c.setFillColor(HexColor(GRAPHITE))
        c.circle(X,Y,2.1,stroke=0,fill=1)
    c.restoreState()


canvas = Canvas("tangents.pdf", pagesize=(436,137), invariant=True)
canvas.setAuthor("Sergiu Alexandru Bîsceanu")
canvas.setTitle("The second tangent at a double root")
panel(canvas, 104, 1.8)
panel(canvas, 332, 0)
canvas.save()
