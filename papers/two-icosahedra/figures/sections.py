"""Generate the three sets of points used in the pencil illustration."""

import json
import sys
from pathlib import Path

from sympy import Rational

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "checks"))
from pencils import section

if __name__ == "__main__":
    panels = []
    for e in [Rational(1, 4), Rational(1, 32), 0]:
        p = section(e)
        roots = p.nroots(n=34, maxsteps=1000)
        points = [[float(v) for v in z.as_real_imag()] for z in roots]
        assert sum(y > 0 for x, y in points) * 2 == p.degree()
        coeffs = [float(c) for c in p.all_coeffs()]
        for x, y in points:
            z = complex(x, y)
            value = size = 0
            for coefficient in coeffs:
                value = z * value + coefficient
                size = abs(z) * size + abs(coefficient)
            assert abs(value) < 1e-10 * size
        panels.append(points)
    Path("points.json").write_text(json.dumps(panels, indent=2) + "\n")
