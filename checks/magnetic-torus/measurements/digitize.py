"""Coarse aperture samples from Olsen et al., arXiv:cond-mat/0607532, Fig. 1."""
import csv
import hashlib
import subprocess
import sys
from io import BytesIO
from pathlib import Path

import numpy as np
from pypdf import PdfReader

URL = "https://arxiv.org/pdf/cond-mat/0607532"
JPEG_SHA256 = "88e6fa64d652949894bf88d13f7d56d69ac76e0ea9dea44309f78741dec834a3"


def graph():
    raw = (Path(sys.argv[1]).read_bytes() if len(sys.argv) == 2 else
           subprocess.check_output(["curl", "-fsSL", "--max-time", "60", URL]))
    page = PdfReader(BytesIO(raw)).pages[1]
    fig = next(im for im in page.images if im.image.size == (1144, 838))
    if hashlib.sha256(fig.data).hexdigest() != JPEG_SHA256:
        raise ValueError("The published graph has changed. Check the original axes.")
    pixels = np.asarray(fig.image.convert("RGB"), dtype=float)
    dark = pixels.max(axis=2) < 80
    # Plot frame and zero line, in zero-based pixels from the top left.
    assert np.all(dark[[29, 514, 757], 112:1105].mean(axis=1) > 0.75)
    assert np.all(dark[29:758, [112, 1104]].mean(axis=0) > 0.75)
    assert dark[32, [277, 442, 608, 773, 938]].all()  # r = 5,4,3,2,1 mm
    return pixels


def trace(pixels, threshold):
    # Restrict to the aperture and read from the centre out to the rim.
    x = np.arange(1104, 607, -1)
    r = (1104 - x) * 6.0 / (1104 - 112)
    red, green, blue = pixels[29:758, x, :].T
    mask = blue - np.maximum(red, green) > threshold
    y = np.array([29 + np.median(np.flatnonzero(col)) if col.any() else np.nan
                  for col in mask])
    keep = np.isfinite(y)
    # The principal threshold (35) retains points in every aperture column.
    if threshold == 35 and not keep.all():
        raise ValueError("Missing pixels in the principal trace.")
    r, y = r[keep], y[keep]
    field = (514 - y) * 30.0 / (757 - 29)
    j = np.flatnonzero(field <= 0)[0]
    assert j > 0
    zero = r[j-1] + (r[j] - r[j-1]) * field[j-1] / (field[j-1] - field[j])
    return r, field, zero


if __name__ == "__main__":
    pixels = graph()
    r, field, zero = trace(pixels, 35)
    output = Path(__file__).with_name("olsen-fig1.csv")
    with output.open("w", newline="") as stream:
        w = csv.writer(stream, lineterminator="\n")
        w.writerow(["r_mm", "Bz_mT"])
        for radius in np.arange(0, 3.01, 0.25):
            w.writerow([f"{radius:.2f}", f"{np.interp(radius, r, field):.1f}"])
    print(f"Centre {field[0]:.1f} mT, rim {field[-1]:.1f} mT, first zero {zero:.2f} mm")
    print("First zero in the full plotted trace (mm), varying the blue threshold")
    for level in (35, 50, 80, 100):
        print(level, f"{trace(pixels, level)[2]:.3f}")
