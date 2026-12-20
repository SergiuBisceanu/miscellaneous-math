# A measured reversal in a superconducting ring

[Olsen et al., Fig. 1, p. 2](https://arxiv.org/pdf/cond-mat/0607532#page=2) measured a zero-field-cooled MgB₂ film 500 nm thick, with inner and outer radii 3 and 5 mm. During an upward ramp at 0.1 mT/s the applied field reached +3.6 mT. The plotted profile averages the magneto-optical signal across the marked strip. The authors attribute a kink inside the hole to the indicator film.

`olsen-fig1.csv` contains 13 estimates digitized from that plot, rounded to 0.1 mT. The field follows the applied direction near the centre (about +1.9 mT), crosses zero near 2.39 mm and points the other way at the inner edge (about −9.5 mT). The first zero comes from the full plotted trace before subsampling. The sample has flux penetration and dendrites, a different shape, and only one applied direction. The sign change is comparable. The absolute fields, integrated hole flux and two-field shape test cannot be inferred for our tori from this scan.

## Reproduce

Run `python digitize.py` in this directory with NumPy, Pillow, pypdf and curl available. The program fetches the PDF in memory. Alternatively pass a local copy as the first argument. Tested with Python 3.12, NumPy 2.3.5, Pillow 13.0.0 and pypdf 6.21.4.

I checked the original plot and tick marks. In zero-based pixels the horizontal coordinates 112 and 1104 mark 6 and 0 mm. Rows 29, 514 and 757 mark +20, 0 and −10 mT. The script checks the graph digest and uses the median blue pixel row at each radius. A blue excess of 35 over both other channels retains all 497 aperture columns. Thresholds from 35 to 100 shift the first zero by about one pixel (0.006 mm). This tests the extraction only. The authors’ measurement uncertainty cannot be estimated from the plot.
