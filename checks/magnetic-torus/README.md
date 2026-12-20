# The two-probe experiment

See pages 6–7 of [Two magnetic fields determine a solid torus](../../papers/magnetic-torus/paper.pdf). Start with [both_drives.csv](results/both_drives.csv) for the 42 pairs of sensor readings per shape. Each row gives the top and bottom signals in microtesla for a 1 mT drive. We calculate two independent static experiments on the same body.

**Only [measurements](measurements/) contains experimental values.** Its 13 numbers were digitized from [Olsen et al., Fig. 1](https://arxiv.org/pdf/cond-mat/0607532#page=2). They belong to a different sample. The axial and results folders contain synthetic values. The code does not fit the tori to the film. The [1950 bulk torus experiment](https://doi.org/10.1103/PhysRev.78.58) gives a qualitative comparison for flux cancellation. I found no matched experimental maps under both drives for these three bodies.

## Reading the experiment

At the intended position, a single pair separates the three bodies. Move both sensors along $+x$ by 0.012 loop radii. For 24 folds the half-difference becomes −29.92 µT, closer to the seven-fold reading than to the original 24-fold reading. At this position even a noiseless pair gives the wrong answer.

* [templates.csv](results/templates.csv) contains the three nominal 42-vectors in µT, including the first harmonic. These are every eighth sample of [latitude.csv](results/latitude.csv), converted from units of the applied field.
* [offset_maps.csv](results/offset_maps.csv) gives the test vectors on another surface grid. Each vector has one rigid displacement along $x$. The 42 indices run from 0 to 41 in increasing azimuth, starting on the positive $x$ side.
* [margins.csv](results/margins.csv) gives one row per shape and offset. Divide `dx_thousandths` by 1000 to get the displacement in loop radii. `D0_uT` is the signal at index zero. `one_pair_choice` is the nearest nominal shape there. `limiting_rival` and `margin_uT` refer to the full scan. Use the original vectors for calculations since this summary rounds the signal and margin.

The fixed pair misses eight cases for seven folds (−0.020 through −0.013) and nine for 24 folds (+0.012 through +0.020). The scan classifies all 123 cases correctly. For signal $x$, true nominal template $a$ and rival $b$, write

$$
\Delta=\lVert x-b\rVert_2^2-\lVert x-a\rVert_2^2.
$$

Adding $e$ changes this gap by $2e\cdot(a-b)$. The smallest uniform error in the half-differences that allows a tie with $b$ is $\Delta/(2\lVert a-b\rVert_1)$. Choose the error at each site opposite to the sign of $a_j-b_j$. The minimum over all 246 comparisons is 0.4236488047 µT to ten decimal places, at 24 folds against seven and displacement −0.020. This is a property of the stored arrays. It gives no bound between lattice points or on the discretization error in the fields.

### Noise check

The same 42 noise differences are used for repeats and the scan. One pair uses just the first difference. All three methods share the displacement in each trial. The drive, orientation and three candidate templates are given. Each raw reading has independent centred Gaussian noise with standard deviation $\sigma=1$ µT. Each half-difference has standard deviation $\sigma/\sqrt 2$. The random seed is 90714 in [equal_budget.py](equal_budget.py).

| Positions | One pair | 42 repeats | 42 angles |
|---|---:|---:|---:|
| Exact, simulated | 3,184 | 0 | 12 |
| Exact, expected | 3,163.2 | <0.001 | 16.70 |
| Shifted, simulated | 5,715 | 4,933 | 18 |
| Shifted, expected | 5,767.6 | 4,971.2 | 16.73 |

Entries are errors per 36,000 trials, with 12,000 per shape. Shifts are uniform on the 41-point grid. For the pair, integrate the normal density between the midpoint thresholds. Averaging 42 repeats divides the standard deviation by $\sqrt{42}$ without changing the shift. For the scan, projection onto $a-b$ gives the probability of losing to $b$,

$$
\Pr(b\text{ beats }a)=\Phi\!\left(-\frac{\Delta}{\sqrt{2}\,\sigma\lVert a-b\rVert_2}\right),
$$

where $\Phi$ is the standard normal distribution function. For each displacement and shape, the probability of either rival winning lies between the larger of the two probabilities and their sum. Averaging the bounds gives the same expected counts to the displayed precision. These are predictions under the noise model. The observed counts in the paper come from the simulated trials.

## Run locally

From the repository root, `make check-torus` checks the stored data with the Python standard library. The [audit](audit_data.py) uses rational arithmetic for the template comparisons, recomputes the nominal harmonics and Gaussian predictions, and checks the counts and convergence figures. Run `make replay-torus` for the [Lean checks](../../THEOREMS.md#magnetic-torus).

To regenerate the data, change to `checks/magnetic-torus` and use a Python environment with the packages below. Tested with Python 3.12 and a C++17 compiler named c++. Use a 64-bit machine with a few GB available. The largest dense complex matrix is about 2.4 GB. The integrals are evaluated in double precision.

    python -m pip install -r requirements.txt
    sh run.sh

This regenerates the simulated CSVs, runs the checks and leaves the measured profile unchanged. It requires no network after package installation. The final step, `python audit_data.py --write`, derives templates.csv and margins.csv. Last digits of floating-point outputs can depend on the platform. For the bounds on page 2, compare `python bounds.py` with [bounds.txt](bounds.txt).

Build the PDF from the repository root with `make -B papers/magnetic-torus/paper.pdf`. This uses Tectonic and pypdf, preserves the bookmarks and verifies all nine attachments byte for byte. The first typesetting run may need to populate the Tectonic cache. To redraw the plates, run `python checks/magnetic-torus/draw.py` from the root with the TeX resources cached, then rebuild the paper. Compare the printed volumes, areas and limiting slope with [geometry.txt](geometry.txt).

The optional digitization script and dependencies are described in [measurements/README.md](measurements/README.md). Its source file can be supplied locally. No journal PDF is distributed here.

## Geometry and equations

Use cylindrical (rho, phi, z), with the generating loop at rho=1, z=0. Both azimuth and meridian angle increase in radians. Take rho=1+r cos(theta), z=r sin(theta). Solve the following level equation for 0<r<0.35 with m equal to 2, 7 or 24, with K, E the complete elliptic integrals in the parameter convention.

    L = sqrt(r^2 + 4 rho)
    h = 4 rho / L^2
    L [(2-h) K(h) - 2 E(h)] - 4.5 rho^2 = 0.28 cos(m phi)

The solid is the tube inside each radial graph. The three equal volumes are approximately 0.35725. The external field is divergence-free, curl-free and tangent to the boundary. The material excludes flux. Inside the aperture, vacuum field lines may point either way.

* axial/axial.py integrates Biot–Savart over the analytic current sheet. The applied field is -9 in the z direction and the flux through the aperture is zero. Only the comparison integral uses an actual wire as a source at the target. For a 1 mT drive multiply each loop-unit field by 1000/9 to obtain microtesla.
* forward.py and kernel.cpp solve a separate exterior Neumann problem for a horizontal uniform drive. The only input from the wire is the geometry and its normal. The scalar potential has zero period. Midplane symmetry makes the potential even in z, so Bz is odd. The aperture has zero normal field for this response. For the symmetric probe pair, the half-difference is unchanged if a nonzero meridional circulation is added to the horizontal problem. This follows by symmetrizing the vector solution as shown in A.2. No flux freezing, London penetration or time history is simulated.
* The potential uses a double layer. On the boundary, subtracting the target trace from the source trace makes the integral weak enough to omit a coincident point. Periodic midpoint quadrature on one upper half-cell uses theta=t+w sin(t) and m phi=v+a sin(v), with t in (0,pi), v in (0,2pi), and their Jacobians. For rotated cells, the complex combination of x and y responses acquires the rotation phase. Reflect in z to include the lower half. See results/refinement.csv for node counts and clustering. controls.py checks the angular reduction with a separate solve using independent unknowns for all folds on a coarser grid.
* GMRES residuals measure the linear solve only. Interior evaluations use the zero continuation of the representation. The analytic sphere control, staggered probe grids, alternate surface grid and the direct sheet calculation test different sources of error. The numerical estimates are not certified bounds. In exploratory very coarse or badly proportioned meshes the 24-fold answer could move appreciably even with a small solver residual. Use the refined grids to reproduce the report.

## Data dictionary

Lengths are normalized to the generating radius. Unless tagged uT or in axial/, the synthetic field columns are divided by drive magnitude. Every synthetic row assumes the phase of the folds in the level equation above. The magnetic field scale of 1 mT is illustrative.

* results/both_drives.csv compares the two drives. The vertical entries use direct sheet integration with 128 by 128 nodes per fold and the horizontal entries use the alternate surface grid. The lower horizontal values follow by reflection. results/two_probes.csv and results/alternate_two_probes.csv give the nominal positions on the fine and alternate grids.
* results/sphere_maps.csv and results/alternate_maps.csv use 12 Gauss–Legendre nodes in cos(colatitude) by 48 azimuths. Surface-average weights sum to one. The staggered and dense grids use 24 by 168 and 48 by 336 sites. The latter uses rotational and reflection symmetry and checks a subset of points by direct quadrature. contrasts.csv reports weighted RMS gaps and sampled maxima.
* latitude.csv and alternate_latitude.csv give 336 angles on the upper ring. Use every eighth row for 42 pairs. The bottom has the opposite sign. residual_scan.csv removes the first harmonic using all 336 angles. The dots in the plate sample this smooth curve. The identification code uses only the 42 sites. harmonics.csv lists angular coefficients and their magnitudes. The 42-point samples alone cannot resolve the last curve's high frequencies. The 24-fold case is identified by the absence of the much larger third and eighth harmonics.
* meridian.csv samples the half-circle at y=0, x nonnegative. distance.csv moves the pair along fixed rays. position.csv translates a single pair together along each axis. position_summary.csv lists first misclassifications on this discrete grid. A blank indicates none in the tested interval.
* refinement.csv, sphere_control.csv and rotation_check.csv contain numerical controls. The fine-grid changes compare with the middle grid. The final row for each geometry compares the alternate and fine grids. The azimuthal rotation control uses the same discretization for a full solve and a reduced solve.
* noise.csv records confusion counts by true shape for independent Gaussian noise per raw sensor, 12,000 scans per class and setting. Half-difference noise has standard deviation sigma/sqrt(2). Predictions use the fine grid. Test signals use the same physical idealization on the alternate grid. The classifier minimizes unweighted squared distances. One variant fits one nonnegative global amplitude per template. The two-harmonic variant minimizes distance in the two magnitudes. Noise draws are reused across noise levels for the full-template sweep.
* offset_maps.csv and offset_trials.csv add an x shift common to all positions in a scan. Shifts are uniform on the 0.001-spaced lattice in each stated interval, independent of noise. Each trial compares a single pair with all 42 pairs at the same per-reading noise. This costs 42 times as many readings. The stress test treats a rigid translation along x only. Orientation, height calibration, ideal geometry and drive direction are known.
* equal_budget.csv adds 42 repeats at the original pair. The repeats and the scan share a fixed translation and the same sequence of noise differences, with the original placement repeated for the former. The script equal_budget.py checks both other columns against offset_trials.csv, then integrates the repeat decision probabilities over the displacement grid.

## Interpretation

These simulations test whether the three prescribed shapes can be distinguished. They do not prove the theorem, demonstrate general reconstruction from finite noisy data, or validate the ideal material in a lab. The axial equality is engineered in the prescribed currents. The horizontal computation does not use a target field from the paper. All Monte Carlo percentages are conditional on this solver and the chosen noise model. No sensor drift, specimen variations or correlated errors beyond the stated common displacement were fitted.
