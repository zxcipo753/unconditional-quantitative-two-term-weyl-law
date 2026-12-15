# Unconditional Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains

**Qian Peng and Peiwei Wu** · December 15, 2026 · [Paper](main.pdf) · [LaTeX source](main.tex)

The companion preprint is Q. Peng and P. Wu, [*Finite-Order Nondegeneracy and Measure-Zero Periodic Trajectories for Smooth Euclidean Billiards*](https://doi.org/10.5281/zenodo.25222946), DOI 10.5281/zenodo.25222946.

## Results

We count eigenvalues with multiplicity in frequency units on smooth bounded domains in Euclidean dimension $d\ge2$.

- **Theorem A** shows that almost every ordinary billiard is complete and agrees with every generalized continuation. Using the companion's Theorem A, the interior data admitting any periodic generalized ray have outer Liouville measure zero.
- **Theorem B** gives sharp two-term counts for Dirichlet, Neumann and fixed real Robin Laplacians, spectral powers, clamped polyharmonic operators, three further plate problems, Hodge Laplacians, homogeneous perfect-conductor Maxwell cavities in dimension three, mixed isotropic elasticity and impermeable Stokes flow with fixed Navier friction. The Maxwell surface term vanishes.
- **Theorem C** bounds the normalized Dirichlet and Neumann remainders by the sum of the reciprocal observation time and a weighted volume of near returns, optimized up to logarithmic time. It is independent of the companion preprint.
- **Theorem D** uses the finite jet obstruction in the companion's Appendix A to obtain a divergent saving computable from supplied signed-distance derivative bounds. Independently, real-analytic convex boundaries give a saving of $(\log\log\log\lambda)^{1/2}$, improved to $\log\log\log\lambda$ under positive curvature. A power of $\log\lambda$ requires an additional quantitative hypothesis.

The systems results leave out pure displacement or traction with mode conversion, no-slip Stokes flow and general anisotropic Maxwell problems.

## Build and verification

Run from the repository root with Tectonic and Python 3.8 or later.

```sh
tectonic main.tex
python3 -I -B -W error -O verify.py
```

The runner executes both suites offline using the Python standard library. [The spectral checks](verify_weyl.py) test exact coefficients, curvature identities, scattering phases and model spectra. [The remainder checks](verify_remainder.py) test finite reflection jets, interpolation, chord geometry, stopping times and model rate inequalities. Running either file separately prints the detailed results. The general jet obstruction and the analytic estimates are outside the scope of these tests.

## Citation

Qian Peng and Peiwei Wu, *Unconditional Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains*, preprint, December 15, 2026. See [CITATION.cff](CITATION.cff) for machine-readable metadata.
