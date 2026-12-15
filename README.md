# Unconditional Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains

**Qian Peng and Peiwei Wu** · Version 2.0.0 · December 15, 2026 · [Paper](main.pdf) · [LaTeX source](main.tex)

The two external billiard inputs are Theorem A and Appendix A of Q. Peng and P. Wu, [*Finite-Order Nondegeneracy and Measure-Zero Periodic Trajectories for Smooth Euclidean Billiards*](https://doi.org/10.5281/zenodo.25222946).

## Results

We count eigenvalues with multiplicity in frequency units on smooth bounded domains in Euclidean dimension $d\ge2$.

- **Theorem A** shows that almost every ordinary billiard is complete and agrees with every generalized continuation. Using the companion's Theorem A, the interior data admitting any periodic generalized ray have outer Liouville measure zero.
- **Theorem B** gives sharp two-term counts for Dirichlet, Neumann and fixed real Robin Laplacians, positive integer spectral powers, clamped polyharmonic operators, three further plate problems, Hodge Laplacians, homogeneous perfect-conductor Maxwell cavities in dimension three, mixed isotropic elasticity and impermeable Stokes flow with fixed Navier friction. The Maxwell surface term vanishes.
- **Theorem C** bounds the normalized Dirichlet and Neumann remainders by the sum of the reciprocal observation time and a weighted volume of near returns, optimized up to logarithmic time. It is independent of the companion preprint.
- **Theorem D** uses the finite jet obstruction in the companion's Appendix A to obtain a divergent saving computable from supplied signed-distance derivative bounds. Independently, real-analytic convex boundaries give a saving of $(\log\log\log\lambda)^{1/2}$, improved to $\log\log\log\lambda$ under positive curvature. A power of $\log\lambda$ requires an additional quantitative hypothesis.
- **Theorem E** reduces spatial returns with arbitrary final direction to periodic returns up to a Liouville-null set. For scalar Dirichlet and smooth real Robin conditions on separate boundary components, including Neumann data, it gives a weighted two-term law and $e_A(\lambda;x,x)=a_d\lambda^d+o(\lambda^{d-1})$ at almost every interior point. At the center of the Dirichlet unit three-ball the jump at $\lambda=k\pi$ is exactly $\lambda^2/(2\pi)$.

The systems results exclude pure Dirichlet and pure traction Lamé problems with Snell-law mode conversion, no-slip Stokes flow and general anisotropic Maxwell problems.

## Changes in 2.0.0

- Sections 3 and 16 prove Theorem E. The proof uses a radial interior source and a separate estimate for weights near the boundary.
- Section 14 distinguishes the maximum order of an actual return, $N_{\mathrm{exact}}(d,q)$, from the first infeasible polynomial test, $N(d,q)$. At period two the orders are 1 and 2, respectively. At prescribed periods the construction gives $N_{\mathrm{exact}}(2,q)\ge q-1$ for $q\ge2$ and $N_{\mathrm{exact}}(3,q)\ge\lfloor\sqrt q\rfloor-1$ for $q\ge9$. It also gives a bound in every higher dimension. These are lower bounds and do not yield an upper growth estimate for the obstruction index.
- Section 12 derives the weighted trace by integrating the normal trace over the tangential chart. Section 6 starts from the full relative Hodge count and identifies the weak positive Maxwell modes with smooth co-closed eigenforms.
- The introduction compares the remainder with Ivrii's variable-time and analytic results. The scalar Robin comparison, plate endpoints, packet errors and the scope of the elasticity reduction are explicit. For $\beta=1/4$ the rate algorithm gives integer thresholds from supplied integer derivative bounds. It computes the saving at rational cutoffs without determining the implicit constant or the initial asymptotic scale.

## Build and verification

Run from the repository root with Tectonic and Python 3.8 or later.

```sh
tectonic main.tex
python3 -I -B -W error -O verify.py
```

The runner executes both suites offline using the Python standard library. [The spectral checks](verify_weyl.py) test coefficients, curvature identities and model spectra. They track the unwrapped scattering phase for $1\le m\le16$, check both one-sided ball-center values for $1\le k\le1000$ and differentiate ball trajectories in dimensions two through four. [The remainder checks](verify_remainder.py) test packet matching, interpolation, chord geometry, stopping times, model rate inequalities and cyclic averages. An exact bivariate Taylor calculation follows six reflections in a planar example through degree five.

Running either file separately prints the detailed results. The general jet obstruction and the analytic estimates are outside the scope of these tests.

## Citation

Qian Peng and Peiwei Wu, *Unconditional Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains*, preprint, December 15, 2026. See [CITATION.cff](CITATION.cff) for machine-readable metadata.
