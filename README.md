# Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains

**Qian Peng and Peiwei Wu** · Version 3.0.0 · December 15, 2026 (expanded December 19, 2026) · [Paper](main.pdf) · [LaTeX source](main.tex) · [Concept DOI](https://doi.org/10.5281/zenodo.25225134)

## Overview

We estimate the sharp two-term Weyl remainder on smooth bounded Euclidean domains $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) by the volume of near returns of the billiard flow, weighted by the reciprocal return time, permitting tangencies of infinite order.

- **Theorem A** establishes almost-everywhere completeness and agreement of ordinary billiard trajectories with every generalized continuation, and deduces outer Liouville measure zero of periodic generalized rays from Theorem A of the companion preprint [*Finite-Order Nondegeneracy and Measure-Zero Periodic Trajectories for Smooth Euclidean Billiards*](https://doi.org/10.5281/zenodo.25222791).
- **Theorem B** yields sharp two-term counting laws for scalar Dirichlet, Neumann, and smooth real Robin Laplacians, positive integer spectral powers, clamped polyharmonic operators, three further plate problems, Hodge Laplacians, homogeneous perfect-conductor Maxwell cavities in dimension three (with vanishing surface term), mixed isotropic elasticity, and impermeable Stokes flow with bounded Hermitian Navier friction.
- **Theorem C** bounds the sharp weighted two-term remainder for smooth mixed Dirichlet/Robin projections and bounded symmetric nonlocal Robin perturbations (including projector trace-norm differences uniform on fixed operator-norm balls), and transfers the estimate to Hodge, Maxwell, mixed elasticity, and Navier-slip Stokes problems. Theorem C is independent of the companion preprint.
- **Theorem D** proves $O(\lambda^{d-1}/\log\log\log\lambda)$ for convex domains with real-analytic boundary (including points of zero curvature) and $O(\lambda^{d-1}/\log\log\lambda)$ for algebraic walls in this class—both independent of any nonperiodicity theorem—extends the double-logarithmic saving to arbitrary smooth boundaries contained in a proper algebraic hypersurface (using the companion's Theorem B), computes an explicit divergent saving for general smooth domains from signed-distance derivative bounds (saving one jet order by closing the polygon before truncation), and constructs positively curved real-analytic tables with prescribed periods and high-order returns.
- **Theorem E** reduces spatial loops to periodic rays up to a Liouville-null set, obtaining a pointwise remainder $o(\lambda^{d-1})$ at almost every interior point (with explicit failure at the center of the Dirichlet unit three-ball), and for algebraic boundaries a double-logarithmic pointwise saving with a locally $L^2$ frequency-maximal majorant.

## Lean 4 formalization (`TwoTermWeylLawLean` 5.1.0)

The companion Lean 4 development in [`lean/`](lean/) (`TwoTermWeylLawLean` 5.1.0, Lean 4.37.0, Mathlib `cbec901b2bf1156bb0dda5565e84fc4c71c18fb7`) proves **conditional implications** for formal versions of Theorems A through E, **not** an unconditional verification of the entire analytic/microlocal manuscript:

- The common implication (`Weyl.v51_full_five_targets`) takes a bundle of twelve interface hypotheses (`Weyl.LocalAndGeometricInterfaces`), comprising the companion billiard obstruction from period nine onward, quantitative geometric estimates, spectral representations of the systems, and short-time, packet, and local spectral estimates.
- For clamped operators of differential order at least four and for the three additional plate problems, the development assumes a smoothed expansion with the prescribed boundary coefficient together with propagation and density bounds, and derives the sharp counting laws for smooth variational trial spaces.
- The common matrix statement is an abstract count transfer. A separate implication (`Weyl.v51_full_five_targets_with_nonlocal_robin`) treats fixed scalar nonlocal Robin operators (`NonlocalRobinOperatorC`, `ScalarOperatorD`). Under additional vector realization, form, heat, and propagation hypotheses (`Weyl.VectorWall.MatrixInputs`), a further implication (`Weyl.v51_full_five_targets_with_operators`) yields arbitrary-rank weighted and projector trace-norm estimates uniform on fixed operator-norm balls (`UniformC`), together with quantitative rates for each fixed problem (`OperatorD`).

### Machine-check audit (`audit/`)

All 1,508 frozen Lean 4 source and build files (1,504 library modules, `checks/final_r10/SpecAndAxiomAudit.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`) are SHA-256 anchored in [`audit/sources_sha256.txt`](audit/sources_sha256.txt) and contain **0 `sorry`, 0 custom `axiom`, 0 `native_decide`, and 0 `unsafe`** declarations in library source:

| Stage | Command / Tool | Result | Log |
|---|---|---|---|
| Spec-gate & module-wide axiom sweep | `lake env lean checks/final_r10/SpecAndAxiomAudit.lean` | `EXIT 0` · 1,504 modules, 21,122 safe entries (21,064 distinct names), axioms strictly `[propext, Classical.choice, Quot.sound]` | [`audit/spec_axiom_audit.log`](audit/spec_axiom_audit.log) |
| Stage 1: Strict build | `lake --wfail build TwoTermWeylLawLean` | `EXIT 0` (21,459 jobs) | [`audit/k1_lake_wfail.log`](audit/k1_lake_wfail.log) |
| Stage 2: Fresh C++ replay | `lake env leanchecker --fresh TwoTermWeylLawLean` | `EXIT 0` (`3575.89s`) | [`audit/k2_leanchecker.log`](audit/k2_leanchecker.log) |
| Stage 3: Paranoid C++ replay | `lake env leanchecker-paranoid --fresh TwoTermWeylLawLean` | `EXIT 0` (`4604.05s`) | [`audit/k3_leanchecker_paranoid.log`](audit/k3_leanchecker_paranoid.log) |
| Stage 4: Independent Rust kernel | `lake env nanoda_bin` on zero-panic 21,018-root NDJSON export | `EXIT 0` (`738.37s`, 113,707 decls, 0 errors, `k4_export.stderr` = 0 bytes) | [`audit/k4_nanoda.stdout`](audit/k4_nanoda.stdout), [`audit/export_inventory.txt`](audit/export_inventory.txt) |

The compressed zero-panic NDJSON export (`weyl_v51_spotless_export.ndjson.gz`, 256 MB, SHA-256 `3a8e87a3ff377ae19e856b6bd120ff20aeda9519ca8e98b8e13e312829846d06`; raw NDJSON SHA-256 `09dc100894d7533bf8d0a6171c8cfa18cdc9152f7e30f6a2f1a975892deac1d4`) is attached to the GitHub `v3.0.0` Release.

These machine checks verify the internal conditional implications and axiom cleanliness; they do not prove the twelve interface hypotheses or the vector input bundle, and definitional specification checks do not substitute for mathematical comparison with the prose manuscript.

## Build and finite verification scripts

Run from the repository root with Tectonic and Python 3.8 or later:

```sh
tectonic main.tex
python3 -I -B -W error -O verify.py
```

The finite test suites ([`verify_weyl.py`](verify_weyl.py) and [`verify_remainder.py`](verify_remainder.py)) run offline using the Python standard library only. To rebuild the Lean 4 development from `lean/`:

```sh
cd lean
lake --wfail build TwoTermWeylLawLean
lake env lean checks/final_r10/SpecAndAxiomAudit.lean
```

## Citation

Qian Peng and Peiwei Wu, *Quantitative Two-Term Weyl Laws on Smooth Bounded Euclidean Domains*, preprint, December 15, 2026 (expanded December 19, 2026), doi:10.5281/zenodo.25225134. See [CITATION.cff](CITATION.cff) for machine-readable metadata.
