module

public import TwoTermWeylLawLean.AuxBridge.BoundaryFormStability
public import TwoTermWeylLawLean.AuxBridge.TauberianStep
public import TwoTermWeylLawLean.AuxBridge.HigherOrderAndHodge

@[expose] public section

/-!
# Unified Export: Spectral, Tauberian & Systems Auxiliary Bridge (`AuxBridge`)

Public entry point re-exporting the three self-contained spectral/Tauberian/systems modules
covering Sections 5–9, 13, and 17 of the two-term Weyl law proof (strictly disjoint from root
`TwoTermWeylLawLean/*.lean`):

1. `TwoTermWeylLawLean.AuxBridge.BoundaryFormStability` (§§7–8):
   frequency-sandwich two-term Weyl law transfer (`law_of_frequency_sandwich`), variational
   `Weyl.dimensions` monotonicity & finite-codimension bounds, trace-window resolvent decay
   (`trace_window_lower_littleO`, `trace_window_upper_littleO`) + subcollection/speed-rescaling
   closure, finite-dimensional spectral Markov inequality, spectral Jensen heat-trace sandwich
   (Eq. 7.3), exact pointwise elasticity bulk energy identity, and exact Hodge-to-Elasticity /
   Hodge-to-Stokes Weyl law combinations matching `SpecGate.Weyl.ElasticB` and `SpecGate.Weyl.StokesB`.

2. `TwoTermWeylLawLean.AuxBridge.TauberianStep` (§13 & §17):
   positive measure resolution subtraction (Eq. 13.1), uniform kernel-to-interval mass bound,
   uniform sharp step-error Tauberian bound (`tauberian_step_error_bound`, Eq. 13.3 & Eq. 17.4),
   direct `Weyl.Budget.PacketEstimate` assembly for Theorem C, and §17.3–17.4 local spectral
   function Cauchy–Schwarz cutoff split & collar-weight upgrade.

3. `TwoTermWeylLawLean.AuxBridge.HigherOrderAndHodge` (§§5, 6, 9):
   `volume_unit_ball_eq_omega`, `clampCoeff_one_eq_neg_b`, half-line clamped Lagrange weight
   vanishing & scattering unitarity, free plate `f(α)` positivity on `(-3, 1)`, exact heat-to-Weyl
   Gamma identities for `Weyl.a` and `Weyl.b`, Hodge star coefficient duality, abstract
   positive-mode Hodge exact/coexact orthogonal splitting & `s^(-1/2) d` isometry, and the §9
   round hemisphere counterexample (`hemisphere_jump_tendsto`, `hemisphere_littleO_failure`).
-/
