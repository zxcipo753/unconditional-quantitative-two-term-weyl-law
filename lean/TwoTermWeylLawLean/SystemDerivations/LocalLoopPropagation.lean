module

public import TwoTermWeylLawLean.ShortTimeWiring.RobinAndSystemsC
public import TwoTermWeylLawLean.SystemDerivations.PointWindows

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate Classical Pointwise

namespace Weyl.SystemDerivations
open Weyl.ShortTime Weyl.Dyn Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)}

theorem ae_localLaw_of_A (hA : TheoremA) (hΩ : Domain Ω) (hD : Partition Ω D)
    {σ : V d → ℝ} (hσ : ContDiff ℝ ∞ σ) {S : Spectrum d} (hS : BasisFor Ω D σ S)
    (hloc : LocalWaveParametrix) (c : Cut) :
    ∀ᵐ x ∂dx Ω, LocalLaw S c x :=
  (ae_qualifyingPoint_of_A hA hΩ).mono fun _ hx =>
    localLaw_of_jointLocalLimit (jointLocalLimit_of_qualifying hΩ hD hσ hS hloc c hx)

theorem localE_of_A_and_local_inputs
    (hA : TheoremA) (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : AllWeightedPacketComparison) (hbnd : AllBoundaryShortTimeDensityBound)
    (hloc : LocalWaveParametrix)
    {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    LocalE Ω := by
  intro D hD σ hσ
  have hD_meas : MeasurableSet D := hD.2.1.measurableSet
  have hσ_lp : MemLp σ ⊤ (area Ω) := by
    have : IsFiniteMeasure (area Ω) := area_finite hΩ
    obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hσ.continuous.continuousOn
    refine memLp_top_of_bound hσ.continuous.aestronglyMeasurable (max M 0) ?_
    filter_upwards [Boundary.wall_ae Ω] with y hy
    exact (hM y (frontier_subset_closure hy)).trans (le_max_left M 0)
  obtain ⟨U, htU, _, hmU⟩ := multiplier hσ_lp
  refine ⟨Boundary.robin_basis hΩ hD_meas hσ_lp, fun S hS c => ⟨ae_localLaw_of_A hA hΩ hD hσ hS hloc c, ?_⟩⟩
  intro ψ hψ
  have hR : Realization Ω D U S := (multiplier_iff hD_meas hmU).mpr hS
  exact weightedLaw_of_A_and_short_packets hA hpunc hpack hbnd hΩ hD htU hR c hψ

end Weyl.SystemDerivations
