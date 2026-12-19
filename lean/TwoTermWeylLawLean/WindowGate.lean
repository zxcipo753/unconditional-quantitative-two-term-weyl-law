module
public import TwoTermWeylLawLean.ObservationInterpolation
public import TwoTermWeylLawLean.WindowMixed
public import TwoTermWeylLawLean.WindowSystems
public import TwoTermWeylLawLean.JetFocusRank
public import TwoTermWeylLawLean.Upgrade58.WindowFreeGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl
open Windows Upgrade58.NonlocalRobinTraceNorm

theorem five_targets_iff_windows :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      MeshObservation ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧
        MixedTests Ω ∧ HigherMeans Ω ∧ FormMeans Ω ∧ ElasticMeans Ω ∧ SlipMeans Ω := by
  rw [five_targets_iff_normalized,mesh_iff]
  apply and_congr_right
  intro _
  refine forall_congr' fun d => forall_congr' fun Ω => forall_congr' fun hΩ => ?_
  rw [mixed_iff hΩ,higher_means hΩ,form_means hΩ,elastic_means hΩ,slip_means hΩ]

end Weyl
