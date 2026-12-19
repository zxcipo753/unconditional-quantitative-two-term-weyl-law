module
public import TwoTermWeylLawLean.GateReduction
public import TwoTermWeylLawLean.HigherLaws
public import TwoTermWeylLawLean.JetOrientation
public import TwoTermWeylLawLean.SparseObservation
public import TwoTermWeylLawLean.Upgrade58.NaturalWeighted
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

open Upgrade58.NonlocalRobinTraceNorm

/-- Exact residual statement. No additional hypothesis on boundary
restriction is used in this equivalence. -/
theorem five_targets_iff_normalized :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      SparseObservation ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧
        ClosedLocal Ω ∧ Systems.HigherLaws Ω ∧ InteriorForms Ω ∧
          Systems.UnitElastic Ω ∧ Systems.UnitSlip Ω := by
  rw [five_targets_iff_closed,sparse_iff_closed]
  apply and_congr_right
  intro _
  refine forall_congr' fun d => forall_congr' fun Ω => forall_congr' fun hΩ => ?_
  rw [Systems.higher_iff hΩ,Systems.elastic_iff,Systems.slip_iff]

/-- Sufficient inputs using the unperturbed mixed weighted law, a single
boundary window, and exclusion of exact differential polygons. -/
theorem five_targets_of_natural (ho : SparseObservation)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → Jet.Infinite.obstructed d q) ∧
      (∀ D, Partition Ω D → NaturalData Ω D) ∧ InteriorLocal Ω ∧
      Systems.HigherLaws Ω ∧ InteriorForms Ω ∧ Systems.UnitElastic Ω ∧ Systems.UnitSlip Ω) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine (five_targets_iff_normalized.mpr ⟨ho,fun d Ω hΩ => ?_⟩).2
  obtain ⟨hj,hn,hi,hr⟩ := h d Ω hΩ
  exact ⟨fun q hq => Jet.Infinite.failure_of_obstructed (by omega) (hj q hq),
    closedLocal_of_natural hΩ hn hi,hr⟩

end Weyl
