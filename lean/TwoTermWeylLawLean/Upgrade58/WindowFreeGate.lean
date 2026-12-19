module
public import TwoTermWeylLawLean.SpatialGate
public import TwoTermWeylLawLean.Upgrade58.WindowFree

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl
open Upgrade58 Upgrade58.NonlocalRobinTraceNorm

theorem five_targets_iff_natural_weighted :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      SparseObservation ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧
        (∀ D, Partition Ω D → NaturalWeighted Ω D) ∧ InteriorLocal Ω ∧
        Systems.HigherLaws Ω ∧ InteriorForms Ω ∧ Systems.UnitElastic Ω ∧ Systems.UnitSlip Ω := by
  rw [five_targets_iff_normalized]
  apply and_congr_right
  intro _
  refine forall_congr' fun d => forall_congr' fun Ω => forall_congr' fun hΩ => ?_
  rw [closedLocal_iff_natural hΩ,and_assoc]

theorem five_targets_of_weighted_spatial (ho : SparseObservation)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → Jet.Infinite.obstructed d q) ∧
      (∀ D, Partition Ω D → NaturalWeighted Ω D) ∧ SpatialTests Ω ∧
      Systems.HigherLaws Ω ∧ InteriorForms Ω ∧ Systems.UnitElastic Ω ∧ Systems.UnitSlip Ω) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine (five_targets_iff_natural_weighted.mpr ⟨ho,fun d Ω hΩ => ?_⟩).2
  obtain ⟨hj,hn,hs,hr⟩ := h d Ω hΩ
  exact ⟨fun q hq => Jet.Infinite.failure_of_obstructed (by omega) (hj q hq),
    hn,hs.interior hΩ,hr⟩

end Weyl
