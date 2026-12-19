module
public import TwoTermWeylLawLean.R8RigidPath
public import TwoTermWeylLawLean.R8Reductions
public import TwoTermWeylLawLean.R8TestTransfer
public import TwoTermWeylLawLean.R8IntegerTrace

@[expose] public section
noncomputable section
open Set

namespace Weyl
open Packets

/-- A single pair of sharp scalar spectra calibrates the remaining
system counts. The free-plate excess allows arbitrary fixed Abel time. -/
theorem five_targets_iff_phase {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      ReflectedGrid ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧ Phase.Tests Ω δ τ := by
  rw [five_targets_iff_reflected hδ]
  exact and_congr_right fun _ => forall_congr' fun d => forall_congr' fun Ω =>
    forall_congr' fun hΩ => and_congr_right fun _ => (Phase.tests_iff hΩ hδ τ).symm

theorem five_targets_of_exclusion {δ τ : ℝ} (hδ : 0 < δ) (hg : ReflectedGrid)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → Jet.Infinite.exclusion d q) ∧ Phase.Tests Ω δ τ) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine ((five_targets_iff_phase hδ τ).mpr ⟨hg,fun d Ω hΩ => ?_⟩).2
  obtain ⟨hj,hr⟩ := h d Ω hΩ
  exact ⟨fun q hq => Jet.Infinite.failure_of_exclusion hΩ.1 hq (hj q hq),hr⟩

end Weyl
