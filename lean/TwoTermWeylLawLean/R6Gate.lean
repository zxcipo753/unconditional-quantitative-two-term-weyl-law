module
public import TwoTermWeylLawLean.R6Blocks
public import TwoTermWeylLawLean.R6JetGate
public import TwoTermWeylLawLean.R6Speeds

@[expose] public section
noncomputable section
open Set

namespace Weyl
open Windows Packets

/-- Only the signed cancellation at the boundary scale is required on
the observation grids. The total leakage has the unconditional bound
in Packets.grid. -/
theorem five_targets_iff_fourier :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      FourierGrid ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧ Remaining Ω := by
  rw [five_targets_iff_integrated,grid_iff]

/-- Sufficient differential obstruction. The hypotheses are separate
from the unconditional restrictions on an exact path in Path.rigid. -/
theorem five_targets_of_degeneracy (hg : FourierGrid)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → Jet.Infinite.degeneracy d q) ∧ Remaining Ω) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine (five_targets_iff_fourier.mpr ⟨hg,fun d Ω hΩ => ?_⟩).2
  obtain ⟨hj,hr⟩ := h d Ω hΩ
  exact ⟨fun q hq => Jet.Infinite.failure_of_degeneracy hΩ.1 (by omega) (hj q hq),hr⟩

end Weyl
