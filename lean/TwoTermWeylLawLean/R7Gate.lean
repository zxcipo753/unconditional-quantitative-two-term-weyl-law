module
public import TwoTermWeylLawLean.R6Gate
public import TwoTermWeylLawLean.R7ChannelLimits
public import TwoTermWeylLawLean.R7CollarTests
public import TwoTermWeylLawLean.R7JetGate
public import TwoTermWeylLawLean.R7MeanPointwise
public import TwoTermWeylLawLean.R7FaceComparison
public import TwoTermWeylLawLean.R7ReflectedGrid
public import TwoTermWeylLawLean.R7Traction

@[expose] public section
noncomputable section
open Set

namespace Weyl
open Windows Packets

def SurfaceTests {d : ℕ} (Ω : Set (V d)) (δ : ℝ) :=
  CollarTests Ω δ ∧ FormMeans Ω ∧ HigherTail Ω ∧ ElasticComparison Ω ∧ SlipComparison Ω

theorem surface_iff_remaining {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {δ : ℝ} (hδ : 0 < δ) : SurfaceTests Ω δ ↔ Remaining Ω := by
  unfold SurfaceTests Remaining
  rw [collar_iff hΩ hδ]

/-- The collar can be chosen arbitrarily thin before the limits. The scalar
grid compares the two one-sided secants with a finite-time image. -/
theorem five_targets_iff_reflected {δ : ℝ} (hδ : 0 < δ) :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      ReflectedGrid ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧ SurfaceTests Ω δ := by
  rw [five_targets_iff_integrated,reflected_iff]
  exact and_congr_right fun _ => forall_congr' fun d => forall_congr' fun Ω =>
    forall_congr' fun hΩ => and_congr_right fun _ => (surface_iff_remaining hΩ hδ).symm

/-- Compression of all putative paths is a sufficient geometric hypothesis. -/
theorem five_targets_of_compression {δ : ℝ} (hδ : 0 < δ) (hg : ReflectedGrid)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → Jet.Infinite.compression d q) ∧ SurfaceTests Ω δ) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine ((five_targets_iff_reflected hδ).mpr ⟨hg,fun d Ω hΩ => ?_⟩).2
  obtain ⟨hj,hr⟩ := h d Ω hΩ
  exact ⟨fun q hq => Jet.Infinite.failure_of_compression hΩ.1 (by omega) (hj q hq),hr⟩

end Weyl
