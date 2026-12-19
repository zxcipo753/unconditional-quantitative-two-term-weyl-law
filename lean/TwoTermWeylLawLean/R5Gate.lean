module
public import TwoTermWeylLawLean.WindowGate
public import TwoTermWeylLawLean.R5Shared
public import TwoTermWeylLawLean.R5Clamp
public import TwoTermWeylLawLean.R5PlateGrowth
public import TwoTermWeylLawLean.R5Incompressible
public import TwoTermWeylLawLean.R5Adaptive
public import TwoTermWeylLawLean.R5JetTest
public import TwoTermWeylLawLean.R5Lenses

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

def Remaining (Ω : Set (V d)) :=
  IntegratedTests Ω ∧ FormMeans Ω ∧ HigherTail Ω ∧ ElasticComparison Ω ∧ SlipComparison Ω

theorem remaining_iff (hΩ : Domain Ω) :
    Remaining Ω ↔ MixedTests Ω ∧ HigherMeans Ω ∧ FormMeans Ω ∧ ElasticMeans Ω ∧ SlipMeans Ω := by
  unfold Remaining
  rw [integrated_tests hΩ]
  apply and_congr_right
  intro hm
  constructor
  · rintro ⟨hf,ht,he,hs⟩
    exact ⟨(higher_tail hΩ hm hf).mp ht,hf,(elastic_comparison hΩ hf).mp he,
      (slip_comparison hΩ hf).mp hs⟩
  rintro ⟨ht,hf,he,hs⟩
  exact ⟨hf,(higher_tail hΩ hm hf).mpr ht,(elastic_comparison hΩ hf).mpr he,
    (slip_comparison hΩ hf).mpr hs⟩

end Weyl.Windows

namespace Weyl
open Windows

theorem five_targets_iff_integrated :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      Octaves ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧ Remaining Ω := by
  rw [five_targets_iff_windows,octaves_iff]
  exact and_congr_right fun _ => forall_congr' fun d => forall_congr' fun Ω =>
    forall_congr' fun hΩ => and_congr_right fun _ => (remaining_iff hΩ).symm

/-- The rise condition is used only in this sufficient direction. -/
theorem five_targets_of_rises (ho : Octaves)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧ RiseTests Ω ∧ FormMeans Ω ∧
        HigherTail Ω ∧ ElasticComparison Ω ∧ SlipComparison Ω) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine (five_targets_iff_integrated.mpr ⟨ho,fun d Ω hΩ => ?_⟩).2
  obtain ⟨hj,hr,hs⟩ := h d Ω hΩ
  exact ⟨hj,hr.integrated hΩ,hs⟩


end Weyl
