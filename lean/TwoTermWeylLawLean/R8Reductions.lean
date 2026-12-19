module
public import TwoTermWeylLawLean.R8HigherGap
public import TwoTermWeylLawLean.R8FormGap
public import TwoTermWeylLawLean.R8Channels
public import TwoTermWeylLawLean.R8SlipGap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B C : ℝ}

def Comparisons (Ω : Set (V d)) (R : Wall → ℝ → ℝ) (τ : ℝ) :=
  FormGaps Ω R ∧ (ClampGaps Ω R ∧ PlateGaps Ω τ) ∧ ElasticGaps Ω R ∧ SlipGaps Ω R

theorem comparisons_iff {R : Wall → ℝ → ℝ} (hΩ : Domain Ω) (hR : reference Ω R) (τ : ℝ) :
    Comparisons Ω R τ ↔
      FormMeans Ω ∧ HigherTail Ω ∧ ElasticComparison Ω ∧ SlipComparison Ω := by
  rw [Comparisons,forms_iff hΩ hR,higher_iff hΩ hR,elastic_iff hΩ hR,slip_iff hΩ hR]
  apply and_congr_right
  intro hf
  rw [elastic_comparison hΩ hf,slip_comparison hΩ hf]

def Tests (Ω : Set (V d)) (δ τ : ℝ) :=
  CollarTests Ω δ ∧ ∃ S : Wall → Spectrum d,
    (∀ w, BasisFor Ω (w.D Ω) 0 (S w)) ∧
    Comparisons Ω (fun w => count (S w).μ .closed 1) τ

theorem tests_iff (hΩ : Domain Ω) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    Tests Ω δ τ ↔ SurfaceTests Ω δ := by
  apply and_congr_right
  intro h
  have hm := (mixed_iff hΩ).mp ((integrated_tests hΩ).mp ((collar_iff hΩ hδ).mp h))
  have he := (local_iff_closed hΩ.2.2.1).mpr hm
  constructor
  · rintro ⟨S,hS,hh⟩
    exact (comparisons_iff hΩ (R:=fun w => count (S w).μ .closed 1)
      (fun w => (smooth_scalar_of_local he w (σ:=0) contDiff_const).2
        _ (hS w) .closed 1 le_rfl) τ).mp hh
  intro hh
  obtain ⟨S,hS,hR⟩ := scalar_reference hΩ ((integrated_tests hΩ).mp ((collar_iff hΩ hδ).mp h))
  exact ⟨S,hS,(comparisons_iff hΩ hR τ).mpr hh⟩
end Weyl.Phase
