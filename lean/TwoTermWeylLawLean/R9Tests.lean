module
public import TwoTermWeylLawLean.R9FormCopies
public import TwoTermWeylLawLean.R9PlateCopies

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal
namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B : ℝ} {R : Wall → ℝ → ℝ}

def Copies (Ω : Set (V d)) (R : Wall → ℝ → ℝ) (τ : ℝ) :=
  FormCopies Ω R ∧ HigherCopies Ω R τ ∧ ElasticCopies Ω R ∧ SlipCopies Ω R

theorem copies_iff (hΩ : Domain Ω) (hR : reference Ω R) (τ : ℝ) :
    Copies Ω R τ ↔ Comparisons Ω R τ := by
  rw [Copies,Comparisons,form_copies hΩ hR,forms_iff hΩ hR,
    higher_copies hΩ hR,higher_iff hΩ hR,elastic_copies hΩ hR,elastic_iff hΩ hR,
    slip_copies hΩ hR,slip_iff hΩ hR,elastic_means hΩ,slip_means hΩ,
    Systems.elastic_iff,Slip.stokes_iff_constant hΩ,Systems.slip_iff]

/-- All comparisons use one pair of scalar spectra, without a moving Abel phase. -/
def ScalarTests (Ω : Set (V d)) (δ τ : ℝ) :=
  CollarTests Ω δ ∧ ∃ S : Wall → Spectrum d,
    (∀ w, BasisFor Ω (w.D Ω) 0 (S w)) ∧
    Copies Ω (fun w => count (S w).μ .closed 1) τ

theorem scalar_tests (hΩ : Domain Ω) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    ScalarTests Ω δ τ ↔ Tests Ω δ τ := by
  apply and_congr_right
  intro h
  have hm := (mixed_iff hΩ).mp ((integrated_tests hΩ).mp ((collar_iff hΩ hδ).mp h))
  have he := (local_iff_closed hΩ.2.2.1).mpr hm
  refine exists_congr fun S => and_congr_right fun hS => copies_iff hΩ ?_ τ
  exact fun w => (smooth_scalar_of_local he w (σ:=0) contDiff_const).2
    _ (hS w) .closed 1 le_rfl

end Weyl.Phase
