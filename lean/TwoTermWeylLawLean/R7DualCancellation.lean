module
public import TwoTermWeylLawLean.R7DualMultiplier
public import TwoTermWeylLawLean.R7CrossReference
public import TwoTermWeylLawLean.R7CrossIdentity

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem dual_raw (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    DualBound Ω (fun ψ => contrast h ψ φ) := by
  have hm : Moderate (d:=d) (fun _ _ => 1) := by
    refine ⟨fun _ => continuous_const,1,zero_le_one,fun t ht ξ => ?_⟩
    simp only [abs_one,one_mul]
    exact one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (by simp))
  apply ((dual_multiplier hΩ h hp hs hm).add (reference_bound hΩ h hp)).congr
  intro ψ _ c t ξ
  unfold defect contrast reference
  ring

theorem dual_slope (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (i : Fin d) :
    DualBound Ω (fun ψ c t ξ => slope i ξ * contrast h ψ φ c t ξ) := by
  have hg : Moderate (fun _ => slope i) :=
    ⟨fun _ => slope_cont i,4*Real.pi,by positivity,fun _ ht ξ => slope_bound i ξ ht⟩
  apply ((dual_multiplier hΩ h hp hs hg).add (odd_reference Ω φ i)).congr
  intro ψ _ c t ξ
  unfold defect contrast reference
  ring

theorem dual_derivative (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (i : Fin d) :
    DualBound Ω (fun ψ c t ξ => contrast h ψ (second i φ) c t ξ +
      slope i ξ * contrast h ψ (first i φ) c t ξ) := by
  have hx : tsupport (partialAt i φ) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
  have h₁ : tsupport (first i φ) ⊆ Ω := by
    apply (show tsupport (first i φ) ⊆ tsupport (partialAt i φ) from ?_).trans hx
    apply closure_mono
    intro x hn hz
    apply hn
    simp [first,hz]
  have h₂ : tsupport (second i φ) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ (axis i)).trans hx
  exact (dual_raw hΩ h (second_smooth hp i) h₂).add (dual_slope hΩ h (first_smooth hp i) h₁ i)

def meanDefect (h : BasisFor Ω D σ S) (φ : Func d) (c : Cut) (t : ℝ) (ξ : V d) :=
  rieszDensity h φ c t ξ - (t^2-rho ξ^2)*flat d (mass Ω φ) t ξ

theorem dual_cancellation (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    DualBound Ω (fun ψ c t ξ => meanDefect h (ψ+φ) c t ξ - meanDefect h (ψ-φ) c t ξ) := by
  have hm := DualBound.sum (dual_derivative hΩ h hp hs)
  apply (hm.add (dual_multiplier hΩ h hp hs moderate_gap)).congr
  intro ψ hq c t ξ
  rw [← packet_cross_identity hΩ h hp hs hq]
  unfold contrast meanDefect defect
  ring

end Weyl.Packets
