module
public import TwoTermWeylLawLean.R7DefectMean
public import TwoTermWeylLawLean.R7OddBall
public import TwoTermWeylLawLean.R7RieszSymbol

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem odd_control (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (i : Fin d) :
    Controlled (fun c t ξ => slope i ξ * density h φ c t ξ) := by
  have hg : Moderate (fun _ => slope i) :=
    ⟨fun _ => slope_cont i,4*Real.pi,by positivity,fun _ ht ξ => slope_bound i ξ ht⟩
  have hz : Controlled (fun _ t ξ => slope i ξ * flat d (mass Ω φ) t ξ) := by
    refine ⟨0,le_rfl,fun _ t _ => ⟨(slope_int _ _ _).1,?_⟩⟩
    rw [(slope_int _ _ _).2,abs_zero,zero_mul]
  apply ((moderate_control hΩ h hp hs hg).add hz).congr
  intro c t ξ
  unfold defect
  ring

theorem pm_support (hs : tsupport φ ⊆ Ω) (hr : tsupport ψ ⊆ Ω) :
    tsupport (φ+ψ) ⊆ Ω ∧ tsupport (φ-ψ) ⊆ Ω :=
  ⟨(tsupport_binop_subset (· + ·) (zero_add (0:ℂ)) φ ψ).trans (union_subset hs hr),
   (tsupport_binop_subset (· - ·) (sub_zero (0:ℂ)) φ ψ).trans (union_subset hs hr)⟩

theorem derivative_control (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (i : Fin d) :
    Controlled (fun c t ξ => contrast h φ (second i φ) c t ξ +
      slope i ξ * contrast h φ (first i φ) c t ξ) := by
  have hx : tsupport (partialAt i φ) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
  have h₁ : tsupport (first i φ) ⊆ Ω := by
    apply (show tsupport (first i φ) ⊆ tsupport (partialAt i φ) from ?_).trans hx
    apply closure_mono
    intro x hn hz
    apply hn
    simp [first,hz]
  have h₂ : tsupport (second i φ) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ (axis i)).trans hx
  obtain ⟨ha,hb⟩ := pm_support hs h₁
  obtain ⟨hc,he⟩ := pm_support hs h₂
  have hu := (raw_control hΩ h (φ:=φ+second i φ) (hp.add (second_smooth hp i)) hc).sub
    (raw_control hΩ h (φ:=φ-second i φ) (hp.sub (second_smooth hp i)) he)
  have hv := (odd_control hΩ h (φ:=φ+first i φ) (hp.add (first_smooth hp i)) ha i).sub
    (odd_control hΩ h (φ:=φ-first i φ) (hp.sub (first_smooth hp i)) hb i)
  apply (hu.add hv).congr
  intro c t ξ
  rw [contrast,contrast,mul_sub]

theorem cancellation (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    Controlled (fun c t ξ => rieszDensity h φ c t ξ -
      (t^2-rho ξ^2) * flat d (mass Ω φ) t ξ) := by
  have hm := Controlled.sum (derivative_control hΩ h hp hs)
  apply ((hm.scale (1/4)).add (moderate_control hΩ h hp hs moderate_gap)).congr
  intro c t ξ
  rw [← riesz_identity hΩ h hp hs,defect]
  ring

end Weyl.Packets
