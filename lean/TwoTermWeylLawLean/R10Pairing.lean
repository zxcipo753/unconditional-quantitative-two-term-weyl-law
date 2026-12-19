module
public import TwoTermWeylLawLean.R10NearCross
public import TwoTermWeylLawLean.R7SharpInterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz Windows
variable {w : V d → ℝ}

def testError (Ω : Set (V d)) (S : Spectrum d) (w : V d → ℝ) (t : ℝ) :=
  bulkTest Ω S w t - a d * (∫ x, w x ∂dx Ω) * t^d

theorem residual_error (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hw : Continuous w) (t : ℝ) :
    Integrable (fun x => w x * residual S .closed t x) (dx Ω) ∧
    (∫ x, w x * residual S .closed t x ∂dx Ω) = testError Ω S w t := by
  have hi : Integrable w (dx Ω) := (hw.continuousOn.integrableOn_compact
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hj := real_int hΩ h hw t
  simp only [Packets.residual,mul_sub]
  refine ⟨hj.sub (hi.mul_const _),?_⟩
  rw [integral_sub hj (hi.mul_const _),integral_mul_const,testError,bulkTest]
  ring

theorem polar_trace (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hw : ContDiff ℝ ∞ w) {t : ℝ} (ht : 1 ≤ t) :
    (∫ ξ, polarized h (realCut w) t ξ) = 4 * testError Ω S w t := by
  have hp : ContDiff ℝ ∞ (realCut w) := Complex.ofRealCLM.contDiff.comp hw
  obtain ⟨ha,hb,he⟩ := defect_energy hΩ h (φ:=realCut w+1) (hp.add contDiff_const) .closed ht
  obtain ⟨hc,hd,hf⟩ := defect_energy hΩ h (φ:=realCut w-1) (hp.sub contDiff_const) .closed ht
  unfold polarized
  rw [integral_sub ha hc,he,hf,← integral_sub hb hd,← (residual_error hΩ h hw.continuous t).2,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change ‖(w x:ℂ)+1‖^2*_ - ‖(w x:ℂ)-1‖^2*_ = 4*(w x*_)
  rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem error_small (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : V d → ℝ, ContDiff ℝ ∞ v →
      (∀ y ∈ frontier Ω, v y = 0) → mass Ω (realCut v) ≤ η →
      (∑ i, mass Ω (partialAt i (realCut v))) ≤ B →
      ∀ᶠ t : ℝ in atTop, |testError Ω S v t| ≤ δ/2*t^(d-1) := by
  obtain ⟨η,hη,ha⟩ := near_small hΩ hB hδ
  refine ⟨η,hη,fun v hv hz hm hc => ?_⟩
  have hp : ContDiff ℝ ∞ (realCut v) := Complex.ofRealCLM.contDiff.comp hv
  filter_upwards [far_small hΩ hD h hv hz hδ,eventually_ge_atTop 1] with t hf ht
  have hu := ha h hp (fun y hy => by simp [realCut,hz y hy]) hm hc t ht
  have he := abs_integral_le_integral_abs (μ:=volume) (f:=polarized h (realCut v) t)
  rw [polar_trace hΩ h hv ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    ← integral_add_compl (measurableSet_ball (x:=(0:V d)) (ε:=2*radius t))
      (polar_int hΩ h hp ht).abs] at he
  unfold outside at hf
  linarith only [he,hu,hf]


end Weyl.Fringe
