module
public import TwoTermWeylLawLean.R9Charge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

def realCut (w : V d → ℝ) : Func d := Complex.ofRealCLM ∘ w

def dirCost (Ω : Set (V d)) (w : V d → ℝ) :=
  ∑ i, ∫ x, (Upgrade58.NonlocalRobinTraceNorm.slope w i x)^2 ∂dx Ω

theorem phase_mass (Ω : Set (V d)) (w : V d → ℝ) (ξ : V d) :
    mass Ω (realCut w * phase ξ) = ∫ x, w x^2 ∂dx Ω := by
  simp [mass,realCut,phase,sq_abs]

theorem phase_energy (hΩ : Domain Ω) (hw : ContDiff ℝ ∞ w) (ξ : V d) :
    (∑ i, mass Ω (partialAt i (realCut w * phase ξ))) =
      dirCost Ω w + rho ξ^2 * (∫ x, w x^2 ∂dx Ω) := by
  have hd {f : V d → ℝ} (hf : Continuous f) : Integrable (fun x => f x^2) (dx Ω) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (Complex.ofRealCLM.continuous.comp hf)).norm.integrable_sq.congr
        (Eventually.of_forall fun x => by simp [sq_abs])
  rw [dirCost,← frequency_eq,Clamped.frequency,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass,← integral_const_mul,← integral_add (hd (slope_cont hw i))
    ((hd hw.continuous).const_mul _),partial_phase (φ:=realCut w) ξ i (Complex.ofRealCLM.contDiff.comp hw)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  let u := Upgrade58.NonlocalRobinTraceNorm.slope w i x
  have he : partialAt i (realCut w) x = (u:ℂ) := by
    unfold partialAt realCut
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hw.differentiable (by simp) _),
      Complex.ofRealCLM.fderiv]
    rfl
  change ‖partialAt i (realCut w) x * phase ξ x +
    symbol ξ i * ((w x:ℂ)*phase ξ x)‖^2 = u^2 + ‖symbol ξ i‖^2 * w x^2
  rw [he,← mul_assoc,← add_mul,norm_mul,show ‖phase ξ x‖ = 1 from Circle.norm_coe _,mul_one]
  have hs : (symbol ξ i).re = 0 := by simp [symbol]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hs]
  ring

end Weyl.Riesz
