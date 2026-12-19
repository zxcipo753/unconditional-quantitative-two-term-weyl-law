module
public import TwoTermWeylLawLean.Upgrade58.DiagonalMass
public import TwoTermWeylLawLean.UniformTube
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Metric

open scoped Convolution
open ContinuousLinearMap

theorem distance_smooth (Ω : Set (V d)) {ε : ℝ} (he : 0 < ε) :
    ∃ f : V d → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, |f x - infDist x Ωᶜ| ≤ ε) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ 1 := by
  let g := fun x => infDist x Ωᶜ
  have hg : LipschitzWith 1 g := lipschitz_infDist_pt _
  let b : ContDiffBump (0 : V d) := ⟨ε/2,ε,by positivity,by linarith⟩
  let f := b.normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hf : ContDiff ℝ ∞ f := b.hasCompactSupport_normed.contDiff_convolution_left
    _ b.contDiff_normed hg.continuous.locallyIntegrable
  have hl (x y) : dist (g x) (g y) ≤ dist x y := by simpa using hg.dist_le_mul x y
  refine ⟨f,hf,fun x => ?_,?_⟩
  · rw [← Real.dist_eq]
    exact b.dist_normed_convolution_le (μ := volume) hg.continuous.aestronglyMeasurable
      (fun y hy => (hl y x).trans (mem_ball.mp hy).le)
  have hi (x : V d) : Integrable (fun z => b.normed volume z * g (x-z)) :=
    ((b.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) b.integrable_normed.locallyIntegrable hg.continuous) x).integrable
  have h : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm]
    change ‖(∫ z, b.normed volume z * g (x-z)) - ∫ z, b.normed volume z * g (y-z)‖ ≤ _
    rw [← integral_sub (hi x) (hi y)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono ((hi x).sub (hi y)).norm
      (b.integrable_normed.mul_const (dist x y)) ?_).trans_eq ?_)
    · intro z
      change ‖b.normed volume z * g (x-z) - b.normed volume z * g (y-z)‖ ≤ _
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (b.nonneg_normed _),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left ((hl _ _).trans_eq (dist_sub_right _ _ _)) (b.nonneg_normed _)
    · rw [integral_mul_const,b.integral_normed,one_mul]
  intro x
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h

end Weyl.Upgrade58.NonlocalRobinTraceNorm

