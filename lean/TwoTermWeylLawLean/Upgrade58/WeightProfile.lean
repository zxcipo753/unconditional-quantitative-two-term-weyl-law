module
public import TwoTermWeylLawLean.Upgrade58.DistanceSmooth
public import TwoTermWeylLawLean.Upgrade58.LayerWeight
public import TwoTermWeylLawLean.Upgrade58.FieldCut
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


open Metric

theorem profile (hΩ : Domain Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∃ k : V d → ℝ, ContDiff ℝ ∞ k ∧
      (∀ x, 0 ≤ k x) ∧ (∀ y ∈ frontier Ω, 1 ≤ k y) ∧
      (∀ i x, |slope k i x| ≤ r*k x) ∧ (∫ x, k x^2 ∂dx Ω) ≤ A/r := by
  obtain ⟨A,hA,ha⟩ := layer_exp hΩ
  refine ⟨exp 4 * A,by positivity,fun r hr => ?_⟩
  obtain ⟨f,hf,he,hd⟩ := distance_smooth Ω (inv_pos.mpr hr)
  let g := fun x => 1 + (-r)*f x
  let k := fun x => exp (g x)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hf)
  have hk : ContDiff ℝ ∞ k := Real.contDiff_exp.comp hg
  have hl (x) : |r*f x - r*infDist x Ωᶜ| ≤ 1 := by
    rw [← mul_sub,abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (he x) hr.le).trans_eq (mul_inv_cancel₀ hr.ne')
  refine ⟨k,hk,fun x => (exp_pos _).le,?_,?_,?_⟩
  · intro y hy
    have hh := (abs_le.mp (hl y)).2
    rw [infDist_zero_of_mem (outside_frontier hΩ.2.2.1 hy)] at hh
    exact one_le_exp_iff.mpr (by unfold g; linarith)
  · intro i x
    have h := (((hf.differentiable (by simp) x).hasFDerivAt.const_mul (-r)).const_add 1).exp
    have hx : |fderiv ℝ f x (axis i)| ≤ 1 := by
      simpa [axis] using ((fderiv ℝ f x).le_opNorm (axis i)).trans
        (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    unfold slope k
    rw [show (fun x => exp (g x)) = (fun x => exp (1 + -r * f x)) from rfl,h.fderiv]
    change |exp (g x) * (-r * fderiv ℝ f x (axis i))| ≤ _
    rw [abs_mul,abs_of_pos (exp_pos _),abs_mul,abs_neg,abs_of_pos hr,mul_comm r (exp _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hx) (exp_pos _).le
  · have hi : Integrable (fun x => k x ^ 2) (dx Ω) :=
      (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
        (Complex.ofRealCLM.continuous.comp hk.continuous)).norm.integrable_sq.congr
        (Eventually.of_forall fun x => by simp [sq_abs])
    have hj : Integrable (fun x => exp (-r * sd Ω x)) (dx Ω) := by
      have := finite_dx hΩ.2.2.2.1
      refine (integrable_const (1:ℝ)).mono
        ((continuous_const.mul (Collar.sd_cont Ω)).rexp.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      rw [Real.norm_of_nonneg (exp_pos _).le,norm_one,exp_le_one_iff,sd_inside hx]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) infDist_nonneg
    refine (integral_mono_ae hi (hj.const_mul (exp 4)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      change exp (g x)^2 ≤ exp 4 * exp (-r * sd Ω x)
      rw [sq,← exp_add,← exp_add,exp_le_exp,sd_inside hx]
      unfold g
      linarith [(abs_le.mp (hl x)).1,mul_nonneg hr.le (infDist_nonneg (x := x) (s := Ωᶜ))]
    · rw [integral_const_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ha r hr) (exp_pos _).le

end Weyl.Upgrade58.NonlocalRobinTraceNorm

