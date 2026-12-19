module
public import TwoTermWeylLawLean.R7Polarization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem slope_cont (i : Fin d) : Continuous (slope i) := by unfold slope; fun_prop

theorem slope_int (i : Fin d) (t m : ℝ) :
    Integrable (fun ξ => slope i ξ * flat d m t ξ) ∧
    (∫ ξ, slope i ξ * flat d m t ξ) = 0 := by
  constructor
  · have he : (fun ξ => slope i ξ * flat d m t ξ) =
        (ball (0 : V d) (radius t)).indicator (fun ξ => slope i ξ * m) := by
      funext ξ
      simp [flat,indicator,mul_ite]
    rw [he,integrable_indicator_iff measurableSet_ball]
    exact (((slope_cont i).mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have he (ξ : V d) : slope i (-ξ) * flat d m t (-ξ) = -(slope i ξ * flat d m t ξ) := by
    simp [flat,slope,indicator,mem_ball]
    split <;> simp
  have h := integral_neg_eq_self (f:=fun ξ => slope i ξ * flat d m t ξ) (μ:=volume)
  simp_rw [he] at h
  rw [integral_neg] at h
  linarith

theorem slope_bound (i : Fin d) (ξ : V d) {t : ℝ} (ht : 1 ≤ t) :
    |slope i ξ| ≤ (4*Real.pi) * t * (1+|‖ξ‖-radius t|)^2 := by
  have hh : ‖ξ‖ ≤ t * (1+|‖ξ‖-radius t|) := by
    nlinarith [le_abs_self (‖ξ‖-radius t),abs_nonneg (‖ξ‖-radius t),radius_le ht]
  have ht' := zero_lt_one.trans_le ht
  unfold slope
  rw [abs_mul,neg_mul,abs_neg,abs_of_pos (by positivity : 0 < 4*Real.pi),mul_assoc (4*Real.pi) t]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  refine ((PiLp.norm_apply_le ξ i).trans hh).trans (mul_le_mul_of_nonneg_left ?_ ht'.le)
  exact le_self_pow₀ (by simp) (by norm_num)

end Weyl.Packets
