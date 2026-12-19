module

public import TwoTermWeylLawLean.Radial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal NNReal ComplexConjugate

namespace Weyl
namespace Ball

/-- Write sinc as an entire function of the squared radius. Taking
derivatives of the norm at zero is thereby avoided. -/
def evenSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => (-1 : ℝ)^n / (2*n+1).factorial)

theorem infinite_radius : evenSeries.radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  apply FormalMultilinearSeries.le_radius_of_summable
  apply Summable.of_nonneg_of_le _ _ (Real.summable_pow_div_factorial r)
  · intro n
    positivity
  · intro n
    simp only [evenSeries,FormalMultilinearSeries.ofScalars_norm,norm_div,norm_pow,
      norm_neg,norm_one,one_pow,Real.norm_natCast,one_div,inv_mul_eq_div]
    have he : n.factorial ≤ (2*n+1).factorial := Nat.factorial_le (by omega)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast he)

theorem even_sum (t : ℝ) : evenSeries.sum (t^2) = Real.sinc t := by
  by_cases ht : t = 0
  · subst t
    simp [evenSeries,FormalMultilinearSeries.sum,
      zero_pow_eq]
  rw [Real.sinc_of_ne_zero ht]
  unfold FormalMultilinearSeries.sum
  refine HasSum.tsum_eq ?_
  have he := (Real.hasSum_sin t).div_const t
  refine he.congr_fun ?_
  intro n
  simp only [evenSeries,FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    pow_succ t]
  field_simp
  exact (pow_mul t 2 n).symm

theorem even_smooth : ContDiff ℝ ∞ evenSeries.sum := by
  have he := (evenSeries.hasFPowerSeriesOnBall (by rw [infinite_radius]; simp)).analyticOnNhd
  rw [infinite_radius, eball_top_eq_univ] at he
  exact he.contDiff

theorem wave_smooth (k : ℕ) : ContDiff ℝ ∞ (wave k) := by
  have hf : ContDiff ℝ ∞ (fun x : V 3 => (freq k * ‖x‖)^2) := by
    simp only [mul_pow]
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  have hs : ContDiff ℝ ∞ (fun x : V 3 => Real.sinc (freq k * ‖x‖)) := by
    simp_rw [← even_sum]
    exact even_smooth.comp hf
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hs)

end Ball

end Weyl

