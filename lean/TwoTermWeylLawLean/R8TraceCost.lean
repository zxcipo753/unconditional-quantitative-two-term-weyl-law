module
public import TwoTermWeylLawLean.Upgrade58.HeatGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm


theorem trace_cost {w x y C t Z : ℝ} (ht : 0 < t) (hc : 0 < C)
    (hw : 0 ≤ w) (hz : 0 ≤ Z)
    (h1 : y^2 ≤ Z) (h2 : x^2 ≤ 8*t^2 * Z) (h3 : w^2 ≤ C*x*y)
    {b : ℝ} (hb : 0 ≤ b) (h4 : Z ≤ w*b) :
    y^2 ≤ 3*C*t*b^2 := by
  have he : x*y ≤ 3*t*Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul h2 h1 (sq_nonneg _) (by positivity)).trans ?_
    linarith only [mul_nonneg (sq_nonneg t) (sq_nonneg Z)]
  have hh : w ≤ 3*C*t*b := by
    rcases hw.eq_or_lt with he' | he'
    · rw [← he']; positivity
    apply le_of_mul_le_mul_left _ he'
    linarith only [h3,mul_le_mul_of_nonneg_left he hc.le,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3*C*t by positivity)]
  exact h1.trans (h4.trans ((mul_le_mul_of_nonneg_right hh hb).trans_eq (by ring)))

end Weyl.Riesz
