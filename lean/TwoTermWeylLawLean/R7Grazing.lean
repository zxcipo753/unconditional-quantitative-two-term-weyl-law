module
public import TwoTermWeylLawLean.R7Face

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- Integrable radial majorant for the nearly tangent channels. -/
def rim (r : ℝ) := (Iio (1:ℝ)).indicator (fun y => (1-y)^(-(1/2:ℝ))) r

theorem rim_int (hd : 0 < d) : Integrable (fun x : V d => rim ‖x‖) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [integrable_fun_norm_addHaar volume (f:=rim),finrank_euclideanSpace_fin]
  let g := (Ioo (0:ℝ) 1).indicator (fun y => y^(-(1/2:ℝ)))
  have hi : Integrable g := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num))
  have hh := hi.comp_sub_left 1
  have hj : AEStronglyMeasurable (fun y : ℝ => y^(d-1)*rim y)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul (by fun_prop)
    exact Measurable.indicator (by fun_prop) measurableSet_Iio
  refine hh.integrableOn.mono' hj ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  by_cases hu : y < 1
  · have hs : 1-y ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    simp only [rim,g,indicator_of_mem hs,indicator_of_mem (show y ∈ Iio (1:ℝ) from hu)]
    rw [Real.norm_of_nonneg (by have ha := hs.1; positivity)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _)
      (pow_le_one₀ hy'.le hu.le)
  simp [rim,g,indicator,hu]

theorem rim_on {η : V d} (hη : η ∈ ball (0:V d) 1) :
    (height η)⁻¹ ≤ rim ‖η‖ := by
  rw [mem_ball,dist_zero_right] at hη
  rw [rim,indicator_of_mem (show ‖η‖ ∈ Iio (1:ℝ) from hη),
    Real.rpow_neg (by linarith),← Real.sqrt_eq_rpow]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt
    (by nlinarith [norm_nonneg η]))

end Weyl.HalfSpace
