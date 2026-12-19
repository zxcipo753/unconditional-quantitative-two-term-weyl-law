module
public import TwoTermWeylLawLean.R7ReflectedWave

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

def height (η : V d) := Real.sqrt (1-‖η‖^2)

theorem height_pos {η : V d} (hη : η ∈ ball (0:V d) 1) : 0 < height η := by
  rw [mem_ball,dist_zero_right] at hη
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg η])

def face (d : ℕ) (N : ℝ) :=
  (∫ η in ball (0 : V (d-1)) 1, normalMass N (height η)) / (2*Real.pi)^(d-1)

theorem face_limit (hd : 2 ≤ d) : Tendsto (face d) atTop (𝓝 (b d)) := by
  let B := ball (0 : V (d-1)) 1
  have hb : MeasurableSet B := measurableSet_ball
  have hh : Tendsto (fun N => ∫ η in B, normalMass N (height η)) atTop
      (𝓝 (∫ _η in B, (1/4:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1/4) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
      apply Continuous.aestronglyMeasurable
      simp_rw [mass_eq hN]
      unfold height
      fun_prop
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
      filter_upwards [ae_restrict_mem hb] with η hη
      rw [mass_eq hN,Real.norm_of_nonneg
        (div_nonneg (Real.arctan_nonneg.mpr (mul_nonneg (by positivity) (height_pos hη).le))
          (by positivity)),div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.arctan_lt_pi_div_two (2*N*height η)]
    filter_upwards [ae_restrict_mem hb] with η hη
    exact quarter (height_pos hη)
  have hx := hh.div_const ((2*Real.pi)^(d-1))
  unfold B at hx
  rw [setIntegral_const,smul_eq_mul,Windows.ball_unit (show 0 < d-1 by omega)] at hx
  unfold face b a
  convert hx using 2
  ring

def scalar (w : Wall) (d : ℕ) (N : ℝ) := w.sign * face d N

theorem scalar_limit (hd : 2 ≤ d) (w : Wall) :
    Tendsto (scalar w d) atTop (𝓝 (w.sign * b d)) :=
  (face_limit hd).const_mul _

end Weyl.HalfSpace
