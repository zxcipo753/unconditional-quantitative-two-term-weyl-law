module
public import TwoTermWeylLawLean.R7Grazing
public import TwoTermWeylLawLean.R7AbelRate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

def rimConstant (d : ℕ) :=
  |∫ η in ball (0 : V (d-1)) 1, rim ‖η‖| / (2*Real.pi)^(d-1)

theorem rimConstant_nonneg (d : ℕ) : 0 ≤ rimConstant d := by
  unfold rimConstant
  positivity

theorem face_rate (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) :
    |face d N - b d| ≤ rimConstant d * (1/N) := by
  let B := ball (0 : V (d-1)) 1
  have hi : IntegrableOn (fun η => normalMass N (height η)) B := by
    refine (Continuous.continuousOn (s:=closedBall (0 : V (d-1)) 1) ?_ |>.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    simp_rw [mass_eq hN]
    unfold height
    fun_prop
  have hj : IntegrableOn (fun _ : V (d-1) => (1/4:ℝ)) B :=
    integrableOn_const measure_ball_lt_top.ne
  have he : b d = (∫ _η in B, (1/4:ℝ))/(2*Real.pi)^(d-1) := by
    unfold B
    rw [setIntegral_const,smul_eq_mul,Windows.ball_unit (show 0 < d-1 by omega),b,a]
    ring
  rw [he,face,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2*Real.pi)^(d-1)),
    ← integral_sub hi hj]
  have hh := ((rim_int (show 0 < d-1 by omega)).integrableOn (s:=B)).const_mul (1/N)
  have ha : |∫ η in B, normalMass N (height η) - 1/4| ≤
      ∫ η in B, 1/N * rim ‖η‖ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hi.sub hj).abs hh ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_ball)] with η hη
    exact (mass_rate hN (height_pos hη)).trans
      (mul_le_mul_of_nonneg_left (rim_on hη) (by positivity))
  rw [integral_const_mul] at ha
  unfold rimConstant
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (ha.trans (by rw [mul_comm]; gcongr; exact le_abs_self _))
    (by positivity)

theorem scalar_rate (hd : 2 ≤ d) (w : Wall) {N : ℝ} (hN : 0 < N) :
    |scalar w d N - w.sign*b d| ≤ rimConstant d * (1/N) := by
  rw [scalar,← mul_sub,abs_mul,show |w.sign| = 1 by cases w <;> simp [Wall.sign],one_mul]
  exact face_rate hd hN

end Weyl.HalfSpace
