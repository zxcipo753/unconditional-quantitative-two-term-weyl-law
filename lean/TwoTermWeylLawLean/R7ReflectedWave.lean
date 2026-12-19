module
public import TwoTermWeylLawLean.R5ClampCoeff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- Real part of the Abel-damped image wave in the positive normal
direction. The round trip doubles the normal frequency. -/
def image (N u : ℝ) :=
  (∫ x : ℝ in Ioi 0, Complex.exp ((-(N:ℂ)⁻¹ + 2 * u * Complex.I) * x)).re

theorem image_eq {N : ℝ} (hN : 0 < N) (u : ℝ) :
    image N u = N * (1 / (1+(2*N*u)^2)) := by
  have ha : (-(N:ℂ)⁻¹ + 2 * u * Complex.I).re < 0 := by
    rw [← Complex.ofReal_inv]
    simp [hN]
  rw [image,integral_exp_mul_complex_Ioi ha,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,← Complex.ofReal_inv,Complex.div_re,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  simp only [mul_zero,zero_mul,mul_one,neg_zero,sub_zero,add_zero,zero_add,neg_neg,
    zero_div,neg_mul,mul_neg]
  have hn : 0 < N⁻¹ * N⁻¹ + 2*u*(2*u) :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_self_nonneg _)
  field_simp

def normalMass (N r : ℝ) := (∫ u in (0:ℝ)..r, image N u) / Real.pi

theorem mass_eq {N : ℝ} (hN : 0 < N) (r : ℝ) :
    normalMass N r = Real.arctan (2*N*r) / (2*Real.pi) := by
  unfold normalMass
  simp_rw [image_eq hN]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => 1 / (1+y^2)) (by positivity : 2*N ≠ 0),
    mul_zero,integral_one_div_one_add_sq,Real.arctan_zero,sub_zero,smul_eq_mul]
  field_simp

theorem quarter {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => normalMass N r) atTop (𝓝 (1/4)) := by
  have ht : Tendsto (fun N : ℝ => 2*N*r) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_mul_const hr
  have hu := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ht).div_const
    (2 * Real.pi)
  rw [show Real.pi / 2 / (2 * Real.pi) = 1/4 by field_simp; norm_num] at hu
  exact hu.congr' ((eventually_gt_atTop 0).mono fun _ h => (mass_eq h r).symm)

end Weyl.HalfSpace
