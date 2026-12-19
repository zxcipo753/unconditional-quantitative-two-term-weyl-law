module

public import TwoTermWeylLawLean.SpectralJump

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Ball

/-- The factor sinc supplies the removable value at the center. -/
def profile (k : ℕ) (r : ℝ) :=
  freq k / Real.sqrt (2 * Real.pi) * Real.sinc (freq k * r)

def wave (k : ℕ) : Func 3 := fun x => (profile k ‖x‖ : ℂ)

theorem freq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < freq k := by
  have : 0 < k := hk
  unfold freq
  positivity

theorem wave_zero (k : ℕ) : ‖wave k 0‖ ^ 2 = freq k ^ 2 / (2 * Real.pi) := by
  simp only [wave, profile, norm_zero, mul_zero, Real.sinc_zero, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]

theorem profile_ne {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    profile k r = Real.sin (freq k * r) / (Real.sqrt (2 * Real.pi) * r) := by
  have ht := freq_pos hk
  rw [profile, Real.sinc_of_ne_zero (by positivity)]
  field_simp

theorem wave_boundary {k : ℕ} (hk : 1 ≤ k) {y : V 3} (hy : y ∈ frontier U) :
    wave k y = 0 := by
  have he : ‖y‖ = 1 := by
    simpa [U,frontier_ball,mem_sphere] using hy
  rw [wave,he,profile_ne hk one_pos,mul_one,freq,Real.sin_nat_mul_pi,zero_div,
    Complex.ofReal_zero]

theorem sin_integral {k : ℕ} (hk : 1 ≤ k) :
    (∫ r in Ioo (0 : ℝ) 1, Real.sin (freq k * r) ^ 2) = 1 / 2 := by
  have ht := freq_pos hk
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun y => Real.sin y ^ 2) ht.ne',
    mul_zero, mul_one, integral_sin_sq, show Real.sin (freq k) = 0 from Real.sin_nat_mul_pi k]
  simp only [Real.sin_zero, zero_mul, sub_zero, zero_add, smul_eq_mul]
  field_simp

theorem radial_integral (f : ℝ → ℝ) :
    (∫ x, f ‖x‖ ∂dx U) = 4 * Real.pi * ∫ y in Ioo (0 : ℝ) 1, y ^ 2 * f y := by
  have hi : U.indicator (fun x => f ‖x‖) =
      fun x => (Iio (1 : ℝ)).indicator f ‖x‖ := by
    ext x
    simp [indicator,U,mem_ball]
  have hv : (volume : Measure (V 3)).real (ball 0 1) = Real.pi * 4 / 3 := by
    simp only [measureReal_def, V, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_one,one_pow,one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  unfold dx
  rw [← integral_indicator (show MeasurableSet U from measurableSet_ball), hi,
    integral_fun_norm_addHaar volume ((Iio (1 : ℝ)).indicator f), hv]
  have hd : Module.finrank ℝ (V 3) = 3 := by simp [V]
  simp only [hd, show 3 - 1 = 2 by decide, smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  have hi' : (fun y => y ^ 2 * (Iio (1 : ℝ)).indicator f y) =
      (Iio (1 : ℝ)).indicator (fun y => y ^ 2 * f y) := by
    ext y
    simp [indicator]
  rw [hi', setIntegral_indicator measurableSet_Iio, show Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 by rfl]
  ring

theorem wave_mass {k : ℕ} (hk : 1 ≤ k) : mass U (wave k) = 1 := by
  have hπ := Real.pi_pos
  unfold mass wave
  rw [radial_integral (fun r => ‖(profile k r : ℂ)‖ ^ 2)]
  have he : EqOn (fun r : ℝ => r ^ 2 * ‖(profile k r : ℂ)‖ ^ 2)
      (fun r => (1 / (2 * Real.pi)) * Real.sin (freq k * r) ^ 2) (Ioo 0 1) := by
    intro r hr
    have hp := hr.1
    dsimp
    rw [profile_ne hk hp,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul, sin_integral hk]
  field_simp
  norm_num

theorem center_of_radial (hs : ∃ S, BasisFor U (frontier U) 0 S)
    (hm : ∀ k : ℕ, 1 ≤ k → ∃ u, ScalarMode U (frontier U) 0 (freq k ^ 2) u ∧
      u.f = wave k) : CenterE := by
  apply center_of_modes hs
  intro k hk
  obtain ⟨u,hu,he⟩ := hm k hk
  exact ⟨u,hu, he.symm ▸ wave_mass hk, by rw [he,wave_zero]⟩

end Ball

end Weyl

