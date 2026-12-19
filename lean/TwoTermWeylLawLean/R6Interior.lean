module
public import TwoTermWeylLawLean.R6Plancherel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

theorem flat_integral (hd : 0 < d) (m : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (flat d m t) ∧ (∫ ξ, flat d m t ξ) = a d * m * t^d := by
  have h : 0 < radius t := div_pos (by linarith) (by positivity)
  unfold flat
  constructor
  · rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,measureReal_def,
    Measure.addHaar_ball_of_pos volume _ h,ENNReal.toReal_mul,finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity),← measureReal_def,Windows.ball_unit hd]
  unfold a radius
  rw [div_pow]
  ring

/-- Sharp order of the remainder for fixed smooth interior weights,
including arbitrary real boundary coefficients and either endpoint. -/
theorem interior_remainder (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : Cut) (t : ℝ), 1 ≤ t →
      |(∫ x, ‖φ x‖^2 * diagonal S c t x ∂dx Ω) - a d * mass Ω φ * t^d| ≤ B*t^(d-1) := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  obtain ⟨C,hC,hc⟩ := symbol_bound hΩ h hp hs
  refine ⟨|C * shellConstant d|,abs_nonneg _,fun c t ht => ?_⟩
  obtain ⟨hi,he⟩ := density_energy hΩ h hp c t
  obtain ⟨hj,hf⟩ := flat_integral hd (mass Ω φ) ht
  obtain ⟨hk,ha⟩ := radial hd (radius_le ht) ht
  rw [← he,← hf,← integral_sub hi hj]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hi.sub hj).abs
    (hk.const_mul C) (hc c t ht)).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left ha hC).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end Weyl.Packets
