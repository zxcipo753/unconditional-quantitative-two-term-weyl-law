module
public import TwoTermWeylLawLean.R9Complexity
public import TwoTermWeylLawLean.R9Majorants

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
namespace Weyl.Tubes
variable {d : ℕ} {Ω : Set (V d)} {M : ℕ → ℕ}

/-- Polynomial sublevel estimate at a fixed number of flights. The exponent is
dimension-only. The large-scale threshold can depend on the collar bounds. -/
theorem eight_rate (hΩ : Domain Ω) (hM : Majorants Ω M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ ε : ℝ, ε ≤ ((L:ℝ)^eightPower d)⁻¹ →
      TubeBound Ω 8 ε (C/L) (fun _ => 1/(L:ℝ)^12) := by
  obtain ⟨C,K,hC,hK,h⟩ := eight_tubes hΩ hM (by norm_num : (0:ℝ) < 1)
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^eightPower d) atTop atTop :=
    (tendsto_pow_atTop (show eightPower d ≠ 0 by have := power_ge d; omega)).comp
      tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually h,term_small hΩ hM,eventually_ge_atTop 8,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop K⁻¹)]
    with L hh hsmall hL hK'
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : 0 < (L:ℝ) := by linarith
  have he : (L:ℝ)*((L:ℝ)^eightPower d)^(-(1:ℝ)) < K := by
    rw [Real.rpow_neg (by positivity),Real.rpow_one,← div_eq_mul_inv]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left hp.le (by positivity)
      (pow_le_pow_right₀ hl (power_ge d))) ?_
    rw [show (L:ℝ)/(L:ℝ)^2 = (L:ℝ)⁻¹ by field_simp]
    exact (inv_lt_comm₀ hp hK).mpr hK'
  obtain ⟨E,hE,hq⟩ := hh L hL he
  intro ε hε
  refine ⟨E,hE,fun q hq' => ?_⟩
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  refine (measureReal_mono ?_).trans ((hq q hq').trans (hsmall q hq'))
  rintro z ⟨⟨o,ho,s,hs,hs',hi,hg⟩,hz⟩
  refine ⟨⟨o,ho,s,hs,hs'.trans (by exact_mod_cast hL),hi,hg.trans ?_⟩,hz⟩
  simpa only [Real.rpow_neg (by positivity : 0 ≤ (L:ℝ)^eightPower d),Real.rpow_one] using hε

theorem eight_weight (hΩ : Domain Ω) (hM : Majorants Ω M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ ε : ℝ, ε ≤ ((L:ℝ)^eightPower d)⁻¹ →
      (∫ z, W Ω 8 ε z ∂liouville Ω) ≤ C/L := by
  obtain ⟨C,hC,h⟩ := eight_rate hΩ hM
  refine ⟨C+8,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with L hh hL
  intro ε he
  refine (TubeBound.integral hΩ (hh ε he)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,add_div]
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  norm_num [Nat.card_Icc]
  have hp : 0 < (L:ℝ) := by linarith
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hp (le_self_pow₀ h1 (by decide))

theorem analytic_weight (hΩ : Domain Ω) (ha : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ ε : ℝ, ε ≤ ((L:ℝ)^eightPower d)⁻¹ →
      (∫ z, W Ω 8 ε z ∂liouville Ω) ≤ C/L := by
  obtain ⟨_,hM⟩ := analytic_majorants hΩ ha
  exact eight_weight hΩ hM

end Weyl.Tubes
