module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

open Real

variable {d k L : ℕ} {c C t : ℝ}

theorem tripleLog_tendsto : Tendsto tripleLog atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)

theorem kappa_pos (Ω : Set (V d)) : 0 < kappa Ω := by
  unfold kappa
  split <;> decide

theorem exp_exp_small (ht : 0 < Real.log t) (hu : 4 ≤ Real.log (Real.log t))
    (hlog : tripleLog t ≤ Real.log (Real.log t) / 4)
    {y : ℝ} (hy : 2 * y ≤ tripleLog t) (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ tripleLog t) :
    (L : ℝ) ^ 2 * exp (exp y) ≤ Real.log t := by
  have hpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  have he : exp y ^ 2 ≤ Real.log (Real.log t) := by
    rw [sq,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (show y + y ≤ tripleLog t by linarith)).trans_eq
      (Real.exp_log (by linarith : 0 < Real.log (Real.log t)))
  have he' : exp y ≤ Real.log (Real.log t) / 2 := by nlinarith [exp_pos y]
  rw [← Real.log_le_log_iff (by positivity) ht,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- The choice of constant works for either curvature exponent, even
when the coefficient C of the inner exponential is less than one. -/
theorem analytic_time (hk : 0 < k) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∃ L ∈ admissibleTimes t,
      c * (tripleLog t) ^ ((k : ℝ)⁻¹) ≤ 2 * (L : ℝ) ∧
      (L : ℝ) ^ 2 * exp (exp (C * (L : ℝ) ^ k)) ≤ Real.log t := by
  let c := (2 * C + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := (inv_le_one_of_one_le₀ (show 1 ≤ 2 * C + 1 by linarith))
  have hc2 : 2 * C * c ≤ 1 := by
    unfold c
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hek : 0 < (k : ℝ)⁻¹ := by positivity
  have htend : Tendsto (fun t => c * tripleLog t ^ ((k : ℝ)⁻¹)) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hek).comp tripleLog_tendsto)
  have h₂ := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hl := h₂.eventually (isLittleO_iff.mp Real.isLittleO_log_id_atTop
    (by norm_num : (0 : ℝ) < 1/4))
  refine ⟨c,hc,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    h₂.eventually (eventually_ge_atTop 4), tripleLog_tendsto.eventually (eventually_ge_atTop 1),
    htend.eventually (eventually_ge_atTop 2), hl] with t ht hu hx hr hh
  change 4 ≤ Real.log (Real.log t) at hu
  change ‖tripleLog t‖ ≤ 1 / 4 * ‖Real.log (Real.log t)‖ at hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < tripleLog t by linarith),
    abs_of_pos (show 0 < Real.log (Real.log t) by linarith)] at hh
  let r := tripleLog t ^ ((k : ℝ)⁻¹)
  let L := ⌊c * r⌋₊
  have hL : 2 ≤ L := Nat.le_floor (by norm_num; exact hr)
  have hx' : 0 ≤ tripleLog t := by linarith
  have hr' : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hfloor : (L : ℝ) ≤ c * r := Nat.floor_le (by positivity)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hLc : (L : ℝ) ≤ tripleLog t := by
    calc
      _ ≤ c * r := hfloor
      _ ≤ r := mul_le_of_le_one_left hr'.le hc1
      _ ≤ tripleLog t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx
        (inv_le_one_of_one_le₀ hk')
      _ = _ := Real.rpow_one _
  refine ⟨L,⟨hL,?_⟩,?_,?_⟩
  · linarith [Real.log_le_sub_one_of_pos ht]
  · have hh' := Nat.lt_floor_add_one (c * r)
    change c * r ≤ 2 * (L : ℝ)
    change 2 ≤ c * r at hr
    change c * r < (L : ℝ) + 1 at hh'
    linarith
  · apply exp_exp_small ht hu (by linarith) _ (by omega) hLc
    have hc' : c ^ k ≤ c := pow_le_of_le_one hc.le hc1 hk.ne'
    have he : r ^ k = tripleLog t := Real.rpow_inv_natCast_pow hx' hk.ne'
    calc
      _ ≤ 2 * (C * (c * r) ^ k) := by gcongr
      _ = 2 * C * c ^ k * tripleLog t := by rw [mul_pow, he]; ring
      _ ≤ 1 * tripleLog t := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hc' (by positivity)).trans hc2) hx'
      _ = _ := one_mul _

theorem analytic_optimization {R : ℝ → ℝ} (hk : 0 < k) (hC : 0 < C)
    (h : ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t, normalized d R t ≤
      C / (L : ℝ) + C * L * exp (exp (C * (L : ℝ) ^ k)) / Real.log t) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      |R t| ≤ K * t ^ (d-1) * tripleLog t ^ (-1 / (k : ℝ)) := by
  obtain ⟨c,hc,htime⟩ := analytic_time hk hC
  refine ⟨4*C/c, by positivity, ?_⟩
  filter_upwards [h,htime,eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop 0),tripleLog_tendsto.eventually (eventually_gt_atTop 0)]
    with t hr hL ht hlog hx
  obtain ⟨L,had,hsize,he⟩ := hL
  have hl : 0 < (L : ℝ) := by exact_mod_cast (by have := had.1; omega : 0 < L)
  have h₁ : C * L * exp (exp (C * (L : ℝ) ^ k)) / Real.log t ≤ C / (L : ℝ) := by
    rw [div_le_div_iff₀ hlog hl]
    convert mul_le_mul_of_nonneg_left he hC.le using 1
    ring
  have h₂ := hr L had
  have hp : 0 < tripleLog t ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hx _
  rw [neg_div,one_div,Real.rpow_neg hx.le]
  calc
    _ ≤ (2*C/L) * t ^ (d-1) := by
      apply (div_le_iff₀ (pow_pos ht _)).mp
      unfold normalized at h₂
      rw [mul_div_assoc]
      linarith
    _ ≤ _ := by
      field_simp
      rw [one_div]
      linarith

end Weyl

