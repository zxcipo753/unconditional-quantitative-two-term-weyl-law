module
public import TwoTermWeylLawLean.ShortTimeWiring.WindowTransfer

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Classical

namespace Weyl.Window
open Dyn

variable {dim : ℕ} {μ weight : ℕ → ℝ} {indices : Finset ℕ}
  {freq span short cost bulk face : ℝ}

def expansionError (dim : ℕ) (μ : ℕ → ℝ) (freq : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (short bulk face center : ℝ) :=
  (∫ energy in Iic center, timeDensity μ freq indices weight short energy) -
    (bulk * freq * (center / freq) ^ ((dim : ℝ) / 2) +
      face * (center / freq) ^ (((dim : ℝ) - 1) / 2))

def ShortExpansion (dim : ℕ) (μ : ℕ → ℝ) (freq : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (short bulk face cost : ℝ) : Prop :=
  let error := expansionError dim μ freq indices weight short bulk face
  0 ≤ cost ∧ |∫ center in Icc (freq / 2) freq, error center| ≤ freq * cost / 4 ∧
  ∀ center ∈ Icc (freq / 2) freq, DifferentiableAt ℝ error center ∧
    ‖deriv error center‖ ≤ cost / freq

theorem ShortExpansion.anchor (positive : 0 < freq)
    (data : ShortExpansion dim μ freq indices weight short bulk face cost) :
    |timePrimitive μ freq indices weight short - (bulk * freq + face)| ≤ cost := by
  let error := expansionError dim μ freq indices weight short bulk face
  obtain ⟨nonneg, average, density⟩ := data
  have order : freq / 2 ≤ freq := by linarith
  have smooth : ContinuousOn error (Icc (freq / 2) freq) :=
    fun center inside => (density center inside).1.continuousAt.continuousWithinAt
  have variation (center) (inside : center ∈ Icc (freq / 2) freq) :
      ‖error freq - error center‖ ≤ cost / 2 := by
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := error) (f' := deriv error)
      (fun pos member => (density pos member).1.hasDerivAt.hasDerivWithinAt)
      (fun pos member => (density pos member).2) (convex_Icc _ _) inside ⟨order, le_rfl⟩).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr inside.2)]
    exact (mul_le_mul_of_nonneg_left (show freq - center ≤ freq / 2 by linarith [inside.1])
      (div_nonneg nonneg positive.le)).trans_eq (by field_simp)
  have integrated := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun center => error freq - error center) measure_Icc_lt_top variation
  rw [integral_sub (integrableOn_const (measure_Icc_lt_top.ne)) smooth.integrableOn_Icc,
    setIntegral_const, Real.volume_real_Icc_of_le order, smul_eq_mul, Real.norm_eq_abs] at integrated
  change |∫ center in Icc (freq / 2) freq, error center| ≤ _ at average
  have estimate : |error freq| ≤ cost := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr (half_lt_self positive))).mp
    rw [← abs_of_pos (sub_pos.mpr (half_lt_self positive)), ← abs_mul,
      abs_of_pos (sub_pos.mpr (half_lt_self positive))]
    have limit := abs_sub_le ((freq - freq / 2) * error freq)
      (∫ center in Icc (freq / 2) freq, error center) 0
    rw [sub_zero, sub_zero] at limit
    linarith only [integrated, average, limit]
  simpa only [error, expansionError, div_self positive.ne', Real.one_rpow, mul_one, timePrimitive]
    using estimate

def ResolventBand (μ : ℕ → ℝ) (freq : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (span cost : ℝ) : Prop :=
  0 < span ∧ 0 ≤ cost ∧ (∀ index ∈ indices, 0 ≤ weight index) ∧
  (∑ index ∈ indices, weight index) ≤ cost * (1 + span / (2 * freq⁻¹)) ^ 2 ∧
  ∀ center ∈ Icc (1 / (2 * freq⁻¹)) (2 / freq⁻¹),
    (ker_decay 2).choose * (∑ index ∈ indices,
      weight index / (1 + (span * (center - freq⁻¹ * μ index)) ^ 2)) ≤ cost

theorem ResolventBand.density (data : ResolventBand μ freq indices weight span cost) :
    Density μ freq indices weight span cost := by
  obtain ⟨positive, budget, nonneg, mass, estimate⟩ := data
  refine ⟨positive, budget, nonneg, mass, ?_⟩
  intro center inside
  rw [timeDensity_eq positive]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (estimate center inside) positive.le)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun index member => ?_
  let arg := span * (center - freq⁻¹ * μ index)
  have bound : ker arg ≤ (ker_decay 2).choose / (1 + arg ^ 2) :=
    ((ker_decay 2).choose_spec.2 arg).trans (div_le_div_of_nonneg_left
      (ker_decay 2).choose_spec.1 (by positivity) (by nlinarith [sq_abs arg, abs_nonneg arg]))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound positive.le)
    (nonneg index member)).trans_eq (by unfold arg; ring)

theorem ResolventBand.enlarge {larger : ℝ} (data : ResolventBand μ freq indices weight span cost)
    (limit : cost ≤ larger) : ResolventBand μ freq indices weight span larger := by
  obtain ⟨positive, budget, nonneg, mass, estimate⟩ := data
  exact ⟨positive, budget.trans limit, nonneg,
    mass.trans (mul_le_mul_of_nonneg_right limit (sq_nonneg _)),
    fun center inside => (estimate center inside).trans limit⟩

def halfShift (freq : ℝ) (trace : ℝ → ℂ) (time : ℝ) :=
  (trace time + trace (time + Real.pi / freq)) / 2

theorem halfShift_integral (freq : ℝ) {trace : ℝ → ℂ} (finite : Integrable trace) :
    Integrable (halfShift freq trace) ∧ (∫ time, halfShift freq trace time) = ∫ time, trace time := by
  have shifted := finite.comp_add_right (Real.pi / freq)
  refine ⟨(finite.add shifted).div_const 2, ?_⟩
  unfold halfShift
  rw [integral_div, integral_add finite shifted, integral_add_right_eq_self]
  ring

def filteredTrace (μ : ℕ → ℝ) (freq : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (long short : ℝ) :=
  (Icc (-long) long).indicator fun time => ∑ index ∈ indices,
    Complex.exp (Complex.I * ((time * (freq - freq⁻¹ * μ index) : ℝ) : ℂ)) *
      diffHat long short time * weight index

def TimeCancellation (μ : ℕ → ℝ) (freq : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (span short cost : ℝ) : Prop :=
  let trace := filteredTrace μ freq indices weight (max span short) (min span short)
  Integrable trace ∧ ‖(2 * Real.pi : ℂ)⁻¹‖ *
    (∫ time, ‖halfShift freq (halfShift freq trace) time‖) ≤ cost

theorem TimeCancellation.change (data : TimeCancellation μ freq indices weight span short cost) :
    |timeChange μ freq indices weight span short| ≤ cost := by
  let trace := filteredTrace μ freq indices weight (max span short) (min span short)
  obtain ⟨finite, bound⟩ := data
  obtain ⟨first, equality⟩ := halfShift_integral freq (trace := trace) finite
  have estimate : |((2 * Real.pi : ℂ)⁻¹ * ∫ time, trace time).re| ≤ cost := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, ← equality, ← (halfShift_integral freq first).2]
    exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans bound
  unfold trace filteredTrace at estimate
  rw [integral_indicator measurableSet_Icc] at estimate
  unfold timeChange
  split
  next order => rw [max_eq_left order, min_eq_right order] at estimate; exact estimate
  next order =>
    rw [max_eq_right (le_of_not_ge order), min_eq_left (le_of_not_ge order)] at estimate
    rw [abs_neg]
    exact estimate

end Weyl.Window
