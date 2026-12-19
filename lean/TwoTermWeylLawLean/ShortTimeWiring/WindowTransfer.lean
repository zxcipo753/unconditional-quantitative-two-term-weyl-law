module
public import TwoTermWeylLawLean.R10DynKernelDiff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ComplexConjugate Classical RealInnerProductSpace ContDiff

namespace Weyl.Window
open Dyn

variable {μ : ℕ → ℝ} {indices : Finset ℕ} {t T cost constant : ℝ}

def Covers (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) : Prop :=
  ∀ index, index ∉ indices → 2 * t ^ 2 < μ index

def taper (dim : ℕ) (t value : ℝ) : ℝ :=
  Real.smoothTransition (2 - value / t ^ 2) / t ^ (dim - 1)

def moment (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (test : ℝ → ℝ) : ℝ :=
  ∑ index ∈ indices, test (t - t⁻¹ * μ index) * weight index

def wavePairing (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (center span : ℝ) (profile : ℝ → ℂ) : ℝ :=
  ((2 * Real.pi : ℂ)⁻¹ * ∫ time in Icc (-span) span,
    ∑ index ∈ indices, Complex.exp (Complex.I * ((time * (center - t⁻¹ * μ index) : ℝ) : ℂ)) *
      profile time * weight index).re

variable {weight : ℕ → ℝ}

theorem pairing_eq {profile : ℝ → ℂ} {test : ℝ → ℝ} (integrable : Integrable profile)
    (support : ∀ time, T ≤ |time| → profile time = 0)
    (identity : ∀ arg, (test arg : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ time : ℝ, Complex.exp (Complex.I * ((time * arg : ℝ) : ℂ)) * profile time)
    (center : ℝ) : wavePairing μ t indices weight center T profile =
      ∑ index ∈ indices, test (center - t⁻¹ * μ index) * weight index := by
  have hint (arg : ℝ) : Integrable (fun time : ℝ =>
      Complex.exp (Complex.I * ((time * arg : ℝ) : ℂ)) * profile time) := by
    have smooth : Continuous (fun time : ℝ => Complex.exp (Complex.I * ((time * arg : ℝ) : ℂ))) :=
      by fun_prop
    refine integrable.norm.mono' (smooth.aestronglyMeasurable.mul integrable.aestronglyMeasurable)
      (Eventually.of_forall fun time => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold wavePairing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_finsetSum _
    (fun index _ => (hint (center - t⁻¹ * μ index)).mul_const (weight index : ℂ)),
    Finset.mul_sum, Complex.re_sum]
  · apply Finset.sum_congr rfl
    intro index _
    rw [integral_mul_const, ← mul_assoc, ← identity, ← Complex.ofReal_mul, Complex.ofReal_re]
  intro time outside
  have high : T ≤ |time| := le_of_not_gt fun lt => outside (abs_le.mp lt.le)
  simp [support time high]

def timeDensity (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (span center : ℝ) : ℝ :=
  wavePairing μ t indices weight center span (fun time => kHat (time / span))

theorem timeDensity_eq (hT : 0 < T) (center : ℝ) :
    timeDensity μ t indices weight T center =
      ∑ index ∈ indices, kT T (center - t⁻¹ * μ index) * weight index := by
  refine pairing_eq (kHat_integrable.comp_div hT.ne').ofReal ?_ (kT_eq_fourier hT) center
  intro time high
  have far : 2 / 3 ≤ |time / T| := by rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; linarith
  simp [kHat_eq_zero_of_abs_ge far]

def timePrimitive (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (span : ℝ) : ℝ := ∫ center in Iic t, timeDensity μ t indices weight span center

theorem timePrimitive_eq (hT : 0 < T) :
    timePrimitive μ t indices weight T = moment μ t indices weight (FT T) := by
  have hint (shift : ℝ) : Integrable (fun center => kT T (center - shift)) := by
    simpa only [sub_eq_add_neg] using (kT_integrable hT).comp_add_right (-shift)
  unfold timePrimitive moment
  simp_rw [timeDensity_eq hT]
  rw [integral_finsetSum _ (fun index _ => ((hint _).mul_const (weight index)).integrableOn)]
  apply Finset.sum_congr rfl
  intro index _
  rw [integral_mul_const, FT, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic, ← integral_sub_right_eq_self
      ((Iic (t - t⁻¹ * μ index)).indicator (kT T)) (t⁻¹ * μ index)]
  apply congrArg (fun value => value * weight index)
  apply integral_congr_ae
  exact Eventually.of_forall fun center => by simp [Set.indicator]

def timeChange (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (long short : ℝ) : ℝ :=
  if short ≤ long then wavePairing μ t indices weight t long (diffHat long short)
  else -wavePairing μ t indices weight t short (diffHat short long)

theorem timeChange_eq {short : ℝ} (hT : 0 < T) (hs : 0 < short) :
    timeChange μ t indices weight T short =
      moment μ t indices weight (FT T) - moment μ t indices weight (FT short) := by
  obtain ⟨_, _, hint⟩ := diffHat_integrable_and_L1
  have ordered {first second : ℝ} (pos : 0 < first) (lower : first ≤ second) :
      wavePairing μ t indices weight t second (diffHat second first) =
        moment μ t indices weight (FT second) - moment μ t indices weight (FT first) := by
    rw [pairing_eq (test := fun arg => FT second arg - FT first arg) (hint pos lower).1
      (fun _ high => diffHat_eq_zero_of_abs_ge (pos.trans_le lower) pos lower high)
      (FT_sub_FT_eq_fourier pos lower)]
    simp only [moment, sub_mul, Finset.sum_sub_distrib]
  unfold timeChange
  split
  next le => exact ordered hs le
  next gt => rw [ordered hT (le_of_not_ge gt), neg_sub]

structure Density (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ) (weight : ℕ → ℝ)
    (T cost : ℝ) : Prop where
  positive : 0 < T
  budget : 0 ≤ cost
  nonneg : ∀ index ∈ indices, 0 ≤ weight index
  mass : (∑ index ∈ indices, weight index) ≤ cost * (1 + T / (2 * t⁻¹)) ^ 2
  wave : ∀ center ∈ Icc (1 / (2 * t⁻¹)) (2 / t⁻¹), timeDensity μ t indices weight T center ≤ cost * T

theorem Density.density (data : Density μ t indices weight T cost) (center : ℝ)
    (inside : center ∈ Icc (1 / (2 * t⁻¹)) (2 / t⁻¹)) :
    (∑ index ∈ indices, kT T (center - t⁻¹ * μ index) * weight index) ≤ cost * T := by
  rw [← timeDensity_eq data.positive]
  exact data.wave center inside

def Transfer (constant : ℝ) : Prop :=
  ∀ {μ : ℕ → ℝ} {t : ℝ} {indices : Finset ℕ} {weight : ℕ → ℝ} {T cost : ℝ},
    0 < t → Density μ t indices weight T cost → ∀ cut : Cut,
      moment μ t indices weight (fun arg => |stepFn cut arg - FT T arg|) ≤ constant * cost

theorem transfer_exists : ∃ constant : ℝ, 0 < constant ∧ Transfer constant := by
  obtain ⟨factor, hfactor, bound⟩ := tauberian_step_of_density_finite
  refine ⟨2 * factor, by positivity, ?_⟩
  intro μ t indices weight T cost ht data cut
  let masked := fun index => if index ∈ indices then weight index else 0
  have sum_eq (test : ℕ → ℝ) : (∑' index, test index * masked index) =
      ∑ index ∈ indices, test index * weight index := by
    rw [tsum_eq_sum (s := indices) (fun index hi => by simp [masked, hi])]
    exact Finset.sum_congr rfl fun index hi => by simp [masked, hi]
  have hsum : Summable masked := summable_of_ne_finset_zero (s := indices)
    (fun index hi => by simp [masked, hi])
  have htotal : (∑' index, masked index) = ∑ index ∈ indices, weight index := by
    simpa using sum_eq (fun _ => 1)
  have hn : ∀ index, 0 ≤ masked index := by
    intro index
    unfold masked
    split
    · exact data.nonneg index ‹_›
    · exact le_rfl
  have hT := data.positive
  have hc := data.budget
  have estimate := bound (μ := μ) (M := cost * T) cut hT (inv_pos.mpr ht)
    (by positivity) hn hsum (fun center hcenter => by
      rw [sum_eq]; exact data.density center hcenter)
  rw [sum_eq, htotal, one_div, inv_inv, mul_div_cancel_right₀ _ hT.ne'] at estimate
  have tail := (div_le_iff₀ (by positivity : 0 < (1 + T / (2 * t⁻¹)) ^ 2)).mpr data.mass
  exact estimate.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) hfactor.le).trans_eq
    (by ring))

theorem step_eq (ht : 0 < t) (cut : Cut) (value : ℝ) :
    stepFn cut (t - t⁻¹ * value) = if cut.test value (t ^ 2) then 1 else 0 := by
  rw [inv_mul_eq_div]
  cases cut <;> simp [stepFn, Cut.test, sub_nonneg, sub_pos, div_le_iff₀ ht,
    div_lt_iff₀ ht, sq]

theorem taper_step (ht : 0 < t) (dim : ℕ) (cut : Cut) (value : ℝ) :
    stepFn cut (t - t⁻¹ * value) * taper dim t value =
      if cut.test value (t ^ 2) then 1 / t ^ (dim - 1) else 0 := by
  rw [step_eq ht]
  split
  next htest =>
    have hle : value ≤ t ^ 2 := by cases cut <;> first | exact htest | exact le_of_lt htest
    have hu := (div_le_one (sq_pos_of_pos ht)).mpr hle
    rw [one_mul, taper, Real.smoothTransition.one_of_one_le (by linarith)]
  next => rw [zero_mul]

def weights (dim : ℕ) (μ : ℕ → ℝ) (t : ℝ) (source : ℕ → ℂ) (index : ℕ) : ℝ :=
  taper dim t (μ index) * ‖source index‖ ^ 2

def point {dim : ℕ} (spectrum : Spectrum dim) (location : V dim) (index : ℕ) : ℂ :=
  (spectrum.φ index).f location

theorem diagonal_eq {dim : ℕ} {spectrum : Spectrum dim} (ht : 0 < t)
    (cover : Covers spectrum.μ t indices) (cut : Cut) (location : V dim) :
    diagonal spectrum cut t location / t ^ (dim - 1) =
      moment spectrum.μ t indices (weights dim spectrum.μ t (point spectrum location))
        (stepFn cut) := by
  unfold diagonal
  rw [finsum_eq_sum_of_support_subset _ (s := indices), Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro index _
    rw [weights, ← mul_assoc, taper_step ht]
    cases cut <;> simp [Cut.test, point] <;> split <;> ring
  · rw [Function.support_subset_iff']
    intro index hi
    have hlt : t ^ 2 < spectrum.μ index := by linarith [cover index hi, sq_nonneg t]
    cases cut <;> simp [not_le.mpr hlt, not_lt.mpr hlt.le]

def jump (dim : ℕ) (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ)
    (source : ℕ → ℂ) (cut : Cut) (T : ℝ) :=
  moment μ t indices (weights dim μ t source) (stepFn cut) -
    moment μ t indices (weights dim μ t source) (FT T)

private theorem polarization (left right : ℂ) :
    |‖left‖ ^ 2 - ‖right‖ ^ 2| ≤ ‖left - right‖ * ‖left + right‖ := by
  have heq : ‖left‖ ^ 2 - ‖right‖ ^ 2 = ((left - right) * conj (left + right)).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im]
    ring
  rw [heq]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])

theorem Transfer.mixed (transfer : Transfer constant) (hc : 0 < constant) (ht : 0 < t)
    {dim : ℕ} {left right : ℕ → ℂ} {minus plus : ℝ}
    (hm : Density μ t indices (weights dim μ t (left - right)) T minus)
    (hp : Density μ t indices (weights dim μ t (left + right)) T plus) (cut : Cut) :
    |jump dim μ t indices left cut T - jump dim μ t indices right cut T| ≤
      constant * Real.sqrt (minus * plus) := by
  let factor := fun index => |stepFn cut (t - t⁻¹ * μ index) - FT T (t - t⁻¹ * μ index)| *
    taper dim t (μ index)
  have hn (index) : 0 ≤ factor index :=
    mul_nonneg (abs_nonneg _) (div_nonneg (Real.smoothTransition.nonneg _) (by positivity))
  let root := fun (source : ℕ → ℂ) index => Real.sqrt (factor index) * ‖source index‖
  have bound {source cost} (data : Density μ t indices (weights dim μ t source) T cost) :
      (∑ index ∈ indices, root source index ^ 2) ≤ constant * cost := by
    apply le_trans _ (transfer ht data cut)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro index _
    simp only [root, mul_pow, Real.sq_sqrt (hn index), weights, factor, mul_assoc]
  refine le_trans (b := ∑ index ∈ indices, root (left - right) index * root (left + right) index) ?_ ?_
  · unfold jump moment
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun index _ => ?_)
    simp only [root, Pi.sub_apply, Pi.add_apply, weights]
    rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), ← sq, Real.sq_sqrt (hn index)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (polarization _ _) (hn index))
    have hτ : 0 ≤ taper dim t (μ index) := div_nonneg (Real.smoothTransition.nonneg _) (by positivity)
    unfold factor
    rw [← abs_of_nonneg hτ, ← abs_mul, ← abs_mul, abs_of_nonneg hτ]
    exact le_of_eq (congrArg abs (by ring))
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq indices (root (left - right)) (root (left + right))
    have hsq := hcs.trans (mul_le_mul (bound hm) (bound hp)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hc.le hm.budget))
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, mul_mul_mul_comm constant minus constant plus,
      ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le] at hle
    exact (le_abs_self _).trans hle

theorem Transfer.single (transfer : Transfer constant) (ht : 0 < t) {weight : ℕ → ℝ}
    (data : Density μ t indices weight T cost) (cut : Cut) :
    |moment μ t indices weight (stepFn cut) - moment μ t indices weight (FT T)| ≤
      constant * cost := by
  refine le_trans ?_ (transfer ht data cut)
  unfold moment
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro index hi
  rw [← sub_mul, abs_mul, abs_of_nonneg (data.nonneg index hi)]

def primitive (dim : ℕ) (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ)
    (source : ℕ → ℂ) (time : ℝ) :=
  moment μ t indices (weights dim μ t source) (FT time)

structure Aperture (dim : ℕ) where
  symbol : Func dim
  smooth : ContDiff ℝ ∞ symbol
  compact : tsupport symbol ⊆ Metric.ball 0 2
  bounded : ∀ momentum, ‖symbol momentum‖ ≤ 1
  radius : ℝ
  pos : 0 < radius

def Aperture.source {dim : ℕ} (aperture : Aperture dim) (Ω : Set (V dim))
    (spectrum : Spectrum dim) (location : V dim) (t : ℝ) (index : ℕ) : ℂ :=
  ((t / (2 * Real.pi) : ℝ) : ℂ) ^ dim * ∫ position,
    (Real.smoothTransition (2 - 2 * ‖position - location‖ / aperture.radius) : ℂ) *
    (spectrum.φ index).f position * (∫ momentum,
      Complex.exp (Complex.I * (t * ⟪location - position, momentum⟫ : ℝ)) *
        aperture.symbol momentum) ∂dx Ω

theorem point_bound {dim : ℕ} {spectrum : Spectrum dim} (hd : 2 ≤ dim) (ht : 0 < t)
    (cover : Covers spectrum.μ t indices) (cut : Cut) (location : V dim) (short : ℝ) :
    |diagonal spectrum cut t location - a dim * t ^ dim| / t ^ (dim - 1) ≤
      |jump dim spectrum.μ t indices (point spectrum location) cut short| +
      |primitive dim spectrum.μ t indices (point spectrum location) short - a dim * t| := by
  have he : a dim * t ^ dim / t ^ (dim - 1) = a dim * t := by
    conv_lhs => lhs; rhs; rw [show dim = dim - 1 + 1 by omega, pow_succ]
    field_simp
  rw [← abs_of_pos (pow_pos ht (dim - 1)), ← abs_div, sub_div, he,
    diagonal_eq ht cover]
  exact abs_sub_le _ _ _

theorem jump_change {dim : ℕ} {left right : ℕ → ℂ} (cut : Cut) (short long : ℝ) :
    |jump dim μ t indices left cut short - jump dim μ t indices right cut short| ≤
      |jump dim μ t indices left cut long - jump dim μ t indices right cut long| +
      |primitive dim μ t indices left long - primitive dim μ t indices left short| +
      |primitive dim μ t indices right long - primitive dim μ t indices right short| := by
  rw [show jump dim μ t indices left cut short - jump dim μ t indices right cut short =
    (jump dim μ t indices left cut long - jump dim μ t indices right cut long) +
    (primitive dim μ t indices left long - primitive dim μ t indices left short) -
    (primitive dim μ t indices right long - primitive dim μ t indices right short) by
      unfold jump primitive; ring]
  exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

end Weyl.Window
