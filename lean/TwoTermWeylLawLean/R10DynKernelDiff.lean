module

public import TwoTermWeylLawLean.R10DynKernel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexConjugate BigOperators

namespace Weyl.Dyn

/-- Window difference Fourier multiplier `diffHat T s₀ t = (kHat (t / T) - kHat (t / s₀)) / (i t)`
for `t ≠ 0`, extended continuously by `0` at `t = 0`. -/
def diffHat (T s₀ t : ℝ) : ℂ :=
  if t = 0 then 0 else ((kHat (t / T) - kHat (t / s₀) : ℝ) : ℂ) / (Complex.I * (t : ℂ))

theorem diffHat_eq_zero_of_abs_ge {T s₀ t : ℝ} (hT : 0 < T) (hs : 0 < s₀) (hle : s₀ ≤ T)
    (ht : T ≤ |t|) : diffHat T s₀ t = 0 := by
  have h1 : 2 / 3 ≤ |t / T| := by
    rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; linarith
  have h2 : 2 / 3 ≤ |t / s₀| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith
  unfold diffHat
  split_ifs
  · rfl
  · rw [kHat_eq_zero_of_abs_ge h1, kHat_eq_zero_of_abs_ge h2, sub_self, Complex.ofReal_zero, zero_div]

theorem kHat_deriv_zero : deriv kHat 0 = 0 := by
  have hd : HasDerivAt kHat (deriv kHat 0) 0 := (kHat_contDiff.differentiable (by simp) 0).hasDerivAt
  have hd' : HasDerivAt kHat (deriv kHat 0) (-0) := by simpa using hd
  have hneg : HasDerivAt (fun t => kHat (-t)) (-(deriv kHat 0)) 0 := by
    have hcomp := hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    exact hcomp.congr_deriv (by ring)
  have heq : (fun t => kHat (-t)) = kHat := funext kHat_even
  rw [heq] at hneg
  have := hd.unique hneg
  linarith

/-- Uniform quadratic bound `|kHat t - 1| ≤ C t²`. -/
theorem kHat_sub_one_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |kHat t - 1| ≤ C * t ^ 2 := by
  have hdk : ContDiff ℝ ∞ (deriv kHat) := (contDiff_infty_iff_deriv.mp kHat_contDiff).2
  have hcont2 : Continuous (deriv (deriv kHat)) := hdk.continuous_deriv (by simp)
  have hcomp2 : HasCompactSupport (deriv (deriv kHat)) := kHat_hasCompactSupport.deriv.deriv
  obtain ⟨M, hM⟩ := hcont2.bounded_above_of_compact_support hcomp2
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbound2 : ∀ x : ℝ, |deriv (deriv kHat) x| ≤ B := fun x =>
    (hM x).trans (le_max_left _ _)
  have hbound1 : ∀ x : ℝ, |deriv kHat x| ≤ B * |x| := by
    intro x
    have hdiff : ∀ y, DifferentiableAt ℝ (deriv kHat) y :=
      fun y => hdk.differentiable (by simp) y
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := deriv kHat)
      (fun y _ => hdiff y) (fun y _ => by simpa [Real.norm_eq_abs] using hbound2 y) convex_univ
      (mem_univ 0) (mem_univ x)
    simpa [kHat_deriv_zero, Real.norm_eq_abs] using hmvt
  have hftc : kHat t - 1 = ∫ x in (0 : ℝ)..t, deriv kHat x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := kHat) (f' := deriv kHat) (a := 0) (b := t)
      (fun x _ => (kHat_contDiff.differentiable (by simp) x).hasDerivAt)
      ((kHat_contDiff.continuous_deriv (by simp)).intervalIntegrable 0 t)
    rw [kHat_zero] at h
    exact h.symm
  rw [hftc]
  rcases le_total 0 t with ht | ht
  · calc
      |∫ x in (0 : ℝ)..t, deriv kHat x|
          ≤ ∫ x in (0 : ℝ)..t, |deriv kHat x| := intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ x in (0 : ℝ)..t, B * x := by
          refine intervalIntegral.integral_mono_on ht
            ((kHat_contDiff.continuous_deriv (by simp)).abs.intervalIntegrable _ _)
            ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun x hx => ?_
          simpa [abs_of_nonneg hx.1] using hbound1 x
      _ = B * (t ^ 2 / 2) := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
      _ ≤ B * t ^ 2 := by nlinarith [sq_nonneg t]
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc
      |∫ x in t..(0 : ℝ), deriv kHat x|
          ≤ ∫ x in t..(0 : ℝ), |deriv kHat x| := intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ x in t..(0 : ℝ), B * (-x) := by
          refine intervalIntegral.integral_mono_on ht
            ((kHat_contDiff.continuous_deriv (by simp)).abs.intervalIntegrable _ _)
            ((continuous_const.mul continuous_id.neg).intervalIntegrable _ _) fun x hx => ?_
          simpa [abs_of_nonpos hx.2] using hbound1 x
      _ = B * (t ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring
      _ ≤ B * t ^ 2 := by nlinarith [sq_nonneg t]

/-- `L¹` norm bound `∫ ‖diffHat T s₀ t‖ dt ≤ C (1 + log (T / s₀))` for `0 < s₀ ≤ T`, with universal `C`. -/
theorem diffHat_integrable_and_L1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T s₀ : ℝ}, 0 < s₀ → s₀ ≤ T →
      Integrable (diffHat T s₀) ∧
      (∫ t : ℝ, ‖diffHat T s₀ t‖) ≤ C * (1 + Real.log (T / s₀)) := by
  obtain ⟨B, hB, hquad⟩ := kHat_sub_one_bound
  refine ⟨2 * B + 4, by positivity, fun {T s₀} hs hle => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  let g1 : ℝ → ℝ := (Icc (-s₀) s₀).indicator (fun t => (2 * B / s₀ ^ 2) * |t|)
  let g2 : ℝ → ℝ := (Ioc s₀ T).indicator (fun t => 2 / t)
  let g3 : ℝ → ℝ := (Ico (-T) (-s₀)).indicator (fun t => 2 / (-t))
  let g : ℝ → ℝ := fun t => g1 t + g2 t + g3 t
  have hg1_int : Integrable g1 :=
    ((continuous_const.mul continuous_abs).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg2_int : Integrable g2 := by
    have hcont : ContinuousOn (fun t : ℝ => 2 / t) (Icc s₀ T) :=
      continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hs ht.1).ne'
    exact ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hg3_int : Integrable g3 := by
    have hcont : ContinuousOn (fun t : ℝ => 2 / (-t)) (Icc (-T) (-s₀)) :=
      continuousOn_const.div continuousOn_id.neg fun t ht => by linarith [ht.2]
    exact ((hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hg_int : Integrable g := (hg1_int.add hg2_int).add hg3_int
  have hpt : ∀ t : ℝ, ‖diffHat T s₀ t‖ ≤ g t := by
    intro t
    have h1_nn : 0 ≤ g1 t := indicator_nonneg (fun _ _ => by positivity) _
    have h2_nn : 0 ≤ g2 t := indicator_nonneg (fun x (hx : x ∈ Ioc s₀ T) => div_nonneg zero_le_two (hs.trans hx.1).le) _
    have h3_nn : 0 ≤ g3 t := indicator_nonneg (fun x (hx : x ∈ Ico (-T) (-s₀)) => div_nonneg zero_le_two (by linarith [hx.2])) _
    by_cases ht0 : t = 0
    · subst ht0; simp only [diffHat, ↓reduceIte, norm_zero]; dsimp only [g]; linarith
    · by_cases h1 : |t| ≤ s₀
      · have hmem : t ∈ Icc (-s₀) s₀ := abs_le.mp h1
        have hle1 : ‖diffHat T s₀ t‖ ≤ (2 * B / s₀ ^ 2) * |t| := by
          unfold diffHat
          rw [ite_eq_right ht0, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hdiff : |kHat (t / T) - kHat (t / s₀)| ≤ |kHat (t / T) - 1| + |kHat (t / s₀) - 1| := by
            have := abs_sub_le (kHat (t / T)) 1 (kHat (t / s₀))
            rwa [abs_sub_comm 1 (kHat (t / s₀))] at this
          have hq1 : |kHat (t / T) - 1| ≤ B * (t / s₀) ^ 2 := by
            refine (hquad (t / T)).trans (mul_le_mul_of_nonneg_left ?_ hB)
            rw [div_pow, div_pow]
            exact div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hs)
              (pow_le_pow_left₀ hs.le hle 2)
          have hq2 := hquad (t / s₀)
          rw [div_le_iff₀ (abs_pos.mpr ht0)]
          calc
            |kHat (t / T) - kHat (t / s₀)| ≤ 2 * B * (t / s₀) ^ 2 := by linarith
            _ = (2 * B / s₀ ^ 2) * |t| * |t| := by rw [div_pow, ← sq_abs t]; ring
        have hg1_eq : g1 t = (2 * B / s₀ ^ 2) * |t| := indicator_of_mem hmem _
        dsimp only [g]; linarith
      · by_cases h2 : |t| ≤ T
        · have hle2 : ‖diffHat T s₀ t‖ ≤ 2 / |t| := by
            unfold diffHat
            rw [ite_eq_right ht0, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            refine div_le_div_of_nonneg_right ?_ (abs_nonneg t)
            have ha := kHat_nonneg (t / T)
            have hb := kHat_le_one (t / T)
            have hc := kHat_nonneg (t / s₀)
            have hd := kHat_le_one (t / s₀)
            rw [abs_le]; constructor <;> linarith
          rcases lt_or_gt_of_ne ht0 with hneg | hpos
          · have hmem : t ∈ Ico (-T) (-s₀) := by
              rw [abs_of_neg hneg] at h1 h2; exact ⟨by linarith, by linarith⟩
            have hg3_eq : g3 t = 2 / |t| := by dsimp only [g3]; rw [indicator_of_mem hmem, abs_of_neg hneg]
            dsimp only [g]; linarith
          · have hmem : t ∈ Ioc s₀ T := by
              rw [abs_of_pos hpos] at h1 h2; exact ⟨by linarith, by linarith⟩
            have hg2_eq : g2 t = 2 / |t| := by dsimp only [g2]; rw [indicator_of_mem hmem, abs_of_pos hpos]
            dsimp only [g]; linarith
        · rw [diffHat_eq_zero_of_abs_ge hT hs hle (not_le.mp h2).le, norm_zero]
          dsimp only [g]; linarith
  have hmeas : AEStronglyMeasurable (diffHat T s₀) volume := by
    have hm : Measurable (diffHat T s₀) := by
      unfold diffHat
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact (Complex.continuous_ofReal.measurable.comp
        ((kHat_contDiff.continuous.comp (continuous_id.div_const T)).measurable.sub
          (kHat_contDiff.continuous.comp (continuous_id.div_const s₀)).measurable)).div
        (measurable_const.mul Complex.continuous_ofReal.measurable)
    exact hm.aestronglyMeasurable
  have hint : Integrable (diffHat T s₀) := hg_int.mono' hmeas (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  -- Compute ∫ g1, ∫ g2, ∫ g3 explicitly
  have hI1 : (∫ t : ℝ, g1 t) = 2 * B := by
    rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -s₀ ≤ s₀), intervalIntegral.integral_const_mul]
    have habs : (∫ t in (-s₀)..s₀, |t|) = s₀ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (-s₀) 0) (continuous_abs.intervalIntegrable 0 s₀)]
      have h1 : (∫ t in (-s₀)..(0 : ℝ), |t|) = s₀ ^ 2 / 2 := by
        have hc : (∫ t in (-s₀)..(0 : ℝ), |t|) = ∫ t in (-s₀)..(0 : ℝ), (-t) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le (by linarith : -s₀ ≤ 0)] at ht; exact abs_of_nonpos ht.2
        rw [hc, intervalIntegral.integral_neg, integral_id]; ring
      have h2 : (∫ t in (0 : ℝ)..s₀, |t|) = s₀ ^ 2 / 2 := by
        have hc : (∫ t in (0 : ℝ)..s₀, |t|) = ∫ t in (0 : ℝ)..s₀, t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hs.le] at ht; exact abs_of_nonneg ht.1
        rw [hc, integral_id]; ring
      linarith
    rw [habs]
    field_simp [hs.ne']
  have hI2 : (∫ t : ℝ, g2 t) = 2 * Real.log (T / s₀) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle]
    have h1 : (∫ t in s₀..T, (2 : ℝ) / t) = 2 * ∫ t in s₀..T, t⁻¹ := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [h1, integral_inv_of_pos hs hT]
  have hI3 : (∫ t : ℝ, g3 t) = 2 * Real.log (T / s₀) := by
    rw [integral_indicator measurableSet_Ico,
      setIntegral_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm).symm,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ -s₀)]
    have hsub := intervalIntegral.integral_comp_neg (f := fun t : ℝ => 2 / t) (a := -T) (b := -s₀)
    simp only [neg_neg] at hsub
    rw [hsub]
    have h1 : (∫ t in s₀..T, (2 : ℝ) / t) = 2 * ∫ t in s₀..T, t⁻¹ := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [h1, integral_inv_of_pos hs hT]
  have hlog : 0 ≤ Real.log (T / s₀) := Real.log_nonneg ((one_le_div hs).mpr hle)
  calc
    (∫ t : ℝ, ‖diffHat T s₀ t‖) ≤ ∫ t : ℝ, g t := integral_mono hint.norm hg_int hpt
    _ = (∫ t : ℝ, g1 t) + (∫ t : ℝ, g2 t) + (∫ t : ℝ, g3 t) := by
        have hg12 : Integrable (fun t => g1 t + g2 t) := hg1_int.add hg2_int
        dsimp only [g]
        rw [integral_add hg12 hg3_int, integral_add hg1_int hg2_int]
    _ = 2 * B + 4 * Real.log (T / s₀) := by rw [hI1, hI2, hI3]; ring
    _ ≤ (2 * B + 4) * (1 + Real.log (T / s₀)) := by nlinarith

/-- Exact Fourier representation of `FT T u - FT s₀ u`:
`FT T u - FT s₀ u = (2π)⁻¹ ∫ exp(i t u) diffHat T s₀ t dt`. -/
theorem FT_sub_FT_eq_fourier {T s₀ : ℝ} (hs : 0 < s₀) (hle : s₀ ≤ T) (u : ℝ) :
    ((FT T u - FT s₀ u : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * diffHat T s₀ t := by
  have hT : 0 < T := hs.trans_le hle
  obtain ⟨_, _, hdiff⟩ := diffHat_integrable_and_L1
  have hdh_int : Integrable (diffHat T s₀) := (hdiff hs hle).1
  -- Both sides vanish at u = 0 (since FT T 0 = 1/2 and diffHat is odd!), and have equal derivative kT T u - kT s₀ u
  let F : ℝ → ℂ := fun x =>
    (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * diffHat T s₀ t
  have hF0 : F 0 = 0 := by
    unfold F
    have hodd : (∫ t : ℝ, diffHat T s₀ t) = 0 := by
      have h1 : (∫ t : ℝ, diffHat T s₀ t) = ∫ t : ℝ, diffHat T s₀ (-t) := by
        simpa using (Measure.integral_comp_mul_left (diffHat T s₀) (-1)).symm
      have hflip : (fun t : ℝ => diffHat T s₀ (-t)) = fun t => -(diffHat T s₀ t) := by
        ext t; unfold diffHat
        by_cases ht : t = 0
        · subst ht; simp
        · rw [ite_eq_right (neg_ne_zero.mpr ht), ite_eq_right ht, neg_div, neg_div, kHat_even, kHat_even]
          push_cast; ring
      rw [hflip, integral_neg] at h1
      have : (2 : ℂ) * (∫ t : ℝ, diffHat T s₀ t) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [hodd]
  have hFT0 : ∀ {r : ℝ}, 0 < r → FT r 0 = 1 / 2 := by
    intro r hr
    have h1 : FT r 0 + (∫ v in Ioi (0 : ℝ), kT r v) = 1 := by
      have hc : (Iic (0 : ℝ))ᶜ = Ioi 0 := compl_Iic
      rw [FT, ← hc, integral_add_compl measurableSet_Iic (kT_integrable hr), kT_integral hr]
    have h2 : (∫ v in Ioi (0 : ℝ), kT r v) = FT r 0 := by
      unfold FT
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Iio]
      have hneg := Measure.integral_comp_mul_left (Set.indicator (Iio (0 : ℝ)) (kT r)) (-1)
      simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
      rw [← hneg]
      congr 1; ext v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · have hv' : -v ∈ Iio (0 : ℝ) := by rw [mem_Ioi] at hv; rw [mem_Iio]; linarith
        simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hv', kT_even]
      · have hv' : -v ∉ Iio (0 : ℝ) := by rw [mem_Ioi] at hv; rw [mem_Iio]; linarith
        simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
    linarith
  have hLHS0 : ((FT T 0 - FT s₀ 0 : ℝ) : ℂ) = 0 := by rw [hFT0 hT, hFT0 hs, sub_self, Complex.ofReal_zero]
  -- Derivative of F is kT T x - kT s₀ x
  have hF_deriv : ∀ x : ℝ, HasDerivAt F ((kT T x - kT s₀ x : ℝ) : ℂ) x := by
    intro x
    let g : ℝ → ℝ → ℂ := fun y t => Complex.exp (Complex.I * ((t * y : ℝ) : ℂ)) * diffHat T s₀ t
    let g' : ℝ → ℝ → ℂ := fun y t =>
      Complex.exp (Complex.I * ((t * y : ℝ) : ℂ)) * ((kHat (t / T) - kHat (t / s₀) : ℝ) : ℂ)
    have hpt_deriv : ∀ t : ℝ, t ≠ 0 → ∀ y : ℝ, HasDerivAt (fun y => g y t) (g' y t) y := by
      intro t ht y
      have hl : HasDerivAt (fun y : ℝ => Complex.I * ((t * y : ℝ) : ℂ)) (Complex.I * (t : ℂ)) y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (t : ℂ)).const_mul Complex.I
        simpa [mul_assoc, mul_comm, mul_left_comm, Complex.ofReal_mul] using this
      have h := hl.cexp.mul_const (diffHat T s₀ t)
      convert h using 1
      dsimp only [g', diffHat]
      rw [ite_eq_right ht]
      have hne : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
      field_simp [hne]
    have hbound_int : Integrable (fun t : ℝ => |kHat (t / T)| + |kHat (t / s₀)|) :=
      (kHat_integrable.comp_div hT.ne').norm.add (kHat_integrable.comp_div hs.ne').norm
    have hkT_cont : Continuous (fun t : ℝ => kHat (t / T)) :=
      kHat_contDiff.continuous.comp (continuous_id.div_const T)
    have hks_cont : Continuous (fun t : ℝ => kHat (t / s₀)) :=
      kHat_contDiff.continuous.comp (continuous_id.div_const s₀)
    have hexp_cont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) := by
      fun_prop
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := g')
      (bound := fun t : ℝ => |kHat (t / T)| + |kHat (t / s₀)|) (s := univ) univ_mem
      (Eventually.of_forall fun y =>
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ((t * y : ℝ) : ℂ))).aestronglyMeasurable.mul
          hdh_int.aestronglyMeasurable))
      (hdh_int.norm.mono'
        (hexp_cont.aestronglyMeasurable.mul hdh_int.aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, show Complex.I * ((t * x : ℝ) : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]))
      ((hexp_cont.mul (Complex.continuous_ofReal.comp (hkT_cont.sub hks_cont))).aestronglyMeasurable)
      (Eventually.of_forall fun t y _ => by
        dsimp only [g']
        rw [norm_mul, show Complex.I * ((t * y : ℝ) : ℂ) = ((t * y : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_sub _ _)
      hbound_int
      (by
        have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [hae] with t ht y _
        exact hpt_deriv t ht y)
    have hscaled := hderiv_int.2.const_mul (2 * Real.pi : ℂ)⁻¹
    convert hscaled using 1
    push_cast
    rw [kT_eq_fourier hT x, kT_eq_fourier hs x, ← mul_sub]
    congr 1
    have hi1 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (kHat (t / T) : ℂ)) :=
      (kHat_integrable.comp_div hT.ne').norm.mono'
        (hexp_cont.mul (Complex.continuous_ofReal.comp hkT_cont)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [norm_mul, show Complex.I * ((t * x : ℝ) : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    have hi2 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (kHat (t / s₀) : ℂ)) :=
      (kHat_integrable.comp_div hs.ne').norm.mono'
        (hexp_cont.mul (Complex.continuous_ofReal.comp hks_cont)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [norm_mul, show Complex.I * ((t * x : ℝ) : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only [g']; push_cast; ring)
  -- Derivative of FT r is kT r
  have hFT_deriv : ∀ {r : ℝ}, 0 < r → ∀ x : ℝ, HasDerivAt (FT r) (kT r x) x := by
    intro r hr x
    have hcont : Continuous (kT r) := continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))
    have hsplit : ∀ y : ℝ, FT r y = FT r 0 + ∫ v in (0 : ℝ)..y, kT r v := by
      intro y
      unfold FT
      rcases le_total 0 y with hy | hy
      · rw [intervalIntegral.integral_of_le hy]
        have hu : Iic (0 : ℝ) ∪ Ioc 0 y = Iic y := Iic_union_Ioc_eq_Iic hy
        rw [← hu, setIntegral_union
          (Set.disjoint_left.mpr fun t (ht1 : t ≤ 0) (ht2 : 0 < t ∧ t ≤ y) => not_lt.mpr ht1 ht2.1)
          measurableSet_Ioc (kT_integrable hr).integrableOn (kT_integrable hr).integrableOn]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
        have hu : Iic y ∪ Ioc y 0 = Iic 0 := Iic_union_Ioc_eq_Iic hy
        have hsum : (∫ v in Iic y, kT r v) + (∫ v in Ioc y 0, kT r v) = ∫ v in Iic 0, kT r v := by
          rw [← hu, setIntegral_union
            (Set.disjoint_left.mpr fun t (ht1 : t ≤ y) (ht2 : y < t ∧ t ≤ 0) => not_lt.mpr ht1 ht2.1)
            measurableSet_Ioc (kT_integrable hr).integrableOn (kT_integrable hr).integrableOn]
        linarith
    have heq : FT r = fun y => FT r 0 + ∫ v in (0 : ℝ)..y, kT r v := funext hsplit
    rw [heq]
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (FT r 0)
  have hLHS_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((FT T y - FT s₀ y : ℝ) : ℂ))
      ((kT T x - kT s₀ x : ℝ) : ℂ) x := fun x => by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hFT_deriv hT x).sub (hFT_deriv hs x)).hasFDerivAt).hasDerivAt
  -- Difference has derivative 0 everywhere and vanishes at 0
  have hdiff0 : ∀ x : ℝ, HasDerivAt (fun y => ((FT T y - FT s₀ y : ℝ) : ℂ) - F y) 0 x := fun x =>
    ((hLHS_deriv x).sub (hF_deriv x)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun x => (hdiff0 x).differentiableAt)
    (fun x => (hdiff0 x).deriv) u 0
  simp only [hLHS0, hF0, sub_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Universal positivity window for `ker`: `ker u ≥ c₀` on `|u| ≤ c₁`. -/
theorem ker_pos_on_ball :
    ∃ (c₀ c₁ : ℝ), 0 < c₀ ∧ 0 < c₁ ∧ ∀ u : ℝ, |u| ≤ c₁ → c₀ ≤ ker u := by
  have h0 : 0 < ker 0 := ker_zero_pos
  have hmem : {u : ℝ | ker 0 / 2 < ker u} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const ker_continuous).mem_nhds (by change ker 0 / 2 < ker 0; linarith)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ker 0 / 2, δ / 2, by positivity, by positivity, fun u hu => ?_⟩
  have hball : u ∈ ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
  exact (hsub hball).le

/-- Universal interval-summation Tauberian lemma (`eq:step` of Section 13.3 and `eq:localstep` of Section 16.2):
for ANY nonnegative spectral weights `w : ℕ → ℝ` and ANY frequencies `μ : ℕ → ℝ` whose smoothed density
satisfies `∑' j, kT T (u - h μ_j) * w j ≤ M` on `[1/(2h), 2/h]` with finite total weight `W` (or band tail),
the sharp-vs-smoothed step discrepancy is bounded by `C_ker * M / T + tail`. -/
theorem tauberian_step_of_density_finite :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ w : ℕ → ℝ} {T h M : ℝ} (c : Cut),
      0 < T → 0 < h → 0 ≤ M →
      (∀ j, 0 ≤ w j) → Summable w →
      (∀ u ∈ Icc (1 / (2 * h)) (2 / h), (∑' j, kT T (u - h * μ j) * w j) ≤ M) →
      (∑' j, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
        C * (M / T + (∑' j, w j) / (1 + T / (2 * h)) ^ 2) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hker_pos⟩ := ker_pos_on_ball
  obtain ⟨K2, hK2, hdec2⟩ := step_sub_FT_decay 2
  -- Universal constant: C = max ((K2 / c₀) * (2 * ∑_{n=0}^∞ 1 / (1 + c₁ * n)^2)) K2 + 1
  have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      have := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num))
      refine (this.comp_injective Nat.succ_injective).congr fun n => ?_
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    refine (h1.mul_left (max 1 c₁⁻¹ ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hbase : 1 + c₁ * (n : ℝ) ≥ (max 1 c₁⁻¹)⁻¹ * ((n : ℝ) + 1) := by
      have hm : 0 < max 1 c₁⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1' : (max 1 c₁⁻¹)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      have h2' : (max 1 c₁⁻¹)⁻¹ ≤ c₁ := by
        rw [inv_le_comm₀ hm hc₁]; exact le_max_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos1 : 0 < (max 1 c₁⁻¹)⁻¹ * ((n : ℝ) + 1) := by
      have hm : 0 < max 1 c₁⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    have hpow := pow_le_pow_left₀ hpos1.le hbase 2
    rw [mul_pow, inv_pow] at hpow
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Real.rpow_two, div_eq_mul_inv, one_mul]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hpos_m : 0 < max 1 c₁⁻¹ ^ 2 := by
      have hm : 0 < max 1 c₁⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    have h2 : max 1 c₁⁻¹ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ * (1 + c₁ * (n : ℝ)) ^ 2 ≥
        max 1 c₁⁻¹ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ * ((max 1 c₁⁻¹ ^ 2)⁻¹ * ((n : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : max 1 c₁⁻¹ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ * ((max 1 c₁⁻¹ ^ 2)⁻¹ * ((n : ℝ) + 1) ^ 2) = 1 := by
      field_simp [hpos_m.ne']
    linarith
  let S_nat : ℝ := ∑' n : ℕ, 1 / (1 + c₁ * (n : ℝ)) ^ 2
  have hS_nn : 0 ≤ S_nat := tsum_nonneg fun _ => by positivity
  let C : ℝ := max (2 * K2 * S_nat / c₀) K2 + 1
  refine ⟨C, by positivity, fun {μ w T h M} c hT hh hM hw hws hdens => ?_⟩
  -- For any center v ∈ [1/(2h), 2/h], the weight inside |v - h μ_j| ≤ c₁ / T is at most M / (c₀ T)
  have hband : ∀ v ∈ Icc (1 / (2 * h)) (2 / h),
      (∑' j, (if |v - h * μ j| ≤ c₁ / T then w j else 0)) ≤ M / (c₀ * T) := by
    intro v hv
    have hle : ∀ j : ℕ, (if |v - h * μ j| ≤ c₁ / T then w j else 0) ≤
        (c₀ * T)⁻¹ * (kT T (v - h * μ j) * w j) := by
      intro j
      split_ifs with hmem
      · have hker : c₀ ≤ ker (T * (v - h * μ j)) := by
          apply hker_pos
          rw [abs_mul, abs_of_pos hT]
          have := mul_le_mul_of_nonneg_left hmem hT.le
          rwa [mul_div_cancel₀ _ hT.ne'] at this
        have hkT : c₀ * T ≤ kT T (v - h * μ j) := by
          unfold kT; linarith [mul_le_mul_of_nonneg_left hker hT.le]
        have h1 : (c₀ * T) * w j ≤ kT T (v - h * μ j) * w j :=
          mul_le_mul_of_nonneg_right hkT (hw j)
        rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hc₀ hT)]
        linarith
      · exact mul_nonneg (inv_nonneg.mpr (mul_pos hc₀ hT).le)
          (mul_nonneg (kT_nonneg hT.le _) (hw j))
    have hsum_rhs : Summable (fun j => (c₀ * T)⁻¹ * (kT T (v - h * μ j) * w j)) := by
      obtain ⟨K0, hK0, hdec0⟩ := ker_decay 0
      refine (hws.mul_left ((c₀ * T)⁻¹ * (T * K0))).of_nonneg_of_le
        (fun j => mul_nonneg (inv_nonneg.mpr (mul_pos hc₀ hT).le)
          (mul_nonneg (kT_nonneg hT.le _) (hw j))) fun j => ?_
      have hk : kT T (v - h * μ j) ≤ T * K0 := by
        unfold kT
        exact mul_le_mul_of_nonneg_left (by simpa using hdec0 (T * (v - h * μ j))) hT.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (hw j))
        (inv_nonneg.mpr (mul_pos hc₀ hT).le)
    have hsum_lhs : Summable (fun j => if |v - h * μ j| ≤ c₁ / T then w j else 0) :=
      hws.of_nonneg_of_le (fun j => by split_ifs <;> [exact hw j; exact le_rfl])
        (fun j => by split_ifs <;> [exact le_rfl; exact hw j])
    calc
      (∑' j, if |v - h * μ j| ≤ c₁ / T then w j else 0)
          ≤ ∑' j, (c₀ * T)⁻¹ * (kT T (v - h * μ j) * w j) :=
            Summable.tsum_le_tsum hle hsum_lhs hsum_rhs
      _ = (c₀ * T)⁻¹ * ∑' j, kT T (v - h * μ j) * w j := tsum_mul_left
      _ ≤ (c₀ * T)⁻¹ * M := mul_le_mul_of_nonneg_left (hdens v hv) (inv_nonneg.mpr (mul_pos hc₀ hT).le)
      _ = M / (c₀ * T) := by rw [div_eq_inv_mul]
  -- Split indices into near band (h μ_j ∈ [1/(2h), 2/h]) and far tail (outside [1/(2h), 2/h])
  have hsum_term : Summable (fun j => |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) := by
    refine hws.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hw j)) fun j => ?_
    have hab : |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| ≤ 1 := by
      have h0 := FT_nonneg hT.le (1 / h - h * μ j)
      have h1 := FT_le_one hT (1 / h - h * μ j)
      cases c <;> simp only [stepFn] <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    exact mul_le_of_le_one_left (hw j) hab
  -- Bound every finite sum I : Finset ℕ, then take tsum!
  have hfin : ∀ I : Finset ℕ,
      (∑ j ∈ I, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
        C * (M / T + (∑' j, w j) / (1 + T / (2 * h)) ^ 2) := by
    intro I
    let step_w : ℝ := c₁ / T
    have hsw : 0 < step_w := div_pos hc₁ hT
    -- Partition I into far (h μ_j ∉ [1/(2h), 2/h]) and near (h μ_j ∈ [1/(2h), 2/h])
    let Ifar := I.filter fun j => h * μ j ∉ Icc (1 / (2 * h)) (2 / h)
    let Inear := I.filter fun j => h * μ j ∈ Icc (1 / (2 * h)) (2 / h)
    have hsplit_I : (∑ j ∈ I, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) =
        (∑ j ∈ Inear, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) +
        (∑ j ∈ Ifar, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun j => h * μ j ∈ Icc (1 / (2 * h)) (2 / h))]
    -- Far bound
    have hfar_le : (∑ j ∈ Ifar, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
        K2 * ((∑' j, w j) / (1 + T / (2 * h)) ^ 2) := by
      have h1 : ∀ j ∈ Ifar, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| ≤
          K2 / (1 + T / (2 * h)) ^ 2 := by
        intro j hj
        have hnot := (Finset.mem_filter.mp hj).2
        have hab : 1 / (2 * h) ≤ |1 / h - h * μ j| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · have h2h : 1 / h = 2 * (1 / (2 * h)) := by field_simp [hh.ne']
            have hpos_h : 0 < 1 / (2 * h) := by positivity
            rw [abs_of_pos (by linarith : 0 < 1 / h - h * μ j)]
            linarith
          · rw [abs_of_neg (by
              have : 1 / h < 2 / h := by apply div_lt_div_of_pos_right (by norm_num) hh
              linarith : 1 / h - h * μ j < 0)]
            have : 1 / (2 * h) ≤ 1 / h := by
              rw [div_le_div_iff₀ (by positivity) hh]; linarith
            have : 2 / h - 1 / h = 1 / h := by ring
            linarith
        refine (hdec2 c hT (1 / h - h * μ j)).trans (div_le_div_of_nonneg_left hK2 (by positivity) ?_)
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have := mul_le_mul_of_nonneg_left hab hT.le
        rw [mul_one_div] at this
        linarith
      calc
        (∑ j ∈ Ifar, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j)
            ≤ ∑ j ∈ Ifar, (K2 / (1 + T / (2 * h)) ^ 2) * w j :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h1 j hj) (hw j)
        _ = (K2 / (1 + T / (2 * h)) ^ 2) * ∑ j ∈ Ifar, w j := (Finset.mul_sum ..).symm
        _ ≤ (K2 / (1 + T / (2 * h)) ^ 2) * ∑' j, w j :=
              mul_le_mul_of_nonneg_left (hws.sum_le_tsum Ifar fun _ _ => hw _) (by positivity)
        _ = K2 * ((∑' j, w j) / (1 + T / (2 * h)) ^ 2) := by ring
    -- Near bound: bin each j ∈ Inear by k = ⌊|1/h - h μ_j| / step_w⌋₊ and sign (right vs left of 1/h)
    let N : ℕ := ⌊(1 / h) / step_w⌋₊ + 1
    let binR (k : ℕ) : Finset ℕ :=
      Inear.filter fun j => 1 / h ≤ h * μ j ∧ ⌊(h * μ j - 1 / h) / step_w⌋₊ = k
    let binL (k : ℕ) : Finset ℕ :=
      Inear.filter fun j => h * μ j < 1 / h ∧ ⌊(1 / h - h * μ j) / step_w⌋₊ = k
    have hnear_cover : ∀ j ∈ Inear,
        ∃ k ∈ Finset.range (N + 1), j ∈ binR k ∨ j ∈ binL k := by
      intro j hj
      have hmem := (Finset.mem_filter.mp hj).2
      have hdiff_le : |h * μ j - 1 / h| ≤ 1 / h := by
        rw [abs_le]
        have h1 : 1 / (2 * h) ≥ 0 := by positivity
        have h2 : 2 / h - 1 / h = 1 / h := by ring
        constructor <;> linarith [hmem.1, hmem.2]
      rcases le_or_gt (1 / h) (h * μ j) with hge | hlt
      · let k := ⌊(h * μ j - 1 / h) / step_w⌋₊
        have hk : k < N + 1 := by
          have hle1 : (h * μ j - 1 / h) / step_w ≤ (1 / h) / step_w := by
            refine div_le_div_of_nonneg_right ?_ hsw.le
            rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hdiff_le; exact hdiff_le
          have := Nat.floor_mono hle1
          dsimp only [k, N]; omega
        exact ⟨k, Finset.mem_range.mpr hk, Or.inl (Finset.mem_filter.mpr ⟨hj, hge, rfl⟩)⟩
      · let k := ⌊(1 / h - h * μ j) / step_w⌋₊
        have hk : k < N + 1 := by
          have hle1 : (1 / h - h * μ j) / step_w ≤ (1 / h) / step_w := by
            refine div_le_div_of_nonneg_right ?_ hsw.le
            rw [abs_of_neg (sub_neg.mpr hlt)] at hdiff_le; linarith
          have := Nat.floor_mono hle1
          dsimp only [k, N]; omega
        exact ⟨k, Finset.mem_range.mpr hk, Or.inr (Finset.mem_filter.mpr ⟨hj, hlt, rfl⟩)⟩
    -- Each binR k and binL k has total weight ≤ M / (c₀ * T) and step error ≤ K2 / (1 + c₁ k)^2
    have hbinR_bound : ∀ k : ℕ,
        (∑ j ∈ binR k, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
          (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * (M / (c₀ * T)) := by
      intro k
      rcases (binR k).eq_empty_or_nonempty with hempty | ⟨j₀, hj₀⟩
      · rw [hempty, Finset.sum_empty]; positivity
      · have hmem0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).2
        let v := h * μ j₀
        have hv : v ∈ Icc (1 / (2 * h)) (2 / h) := hmem0
        have hclose : ∀ j ∈ binR k, |v - h * μ j| ≤ step_w := by
          intro j hj
          have hj_k := (Finset.mem_filter.mp hj).2.2
          have hj0_k := (Finset.mem_filter.mp hj₀).2.2
          have h1 : (k : ℝ) ≤ (h * μ j - 1 / h) / step_w := by
            rw [← hj_k]; exact Nat.floor_le (div_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.1) hsw.le)
          have h2 : (h * μ j - 1 / h) / step_w < (k : ℝ) + 1 := by
            rw [← hj_k]; exact Nat.lt_floor_add_one _
          have h3 : (k : ℝ) ≤ (v - 1 / h) / step_w := by
            rw [← hj0_k]; exact Nat.floor_le (div_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj₀).2.1) hsw.le)
          have h4 : (v - 1 / h) / step_w < (k : ℝ) + 1 := by
            rw [← hj0_k]; exact Nat.lt_floor_add_one _
          have hd : |(v - h * μ j) / step_w| ≤ 1 := by
            rw [abs_le]
            have heq : (v - h * μ j) / step_w = (v - 1 / h) / step_w - (h * μ j - 1 / h) / step_w := by ring
            rw [heq]; constructor <;> linarith
          rwa [abs_div, abs_of_pos hsw, div_le_one hsw] at hd
        have herr : ∀ j ∈ binR k, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| ≤
            K2 / (1 + c₁ * (k : ℝ)) ^ 2 := by
          intro j hj
          have hge := (Finset.mem_filter.mp hj).2.1
          have hfl : (k : ℝ) ≤ (h * μ j - 1 / h) / step_w := by
            rw [← (Finset.mem_filter.mp hj).2.2]
            exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hge) hsw.le)
          have hab : c₁ * (k : ℝ) ≤ T * |1 / h - h * μ j| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
            have hmul := (le_div_iff₀ hsw).mp hfl
            dsimp only [step_w] at hmul
            have := mul_le_mul_of_nonneg_left hmul hT.le
            have halg : T * ((k : ℝ) * (c₁ / T)) = c₁ * (k : ℝ) := by field_simp [hT.ne']
            linarith
          refine (hdec2 c hT (1 / h - h * μ j)).trans (div_le_div_of_nonneg_left hK2 (by positivity) ?_)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hw_sum : (∑ j ∈ binR k, w j) ≤ M / (c₀ * T) := by
          have hle_ind : (∑ j ∈ binR k, w j) ≤ ∑' j, (if |v - h * μ j| ≤ c₁ / T then w j else 0) := by
            calc
              (∑ j ∈ binR k, w j)
                  = ∑ j ∈ binR k, (if |v - h * μ j| ≤ c₁ / T then w j else 0) :=
                    Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hclose j hj)]
              _ ≤ ∑' j, (if |v - h * μ j| ≤ c₁ / T then w j else 0) := by
                    refine (hws.of_nonneg_of_le (fun j => by split_ifs <;> [exact hw j; exact le_rfl])
                      (fun j => by split_ifs <;> [exact le_rfl; exact hw j])).sum_le_tsum (binR k)
                      fun j _ => by split_ifs <;> [exact hw j; exact le_rfl]
          exact hle_ind.trans (hband v hv)
        calc
          (∑ j ∈ binR k, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j)
              ≤ ∑ j ∈ binR k, (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * w j :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (herr j hj) (hw j)
          _ = (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * ∑ j ∈ binR k, w j := (Finset.mul_sum ..).symm
          _ ≤ (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * (M / (c₀ * T)) :=
                mul_le_mul_of_nonneg_left hw_sum (by positivity)
    have hbinL_bound : ∀ k : ℕ,
        (∑ j ∈ binL k, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
          (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * (M / (c₀ * T)) := by
      intro k
      rcases (binL k).eq_empty_or_nonempty with hempty | ⟨j₀, hj₀⟩
      · rw [hempty, Finset.sum_empty]; positivity
      · have hmem0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).2
        let v := h * μ j₀
        have hv : v ∈ Icc (1 / (2 * h)) (2 / h) := hmem0
        have hclose : ∀ j ∈ binL k, |v - h * μ j| ≤ step_w := by
          intro j hj
          have hj_k := (Finset.mem_filter.mp hj).2.2
          have hj0_k := (Finset.mem_filter.mp hj₀).2.2
          have h1 : (k : ℝ) ≤ (1 / h - h * μ j) / step_w := by
            rw [← hj_k]; exact Nat.floor_le (div_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.1.le) hsw.le)
          have h2 : (1 / h - h * μ j) / step_w < (k : ℝ) + 1 := by
            rw [← hj_k]; exact Nat.lt_floor_add_one _
          have h3 : (k : ℝ) ≤ (1 / h - v) / step_w := by
            rw [← hj0_k]; exact Nat.floor_le (div_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj₀).2.1.le) hsw.le)
          have h4 : (1 / h - v) / step_w < (k : ℝ) + 1 := by
            rw [← hj0_k]; exact Nat.lt_floor_add_one _
          have hd : |(v - h * μ j) / step_w| ≤ 1 := by
            rw [abs_le]
            have heq : (v - h * μ j) / step_w = (1 / h - h * μ j) / step_w - (1 / h - v) / step_w := by ring
            rw [heq]; constructor <;> linarith
          rwa [abs_div, abs_of_pos hsw, div_le_one hsw] at hd
        have herr : ∀ j ∈ binL k, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| ≤
            K2 / (1 + c₁ * (k : ℝ)) ^ 2 := by
          intro j hj
          have hlt := (Finset.mem_filter.mp hj).2.1
          have hfl : (k : ℝ) ≤ (1 / h - h * μ j) / step_w := by
            rw [← (Finset.mem_filter.mp hj).2.2]
            exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hlt.le) hsw.le)
          have hab : c₁ * (k : ℝ) ≤ T * |1 / h - h * μ j| := by
            rw [abs_of_pos (sub_pos.mpr hlt)]
            have hmul := (le_div_iff₀ hsw).mp hfl
            dsimp only [step_w] at hmul
            have := mul_le_mul_of_nonneg_left hmul hT.le
            have halg : T * ((k : ℝ) * (c₁ / T)) = c₁ * (k : ℝ) := by field_simp [hT.ne']
            linarith
          refine (hdec2 c hT (1 / h - h * μ j)).trans (div_le_div_of_nonneg_left hK2 (by positivity) ?_)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hw_sum : (∑ j ∈ binL k, w j) ≤ M / (c₀ * T) := by
          have hle_ind : (∑ j ∈ binL k, w j) ≤ ∑' j, (if |v - h * μ j| ≤ c₁ / T then w j else 0) := by
            calc
              (∑ j ∈ binL k, w j)
                  = ∑ j ∈ binL k, (if |v - h * μ j| ≤ c₁ / T then w j else 0) :=
                    Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hclose j hj)]
              _ ≤ ∑' j, (if |v - h * μ j| ≤ c₁ / T then w j else 0) := by
                    refine (hws.of_nonneg_of_le (fun j => by split_ifs <;> [exact hw j; exact le_rfl])
                      (fun j => by split_ifs <;> [exact le_rfl; exact hw j])).sum_le_tsum (binL k)
                      fun j _ => by split_ifs <;> [exact hw j; exact le_rfl]
          exact hle_ind.trans (hband v hv)
        calc
          (∑ j ∈ binL k, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j)
              ≤ ∑ j ∈ binL k, (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * w j :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (herr j hj) (hw j)
          _ = (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * ∑ j ∈ binL k, w j := (Finset.mul_sum ..).symm
          _ ≤ (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * (M / (c₀ * T)) :=
                mul_le_mul_of_nonneg_left hw_sum (by positivity)
    have hnear_le : (∑ j ∈ Inear, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
        (2 * K2 * S_nat / c₀) * (M / T) := by
      let term : ℕ → ℝ := fun j => |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j
      have hterm_nn : ∀ j, 0 ≤ term j := fun j => mul_nonneg (abs_nonneg _) (hw j)
      have hsub_u : Inear ⊆ (Finset.range (N + 1)).biUnion fun k => binR k ∪ binL k := by
        intro j hj
        obtain ⟨k, hk, hmem⟩ := hnear_cover j hj
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_union.mpr hmem⟩
      have hsum_union_le : ∀ A B : Finset ℕ, (∑ j ∈ A ∪ B, term j) ≤ (∑ j ∈ A, term j) + ∑ j ∈ B, term j := by
        intro A B
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
        have hnn : 0 ≤ ∑ j ∈ A ∩ B, term j := Finset.sum_nonneg fun j _ => hterm_nn j
        linarith
      have hsum_biUnion_le : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ),
          (∑ j ∈ s.biUnion f, term j) ≤ ∑ k ∈ s, ∑ j ∈ f k, term j := by
        intro s f
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact (hsum_union_le _ _).trans (add_le_add le_rfl ih)
      calc
        (∑ j ∈ Inear, term j)
            ≤ ∑ j ∈ (Finset.range (N + 1)).biUnion (fun k => binR k ∪ binL k), term j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun j _ _ => hterm_nn j
        _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ binR k ∪ binL k, term j :=
              hsum_biUnion_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1), ((∑ j ∈ binR k, term j) + ∑ j ∈ binL k, term j) :=
              Finset.sum_le_sum fun k _ => hsum_union_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * (K2 / (1 + c₁ * (k : ℝ)) ^ 2) * (M / (c₀ * T))) :=
              Finset.sum_le_sum fun k _ => by linarith [hbinR_bound k, hbinL_bound k]
        _ = (2 * K2 * (M / (c₀ * T))) * ∑ k ∈ Finset.range (N + 1), 1 / (1 + c₁ * (k : ℝ)) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (2 * K2 * (M / (c₀ * T))) * S_nat :=
              mul_le_mul_of_nonneg_left (hsum_nat.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
        _ = (2 * K2 * S_nat / c₀) * (M / T) := by ring
    rw [hsplit_I]
    have hC1 : 2 * K2 * S_nat / c₀ ≤ C := le_trans (le_max_left _ _) (by dsimp only [C]; linarith)
    have hC2 : K2 ≤ C := le_trans (le_max_right _ _) (by dsimp only [C]; linarith)
    have hM_nn : 0 ≤ M / T := div_nonneg hM hT.le
    have hW_nn : 0 ≤ (∑' j, w j) / (1 + T / (2 * h)) ^ 2 :=
      div_nonneg (tsum_nonneg hw) (by positivity)
    calc
      (∑ j ∈ Inear, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) +
          (∑ j ∈ Ifar, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j)
          ≤ (2 * K2 * S_nat / c₀) * (M / T) + K2 * ((∑' j, w j) / (1 + T / (2 * h)) ^ 2) :=
            add_le_add hnear_le hfar_le
      _ ≤ C * (M / T) + C * ((∑' j, w j) / (1 + T / (2 * h)) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hC1 hM_nn) (mul_le_mul_of_nonneg_right hC2 hW_nn)
      _ = C * (M / T + (∑' j, w j) / (1 + T / (2 * h)) ^ 2) := by ring
  exact hsum_term.tsum_le_of_sum_le hfin

end Weyl.Dyn
