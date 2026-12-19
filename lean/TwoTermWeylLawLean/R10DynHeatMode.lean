module

public import TwoTermWeylLawLean.R10DynHeatOps
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-! ## Section 1: Hilbert-space Bochner measurability & weighted HS Minkowski inequality -/

theorem measurable_slice_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {K : α → β → γ} (hK : Measurable (Function.uncurry K)) (x : α) :
    Measurable (K x) :=
  hK.comp (measurable_const.prodMk measurable_id)

/-- On `Space Ω` with orthonormal eigenbasis `modeVec hS`, weak measurability in every spectral
coordinate implies `AEStronglyMeasurable` in `Space Ω`! -/
theorem aestronglyMeasurable_space_of_coeff {μ : Measure ℝ} (hS : BasisFor Ω D σ S)
    {f : ℝ → Space Ω} (hcoeff : ∀ j : ℕ, AEStronglyMeasurable (fun s => coeff hS (f s) j) μ) :
    AEStronglyMeasurable f μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N s => ∑ j ∈ Finset.range N, (coeff hS (f s) j) • modeVec hS j)
    (fun N => Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hcoeff j).smul aestronglyMeasurable_const) ?_
  filter_upwards with s
  have hsum := (hilbertBasis hS).hasSum_repr (f s)
  simpa only [hilbertBasis_apply, coeff] using hsum.tendsto_sum_nat

/-- **Weighted Hilbert-Schmidt Minkowski Inequality for Bochner Integrals in `Space Ω`**:
if `T u = ∫ s in I, F s u` for all `u`, `w > 0` is integrable on `I`, and `hsNorm hS (F s) ≤ B_F * w s`
for all `s ∈ I`, then `IsHS hS T` and `hsNorm hS T ≤ B_F * ∫ s in I, w s`! -/
theorem hsNorm_bochner_integral_le {I : Set ℝ} (hI : MeasurableSet I) (hS : BasisFor Ω D σ S)
    {F : ℝ → Space Ω →L[ℂ] Space Ω} {T : Space Ω →L[ℂ] Space Ω}
    (hT : ∀ u : Space Ω, T u = ∫ s in I, F s u)
    (hint : ∀ u : Space Ω, IntegrableOn (fun s => F s u) I)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ s ∈ I, 0 < w s) (hw_int : IntegrableOn w I)
    {B_F : ℝ} (hBF : 0 ≤ B_F)
    (hhs : ∀ s ∈ I, IsHS hS (F s) ∧ hsNorm hS (F s) ≤ B_F * w s) :
    IsHS hS T ∧ hsNorm hS T ≤ B_F * (∫ s in I, w s) := by
  let μ : Measure ℝ := volume.restrict I
  let M_w : ℝ := ∫ s in I, w s
  have hMw_nn : 0 ≤ M_w := setIntegral_nonneg hI fun s hs => (hw_pos s hs).le
  have hpt_le : ∀ (j : ℕ) (s : ℝ), s ∈ I → ‖F s (modeVec hS j)‖ ≤ B_F * w s := fun j s hs => by
    have hsq1 : ‖F s (modeVec hS j)‖ ^ 2 ≤ hsNormSq hS (F s) :=
      (hhs s hs).1.le_tsum j fun _ _ => sq_nonneg _
    have hsq2 : hsNormSq hS (F s) ≤ (B_F * w s) ^ 2 := by
      have h := pow_le_pow_left₀ (hsNorm_nonneg hS (F s)) (hhs s hs).2 2
      rwa [hsNorm, Real.sq_sqrt (hsNormSq_nonneg hS (F s))] at h
    exact le_of_sq_le_sq (hsq1.trans hsq2) (mul_nonneg hBF (hw_pos s hs).le)
  have hcs_j : ∀ j : ℕ, ‖T (modeVec hS j)‖ ^ 2 ≤ M_w * ∫ s in I, (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2 := by
    intro j
    have hg_int : Integrable (fun s => ‖F s (modeVec hS j)‖) μ := (hint (modeVec hS j)).norm
    have hg2_int : Integrable (fun s => (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2) μ := by
      refine (hw_int.const_mul (B_F ^ 2)).mono'
        ((hw_meas.inv.aestronglyMeasurable).mul (hg_int.aestronglyMeasurable.pow 2)) ?_
      filter_upwards [ae_restrict_mem hI] with s hs
      have hws : 0 < w s := hw_pos s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖F s (modeVec hS j)‖ ^ 2 ≤ (B_F * w s) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hpt_le j s hs) 2
      calc (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2
          ≤ (w s)⁻¹ * (B_F * w s) ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hws.le)
        _ = B_F ^ 2 * w s := by field_simp [hws.ne']
    have hnorm_le : ‖T (modeVec hS j)‖ ≤ ∫ s in I, ‖F s (modeVec hS j)‖ := by
      rw [hT (modeVec hS j)]; exact norm_integral_le_integral_norm _
    by_cases hMw0 : M_w = 0
    · have hae0 : w =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem hI).mono fun s hs => (hw_pos s hs).le) hw_int).mp hMw0
      have hfalse : ∀ᵐ s ∂μ, False := by
        filter_upwards [ae_restrict_mem hI, hae0] with s hs h0
        exact (hw_pos s hs).ne' h0
      have hT0 : T (modeVec hS j) = 0 := by
        rw [hT (modeVec hS j)]
        exact integral_eq_zero_of_ae (hfalse.mono fun _ hf => hf.elim)
      rw [hT0, norm_zero, zero_pow two_ne_zero, hMw0, zero_mul]
    · have hMw_pos : 0 < M_w := lt_of_le_of_ne hMw_nn (Ne.symm hMw0)
      let G := ∫ s in I, ‖F s (modeVec hS j)‖
      let H := ∫ s in I, (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2
      let c : ℝ := G / M_w
      have hq : 0 ≤ ∫ s in I, (w s)⁻¹ * (c * w s - ‖F s (modeVec hS j)‖) ^ 2 :=
        setIntegral_nonneg hI fun s hs => mul_nonneg (inv_nonneg.mpr (hw_pos s hs).le) (sq_nonneg _)
      have hrew : (fun s => (w s)⁻¹ * (c * w s - ‖F s (modeVec hS j)‖) ^ 2) =ᵐ[μ]
          fun s => (c ^ 2 * w s - (2 * c) * ‖F s (modeVec hS j)‖) + (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2 := by
        filter_upwards [ae_restrict_mem hI] with s hs
        have hws : w s ≠ 0 := (hw_pos s hs).ne'
        field_simp [hws]; ring
      have hi1 : Integrable (fun s => c ^ 2 * w s) μ := hw_int.const_mul (c ^ 2)
      have hi2 : Integrable (fun s => (2 * c) * ‖F s (modeVec hS j)‖) μ := hg_int.const_mul (2 * c)
      have hi12 : Integrable (fun s => c ^ 2 * w s - (2 * c) * ‖F s (modeVec hS j)‖) μ := hi1.sub hi2
      have hexp : (∫ s in I, (w s)⁻¹ * (c * w s - ‖F s (modeVec hS j)‖) ^ 2) =
          c ^ 2 * M_w - 2 * c * G + H := by
        rw [integral_congr_ae hrew, integral_add hi12 hg2_int, integral_sub hi1 hi2,
          integral_const_mul, integral_const_mul]
      rw [hexp] at hq
      have hmul := mul_nonneg hMw_pos.le hq
      have halg : M_w * (c ^ 2 * M_w - 2 * c * G + H) = M_w * H - G ^ 2 := by
        dsimp only [c]; field_simp [hMw_pos.ne']; ring
      have hG2 : G ^ 2 ≤ M_w * H := by linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hG2
  have htsum_l : (∑' j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2)) ≤ ENNReal.ofReal ((B_F * M_w) ^ 2) := by
    have hstep1 : ∀ j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2) ≤
        ENNReal.ofReal M_w * ∫⁻ s in I, ENNReal.ofReal ((w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2) := fun j => by
      have hg2_int : Integrable (fun s => (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2) μ := by
        refine (hw_int.const_mul (B_F ^ 2)).mono'
          ((hw_meas.inv.aestronglyMeasurable).mul ((hint (modeVec hS j)).norm.aestronglyMeasurable.pow 2)) ?_
        filter_upwards [ae_restrict_mem hI] with s hs
        have hws : 0 < w s := hw_pos s hs
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : ‖F s (modeVec hS j)‖ ^ 2 ≤ (B_F * w s) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hpt_le j s hs) 2
        calc (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2
            ≤ (w s)⁻¹ * (B_F * w s) ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hws.le)
          _ = B_F ^ 2 * w s := by field_simp [hws.ne']
      refine (ENNReal.ofReal_le_ofReal (hcs_j j)).trans ?_
      rw [ENNReal.ofReal_mul hMw_nn,
        ofReal_integral_eq_lintegral_ofReal hg2_int
          ((ae_restrict_mem hI).mono fun s hs => mul_nonneg (inv_nonneg.mpr (hw_pos s hs).le) (sq_nonneg _))]
    calc (∑' j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2))
        ≤ ∑' j, ENNReal.ofReal M_w * ∫⁻ s in I, ENNReal.ofReal ((w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2) :=
          tsum_le_tsum hstep1
      _ = ENNReal.ofReal M_w * ∑' j, ∫⁻ s in I, ENNReal.ofReal ((w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal M_w * ∫⁻ s in I, ∑' j, ENNReal.ofReal ((w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2) := by
          congr 1
          exact (lintegral_tsum fun j =>
            ((hw_meas.inv.aemeasurable.mul ((hint (modeVec hS j)).norm.aemeasurable.pow_const 2)).ennreal_ofReal)).symm
      _ ≤ ENNReal.ofReal M_w * ∫⁻ s in I, ENNReal.ofReal (B_F ^ 2 * w s) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
          filter_upwards [ae_restrict_mem hI] with s hs
          have hws : 0 < w s := hw_pos s hs
          have hsm : Summable fun j => (w s)⁻¹ * ‖F s (modeVec hS j)‖ ^ 2 := (hhs s hs).1.mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (inv_nonneg.mpr hws.le) (sq_nonneg _)) hsm,
            tsum_mul_left]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : hsNormSq hS (F s) ≤ (B_F * w s) ^ 2 := by
            have h := pow_le_pow_left₀ (hsNorm_nonneg hS (F s)) (hhs s hs).2 2
            rwa [hsNorm, Real.sq_sqrt (hsNormSq_nonneg hS (F s))] at h
          calc (w s)⁻¹ * hsNormSq hS (F s)
              ≤ (w s)⁻¹ * (B_F * w s) ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hws.le)
            _ = B_F ^ 2 * w s := by field_simp [hws.ne']
      _ = ENNReal.ofReal M_w * ENNReal.ofReal (B_F ^ 2 * M_w) := by
          congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal (hw_int.const_mul (B_F ^ 2))
            ((ae_restrict_mem hI).mono fun s hs => mul_nonneg (sq_nonneg B_F) (hw_pos s hs).le),
            integral_const_mul]
      _ = ENNReal.ofReal ((B_F * M_w) ^ 2) := by
          rw [← ENNReal.ofReal_mul hMw_nn]; congr 1; ring
  have hne : (∑' j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_l
  have hsumm : IsHS hS T :=
    (ENNReal.summable_toReal hne).congr fun j => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm] at htsum_l
  have hsq_le : hsNormSq hS T ≤ (B_F * M_w) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp htsum_l
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (mul_nonneg hBF hMw_nn))

/-- Exact integrability and value of `∫_0^{1/2} (√s)⁻¹ ds = √2` and integrability on `(0, 1]`. -/
theorem integrableOn_inv_sqrt_Ioc {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc 0 a) := by
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hi
  refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioc
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]

theorem integral_inv_sqrt_Ioc_half :
    (∫ s in Ioc (0 : ℝ) (1 / 2), (Real.sqrt s)⁻¹) = Real.sqrt 2 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (f := fun s : ℝ => 2 * Real.sqrt s) (f' := fun s : ℝ => (Real.sqrt s)⁻¹)
    (by fun_prop : Continuous (fun s : ℝ => 2 * Real.sqrt s)).continuousOn
    (fun s hs => by
      have h1 := (Real.hasDerivAt_sqrt hs.1.ne').const_mul (2 : ℝ)
      refine h1.congr_deriv ?_; ring)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (integrableOn_inv_sqrt_Ioc (by norm_num)))
  rw [hftc, Real.sqrt_zero, mul_zero, sub_zero]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith

/-! ## Section 2: Time continuity, uniform `[δ₀, 1]` bounds, and exact mode Duhamel on `(0, 1]` -/

/-- Continuity in `s ∈ Ioi 0` of `cGauss d (s * α') z`. -/
theorem continuousOn_cGauss_time (d : ℕ) {α' : ℂ} (hα : 0 < α'.re) (z : V d) :
    ContinuousOn (fun s : ℝ => cGauss d ((s : ℂ) * α') z) (Ioi 0) := fun _s hs =>
  (cGauss_hasDerivAt_time d hα hs z).continuousAt.continuousWithinAt

/-- Continuity in `s ∈ Ioi 0` of `α' * lap (cGauss d (s * α')) z`. -/
theorem continuousOn_cGauss_lap_time (d : ℕ) {α' : ℂ} (hα : 0 < α'.re) (z : V d) :
    ContinuousOn (fun s : ℝ => α' * lap (cGauss d ((s : ℂ) * α')) z) (Ioi 0) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have heq : EqOn (fun s : ℝ => α' * lap (cGauss d ((s : ℂ) * α')) z)
      (fun s : ℝ => (-(d : ℂ) / (2 * (s : ℂ)) + ((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α')) *
        cGauss d ((s : ℂ) * α') z) (Ioi 0) := fun s hs => by
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'
    dsimp only; rw [cGauss_lap d (mul_ne_zero hs0 hα0) z]; field_simp [hs0, hα0]
  refine ContinuousOn.congr ?_ heq
  have h1 : ContinuousOn (fun s : ℝ => -(d : ℂ) / (2 * (s : ℂ))) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun s hs =>
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne')
  have h2 : ContinuousOn (fun s : ℝ => ((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α')) (Ioi 0) :=
    continuousOn_const.div ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2)).mul continuousOn_const)
      fun s hs => mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'))) hα0
  exact (h1.add h2).mul (continuousOn_cGauss_time d hα z)

/-- Continuity in `s ∈ Ioi 0` of `heatParamBase`, `heatParamBaseDt`, `heatParamLift`, `heatParamLiftDt`,
and `heatParamResCut`! -/
theorem continuousOn_heatParamBase_and_Dt_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (x y : V (n + 1)) :
    ContinuousOn (fun s : ℝ => heatParamBase G α' s x y) (Ioi 0) ∧
    ContinuousOn (fun s : ℝ => heatParamBaseDt G α' s x y) (Ioi 0) := by
  constructor
  · unfold heatParamBase
    exact (continuousOn_const.mul (continuousOn_cGauss_time (n + 1) hα (y - x))).add
      (continuousOn_const.mul (continuousOn_cGauss_time (n + 1) hα (y - reflectPt Ω x)))
  · unfold heatParamBaseDt
    exact (continuousOn_const.mul (continuousOn_cGauss_lap_time (n + 1) hα (y - x))).add
      (continuousOn_const.mul (continuousOn_cGauss_lap_time (n + 1) hα (y - reflectPt Ω x)))

/-- Continuity in `s ∈ Ioi 0` of `partTraceVal Ω D (heatParamBaseDt G α' s x) z`. -/
theorem continuousOn_partTraceVal_baseDt_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (x z : V (n + 1)) :
    ContinuousOn (fun s : ℝ => partTraceVal Ω D (heatParamBaseDt G α' s x) z) (Ioi 0) := by
  unfold partTraceVal
  split_ifs
  · exact (continuousOn_heatParamBase_and_Dt_time G hα x z).2
  · have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
    let c1 : Func (n + 1) := fun w => ((locBump G (w - x) : ℝ) : ℂ)
    let c2 : Func (n + 1) := fun w => ((colBump G (sd Ω x) * locBump G (w - x) * partSign D (retract Ω x) : ℝ) : ℂ)
    have hc1_cd : ContDiff ℝ ∞ c1 :=
      Complex.ofRealCLM.contDiff.comp ((locBump G).contDiff.comp (contDiff_id.sub contDiff_const))
    have hc2_cd : ContDiff ℝ ∞ c2 := by
      have heq : c2 = fun w => ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) * c1 w := by
        ext w; dsimp only [c1, c2]; push_cast; ring
      rw [heq]; exact contDiff_const.mul hc1_cd
    let ν : V (n + 1) := normal Ω z
    have hform : EqOn (fun s : ℝ => fderiv ℝ (heatParamBaseDt G α' s x) z ν)
        (fun s : ℝ =>
          (fderiv ℝ c1 z ν * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) +
            c1 z * fderiv ℝ (fun w => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (w - x)) z ν) +
          (fderiv ℝ c2 z ν * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) +
            c2 z * fderiv ℝ (fun w => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (w - reflectPt Ω x)) z ν)) (Ioi 0) := by
      intro s _
      have hlg : ContDiff ℝ ∞ (fun w : V (n + 1) => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) w) :=
        contDiff_const.mul (smooth_lap (cGauss_contDiff (n + 1) ((s : ℂ) * α')))
      have hd1 := (hc1_cd.differentiable (by simp) z).hasFDerivAt.mul
        ((hlg.comp (contDiff_id.sub (contDiff_const (c := x)))).differentiable (by simp) z).hasFDerivAt
      have hd2 := (hc2_cd.differentiable (by simp) z).hasFDerivAt.mul
        ((hlg.comp (contDiff_id.sub (contDiff_const (c := reflectPt Ω x)))).differentiable (by simp) z).hasFDerivAt
      have htot : HasFDerivAt (heatParamBaseDt G α' s x) _ z := hd1.add hd2
      dsimp only
      rw [htot.fderiv]
      change (c1 z * fderiv ℝ (fun w => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (w - x)) z ν +
          (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) * fderiv ℝ c1 z ν) +
        (c2 z * fderiv ℝ (fun w => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (w - reflectPt Ω x)) z ν +
          (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) * fderiv ℝ c2 z ν) = _
      ring
    have hcont_fl : ∀ p : V (n + 1),
        ContinuousOn (fun s : ℝ => fderiv ℝ (fun w => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (w - p)) z ν) (Ioi 0) := by
      intro p
      refine ContinuousOn.congr ?_ (fun s hs => cGauss_lap_fderiv_vec_eq hα hs p z ν)
      have hc1 : ContinuousOn (fun s : ℝ => (1 + ((n + 1 : ℕ) : ℂ) / 2) / (2 * (s : ℂ) ^ 2 * α')) (Ioi 0) :=
        continuousOn_const.div ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2)).mul continuousOn_const)
          fun s hs => mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'))) hα0
      have hc2 : ContinuousOn (fun s : ℝ => (1 : ℂ) / (8 * (s : ℂ) ^ 3 * α' ^ 2)) (Ioi 0) :=
        continuousOn_const.div ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 3)).mul continuousOn_const)
          fun s hs => mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'))) (pow_ne_zero 2 hα0)
      exact ((hc1.mul continuousOn_const).sub ((hc2.mul continuousOn_const).mul continuousOn_const)).mul
        (continuousOn_cGauss_time (n + 1) hα (z - p))
    refine ContinuousOn.congr ?_ hform
    exact ((continuousOn_const.mul (continuousOn_cGauss_lap_time (n + 1) hα (z - x))).add
        (continuousOn_const.mul (hcont_fl x))).add
      ((continuousOn_const.mul (continuousOn_cGauss_lap_time (n + 1) hα (z - reflectPt Ω x))).add
        (continuousOn_const.mul (hcont_fl (reflectPt Ω x))))

/-- Continuity in `s ∈ Ioi 0` of `heatParamLift`, `heatParamLiftDt`, `heatParam`, and `heatParamResCut`! -/
theorem continuousOn_heatParamLift_and_Dt_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (x y : V (n + 1)) :
    ContinuousOn (fun s : ℝ => heatParamLift G α' s x y) (Ioi 0) ∧
    ContinuousOn (fun s : ℝ => heatParamLiftDt G α' s x y) (Ioi 0) := by
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have hw_cont : ContinuousOn (scaleW α') (Ioi 0) :=
    (continuous_const.mul Real.continuous_sqrt |>.mul continuous_const).continuousOn
  have hw_ne : ∀ s ∈ Ioi (0 : ℝ), scaleW α' s ≠ 0 := fun s hs => (scaleW_pos hα hs).ne'
  have harg_cont : ContinuousOn (fun s : ℝ => sd Ω y / scaleW α' s) (Ioi 0) :=
    continuousOn_const.div hw_cont hw_ne
  have hb_cont : ContinuousOn (fun s : ℝ => unitCollarBump (sd Ω y / scaleW α' s)) (Ioi 0) :=
    unitCollarBump.continuous.comp_continuousOn harg_cont
  have hη_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
  have hdb_cont : ContinuousOn (fun s : ℝ => deriv unitCollarBump (sd Ω y / scaleW α' s)) (Ioi 0) :=
    (hη_cd.continuous_deriv (by simp)).comp_continuousOn harg_cont
  have htr0_cont : ContinuousOn (fun s : ℝ => partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y)) (Ioi 0) :=
    fun s hs => (partTraceVal_heatParamBase_hasDerivAt_time G hα hs x (retract Ω y)).continuousAt.continuousWithinAt
  have htr1_cont : ContinuousOn (fun s : ℝ => partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)) (Ioi 0) :=
    continuousOn_partTraceVal_baseDt_time G hα x (retract Ω y)
  have hkill_b : ∀ s ∈ Ioi (0 : ℝ), ¬ |sd Ω y| < scaleW α' s →
      unitCollarBump (sd Ω y / scaleW α' s) = 0 ∧ deriv unitCollarBump (sd Ω y / scaleW α' s) = 0 := by
    intro s hs hge
    have hwp : 0 < scaleW α' s := scaleW_pos hα hs
    have hgt : (1 / 2 : ℝ) < |sd Ω y / scaleW α' s| := by
      rw [abs_div, abs_of_pos hwp, lt_div_iff₀ hwp]; linarith [not_lt.mp hge]
    have hev : (unitCollarBump : ℝ → ℝ) =ᶠ[𝓝 (sd Ω y / scaleW α' s)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with r hr
      exact unitCollarBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hr.le)
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; simp⟩
  constructor
  · have heq : EqOn (fun s : ℝ => heatParamLift G α' s x y)
        (fun s : ℝ => liftPartWeight Ω D (scaleW α' s) y *
          partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y)) (Ioi 0) := fun s hs => by
      dsimp only; unfold heatParamLift liftPartition
      split_ifs with hlt
      · rfl
      · have hb0 := (hkill_b s hs hlt).1
        unfold liftPartWeight; split_ifs <;> simp [hb0]
    refine ContinuousOn.congr ?_ heq
    have hwt_cont : ContinuousOn (fun s : ℝ => liftPartWeight Ω D (scaleW α' s) y) (Ioi 0) := by
      unfold liftPartWeight
      split_ifs
      · exact Complex.continuous_ofReal.comp_continuousOn hb_cont
      · exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hb_cont)
    exact hwt_cont.mul htr0_cont
  · let dtB : ℝ → ℝ := fun s =>
      -((sd Ω y * (gaussLen α' / Real.sqrt s)) / scaleW α' s ^ 2) * deriv unitCollarBump (sd Ω y / scaleW α' s)
    have hdtB_cont : ContinuousOn dtB (Ioi 0) := by
      have hnum : ContinuousOn (fun s : ℝ => sd Ω y * (gaussLen α' / Real.sqrt s)) (Ioi 0) :=
        continuousOn_const.mul (continuousOn_const.div Real.continuous_sqrt.continuousOn
          fun s hs => (Real.sqrt_pos.mpr hs).ne')
      exact ((hnum.div (hw_cont.pow 2) fun s hs => pow_ne_zero 2 (hw_ne s hs)).neg).mul hdb_cont
    have heq : EqOn (fun s : ℝ => heatParamLiftDt G α' s x y)
        (fun s : ℝ =>
          if retract Ω y ∈ D then
            ((dtB s : ℝ) : ℂ) * partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y) +
            ((unitCollarBump (sd Ω y / scaleW α' s) : ℝ) : ℂ) * partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)
          else
            (((-sd Ω y) * dtB s : ℝ) : ℂ) * partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y) +
            (((-sd Ω y) * unitCollarBump (sd Ω y / scaleW α' s) : ℝ) : ℂ) * partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)) (Ioi 0) := by
      intro s hs
      dsimp only; unfold heatParamLiftDt
      by_cases hlt : |sd Ω y| < scaleW α' s
      · simp only [hlt, ↓reduceIte]; rfl
      · obtain ⟨hb0, hdb0⟩ := hkill_b s hs hlt
        simp only [hlt, ↓reduceIte]
        dsimp only [dtB]; split_ifs <;> simp [hb0, hdb0]
    refine ContinuousOn.congr ?_ heq
    split_ifs
    · exact ((Complex.continuous_ofReal.comp_continuousOn hdtB_cont).mul htr0_cont).add
        ((Complex.continuous_ofReal.comp_continuousOn hb_cont).mul htr1_cont)
    · exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hdtB_cont)).mul htr0_cont).add
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hb_cont)).mul htr1_cont)

/-- Continuity in `s ∈ Ioi 0` of `heatParamResCut G α' s x y`. -/
theorem continuousOn_heatParamResCut_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (x y : V (n + 1)) :
    ContinuousOn (fun s : ℝ => heatParamResCut G α' s x y) (Ioi 0) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  let c1 : Func (n + 1) := fun w => ((locBump G (w - x) : ℝ) : ℂ)
  let c2 : Func (n + 1) := fun w => ((colBump G (sd Ω x) * locBump G (w - x) * partSign D (retract Ω x) : ℝ) : ℂ)
  have hc1_cd : ContDiff ℝ ∞ c1 :=
    Complex.ofRealCLM.contDiff.comp ((locBump G).contDiff.comp (contDiff_id.sub contDiff_const))
  have hc2_cd : ContDiff ℝ ∞ c2 := by
    have heq : c2 = fun w => ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) * c1 w := by
      ext w; dsimp only [c1, c2]; push_cast; ring
    rw [heq]; exact contDiff_const.mul hc1_cd
  have hlap_term : ∀ (c : Func (n + 1)) (p : V (n + 1)), ContDiff ℝ ∞ c →
      ContinuousOn (fun s : ℝ => lap (fun z => c z * cGauss (n + 1) ((s : ℂ) * α') (z - p)) y) (Ioi 0) := by
    intro c p hc
    have heq : EqOn (fun s : ℝ => lap (fun z => c z * cGauss (n + 1) ((s : ℂ) * α') (z - p)) y)
        (fun s : ℝ =>
          c y * lap (cGauss (n + 1) ((s : ℂ) * α')) (y - p) +
          2 * (∑ i : Fin (n + 1), partialAt i c y * (-(((y - p) i : ℝ) : ℂ) / (2 * ((s : ℂ) * α')) *
            cGauss (n + 1) ((s : ℂ) * α') (y - p))) +
          lap c y * cGauss (n + 1) ((s : ℂ) * α') (y - p)) (Ioi 0) := fun s hs => by
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'
      have hcg0 : ContDiff ℝ ∞ (cGauss (n + 1) ((s : ℂ) * α')) := cGauss_contDiff (n + 1) ((s : ℂ) * α')
      have hcg : ContDiff ℝ ∞ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) :=
        hcg0.comp (contDiff_id.sub (contDiff_const (c := p)))
      dsimp only; rw [lap_mul_eq hc hcg y]
      have hpar : ∀ i : Fin (n + 1),
          partialAt i (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y =
            -(((y - p) i : ℝ) : ℂ) / (2 * ((s : ℂ) * α')) * cGauss (n + 1) ((s : ℂ) * α') (y - p) := fun i => by
        unfold partialAt
        have hcomp := (hcg0.differentiable (by simp) (y - p)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const p)
        change fderiv ℝ (cGauss (n + 1) ((s : ℂ) * α') ∘ fun w => id w - p) y (axis i) = _
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        exact cGauss_partialAt (n + 1) (mul_ne_zero hs0 hα0) (y - p) i
      have hlap_sh : lap (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y =
          lap (cGauss (n + 1) ((s : ℂ) * α')) (y - p) := by
        rw [lap_eq_sum_partialAt hcg y, lap_eq_sum_partialAt hcg0 (y - p)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : partialAt i (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) =
            fun z => partialAt i (cGauss (n + 1) ((s : ℂ) * α')) (z - p) := by
          ext z; unfold partialAt
          have hcomp := (hcg0.differentiable (by simp) (z - p)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).sub_const p)
          change fderiv ℝ (cGauss (n + 1) ((s : ℂ) * α') ∘ fun w => id w - p) z (axis i) = _
          rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        rw [h1]
        have hp_cd : ContDiff ℝ ∞ (partialAt i (cGauss (n + 1) ((s : ℂ) * α'))) :=
          (hcg0.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
        unfold partialAt
        have hcomp := (hp_cd.differentiable (by simp) (y - p)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
        change fderiv ℝ (partialAt i (cGauss (n + 1) ((s : ℂ) * α')) ∘ fun w => id w - p) y (axis i) = _
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; rfl
      rw [hlap_sh]; simp_rw [hpar]
    refine ContinuousOn.congr ?_ heq
    have hlap_c : ContinuousOn (fun s : ℝ => lap (cGauss (n + 1) ((s : ℂ) * α')) (y - p)) (Ioi 0) := by
      have h1 := (continuousOn_cGauss_lap_time (n + 1) hα (y - p)).const_mul α'⁻¹
      refine h1.congr fun s _ => ?_; simp [hα0]
    have hsum_c : ContinuousOn (fun s : ℝ => ∑ i : Fin (n + 1), partialAt i c y *
        (-(((y - p) i : ℝ) : ℂ) / (2 * ((s : ℂ) * α')) * cGauss (n + 1) ((s : ℂ) * α') (y - p))) (Ioi 0) := by
      have hterm : ∀ i : Fin (n + 1), ContinuousOn (fun s : ℝ => partialAt i c y *
          (-(((y - p) i : ℝ) : ℂ) / (2 * ((s : ℂ) * α')) * cGauss (n + 1) ((s : ℂ) * α') (y - p))) (Ioi 0) := fun i =>
        continuousOn_const.mul ((continuousOn_const.div
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          fun s hs => mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne') hα0)).mul
          (continuousOn_cGauss_time (n + 1) hα (y - p)))
      refine Finset.induction_on (Finset.univ : Finset (Fin (n + 1))) ?_ (fun a s ha ih => ?_)
      · simpa using continuousOn_const
      · simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
    exact ((continuousOn_const.mul hlap_c).add (continuousOn_const.mul hsum_c)).add
      (continuousOn_const.mul (continuousOn_cGauss_time (n + 1) hα (y - p)))
  have hlap_base : ContinuousOn (fun s : ℝ => lap (heatParamBase G α' s x) y) (Ioi 0) := by
    have heq : EqOn (fun s : ℝ => lap (heatParamBase G α' s x) y)
        (fun s : ℝ => lap (fun z => c1 z * cGauss (n + 1) ((s : ℂ) * α') (z - x)) y +
          lap (fun z => c2 z * cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y) (Ioi 0) := fun s _ => by
      have h1 : ContDiff ℝ ∞ (fun z => c1 z * cGauss (n + 1) ((s : ℂ) * α') (z - x)) :=
        hc1_cd.mul ((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub (contDiff_const (c := x))))
      have h2 : ContDiff ℝ ∞ (fun z => c2 z * cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) :=
        hc2_cd.mul ((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub (contDiff_const (c := reflectPt Ω x))))
      dsimp only
      change lap (fun z => c1 z * cGauss (n + 1) ((s : ℂ) * α') (z - x) +
        c2 z * cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y = _
      rw [lap_eq_sum_partialAt (h1.add h2) y, lap_eq_sum_partialAt h1 y, lap_eq_sum_partialAt h2 y,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp1 : ∀ z, partialAt i (fun w => c1 w * cGauss (n + 1) ((s : ℂ) * α') (w - x) +
          c2 w * cGauss (n + 1) ((s : ℂ) * α') (w - reflectPt Ω x)) z =
          partialAt i (fun w => c1 w * cGauss (n + 1) ((s : ℂ) * α') (w - x)) z +
          partialAt i (fun w => c2 w * cGauss (n + 1) ((s : ℂ) * α') (w - reflectPt Ω x)) z := fun z => by
        unfold partialAt
        have hd := (h1.differentiable (by simp) z).hasFDerivAt.fun_add (h2.differentiable (by simp) z).hasFDerivAt
        rw [hd.fderiv]; rfl
      have hfun : partialAt i (fun w => c1 w * cGauss (n + 1) ((s : ℂ) * α') (w - x) +
          c2 w * cGauss (n + 1) ((s : ℂ) * α') (w - reflectPt Ω x)) =
          fun z => partialAt i (fun w => c1 w * cGauss (n + 1) ((s : ℂ) * α') (w - x)) z +
            partialAt i (fun w => c2 w * cGauss (n + 1) ((s : ℂ) * α') (w - reflectPt Ω x)) z := funext hp1
      rw [hfun]
      have hp1_cd : ContDiff ℝ ∞ (partialAt i (fun w => c1 w * cGauss (n + 1) ((s : ℂ) * α') (w - x))) :=
        (h1.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
      have hp2_cd : ContDiff ℝ ∞ (partialAt i (fun w => c2 w * cGauss (n + 1) ((s : ℂ) * α') (w - reflectPt Ω x))) :=
        (h2.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
      unfold partialAt
      have hd := (hp1_cd.differentiable (by simp) y).hasFDerivAt.fun_add (hp2_cd.differentiable (by simp) y).hasFDerivAt
      change fderiv ℝ (fun z => partialAt i (fun w => c1 w * cGauss (n + 1) ((s : ℂ) * α') (w - x)) z +
        partialAt i (fun w => c2 w * cGauss (n + 1) ((s : ℂ) * α') (w - reflectPt Ω x)) z) y (axis i) = _
      rw [hd.fderiv]; rfl
    exact ContinuousOn.congr ((hlap_term c1 x hc1_cd).add (hlap_term c2 (reflectPt Ω x) hc2_cd)) heq
  unfold heatParamResCut
  exact (continuousOn_heatParamBase_and_Dt_time G hα x y).2.sub (continuousOn_const.mul hlap_base)

/-- Uniform pointwise bound on `heatParam` and `heatParamBaseDt - heatParamLiftDt` for `s ∈ [δ₀, 1]`
and `x, y ∈ Ω` (for fixed `α'` with `0 < α'.re` and `gaussLen α' ≤ G.r₁ / 8`, `0 < δ₀ ≤ 1`). -/
theorem exists_heatParam_unif_Icc_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc δ₀ 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖heatParam G α' s x y‖ ≤ M ∧ ‖heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y‖ ≤ M := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
  let R₁ : ℝ := max R 0 + 1
  have hR1_pos : 0 < R₁ := by dsimp only [R₁]; linarith [le_max_right R 0]
  have hmem_R : ∀ z ∈ closure Ω, ‖z‖ ≤ R₁ := fun z hz => by
    have h1 := closure_minimal hR isClosed_closedBall hz
    rw [mem_closedBall, dist_zero_right] at h1
    dsimp only [R₁]; linarith [le_max_left R 0]
  let D_max : ℝ := 2 * R₁ + 2 * G.r₁ + 1
  have hDmax_pos : 0 < D_max := by dsimp only [D_max]; have := G.hr₁; positivity
  let G_max : ℝ := (4 * Real.pi * (δ₀ * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  have hGmax_pos : 0 < G_max := by dsimp only [G_max]; positivity
  -- Bounds on cGauss, its fderiv, lap, and fderiv of lap for s ∈ [δ₀, 1] and ‖v‖ ≤ D_max!
  have hcG_bd : ∀ s ∈ Icc δ₀ 1, ∀ v : V (n + 1), ‖cGauss (n + 1) ((s : ℂ) * α') v‖ ≤ G_max := fun s hs v => by
    have hs_pos : 0 < s := lt_of_lt_of_le hδ₀ hs.1
    rw [norm_cGauss_scaled (n + 1) hα hs_pos]
    have hexp : Real.exp (-(‖v‖ ^ 2) / (4 * s * gaussLen α' ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by have := gaussLen_pos hα; positivity))
    have hpre : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤ G_max := by
      dsimp only [G_max]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.1 hαn.le) (by positivity))
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre
  let M_d1 : ℝ := (D_max / (2 * δ₀ * ‖α'‖)) * G_max
  let M_lap : ℝ := (((n + 1 : ℕ) : ℝ) / (2 * δ₀) + D_max ^ 2 / (4 * δ₀ ^ 2 * ‖α'‖)) * G_max
  let M_dlap : ℝ := ((1 + ((n + 1 : ℕ) : ℝ) / 2) * D_max / (2 * δ₀ ^ 2 * ‖α'‖) +
    D_max ^ 3 / (8 * δ₀ ^ 3 * ‖α'‖ ^ 2)) * G_max
  -- Bound on ‖fderiv (locBump G)‖ globally!
  have hloc_cd : ContDiff ℝ ∞ (locBump G : V (n + 1) → ℝ) := (locBump G).contDiff
  obtain ⟨Mloc₀, hMloc₀⟩ := (isCompact_closedBall (0 : V (n + 1)) (G.r₁ / 2)).exists_bound_of_continuousOn
    (hloc_cd.continuous_fderiv (by simp)).continuousOn
  let Mloc : ℝ := max Mloc₀ 0
  have hMloc_bd : ∀ z : V (n + 1), ‖fderiv ℝ (locBump G) z‖ ≤ Mloc := fun z => by
    by_cases hz : ‖z‖ ≤ G.r₁ / 2
    · exact (hMloc₀ z (by rw [mem_closedBall, dist_zero_right]; exact hz)).trans (le_max_left _ _)
    · have ho : IsOpen {w : V (n + 1) | G.r₁ / 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : (locBump G : V (n + 1) → ℝ) =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.Eventually.mono (ho.mem_nhds (not_le.mp hz)) fun w hw =>
          (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact hw.le)
      rw [hev.fderiv_eq]; simp; exact le_max_right _ _
  -- Bound on |deriv unitCollarBump| on [-1, 1]!
  have hη_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
  obtain ⟨Bd₀, hBd₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
    (hη_cd.continuous_deriv (by simp)).continuousOn
  let B_d : ℝ := max Bd₀ 1
  have hBd_pos : 0 < B_d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Helper: bound for heatParamBase and heatParamBaseDt and their fderivs at any (s, x, z) with x ∈ Ω, z ∈ closure Ω!
  let M_b0 : ℝ := 2 * G_max
  let M_b1 : ℝ := 2 * (M_d1 + Mloc * G_max)
  let M_dt0 : ℝ := 2 * M_lap
  let M_dt1 : ℝ := 2 * (M_dlap + Mloc * M_lap)
  have htr_bd : ∀ s ∈ Icc δ₀ 1, ∀ x ∈ Ω, ∀ z ∈ closure Ω,
      ‖heatParamBase G α' s x z‖ ≤ M_b0 ∧
      ‖heatParamBaseDt G α' s x z‖ ≤ M_dt0 ∧
      (z ∈ frontier Ω → ‖partTraceVal Ω D (heatParamBase G α' s x) z‖ ≤ max M_b0 M_b1 ∧
        ‖partTraceVal Ω D (heatParamBaseDt G α' s x) z‖ ≤ max M_dt0 M_dt1) := by
    intro s hs x hx z hz
    have hs_pos : 0 < s := lt_of_lt_of_le hδ₀ hs.1
    have hzx : ‖z - x‖ ≤ D_max := by
      have := (norm_sub_le z x).trans (add_le_add (hmem_R z hz) (hmem_R x (subset_closure hx)))
      dsimp only [D_max]; linarith [G.hr₁]
    have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
    have hcoef2_le : ∀ w : V (n + 1), |colBump G (sd Ω x) * locBump G (w - x) * partSign D (retract Ω x)| ≤ 1 := fun w => by
      rw [abs_mul, abs_mul, abs_of_nonneg (colBump G).nonneg, abs_of_nonneg (locBump G).nonneg]
      have hps : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
      have h1 : colBump G (sd Ω x) * locBump G (w - x) ≤ 1 :=
        (mul_le_mul (colBump G).le_one (locBump G).le_one (locBump G).nonneg zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h1 hps (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hcol_le1 : |colBump G (sd Ω x) * partSign D (retract Ω x)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (colBump G).nonneg]
      have hps : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
      exact (mul_le_mul (colBump G).le_one hps (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hdist_ref : sd Ω x ≤ G.r₁ / 2 → ‖z - reflectPt Ω x‖ ≤ D_max := fun hsd_le => by
      have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
      have hsub : z - reflectPt Ω x = (z - x) - (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg (by positivity)]
      have := (norm_sub_le z x).trans (add_le_add (hmem_R z hz) (hmem_R x (subset_closure hx)))
      dsimp only [D_max]; linarith
    have hlap_pt : ∀ v : V (n + 1), ‖v‖ ≤ D_max → ‖α' * lap (cGauss (n + 1) ((s : ℂ) * α')) v‖ ≤ M_lap := fun v hv => by
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      rw [cGauss_lap (n + 1) (mul_ne_zero hs0 hα0) v,
        show α' * (((( -((n + 1 : ℕ) : ℂ) / (2 * ((s : ℂ) * α')) + ((‖v‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α') ^ 2)) *
          cGauss (n + 1) ((s : ℂ) * α') v))) =
          (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + ((‖v‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α')) *
            cGauss (n + 1) ((s : ℂ) * α') v by field_simp [hs0, hα0], norm_mul]
      refine mul_le_mul ?_ (hcG_bd s hs v) (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith [hs.1])
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul,
          Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀.le hs.1 2) zero_le_four) hαn.le)
    have hfd_cG : ∀ (p : V (n + 1)) (ν : V (n + 1)), ‖z - p‖ ≤ D_max → ‖ν‖ = 1 →
        ‖fderiv ℝ (fun w => cGauss (n + 1) ((s : ℂ) * α') (w - p)) z ν‖ ≤ M_d1 := fun p ν hp hν => by
      rw [cGauss_fderiv_vec_eq hα hs_pos p z ν, norm_mul, norm_div, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      refine mul_le_mul ?_ (hcG_bd s hs (z - p)) (norm_nonneg _) (by positivity)
      have hip : |⟪z - p, ν⟫| ≤ D_max := by
        calc |⟪z - p, ν⟫| ≤ ‖z - p‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ = ‖z - p‖ := by rw [hν, mul_one]
          _ ≤ D_max := hp
      exact div_le_div₀ hDmax_pos.le hip (by positivity) (by nlinarith [hs.1, hαn])
    have hfd_lap : ∀ (p : V (n + 1)) (ν : V (n + 1)), ‖z - p‖ ≤ D_max → ‖ν‖ = 1 →
        ‖fderiv ℝ (fun w => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (w - p)) z ν‖ ≤ M_dlap := fun p ν hp hν => by
      rw [cGauss_lap_fderiv_vec_eq hα hs_pos p z ν, norm_mul]
      refine mul_le_mul ?_ (hcG_bd s hs (z - p)) (norm_nonneg _) (by positivity)
      have hip : |⟪z - p, ν⟫| ≤ D_max := by
        calc |⟪z - p, ν⟫| ≤ ‖z - p‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ = ‖z - p‖ := by rw [hν, mul_one]
          _ ≤ D_max := hp
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_ofNat,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          show ‖(1 : ℂ) + ((n + 1 : ℕ) : ℂ) / 2‖ = 1 + ((n + 1 : ℕ) : ℝ) / 2 by
            have : (1 : ℂ) + ((n + 1 : ℕ) : ℂ) / 2 = (((1 + ((n + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)], div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hip (by positivity)) (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀.le hs.1 2) zero_le_two) hαn.le)
      · rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le, one_div_mul_eq_div, div_mul_eq_mul_div]
        have hnum : |⟪z - p, ν⟫| * ‖z - p‖ ^ 2 ≤ D_max ^ 3 := by
          calc |⟪z - p, ν⟫| * ‖z - p‖ ^ 2 ≤ D_max * D_max ^ 2 :=
                mul_le_mul hip (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _) hDmax_pos.le
            _ = D_max ^ 3 := by ring
        exact div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀.le hs.1 3) (by norm_num)) (sq_nonneg ‖α'‖))
    have hb0 : ‖heatParamBase G α' s x z‖ ≤ M_b0 := by
      unfold heatParamBase
      refine (norm_add_le _ _).trans ?_
      have t1 : ‖((locBump G (z - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (z - x)‖ ≤ G_max := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
        exact (mul_le_mul (locBump G).le_one (hcG_bd s hs (z - x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have t2 : ‖((colBump G (sd Ω x) * locBump G (z - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
            cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)‖ ≤ G_max := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hcoef2_le z) (hcG_bd s hs (z - reflectPt Ω x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      dsimp only [M_b0]; linarith
    have hdt0 : ‖heatParamBaseDt G α' s x z‖ ≤ M_dt0 := by
      unfold heatParamBaseDt
      refine (norm_add_le _ _).trans ?_
      have t1 : ‖((locBump G (z - x) : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x))‖ ≤ M_lap := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
        exact (mul_le_mul (locBump G).le_one (hlap_pt (z - x) hzx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have t2 : ‖((colBump G (sd Ω x) * locBump G (z - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
            (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x))‖ ≤ M_lap := by
        by_cases hsd_le : sd Ω x ≤ G.r₁ / 2
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hcoef2_le z) (hlap_pt (z - reflectPt Ω x) (hdist_ref hsd_le)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · have hb : colBump G (sd Ω x) = 0 :=
            (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact (not_le.mp hsd_le).le)
          simp [hb]; positivity
      dsimp only [M_dt0]; linarith
    refine ⟨hb0, hdt0, fun hz_fr => ?_⟩
    have hν : ‖normal Ω z‖ = 1 := normal_norm hΩ hz_fr
    have hprod_fd : ∀ (f₁ f₂ : Func (n + 1)) (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
        ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
        ‖f₁ z‖ ≤ A₀ → ‖fderiv ℝ f₁ z (normal Ω z)‖ ≤ A₁ →
        (sd Ω x ≤ G.r₁ / 2 → ‖f₂ z‖ ≤ A₀ ∧ ‖fderiv ℝ f₂ z (normal Ω z)‖ ≤ A₁) →
        ‖fderiv ℝ (fun w => ((locBump G (w - x) : ℝ) : ℂ) * f₁ w +
          ((colBump G (sd Ω x) * locBump G (w - x) * partSign D (retract Ω x) : ℝ) : ℂ) * f₂ w) z (normal Ω z)‖ ≤
          2 * (A₁ + Mloc * A₀) := by
      intro f₁ f₂ A₀ A₁ hA0 hA1 hf1 hf2 hf10 hf11 hf2_bd
      let c1 : Func (n + 1) := fun w => ((locBump G (w - x) : ℝ) : ℂ)
      have hc1_d : HasFDerivAt c1 (Complex.ofRealCLM.comp (fderiv ℝ (locBump G) (z - x))) z := by
        have h1 := (hloc_cd.differentiable (by simp) (z - x)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
        exact (Complex.ofRealCLM.hasFDerivAt.comp z h1).congr_fderiv (by ext v; simp)
      have hdc1_le : ‖Complex.ofRealCLM (fderiv ℝ (locBump G) (z - x) (normal Ω z))‖ ≤ Mloc := by
        rw [Complex.ofRealCLM_apply, Complex.norm_real]
        calc ‖fderiv ℝ (locBump G) (z - x) (normal Ω z)‖
            ≤ ‖fderiv ℝ (locBump G) (z - x)‖ * ‖normal Ω z‖ := (fderiv ℝ (locBump G) (z - x)).le_opNorm _
          _ = ‖fderiv ℝ (locBump G) (z - x)‖ := by rw [hν, mul_one]
          _ ≤ Mloc := hMloc_bd (z - x)
      let k2 : ℂ := ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)
      have hrew : (fun w => ((locBump G (w - x) : ℝ) : ℂ) * f₁ w +
          ((colBump G (sd Ω x) * locBump G (w - x) * partSign D (retract Ω x) : ℝ) : ℂ) * f₂ w) =
          fun w => c1 w * f₁ w + k2 * (c1 w * f₂ w) := by
        ext w; dsimp only [c1, k2]; push_cast; ring
      rw [hrew]
      have hd1 := hc1_d.mul (hf1.differentiable (by simp) z).hasFDerivAt
      have hd2 := (hc1_d.mul (hf2.differentiable (by simp) z).hasFDerivAt).const_mul k2
      have htot : HasFDerivAt (fun w => c1 w * f₁ w + k2 * (c1 w * f₂ w)) _ z := hd1.add hd2
      rw [htot.fderiv]
      change ‖(c1 z * fderiv ℝ f₁ z (normal Ω z) + f₁ z * Complex.ofRealCLM (fderiv ℝ (locBump G) (z - x) (normal Ω z))) +
        k2 * (c1 z * fderiv ℝ f₂ z (normal Ω z) + f₂ z * Complex.ofRealCLM (fderiv ℝ (locBump G) (z - x) (normal Ω z)))‖ ≤ _
      have ht1 : ‖c1 z * fderiv ℝ f₁ z (normal Ω z) + f₁ z * Complex.ofRealCLM (fderiv ℝ (locBump G) (z - x) (normal Ω z))‖ ≤ A₁ + Mloc * A₀ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
          exact (mul_le_mul (locBump G).le_one hf11 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [norm_mul, mul_comm Mloc]
          exact mul_le_mul hf10 hdc1_le (norm_nonneg _) hA0
      have ht2 : ‖k2 * (c1 z * fderiv ℝ f₂ z (normal Ω z) + f₂ z * Complex.ofRealCLM (fderiv ℝ (locBump G) (z - x) (normal Ω z)))‖ ≤ A₁ + Mloc * A₀ := by
        by_cases hsd_le : sd Ω x ≤ G.r₁ / 2
        · rw [norm_mul]
          have hk2 : ‖k2‖ ≤ 1 := by dsimp only [k2]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hcol_le1
          have hin : ‖c1 z * fderiv ℝ f₂ z (normal Ω z) + f₂ z * Complex.ofRealCLM (fderiv ℝ (locBump G) (z - x) (normal Ω z))‖ ≤ A₁ + Mloc * A₀ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
              exact (mul_le_mul (locBump G).le_one (hf2_bd hsd_le).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            · rw [norm_mul, mul_comm Mloc]
              exact mul_le_mul (hf2_bd hsd_le).1 hdc1_le (norm_nonneg _) hA0
          exact (mul_le_mul hk2 hin (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · have hb : colBump G (sd Ω x) = 0 :=
            (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact (not_le.mp hsd_le).le)
          have hk0 : k2 = 0 := by simp [k2, hb]
          rw [hk0, zero_mul, norm_zero]
          have hMloc_nn : 0 ≤ Mloc := le_max_right _ _
          positivity
      exact (norm_add_le _ _).trans (by linarith)
    constructor
    · unfold partTraceVal; split_ifs
      · exact hb0.trans (le_max_left _ _)
      · refine (hprod_fd _ _ G_max M_d1 hGmax_pos.le (by positivity)
          ((cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const))
          ((cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const))
          (hcG_bd s hs (z - x)) (hfd_cG x (normal Ω z) hzx hν)
          (fun hsd_le => ⟨hcG_bd s hs (z - reflectPt Ω x), hfd_cG (reflectPt Ω x) (normal Ω z) (hdist_ref hsd_le) hν⟩)).trans
          (le_max_right _ _)
    · unfold partTraceVal; split_ifs
      · exact hdt0.trans (le_max_left _ _)
      · refine (hprod_fd _ _ M_lap M_dlap (by positivity) (by positivity)
          (contDiff_const.mul ((smooth_lap (cGauss_contDiff (n + 1) _)).comp (contDiff_id.sub contDiff_const)))
          (contDiff_const.mul ((smooth_lap (cGauss_contDiff (n + 1) _)).comp (contDiff_id.sub contDiff_const)))
          (hlap_pt (z - x) hzx) (hfd_lap x (normal Ω z) hzx hν)
          (fun hsd_le => ⟨hlap_pt (z - reflectPt Ω x) (hdist_ref hsd_le),
            hfd_lap (reflectPt Ω x) (normal Ω z) (hdist_ref hsd_le) hν⟩)).trans
          (le_max_right _ _)
  let T₀ : ℝ := max M_b0 M_b1
  let T₁ : ℝ := max M_dt0 M_dt1
  have hT0_nn : 0 ≤ T₀ := (by positivity : 0 ≤ M_b0).trans (le_max_left _ _)
  have hT1_nn : 0 ≤ T₁ := (by positivity : 0 ≤ M_dt0).trans (le_max_left _ _)
  let M : ℝ := max (M_b0 + (1 + G.r_c) * T₀) (M_dt0 + (1 + G.r_c) * (B_d * δ₀⁻¹ * T₀ + T₁))
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ M_b0 + (1 + G.r_c) * T₀ := by have := G.hr_c; positivity
    exact this.trans (le_max_left _ _)
  refine ⟨M, hM_nn, fun s hs x hx y hy => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hδ₀ hs.1
  have hw_pos : 0 < scaleW α' s := scaleW_pos hα hs_pos
  have hwr : scaleW α' s ≤ G.r_c := scaleW_le_rc G hα hL hs.2
  have hbase_bd := htr_bd s hs x hx y (subset_closure hy)
  have hlift_bd : ‖heatParamLift G α' s x y‖ ≤ (1 + G.r_c) * T₀ := by
    unfold heatParamLift liftPartition
    split_ifs with hlt
    · have hret_fr : retract Ω y ∈ frontier Ω := (G.hcol y (lt_of_lt_of_le hlt hwr).le).2.2
      have htr := (htr_bd s hs x hx (retract Ω y) (frontier_subset_closure hret_fr)).2.2 hret_fr
      rw [norm_mul]
      have hwt : ‖liftPartWeight Ω D (scaleW α' s) y‖ ≤ 1 + G.r_c := by
        unfold liftPartWeight; split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg unitCollarBump.nonneg]
          linarith [unitCollarBump.le_one (x := sd Ω y / scaleW α' s), G.hr_c]
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg unitCollarBump.nonneg]
          have h1 : |sd Ω y| * unitCollarBump (sd Ω y / scaleW α' s) ≤ G.r_c * 1 :=
            mul_le_mul (lt_of_lt_of_le hlt hwr).le unitCollarBump.le_one unitCollarBump.nonneg G.hr_c.le
          linarith
      exact mul_le_mul hwt htr.1 (norm_nonneg _) (by have := G.hr_c; positivity)
    · rw [norm_zero]; have := G.hr_c; positivity
  have hliftDt_bd : ‖heatParamLiftDt G α' s x y‖ ≤ (1 + G.r_c) * (B_d * δ₀⁻¹ * T₀ + T₁) := by
    unfold heatParamLiftDt
    by_cases hlt : |sd Ω y| < scaleW α' s
    · simp only [hlt, ↓reduceIte]
      have hret_fr : retract Ω y ∈ frontier Ω := (G.hcol y (lt_of_lt_of_le hlt hwr).le).2.2
      have htr := (htr_bd s hs x hx (retract Ω y) (frontier_subset_closure hret_fr)).2.2 hret_fr
      have harg_abs : |sd Ω y / scaleW α' s| ≤ 1 := by
        rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]; exact hlt.le
      have hdb_le : |deriv unitCollarBump (sd Ω y / scaleW α' s)| ≤ B_d :=
        (hBd₀ _ (abs_le.mp harg_abs)).trans (le_max_left _ _)
      have hdtB_le : |-(sd Ω y * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2) *
          deriv unitCollarBump (sd Ω y / scaleW α' s)| ≤ B_d * δ₀⁻¹ := by
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hw_pos),
          abs_of_pos (div_pos (gaussLen_pos hα) (Real.sqrt_pos.mpr hs_pos))]
        have h1 : |sd Ω y| * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2 ≤ s⁻¹ := by
          have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
          calc |sd Ω y| * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2
              ≤ scaleW α' s * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le (by positivity)) (sq_nonneg _)
            _ = (2 * s)⁻¹ := by
                unfold scaleW
                have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
                field_simp [(Real.sqrt_pos.mpr hs_pos).ne', hL_pos.ne', hs_pos.ne']
                linarith
            _ ≤ s⁻¹ := inv_anti₀ hs_pos (by linarith)
        have h2 : s⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ₀ hs.1
        calc _ ≤ δ₀⁻¹ * B_d := mul_le_mul (h1.trans h2) hdb_le (abs_nonneg _) (by positivity)
          _ = B_d * δ₀⁻¹ := mul_comm _ _
      have hb_le : |unitCollarBump (sd Ω y / scaleW α' s)| ≤ 1 := by
        rw [abs_of_nonneg unitCollarBump.nonneg]; exact unitCollarBump.le_one
      split_ifs
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have t1 := mul_le_mul hdtB_le htr.1 (norm_nonneg _) (by positivity)
        have t2 := mul_le_mul hb_le htr.2 (norm_nonneg _) zero_le_one
        have hsum : B_d * δ₀⁻¹ * T₀ + T₁ ≤ (1 + G.r_c) * (B_d * δ₀⁻¹ * T₀ + T₁) :=
          le_mul_of_one_le_left (by positivity) (by linarith [G.hr_c])
        linarith
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have heq1 : |-sd Ω y * (-(sd Ω y * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2) *
            deriv unitCollarBump (sd Ω y / scaleW α' s))| =
            |sd Ω y| * |-(sd Ω y * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2) *
              deriv unitCollarBump (sd Ω y / scaleW α' s)| := by rw [abs_mul, abs_neg]
        have heq2 : |-sd Ω y * unitCollarBump (sd Ω y / scaleW α' s)| =
            |sd Ω y| * |unitCollarBump (sd Ω y / scaleW α' s)| := by rw [abs_mul, abs_neg]
        rw [heq1, heq2]
        have hsd_rc : |sd Ω y| ≤ 1 + G.r_c := by linarith [lt_of_lt_of_le hlt hwr]
        have t1 : |sd Ω y| * |-(sd Ω y * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2) *
            deriv unitCollarBump (sd Ω y / scaleW α' s)| * ‖partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y)‖ ≤
            (1 + G.r_c) * (B_d * δ₀⁻¹ * T₀) := by
          have h1 := mul_le_mul (mul_le_mul hsd_rc hdtB_le (abs_nonneg _) (by linarith [G.hr_c])) htr.1 (norm_nonneg _) (by have := G.hr_c; positivity)
          linarith
        have t2 : |sd Ω y| * |unitCollarBump (sd Ω y / scaleW α' s)| *
            ‖partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)‖ ≤ (1 + G.r_c) * T₁ := by
          have h1 := mul_le_mul (mul_le_mul hsd_rc hb_le (abs_nonneg _) (by linarith [G.hr_c])) htr.2 (norm_nonneg _) (by have := G.hr_c; positivity)
          linarith
        linarith
    · simp only [hlt, ↓reduceIte, norm_zero]; have := G.hr_c; positivity
  refine ⟨?_, ?_⟩
  · unfold heatParam
    exact ((norm_sub_le _ _).trans (add_le_add hbase_bd.1 hlift_bd)).trans (le_max_left _ _)
  · exact ((norm_sub_le _ _).trans (add_le_add hbase_bd.2.1 hliftDt_bd)).trans (le_max_right _ _)

/-- Exact mode-by-mode complex heat Duhamel identity for `heatParam G α' s x` on `[δ₀, 1]` (`0 < δ₀ ≤ 1`),
using ONLY `MemLp (S.φ j).f 2 (dx Ω)` from `BasisFor Ω D 0 S`! -/
theorem duhamel_heatParam_mode_Icc {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) {x : V (n + 1)} (hx : x ∈ Ω) (j : ℕ) :
    pair Ω (heatParam G α' 1 x) (S.φ j).f -
      cHeatMul S (((1 - δ₀ : ℝ) : ℂ) * α') j * pair Ω (heatParam G α' δ₀ x) (S.φ j).f =
      ∫ s in Ioc δ₀ 1, cHeatMul S (((1 - s : ℝ) : ℂ) * α') j *
        pair Ω (heatParamRes G α' s x) (S.φ j).f := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_heatParam_unif_Icc_bound hΩ G hα hL hδ₀
  let φ : Func (n + 1) := (S.φ j).f
  have hφ_mem : MemLp φ 2 (dx Ω) := (hS.1 j).1.1.1
  have hφ_asm : AEStronglyMeasurable (fun y => conj (φ y)) (dx Ω) := hφ_mem.star.aestronglyMeasurable
  have hφ_int : Integrable (fun y => M * ‖φ y‖) (dx Ω) :=
    ((hφ_mem.integrable (by norm_num)).norm).const_mul M
  let u : ℝ → Func (n + 1) := fun s => heatParam G α' s x
  let ut : ℝ → Func (n + 1) := fun s y => heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y
  -- ContinuousOn of s ↦ pair Ω (u s) φ and s ↦ pair Ω (ut s) φ on Icc δ₀ 1!
  have hu_cont : ContinuousOn (fun s => pair Ω (u s) φ) (Icc δ₀ 1) := by
    unfold pair
    refine continuousOn_of_dominated (bound := fun y => M * ‖φ y‖) ?_ ?_ hφ_int ?_
    · intro s hs
      exact (heatParam_contDiff_y hΩ hD G hα hL (lt_of_lt_of_le hδ₀ hs.1) hs.2 x).continuous.aestronglyMeasurable.mul hφ_asm
    · intro s hs
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).1 (norm_nonneg _)
    · filter_upwards with y
      have h1 := (continuousOn_heatParamBase_and_Dt_time G hα x y).1.sub
        (continuousOn_heatParamLift_and_Dt_time G hα x y).1
      exact ((h1.mono (t := Icc δ₀ 1) fun s hs => lt_of_lt_of_le hδ₀ hs.1).mul continuousOn_const)
  have hut_cont : ContinuousOn (fun s => pair Ω (ut s) φ) (Icc δ₀ 1) := by
    unfold pair
    refine continuousOn_of_dominated (bound := fun y => M * ‖φ y‖) ?_ ?_ hφ_int ?_
    · intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hδ₀ hs.1
      have hm1 : Measurable (heatParamBaseDt G α' s x) :=
        measurable_slice_right (continuous_heatParamBaseDt_uncurry hΩ hD G α' s).measurable x
      have hm2 : Measurable (heatParamLiftDt G α' s x) :=
        measurable_slice_right (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hs_pos hs.2) x
      exact (hm1.sub hm2).aestronglyMeasurable.mul hφ_asm
    · intro s hs
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).2 (norm_nonneg _)
    · filter_upwards with y
      have h1 := (continuousOn_heatParamBase_and_Dt_time G hα x y).2.sub
        (continuousOn_heatParamLift_and_Dt_time G hα x y).2
      exact ((h1.mono (t := Icc δ₀ 1) fun s hs => lt_of_lt_of_le hδ₀ hs.1).mul continuousOn_const)
  -- Green identity: pair Ω (heatParamRes G α' s x) φ = pair Ω (ut s) φ + α' * μ_j * pair Ω (u s) φ!
  have hgreen : ∀ s ∈ Icc δ₀ 1,
      pair Ω (heatParamRes G α' s x) φ = pair Ω (ut s) φ + α' * (S.μ j : ℂ) * pair Ω (u s) φ := fun s hs => by
    have hs_pos : 0 < s := lt_of_lt_of_le hδ₀ hs.1
    have hu_cd : ContDiff ℝ ∞ (u s) := heatParam_contDiff_y hΩ hD G hα hL hs_pos hs.2 x
    have hu_bc : PartitionBC Ω D (u s) := heatParam_partitionBC hΩ hD G hα hL hs_pos hs.2 x
    have hut_m : Measurable (ut s) :=
      (measurable_slice_right (continuous_heatParamBaseDt_uncurry hΩ hD G α' s).measurable x).sub
        (measurable_slice_right (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hs_pos hs.2) x)
    have hi1 : Integrable (fun y => ut s y * conj (φ y)) (dx Ω) :=
      hφ_int.mono' (hut_m.aestronglyMeasurable.mul hφ_asm)
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).2 (norm_nonneg _))
    have hlap_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap hu_cd).continuous
    have hi2 : Integrable (fun y => α' * (-lap (u s) y) * conj (φ y)) (dx Ω) :=
      ((hlap_mem.neg).const_mul α').integrable_mul hφ_mem.star
    have hsplit : pair Ω (heatParamRes G α' s x) φ =
        (∫ y, ut s y * conj (φ y) ∂dx Ω) + (∫ y, α' * (-lap (u s) y) * conj (φ y) ∂dx Ω) := by
      unfold pair; rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_); unfold heatParamRes ut u; ring
    have h2 : (∫ y, α' * (-lap (u s) y) * conj (φ y) ∂dx Ω) = α' * pair Ω (fun y => -lap (u s) y) φ := by
      unfold pair; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hsplit, h2, green_mode_partition hΩ hD hS hu_cd hu_bc j]; unfold pair; ring
  -- Differentiability under the integral sign on Ioo δ₀ 1!
  have hpair_deriv : ∀ s ∈ Ioo δ₀ 1, HasDerivAt (fun r => pair Ω (u r) φ) (pair Ω (ut s) φ) s := fun s hs => by
    let ε : ℝ := min (s - δ₀) (1 - s)
    have hε : 0 < ε := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    have hball_sub : ball s ε ⊆ Icc δ₀ 1 := fun r hr => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      have h1 : ε ≤ s - δ₀ := min_le_left _ _
      have h2 : ε ≤ 1 - s := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hs_mem : s ∈ Icc δ₀ 1 := Ioo_subset_Icc_self hs
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dx Ω)
      (F := fun r y => u r y * conj (φ y)) (F' := fun r y => ut r y * conj (φ y))
      (bound := fun y => M * ‖φ y‖) (Metric.ball_mem_nhds s hε)
      (Filter.Eventually.mono (Metric.ball_mem_nhds s hε) fun r hr =>
        (heatParam_contDiff_y hΩ hD G hα hL (lt_of_lt_of_le hδ₀ (hball_sub hr).1) (hball_sub hr).2 x).continuous.aestronglyMeasurable.mul hφ_asm)
      (hφ_int.mono'
        ((heatParam_contDiff_y hΩ hD G hα hL (lt_of_lt_of_le hδ₀ hs_mem.1) hs_mem.2 x).continuous.aestronglyMeasurable.mul hφ_asm)
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hM_bd s hs_mem x hx y hy).1 (norm_nonneg _)))
      (by
        have hs_pos : 0 < s := lt_of_lt_of_le hδ₀ hs_mem.1
        have hm1 : Measurable (heatParamBaseDt G α' s x) :=
          measurable_slice_right (continuous_heatParamBaseDt_uncurry hΩ hD G α' s).measurable x
        have hm2 : Measurable (heatParamLiftDt G α' s x) :=
          measurable_slice_right (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hs_pos hs_mem.2) x
        exact (hm1.sub hm2).aestronglyMeasurable.mul hφ_asm)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy r hr => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hM_bd r (hball_sub hr) x hx y hy).2 (norm_nonneg _))
      hφ_int
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y _ r hr =>
        (heatParam_hasDerivAt_time G hα hL (lt_of_lt_of_le hδ₀ (hball_sub hr).1) (hball_sub hr).2 x y).mul_const (conj (φ y)))
    exact hd.2
  -- Apply FTC on [δ₀, 1] to g s = cHeatMul S ((1 - s) α') j * pair Ω (u s) φ!
  let g : ℝ → ℂ := fun s => cHeatMul S (((1 - s : ℝ) : ℂ) * α') j * pair Ω (u s) φ
  let f : ℝ → ℂ := fun s => cHeatMul S (((1 - s : ℝ) : ℂ) * α') j * pair Ω (heatParamRes G α' s x) φ
  have hce_cont : Continuous (fun s : ℝ => cHeatMul S (((1 - s : ℝ) : ℂ) * α') j) := by
    unfold cHeatMul; fun_prop
  have hg_cont : ContinuousOn g (Icc δ₀ 1) := hce_cont.continuousOn.mul hu_cont
  have hf_cont : ContinuousOn f (Icc δ₀ 1) := by
    refine ContinuousOn.congr (hce_cont.continuousOn.mul
      (hut_cont.add ((continuousOn_const (c := α' * (S.μ j : ℂ))).mul hu_cont))) ?_
    intro s hs; dsimp only [f]; rw [hgreen s hs]; rfl
  have hg_deriv : ∀ s ∈ Ioo δ₀ 1, HasDerivAt g (f s) s := fun s hs => by
    have hexp_d : HasDerivAt (fun r : ℝ => cHeatMul S (((1 - r : ℝ) : ℂ) * α') j)
        (cHeatMul S (((1 - s : ℝ) : ℂ) * α') j * (α' * (S.μ j : ℂ))) s := by
      unfold cHeatMul
      have hlin : HasDerivAt (fun r : ℝ => -(((1 - r : ℝ) : ℂ) * α') * (S.μ j : ℂ)) (α' * (S.μ j : ℂ)) s := by
        have hd : HasDerivAt (fun r : ℝ => (1 : ℝ) - r) (-1 : ℝ) s :=
          ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
        have h1 : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (-1 : ℂ) s :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd).congr_deriv (by simp)
        exact (((h1.mul_const α').neg).mul_const (S.μ j : ℂ)).congr_deriv (by ring)
      exact hlin.cexp
    refine (hexp_d.mul (hpair_deriv s hs)).congr_deriv ?_
    dsimp only [f]; rw [hgreen s (Ioo_subset_Icc_self hs)]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ₁ hg_cont hg_deriv
    (hf_cont.intervalIntegrable_of_Icc hδ₁)
  rw [intervalIntegral.integral_of_le hδ₁] at hftc
  have hg1 : g 1 = pair Ω (u 1) φ := by simp [g, cHeatMul_zero]
  rw [← hg1]; exact hftc.symm

/-- Time continuity on `Ioc 0 1` of `s ↦ pair Ω (heatParamRes G α' s x) (S.φ j).f` and
`s ↦ pair Ω (heatParamResCut G α' s x) (S.φ j).f` for every `x ∈ Ω` and `j : ℕ`! -/
theorem continuousOn_pair_heatParamRes {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {x : V (n + 1)} (hx : x ∈ Ω) (j : ℕ) :
    ContinuousOn (fun s => pair Ω (heatParamRes G α' s x) (S.φ j).f) (Ioc 0 1) ∧
    ContinuousOn (fun s => pair Ω (heatParamResCut G α' s x) (S.φ j).f) (Ioc 0 1) := by
  have := finite_dx hΩ.2.2.2.1
  let φ : Func (n + 1) := (S.φ j).f
  have hφ_mem : MemLp φ 2 (dx Ω) := (hS.1 j).1.1.1
  have hφ_asm : AEStronglyMeasurable (fun y => conj (φ y)) (dx Ω) := hφ_mem.star.aestronglyMeasurable
  have hφ_L1 : Integrable (fun y => ‖φ y‖) (dx Ω) := (hφ_mem.integrable (by norm_num)).norm
  constructor
  · intro s hs
    have hs2_pos : 0 < s / 2 := half_pos hs.1
    obtain ⟨M, _, hM_bd⟩ := exists_heatParam_unif_Icc_bound hΩ G hα hL hs2_pos
    have hu_c : ContinuousOn (fun r => pair Ω (heatParam G α' r x) φ) (Icc (s / 2) 1) := by
      unfold pair
      refine continuousOn_of_dominated (bound := fun y => M * ‖φ y‖) ?_ ?_ (hφ_L1.const_mul M) ?_
      · intro r hr
        exact (heatParam_contDiff_y hΩ hD G hα hL (lt_of_lt_of_le hs2_pos hr.1) hr.2 x).continuous.aestronglyMeasurable.mul hφ_asm
      · intro r hr
        filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hM_bd r hr x hx y hy).1 (norm_nonneg _)
      · filter_upwards with y
        exact ((((continuousOn_heatParamBase_and_Dt_time G hα x y).1.sub
          (continuousOn_heatParamLift_and_Dt_time G hα x y).1).mono (t := Icc (s / 2) 1) fun r hr => lt_of_lt_of_le hs2_pos hr.1).mul continuousOn_const)
    have hut_c : ContinuousOn (fun r => pair Ω (fun y => heatParamBaseDt G α' r x y - heatParamLiftDt G α' r x y) φ) (Icc (s / 2) 1) := by
      unfold pair
      refine continuousOn_of_dominated (bound := fun y => M * ‖φ y‖) ?_ ?_ (hφ_L1.const_mul M) ?_
      · intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le hs2_pos hr.1
        have hm1 : Measurable (heatParamBaseDt G α' r x) :=
          measurable_slice_right (continuous_heatParamBaseDt_uncurry hΩ hD G α' r).measurable x
        have hm2 : Measurable (heatParamLiftDt G α' r x) :=
          measurable_slice_right (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hr_pos hr.2) x
        exact (hm1.sub hm2).aestronglyMeasurable.mul hφ_asm
      · intro r hr
        filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hM_bd r hr x hx y hy).2 (norm_nonneg _)
      · filter_upwards with y
        exact ((((continuousOn_heatParamBase_and_Dt_time G hα x y).2.sub
          (continuousOn_heatParamLift_and_Dt_time G hα x y).2).mono (t := Icc (s / 2) 1) fun r hr => lt_of_lt_of_le hs2_pos hr.1).mul continuousOn_const)
    have hres_icc : ContinuousOn (fun r => pair Ω (heatParamRes G α' r x) φ) (Icc (s / 2) 1) := by
      refine ContinuousOn.congr (hut_c.add ((continuousOn_const (c := α' * (S.μ j : ℂ))).mul hu_c)) ?_
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hs2_pos hr.1
      have hu_cd := heatParam_contDiff_y hΩ hD G hα hL hr_pos hr.2 x
      have hu_bc := heatParam_partitionBC hΩ hD G hα hL hr_pos hr.2 x
      have hut_m : Measurable (fun y => heatParamBaseDt G α' r x y - heatParamLiftDt G α' r x y) :=
        (measurable_slice_right (continuous_heatParamBaseDt_uncurry hΩ hD G α' r).measurable x).sub
          (measurable_slice_right (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hr_pos hr.2) x)
      have hi1 : Integrable (fun y => (heatParamBaseDt G α' r x y - heatParamLiftDt G α' r x y) * conj (φ y)) (dx Ω) :=
        (hφ_L1.const_mul M).mono' (hut_m.aestronglyMeasurable.mul hφ_asm)
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hM_bd r hr x hx y hy).2 (norm_nonneg _))
      have hlap_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap hu_cd).continuous
      have hi2 : Integrable (fun y => α' * (-lap (heatParam G α' r x) y) * conj (φ y)) (dx Ω) :=
        ((hlap_mem.neg).const_mul α').integrable_mul hφ_mem.star
      have hsp : pair Ω (heatParamRes G α' r x) φ =
          (∫ y, (heatParamBaseDt G α' r x y - heatParamLiftDt G α' r x y) * conj (φ y) ∂dx Ω) +
          (∫ y, α' * (-lap (heatParam G α' r x) y) * conj (φ y) ∂dx Ω) := by
        unfold pair; rw [← integral_add hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_); unfold heatParamRes; ring
      have h2 : (∫ y, α' * (-lap (heatParam G α' r x) y) * conj (φ y) ∂dx Ω) =
          α' * pair Ω (fun y => -lap (heatParam G α' r x) y) φ := by
        unfold pair; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      dsimp only [Pi.add_apply, Pi.mul_apply]
      rw [hsp, h2, green_mode_partition hΩ hD hS hu_cd hu_bc j]; unfold pair; ring
    have hnhds : Icc (s / 2) 1 ∈ 𝓝[Ioc (0 : ℝ) 1] s :=
      mem_nhdsWithin.mpr ⟨Ioi (s / 2), isOpen_Ioi, show s / 2 < s by linarith [hs.1], fun r hr => ⟨hr.1.le, hr.2.2⟩⟩
    exact (hres_icc s ⟨by linarith [hs.1], hs.2⟩).mono_of_mem_nhdsWithin hnhds
  · obtain ⟨C_cut, _, hcut_pt⟩ := exists_heatParamResCut_bound hΩ G
    let B_cut : ℝ := C_cut * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4
    unfold pair
    refine continuousOn_of_dominated (bound := fun y => B_cut * ‖φ y‖) ?_ ?_ (hφ_L1.const_mul B_cut) ?_
    · intro s _
      exact ((measurable_heatParamResCut_uncurry hΩ hD G α' s).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hφ_asm
    · intro s hs
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hcut_pt hα hL hs.1 hs.2 x hx y hy) (norm_nonneg _)
    · filter_upwards with y
      exact ((continuousOn_heatParamResCut_time G hα x y).mono Ioc_subset_Ioi_self).mul continuousOn_const

/-- Uniform-in-`s ∈ (0, 1]` Schur row & column `L¹` bound for `heatParam G α' s x y`! -/
theorem exists_heatParam_unif_L1_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8) :
    ∃ M_sch : ℝ, 0 < M_sch ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
      (∀ x ∈ Ω, (∫ y, ‖heatParam G α' s x y‖ ∂dx Ω) ≤ M_sch) ∧
      (∀ y ∈ Ω, (∫ x, ‖heatParam G α' s x y‖ ∂dx Ω) ≤ M_sch) := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨C_pt, hCpt_pos, hpt_all⟩ := exists_heatParamLift_and_res_pointwise_bound hΩ G
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  let ρ : ℝ := ‖α'‖ / α'.re
  let L : ℝ := gaussLen α'
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  have hρ_pos : 0 < ρ := div_pos (norm_pos_iff.mpr fun h0 => by rw [h0, Complex.zero_re] at hα; linarith) hα
  let M_b : ℝ := 2 * (100 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2)
  let M_l : ℝ := vol * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) +
    C_pt * ρ ^ 2 * L * ((96 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2))
  refine ⟨M_b + M_l + 1, by dsimp only [M_b, M_l]; positivity, fun s hs => ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsq1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hpt : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParam G α' s x y‖ ≤
      2 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖y - x‖ ^ 2) / (100 * s * L ^ 2))) +
      (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
        C_pt * ρ ^ 2 * L * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)))) := fun x hx y hy => by
    unfold heatParam
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_heatParamBase_le_gauss hΩ G hα hs_pos hx hy).trans_eq (by ring)
    · by_cases hsdy : sd Ω y ≤ Real.sqrt s * L
      · have h1 := (div_le_iff₀ (collarWeight_pos Ω L x)).mp (hpt_all hα hL hs_pos hs1 x hx y hy hsdy).1
        have h2 := h1.trans (mul_le_of_le_one_right (by positivity) (collarWeight_le_one Ω L x))
        have h3 : C_pt * ρ ^ 2 * (Real.sqrt s * L) ≤ C_pt * ρ ^ 2 * L :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL_pos.le hsq1) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) by positivity)
        linarith
      · have hz := (heatParamLift_and_res_eq_zero_of_lt hΩ hD G hα hL hs_pos hs1 (x := x) hy (not_le.mp hsdy)).1
        rw [hz, norm_zero]; positivity
  have hslice : ∀ x₀ : V (n + 1),
      (∫ z, (2 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖z - x₀‖ ^ 2) / (100 * s * L ^ 2))) +
        (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_pt * ρ ^ 2 * L * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖z - x₀‖ ^ 2) / (96 * s * L ^ 2))))) ∂dx Ω) ≤ M_b + M_l + 1 := fun x₀ => by
    have hg1 : Integrable (fun z => (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖z - x₀‖ ^ 2) / (100 * s * L ^ 2))) (dx Ω) :=
      (integrable_const _).mono' (by fun_prop) (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    have hg2 : Integrable (fun z => (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖z - x₀‖ ^ 2) / (96 * s * L ^ 2))) (dx Ω) :=
      (integrable_const _).mono' (by fun_prop) (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    have hi_r : Integrable (fun z => C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
        C_pt * ρ ^ 2 * L * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖z - x₀‖ ^ 2) / (96 * s * L ^ 2)))) (dx Ω) :=
      (integrable_const _).add (hg2.const_mul _)
    rw [integral_add (hg1.const_mul 2) hi_r, integral_add (integrable_const _) (hg2.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul 2, integral_const_mul (C_pt * ρ ^ 2 * L)]
    have h1 := mul_le_mul_of_nonneg_left (integral_gauss_L1_scaling hΩ (C_e := 100) (by norm_num) hα hs_pos x₀) zero_le_two
    have h2 := mul_le_mul_of_nonneg_left (integral_gauss_L1_scaling hΩ (C_e := 96) (by norm_num) hα hs_pos x₀)
      (show 0 ≤ C_pt * ρ ^ 2 * L by positivity)
    dsimp only [M_b, M_l, vol, ρ, L] at h1 h2 ⊢; linarith
  have hmeas := measurable_heatParam_uncurry hΩ hD G hα hL hs_pos hs1
  obtain ⟨M_s, _, hMs_bd⟩ := exists_heatParam_unif_Icc_bound hΩ G hα hL hs_pos
  let C_hi : ℝ := 2 * (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) +
    (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
      C_pt * ρ ^ 2 * L * (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2))
  constructor
  · intro x hx
    have hi_l : Integrable (fun y => ‖heatParam G α' s x y‖) (dx Ω) :=
      (integrable_const M_s).mono' (hmeas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hMs_bd s ⟨le_rfl, hs1⟩ x hx y hy).1)
    have hi_r : Integrable (fun y => 2 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (100 * s * L ^ 2))) +
        (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_pt * ρ ^ 2 * L * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2))))) (dx Ω) :=
      (integrable_const C_hi).mono' (by fun_prop) (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        have he1 : Real.exp (-(‖y - x‖ ^ 2) / (100 * s * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have he2 : Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have h1 : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖y - x‖ ^ 2) / (100 * s * L ^ 2)) ≤
            (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) := mul_le_of_le_one_right (by positivity) he1
        have h2 : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) ≤
            (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) := mul_le_of_le_one_right (by positivity) he2
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_pt * ρ ^ 2 * L by positivity)
        dsimp only [C_hi]; linarith)
    exact (integral_mono_ae hi_l hi_r ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => hpt x hx y hy)).trans (hslice x)
  · intro y hy
    have hi_l : Integrable (fun x => ‖heatParam G α' s x y‖) (dx Ω) :=
      (integrable_const M_s).mono' (hmeas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hMs_bd s ⟨le_rfl, hs1⟩ x hx y hy).1)
    have hi_r : Integrable (fun x => 2 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖x - y‖ ^ 2) / (100 * s * L ^ 2))) +
        (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_pt * ρ ^ 2 * L * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2))))) (dx Ω) :=
      (integrable_const C_hi).mono' (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        have he1 : Real.exp (-(‖x - y‖ ^ 2) / (100 * s * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have he2 : Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have h1 : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (100 * s * L ^ 2)) ≤
            (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) := mul_le_of_le_one_right (by positivity) he1
        have h2 : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2)) ≤
            (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) := mul_le_of_le_one_right (by positivity) he2
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_pt * ρ ^ 2 * L by positivity)
        dsimp only [C_hi]; linarith)
    exact (integral_mono_ae hi_l hi_r ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
      have h := hpt x hx y hy; rwa [norm_sub_rev] at h)).trans (hslice y)

/-- **Weak Initial-Value Convergence of the Parametrix Operator on `Space Ω`**:
for EVERY `u, v : Space Ω`, `0 < α'.re`, and `gaussLen α' ≤ G.r₁ / 8`,
`∫ x, u x * pair Ω (heatParam G α' s x) v ∂dx Ω → inner ℂ v u` as `s → 0⁺`! -/
theorem heatParamOp_tendsto_inner {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    (u v : Space Ω) :
    Tendsto (fun s : ℝ => ∫ x, u x * pair Ω (heatParam G α' s x) (v : Func (n + 1)) ∂dx Ω)
      (𝓝[>] 0) (𝓝 (inner ℂ v u)) := by
  have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
  have : IsFiniteMeasure (volume.restrict Ω) := finite_dx hΩ.2.2.2.1
  obtain ⟨M_sch, hMsch_pos, hsch_all⟩ := exists_heatParam_unif_L1_bound hΩ hD G hα hL
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * (M_sch + 1) * (‖u‖ + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Approximate v ∈ Space Ω by a continuous function g : Func (n + 1) in L²(dx Ω)!
  have hv_ind : MemLp (Ω.indicator (v : Func (n + 1))) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.2.2.1.measurableSet.nullMeasurableSet).mpr (Lp.memLp v)
  obtain ⟨g, _, hgnorm, hg_cont, hg_vol⟩ :=
    hv_ind.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hg_mem : MemLp g 2 (dx Ω) := hg_vol.restrict Ω
  let gLp : Space Ω := hg_mem.toLp g
  have hvg_dist : ‖v - gLp‖ ≤ δ := by
    have heq : eLpNorm (⇑(v - gLp)) 2 (dx Ω) ≤ ENNReal.ofReal δ := by
      have h1 : (⇑(v - gLp)) =ᵐ[dx Ω] (Ω.indicator (⇑v) - g) := by
        filter_upwards [Lp.coeFn_sub v gLp, hg_mem.coeFn_toLp, ae_restrict_mem hΩ.2.2.1.measurableSet] with x h1 h2 hx
        rw [h1, Pi.sub_apply, h2, Pi.sub_apply, indicator_of_mem hx]
      rw [eLpNorm_congr_ae h1]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgnorm
    have h2 : ENNReal.ofReal ‖v - gLp‖ ≤ ENNReal.ofReal δ := by
      rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (v - gLp)).eLpNorm_lt_top.ne]
    exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp h2
  -- For continuous g, ∫ x, u x * pair Ω (heatParam G α' s x) g ∂dx Ω → inner ℂ gLp u by DCT + heatParam_tendsto_delta!
  obtain ⟨Mg₀, hMg₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hg_cont.continuousOn
  let Mg : ℝ := max Mg₀ 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hg_bd : ∀ y ∈ Ω, ‖conj (g y)‖ ≤ Mg := fun y hy => by
    rw [Complex.norm_conj]; exact (hMg₀ y (subset_closure hy)).trans (le_max_left _ _)
  have hg_lim : Tendsto (fun s : ℝ => ∫ x, u x * pair Ω (heatParam G α' s x) g ∂dx Ω)
      (𝓝[>] 0) (𝓝 (inner ℂ gLp u)) := by
    have hinner_g : inner ℂ gLp u = ∫ x, u x * conj (g x) ∂dx Ω := by
      rw [inner_pair, pair_congr EventuallyEq.rfl hg_mem.coeFn_toLp]; rfl
    rw [hinner_g]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (M_sch * Mg) * ‖u x‖) ?_ ?_
      (((Lp.memLp u).integrable (by norm_num)).norm.const_mul (M_sch * Mg)) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hmeas := measurable_heatParam_uncurry hΩ hD G hα hL hs.1 hs.2
      have hprod : Measurable (fun p : V (n + 1) × V (n + 1) => heatParam G α' s p.1 p.2 * conj (g p.2)) :=
        hmeas.mul ((continuous_star.comp hg_cont).measurable.comp measurable_snd)
      exact (Lp.stronglyMeasurable u).aestronglyMeasurable.mul
        hprod.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      rw [norm_mul]
      have hpair_le : ‖pair Ω (heatParam G α' s x) g‖ ≤ M_sch * Mg := by
        obtain ⟨M_s, _, hMs_bd⟩ := exists_heatParam_unif_Icc_bound hΩ G hα hL hs.1
        have hmeas := measurable_heatParam_uncurry hΩ hD G hα hL hs.1 hs.2
        have hi_l : Integrable (fun y => ‖heatParam G α' s x y * conj (g y)‖) (dx Ω) :=
          (integrable_const (M_s * Mg)).mono'
            ((hmeas.comp (measurable_const.prodMk measurable_id)).mul (continuous_star.comp hg_cont).measurable).norm.aestronglyMeasurable
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
              exact mul_le_mul (hMs_bd s ⟨le_rfl, hs.2⟩ x hx y hy).1 (hg_bd y hy) (norm_nonneg _) (by positivity))
        have hi_r : Integrable (fun y => ‖heatParam G α' s x y‖ * Mg) (dx Ω) :=
          ((integrable_const M_s).mono' (hmeas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hMs_bd s ⟨le_rfl, hs.2⟩ x hx y hy).1)).mul_const Mg
        calc ‖pair Ω (heatParam G α' s x) g‖
            ≤ ∫ y, ‖heatParam G α' s x y * conj (g y)‖ ∂dx Ω := norm_integral_le_integral_norm _
          _ ≤ ∫ y, ‖heatParam G α' s x y‖ * Mg ∂dx Ω :=
              integral_mono_ae hi_l hi_r ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
                dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg_bd y hy) (norm_nonneg _))
          _ = (∫ y, ‖heatParam G α' s x y‖ ∂dx Ω) * Mg := integral_mul_const _ _
          _ ≤ M_sch * Mg := mul_le_mul_of_nonneg_right ((hsch_all s hs).1 x hx) hMg_nn
      calc ‖u x‖ * ‖pair Ω (heatParam G α' s x) g‖ ≤ ‖u x‖ * (M_sch * Mg) :=
            mul_le_mul_of_nonneg_left hpair_le (norm_nonneg _)
        _ = (M_sch * Mg) * ‖u x‖ := mul_comm _ _
    · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      exact tendsto_const_nhds.mul (heatParam_tendsto_delta hΩ hD G hα hL hx hg_cont)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hg_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with s hs hball
  change dist _ _ < ε / 2 at hball
  rw [dist_eq_norm] at hball
  -- Rewrite both integrals as inner products with the Schur-bounded integral operator E_s!
  obtain ⟨M_s, hMs_nn, hMs_bd⟩ := exists_heatParam_unif_Icc_bound hΩ G hα hL hs.1
  let hmeas := measurable_heatParam_uncurry hΩ hD G hα hL hs.1 hs.2
  have hbd_s : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParam G α' s x y‖ ≤ M_s := fun x hx y hy => (hMs_bd s ⟨le_rfl, hs.2⟩ x hx y hy).1
  let E_s := integralOp hΩ hmeas hMs_nn hbd_s
  have hEs_norm : ‖E_s‖ ≤ M_sch := by
    have h1 := opNorm_integralOp_le_schur hΩ hmeas hMs_nn hMsch_pos.le hMsch_pos.le hbd_s
      (hsch_all s hs).1 (hsch_all s hs).2
    rwa [Real.sqrt_mul_self hMsch_pos.le] at h1
  have hfubini : ∀ w : Space Ω, inner ℂ w (E_s u) = ∫ x, u x * pair Ω (heatParam G α' s x) (w : Func (n + 1)) ∂dx Ω := fun w => by
    rw [inner_pair]
    have h1 := pair_congr (integralOp_ae hΩ hmeas hMs_nn hbd_s u) (EventuallyEq.rfl (f := (w : Func (n + 1))))
    rw [h1]; unfold pair
    have hprod_int : Integrable (Function.uncurry fun y x : V (n + 1) =>
        heatParam G α' s x y * u x * conj (w y)) ((dx Ω).prod (dx Ω)) := by
      have hm : Measurable (Function.uncurry fun y x : V (n + 1) => heatParam G α' s x y * u x * conj (w y)) :=
        ((hmeas.comp measurable_swap).mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).mul
          ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable w).measurable).comp measurable_fst)
      have hdom : Integrable (fun p : V (n + 1) × V (n + 1) => M_s * (‖w p.1‖ * ‖u p.2‖)) ((dx Ω).prod (dx Ω)) :=
        ((((Lp.memLp w).integrable (by norm_num)).norm).mul_prod (((Lp.memLp u).integrable (by norm_num)).norm)).const_mul M_s
      refine hdom.mono' hm.aestronglyMeasurable ?_
      have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
        have h1' : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
          unfold dx; rw [Measure.prod_restrict]
        rw [h1']; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
      filter_upwards [hpa] with p hp
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc ‖heatParam G α' s p.2 p.1‖ * ‖u p.2‖ * ‖w p.1‖
          ≤ M_s * ‖u p.2‖ * ‖w p.1‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbd_s p.2 hp.2 p.1 hp.1) (norm_nonneg _)) (norm_nonneg _)
        _ = M_s * (‖w p.1‖ * ‖u p.2‖) := by ring
    have hmul_in : (∫ y, (∫ x, heatParam G α' s x y * u x ∂dx Ω) * conj (w y) ∂dx Ω) =
        ∫ y, ∫ x, heatParam G α' s x y * u x * conj (w y) ∂dx Ω ∂dx Ω :=
      integral_congr_ae (Eventually.of_forall fun y => (integral_mul_const _ _).symm)
    rw [hmul_in, integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hg_eq : (∫ x, u x * pair Ω (heatParam G α' s x) g ∂dx Ω) = inner ℂ gLp (E_s u) := by
    rw [hfubini gLp]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only; congr 1; exact (pair_congr (EventuallyEq.rfl (f := heatParam G α' s x)) hg_mem.coeFn_toLp).symm)
  rw [dist_eq_norm, ← hfubini v]; rw [hg_eq] at hball
  have hsplit : inner ℂ v (E_s u) - inner ℂ v u =
      (inner ℂ (v - gLp) (E_s u) - inner ℂ (v - gLp) u) + (inner ℂ gLp (E_s u) - inner ℂ gLp u) := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  have h1 : ‖inner ℂ (v - gLp) (E_s u) - inner ℂ (v - gLp) u‖ ≤ ε / 2 := by
    refine (norm_sub_le _ _).trans ?_
    have ha : ‖inner ℂ (v - gLp) (E_s u)‖ ≤ δ * M_sch * ‖u‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hvg_dist ((E_s.le_opNorm u).trans (mul_le_mul_of_nonneg_right hEs_norm (norm_nonneg _)))
        (norm_nonneg _) hδ_pos.le |>.trans_eq (by ring))
    have hb : ‖inner ℂ (v - gLp) u‖ ≤ δ * ‖u‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hvg_dist (norm_nonneg _))
    have hsum : δ * M_sch * ‖u‖ + δ * ‖u‖ ≤ ε / 2 := by
      have hu1 : ‖u‖ ≤ ‖u‖ + 1 := by linarith
      calc δ * M_sch * ‖u‖ + δ * ‖u‖ = δ * (M_sch + 1) * ‖u‖ := by ring
        _ ≤ δ * (M_sch + 1) * (‖u‖ + 1) := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = ε / 2 := by dsimp only [δ]; field_simp [(by positivity : 0 < M_sch + 1).ne', (by positivity : 0 < ‖u‖ + 1).ne']
    linarith
  linarith

end Weyl.Dyn
