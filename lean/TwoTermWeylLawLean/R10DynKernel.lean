module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate Convolution

namespace Weyl.Dyn

/-- Even smooth bump supported strictly inside `(-1/2, 1/2)`. -/
def bumpObj : ContDiffBump (0 : ℝ) :=
  ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

def bumpEta (t : ℝ) : ℝ := (bumpObj t + bumpObj (-t)) / 2

theorem bumpEta_contDiff : ContDiff ℝ ∞ bumpEta :=
  (bumpObj.contDiff.add (bumpObj.contDiff.comp contDiff_neg)).div_const 2

theorem bumpEta_nonneg (t : ℝ) : 0 ≤ bumpEta t :=
  div_nonneg (add_nonneg bumpObj.nonneg bumpObj.nonneg) zero_le_two

theorem bumpEta_le_one (t : ℝ) : bumpEta t ≤ 1 := by
  unfold bumpEta
  linarith [bumpObj.le_one (x := t), bumpObj.le_one (x := -t)]

theorem bumpEta_even (t : ℝ) : bumpEta (-t) = bumpEta t := by
  unfold bumpEta
  rw [neg_neg, add_comm]

theorem bumpEta_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 3 ≤ |t|) : bumpEta t = 0 := by
  unfold bumpEta
  have h1 : bumpObj t = 0 := bumpObj.zero_of_le_dist (by simpa [bumpObj, Real.dist_eq] using ht)
  have h2 : bumpObj (-t) = 0 := bumpObj.zero_of_le_dist (by simpa [bumpObj, Real.dist_eq] using ht)
  rw [h1, h2]; ring

theorem bumpEta_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 6) : bumpEta t = 1 := by
  unfold bumpEta
  have h1 : bumpObj t = 1 := bumpObj.one_of_mem_closedBall (by simpa [bumpObj, Metric.mem_closedBall, Real.dist_eq] using ht)
  have h2 : bumpObj (-t) = 1 := bumpObj.one_of_mem_closedBall (by simpa [bumpObj, Metric.mem_closedBall, Real.dist_eq] using ht)
  rw [h1, h2]; ring

theorem bumpEta_hasCompactSupport : HasCompactSupport bumpEta :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 3 : ℝ)) (b := 1 / 3))
    fun t ht => by
      by_contra hnot
      have habs : 1 / 3 ≤ |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (bumpEta_eq_zero_of_abs_ge habs)

theorem bumpEta_integrable : Integrable bumpEta :=
  bumpEta_contDiff.continuous.integrable_of_hasCompactSupport bumpEta_hasCompactSupport

theorem bumpEta_sq_integrable : Integrable (fun t => bumpEta t ^ 2) := by
  have heq : (fun t => bumpEta t ^ 2) = fun t => bumpEta t * bumpEta t := funext fun t => sq _
  rw [heq]
  exact (bumpEta_contDiff.continuous.mul bumpEta_contDiff.continuous).integrable_of_hasCompactSupport
    bumpEta_hasCompactSupport.mul_left

theorem bumpEta_sq_integral_pos : 0 < ∫ t : ℝ, bumpEta t ^ 2 := by
  have hcont : Continuous (fun t => bumpEta t ^ 2) := bumpEta_contDiff.continuous.pow 2
  have hnonneg : ∀ t, 0 ≤ bumpEta t ^ 2 := fun _ => sq_nonneg _
  have h0 : 0 < bumpEta 0 ^ 2 := by
    rw [bumpEta_eq_one_of_abs_le (by norm_num)]; norm_num
  exact integral_pos_of_integrable_nonneg_ne_zero hcont bumpEta_sq_integrable hnonneg h0.ne'

/-- Real band-limited amplitude `ψ(u) = ∫ cos(t u) η(t) dt`. -/
def psiKer (u : ℝ) : ℝ :=
  ∫ t : ℝ, Real.cos (t * u) * bumpEta t

theorem psiKer_eq_exp (u : ℝ) :
    (psiKer u : ℂ) = ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (bumpEta t : ℂ) := by
  have hint_cos_r : Integrable (fun t : ℝ => Real.cos (t * u) * bumpEta t) :=
    bumpEta_integrable.mono'
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
        bumpEta_contDiff.continuous).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpEta_nonneg t)]
        exact mul_le_of_le_one_left (bumpEta_nonneg t) (Real.abs_cos_le_one _))
  have hint_sin_r : Integrable (fun t : ℝ => Real.sin (t * u) * bumpEta t) :=
    bumpEta_integrable.mono'
      ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul
        bumpEta_contDiff.continuous).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpEta_nonneg t)]
        exact mul_le_of_le_one_left (bumpEta_nonneg t) (Real.abs_sin_le_one _))
  have hint_c : Integrable (fun t : ℝ => (Real.cos (t * u) * bumpEta t : ℂ)) := by
    simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hint_cos_r
  have hint_s : Integrable (fun t : ℝ => Complex.I * (Real.sin (t * u) * bumpEta t : ℂ)) := by
    have h1 : Integrable (fun t : ℝ => (Real.sin (t * u) * bumpEta t : ℂ)) := by
      simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hint_sin_r
    exact h1.const_mul Complex.I
  have hodd : (∫ t : ℝ, Real.sin (t * u) * bumpEta t) = 0 := by
    have hneg : (∫ t : ℝ, Real.sin (t * u) * bumpEta t) =
        ∫ t : ℝ, Real.sin ((-t) * u) * bumpEta (-t) := by
      simpa using (Measure.integral_comp_mul_left (fun t : ℝ => Real.sin (t * u) * bumpEta t) (-1)).symm
    have hflip : (fun t : ℝ => Real.sin ((-t) * u) * bumpEta (-t)) =
        fun t => -(Real.sin (t * u) * bumpEta t) := by
      ext t; rw [neg_mul, Real.sin_neg, bumpEta_even]; ring
    rw [hflip, integral_neg] at hneg
    linarith
  have hdecomp : (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (bumpEta t : ℂ)) =
      fun t => (Real.cos (t * u) * bumpEta t : ℂ) + Complex.I * (Real.sin (t * u) * bumpEta t : ℂ) := by
    ext t
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  rw [hdecomp, integral_add hint_c hint_s, integral_const_mul]
  have hc_int : (∫ t : ℝ, (Real.cos (t * u) * bumpEta t : ℂ)) = (psiKer u : ℂ) := by
    simpa [psiKer, Complex.ofReal_mul] using Complex.ofRealCLM.integral_comp_comm hint_cos_r
  have hs_int : (∫ t : ℝ, (Real.sin (t * u) * bumpEta t : ℂ)) = 0 := by
    have := Complex.ofRealCLM.integral_comp_comm hint_sin_r
    rw [hodd] at this
    simpa [Complex.ofReal_mul] using this
  rw [hc_int, hs_int, mul_zero, add_zero]

theorem psiKer_even (u : ℝ) : psiKer (-u) = psiKer u := by
  unfold psiKer
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_neg, Real.cos_neg]

theorem psiKer_zero_pos : 0 < psiKer 0 := by
  unfold psiKer
  simp only [mul_zero, Real.cos_zero, one_mul]
  have h0 : 0 < bumpEta 0 := by rw [bumpEta_eq_one_of_abs_le (by norm_num)]; norm_num
  exact integral_pos_of_integrable_nonneg_ne_zero bumpEta_contDiff.continuous
    bumpEta_integrable bumpEta_nonneg h0.ne'

theorem psiKer_continuous : Continuous psiKer := by
  refine continuous_of_dominated (bound := bumpEta) ?_ ?_ bumpEta_integrable ?_
  · intro u
    exact ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      bumpEta_contDiff.continuous).aestronglyMeasurable
  · intro u
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpEta_nonneg t)]
    exact mul_le_of_le_one_left (bumpEta_nonneg t) (Real.abs_cos_le_one _)
  · refine Eventually.of_forall fun t => by fun_prop

/-- Normalized even smooth compactly supported Fourier window `k̂ = (η ⋆ η) / ∫ η²`. -/
def kHat (t : ℝ) : ℝ :=
  (∫ s : ℝ, bumpEta s * bumpEta (t - s)) / (∫ s : ℝ, bumpEta s ^ 2)

theorem kHat_zero : kHat 0 = 1 := by
  unfold kHat
  have heq : (∫ s : ℝ, bumpEta s * bumpEta (0 - s)) = ∫ s : ℝ, bumpEta s ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [zero_sub, bumpEta_even, sq]
  rw [heq, div_self bumpEta_sq_integral_pos.ne']

theorem kHat_even (t : ℝ) : kHat (-t) = kHat t := by
  unfold kHat
  congr 1
  have h1 : (∫ s : ℝ, bumpEta s * bumpEta (-t - s)) =
      ∫ s : ℝ, bumpEta (-s) * bumpEta (-t - (-s)) := by
    simpa using (Measure.integral_comp_mul_left (fun s : ℝ => bumpEta s * bumpEta (-t - s)) (-1)).symm
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [bumpEta_even, show -t - -s = -(t - s) by ring, bumpEta_even]

theorem kHat_nonneg (t : ℝ) : 0 ≤ kHat t := by
  unfold kHat
  exact div_nonneg (integral_nonneg fun s => mul_nonneg (bumpEta_nonneg _) (bumpEta_nonneg _))
    bumpEta_sq_integral_pos.le

theorem kHat_le_one (t : ℝ) : kHat t ≤ 1 := by
  unfold kHat
  rw [div_le_one bumpEta_sq_integral_pos]
  have hcs : ∀ s : ℝ, bumpEta s * bumpEta (t - s) ≤ (bumpEta s ^ 2 + bumpEta (t - s) ^ 2) / 2 :=
    fun s => by nlinarith [sq_nonneg (bumpEta s - bumpEta (t - s))]
  have hint1 : Integrable (fun s : ℝ => bumpEta s * bumpEta (t - s)) :=
    (bumpEta_contDiff.continuous.mul (bumpEta_contDiff.continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (bumpEta_hasCompactSupport.mul_right)
  have hint2 : Integrable (fun s : ℝ => (bumpEta s ^ 2 + bumpEta (t - s) ^ 2) / 2) :=
    (bumpEta_sq_integrable.add (bumpEta_sq_integrable.comp_sub_left t)).div_const 2
  have hle := integral_mono hint1 hint2 hcs
  rw [integral_div, integral_add bumpEta_sq_integrable (bumpEta_sq_integrable.comp_sub_left t),
    integral_sub_left_eq_self (fun s => bumpEta s ^ 2) volume t] at hle
  linarith

theorem kHat_eq_zero_of_abs_ge {t : ℝ} (ht : 2 / 3 ≤ |t|) : kHat t = 0 := by
  unfold kHat
  have hzero : (∫ s : ℝ, bumpEta s * bumpEta (t - s)) = 0 := by
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun s => ?_
    change bumpEta s * bumpEta (t - s) = 0
    by_cases hs : 1 / 3 ≤ |s|
    · rw [bumpEta_eq_zero_of_abs_ge hs, zero_mul]
    · have hts : 1 / 3 ≤ |t - s| := by
        have htri : |t| ≤ |t - s| + |s| := by simpa using abs_add_le (t - s) s
        linarith
      rw [bumpEta_eq_zero_of_abs_ge hts, mul_zero]
  rw [hzero, zero_div]

theorem kHat_contDiff : ContDiff ℝ ∞ kHat := by
  have hconv : kHat = fun t : ℝ =>
      (bumpEta ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] bumpEta) t / (∫ s : ℝ, bumpEta s ^ 2) := rfl
  rw [hconv]
  exact (bumpEta_hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    bumpEta_contDiff bumpEta_contDiff.continuous.locallyIntegrable).div_const _

theorem kHat_hasCompactSupport : HasCompactSupport kHat :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 / 3 : ℝ)) (b := 2 / 3))
    fun t ht => by
      by_contra hnot
      have habs : 2 / 3 ≤ |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (kHat_eq_zero_of_abs_ge habs)

theorem kHat_integrable : Integrable kHat :=
  kHat_contDiff.continuous.integrable_of_hasCompactSupport kHat_hasCompactSupport

/-- The normalized nonnegative even band-limited Schwartz kernel
`k(u) = ψ(u)² / (2π ∫ η²)`. -/
def ker (u : ℝ) : ℝ :=
  psiKer u ^ 2 / (2 * Real.pi * ∫ s : ℝ, bumpEta s ^ 2)

theorem ker_nonneg (u : ℝ) : 0 ≤ ker u := by
  unfold ker
  have hden : 0 < 2 * Real.pi * ∫ s : ℝ, bumpEta s ^ 2 :=
    mul_pos (by positivity) bumpEta_sq_integral_pos
  exact div_nonneg (sq_nonneg _) hden.le

theorem ker_even (u : ℝ) : ker (-u) = ker u := by
  unfold ker; rw [psiKer_even]

theorem ker_zero_pos : 0 < ker 0 := by
  unfold ker
  have hden : 0 < 2 * Real.pi * ∫ s : ℝ, bumpEta s ^ 2 :=
    mul_pos (by positivity) bumpEta_sq_integral_pos
  exact div_pos (sq_pos_of_pos psiKer_zero_pos) hden

theorem ker_continuous : Continuous ker :=
  (psiKer_continuous.pow 2).div_const _

/-- Exact Fourier representation `k(u) = (2π)⁻¹ ∫ exp(i t u) k̂(t) dt` proved purely by Fubini! -/
theorem ker_eq_fourier (u : ℝ) :
    (ker u : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (kHat t : ℂ) := by
  have hden : (∫ s : ℝ, bumpEta s ^ 2) ≠ 0 := bumpEta_sq_integral_pos.ne'
  have hdenC : ((∫ s : ℝ, bumpEta s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  -- Compute ∫ t, exp(i t u) * ∫ s, η(s) η(t-s) ds dt = (psiKer u : ℂ) ^ 2 by Fubini
  have hfub : (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
      ((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) : ℂ)) = (psiKer u : ℂ) ^ 2 := by
    have hprod_int : Integrable (fun q : ℝ × ℝ =>
        Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) * (bumpEta q.2 : ℂ) * (bumpEta (q.1 - q.2) : ℂ)) := by
      have hnorm : Integrable (fun q : ℝ × ℝ => bumpEta q.2 * bumpEta (q.1 - q.2)) := by
        -- Change of variables (t, s) ↦ (t - s, s) preserves product Lebesgue measure
        have hbase : Integrable (fun q : ℝ × ℝ => bumpEta q.2 * bumpEta q.1) :=
          (bumpEta_integrable.mul_prod bumpEta_integrable).swap
        -- Directly verify via integrable_prod_iff
        refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
        · exact ((bumpEta_contDiff.continuous.comp continuous_snd).mul
            (bumpEta_contDiff.continuous.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
        · refine Eventually.of_forall fun t => ?_
          exact (bumpEta_contDiff.continuous.mul
            (bumpEta_contDiff.continuous.comp (continuous_const.sub continuous_id)))
            |>.integrable_of_hasCompactSupport bumpEta_hasCompactSupport.mul_right
        · have heq : (fun t : ℝ => ∫ s : ℝ, ‖bumpEta s * bumpEta (t - s)‖) =
              fun t => (∫ s : ℝ, bumpEta s ^ 2) * kHat t := by
            ext t
            unfold kHat
            rw [mul_div_cancel₀ _ hden]
            refine integral_congr_ae (Eventually.of_forall fun s => ?_)
            exact Real.norm_of_nonneg (mul_nonneg (bumpEta_nonneg _) (bumpEta_nonneg _))
          rw [heq]
          exact kHat_integrable.const_mul _
      refine hnorm.mono' ?_ (Eventually.of_forall fun q => ?_)
      · exact (((by fun_prop : Continuous fun q : ℝ × ℝ =>
          Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ))).mul
          (Complex.continuous_ofReal.comp (bumpEta_contDiff.continuous.comp continuous_snd))).mul
          (Complex.continuous_ofReal.comp (bumpEta_contDiff.continuous.comp
            (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul,
          show Complex.I * ((q.1 * u : ℝ) : ℂ) = ((q.1 * u : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (bumpEta_nonneg _), Real.norm_of_nonneg (bumpEta_nonneg _)]
    have hinner : ∀ t : ℝ,
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) : ℂ) =
        ∫ s : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (bumpEta s : ℂ) * (bumpEta (t - s) : ℂ) := by
      intro t
      have hint_s : Integrable (fun s : ℝ => bumpEta s * bumpEta (t - s)) :=
        (bumpEta_contDiff.continuous.mul
          (bumpEta_contDiff.continuous.comp (continuous_const.sub continuous_id)))
          |>.integrable_of_hasCompactSupport bumpEta_hasCompactSupport.mul_right
      have hof : ((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) : ℂ) =
          ∫ s : ℝ, ((bumpEta s * bumpEta (t - s) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint_s).symm
      rw [hof, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp [mul_assoc]
    simp_rw [hinner]
    rw [integral_integral_swap hprod_int]
    have hinner2 : ∀ s : ℝ,
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (bumpEta s : ℂ) * (bumpEta (t - s) : ℂ)) =
        Complex.exp (Complex.I * ((s * u : ℝ) : ℂ)) * (bumpEta s : ℂ) * (psiKer u : ℂ) := by
      intro s
      rw [← integral_add_right_eq_self _ s]
      have hrew : (fun t : ℝ => Complex.exp (Complex.I * (((t + s) * u : ℝ) : ℂ)) *
          (bumpEta s : ℂ) * (bumpEta (t + s - s) : ℂ)) =
          fun t => (Complex.exp (Complex.I * ((s * u : ℝ) : ℂ)) * (bumpEta s : ℂ)) *
            (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (bumpEta t : ℂ)) := by
        ext t
        rw [add_sub_cancel_right]
        have hexp : Complex.exp (Complex.I * (((t + s) * u : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((s * u : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hrew, integral_const_mul, ← psiKer_eq_exp]
    simp_rw [hinner2, integral_mul_const, ← psiKer_eq_exp, sq]
  unfold ker kHat
  have hpull : (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
      (((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) / (∫ s : ℝ, bumpEta s ^ 2 : ℝ) : ℝ) : ℂ)) =
      (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) : ℂ)) / ((∫ s : ℝ, bumpEta s ^ 2 : ℝ) : ℂ) := by
    have hrew : (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        (((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) / (∫ s : ℝ, bumpEta s ^ 2 : ℝ) : ℝ) : ℂ)) =
        fun t => (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          ((∫ s : ℝ, bumpEta s * bumpEta (t - s) : ℝ) : ℂ)) / ((∫ s : ℝ, bumpEta s ^ 2 : ℝ) : ℂ) := by
      ext t; rw [Complex.ofReal_div, mul_div_assoc]
    rw [hrew, integral_div]
  rw [hpull, hfub]
  push_cast
  field_simp [hdenC, Real.pi_pos.ne']

/-- Rapid Schwartz decay of `psiKer` (hence `ker`) via repeated integration by parts on `[-1/2, 1/2]`. -/
theorem psiKer_decay (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ^ m * |psiKer u| ≤ C := by
  -- Use iterated derivative of bumpEta via integration by parts
  have hibp : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → ∀ u : ℝ, u ≠ 0 →
      (Complex.I * (u : ℂ)) * (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) =
        -(∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) := by
    intro f hf hcf u hu
    -- ∫ d/dt (exp(i t u) f(t)) dt = 0 because f has compact support
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ |t| → f t = 0 := by
      obtain ⟨r, hr⟩ := hcf.isBounded.subset_closedBall 0
      refine ⟨max r 0 + 1, by positivity, fun t ht => ?_⟩
      by_contra hne
      have hmem : t ∈ closedBall (0 : ℝ) r := hr (subset_tsupport f hne)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      have : r ≤ max r 0 := le_max_left _ _
      linarith
    have hzero_deriv : (∫ t in (-R)..R,
        ((Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) +
          Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ))) = 0 := by
      let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)
      have hF_deriv : ∀ t ∈ uIcc (-R) R, HasDerivAt F
          ((Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) +
            Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((s * u : ℝ) : ℂ)))
            (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (Complex.I * (u : ℂ))) t := by
          have hl : HasDerivAt (fun s : ℝ => Complex.I * ((s * u : ℝ) : ℂ)) (Complex.I * (u : ℂ)) t := by
            have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (u : ℂ) |>.const_mul Complex.I
            simpa [mul_assoc, mul_comm, mul_left_comm, Complex.ofReal_mul] using this
          exact hl.cexp
        have h2 : HasDerivAt (fun s : ℝ => (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
          simpa [Function.comp_def] using
            (Complex.ofRealCLM.hasFDerivAt.comp t
              (hf.differentiable (by simp) t).hasFDerivAt).hasDerivAt
        convert h1.mul h2 using 1
        ring
      have hcont : Continuous (fun t : ℝ =>
          (Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) +
            Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) := by
        have hdf : Continuous (deriv f) := (hf.continuous_deriv (by simp))
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable _ _)]
      simp only [F, hR.2 R (by rw [abs_of_pos hR.1]), hR.2 (-R) (by rw [abs_neg, abs_of_pos hR.1]),
        Complex.ofReal_zero, mul_zero, sub_self]
    have hcomp_df : HasCompactSupport (deriv f) := hcf.deriv
    have hint1 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) :=
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))).mul
        (Complex.continuous_ofReal.comp hf.continuous)).integrable_of_hasCompactSupport
        ((hcf.comp_left Complex.ofReal_zero).mul_left)
    have hint2 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) :=
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))).mul
        (Complex.continuous_ofReal.comp (hf.continuous_deriv (by simp)))).integrable_of_hasCompactSupport
        ((hcomp_df.comp_left Complex.ofReal_zero).mul_left)
    have hfull1 : (∫ t in (-R)..R, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) =
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) := by
      rw [intervalIntegral.integral_of_le (by linarith [hR.1])]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have hge : R ≤ |t| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith [hR.1])]; linarith
        · rw [abs_of_pos (by linarith [hR.1])]; linarith
      simp [hR.2 t hge]
    have hfull2 : (∫ t in (-R)..R, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) =
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by linarith [hR.1])]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have hgt : R < |t| ∨ t = -R := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rcases h1.eq_or_lt with rfl | hlt
          · exact Or.inr rfl
          · left; rw [abs_of_neg (by linarith [hR.1])]; linarith
        · left; rw [abs_of_pos (by linarith [hR.1])]; linarith
      have hdf0 : deriv f t = 0 := by
        rcases hgt with hlt | rfl
        · have hzero_nbhd : f =ᶠ[𝓝 t] 0 := by
            filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hlt] with s hs
            exact hR.2 s hs.le
          rw [hzero_nbhd.deriv_eq]; simp
        · -- f = 0 on (-∞, -R], hence left deriv at -R is 0, so deriv f (-R) = 0
          have hd := (hf.differentiable (by simp) (-R)).hasDerivAt.hasDerivWithinAt (s := Iic (-R))
          have h0 : HasDerivWithinAt (0 : ℝ → ℝ) 0 (Iic (-R)) (-R) := hasDerivWithinAt_const _ _ _
          have heq : EqOn f 0 (Iic (-R)) := fun s hs =>
            hR.2 s (by have hs' : s ≤ -R := hs; rw [abs_of_nonpos (by linarith [hR.1])]; linarith)
          have heqL := (uniqueDiffWithinAt_Iic (-R)).eq hd (h0.congr heq (heq le_rfl))
          simpa using congrArg (fun L => L (1 : ℝ)) heqL
      simp [hdf0]
    have hsplit : (∫ t in (-R)..R,
        ((Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) +
          Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ))) =
        (Complex.I * (u : ℂ)) * (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) +
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ) := by
      have hmul_eq : (fun t : ℝ => (Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) =
          fun t => (Complex.I * (u : ℂ)) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) := by
        ext t; ring
      have hmul_int : Integrable (fun t : ℝ => (Complex.I * (u : ℂ)) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) := by
        rw [hmul_eq]; exact hint1.const_mul _
      rw [intervalIntegral.integral_add hmul_int.intervalIntegrable hint2.intervalIntegrable]
      simp_rw [hmul_eq]
      rw [intervalIntegral.integral_const_mul, hfull1, hfull2]
    rw [hsplit] at hzero_deriv
    exact eq_neg_of_add_eq_zero_left hzero_deriv
  -- Iterate m times on bumpEta
  have hiter : ∀ k : ℕ, ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
        |u| ^ k * ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      intro f hf hcf
      refine ⟨∫ t : ℝ, |f t|, integral_nonneg fun _ => abs_nonneg _, fun u => ?_⟩
      rw [pow_zero, one_mul]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    | succ k ih =>
      intro f hf hcf
      obtain ⟨C, hC, hbound⟩ := ih (deriv f) (contDiff_infty_iff_deriv.mp hf).2 hcf.deriv
      refine ⟨C, hC, fun u => ?_⟩
      by_cases hu : u = 0
      · subst hu; simpa using hC
      · have h1 := congrArg norm (hibp f hf hcf u hu)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_neg] at h1
        rw [pow_succ, mul_assoc, h1]
        exact hbound u
  obtain ⟨C, hC, hbound⟩ := hiter m bumpEta bumpEta_contDiff bumpEta_hasCompactSupport
  refine ⟨C, hC, fun u => ?_⟩
  have := hbound u
  rw [← psiKer_eq_exp, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

/-- Schwartz decay of `ker`: for every `m : ℕ`, `ker u ≤ C / (1 + |u|) ^ m`. -/
theorem ker_decay (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ker u ≤ C / (1 + |u|) ^ m := by
  obtain ⟨C0, hC0, h0⟩ := psiKer_decay 0
  obtain ⟨Cm, hCm, hm⟩ := psiKer_decay m
  have hden : 0 < 2 * Real.pi * ∫ s : ℝ, bumpEta s ^ 2 :=
    mul_pos (by positivity) bumpEta_sq_integral_pos
  let B := 2 ^ m * (C0 + Cm) ^ 2 / (2 * Real.pi * ∫ s : ℝ, bumpEta s ^ 2)
  refine ⟨B, by positivity, fun u => ?_⟩
  have hpos : 0 < (1 + |u|) ^ m := by positivity
  rw [le_div_iff₀ hpos]
  have h1 : (1 + |u|) ^ m ≤ 2 ^ m * (1 + |u| ^ m) := by
    have hmax : 1 + |u| ≤ 2 * max 1 |u| := by
      rcases le_total 1 |u| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc
      (1 + |u|) ^ m ≤ (2 * max 1 |u|) ^ m := pow_le_pow_left₀ (by positivity) hmax m
      _ = 2 ^ m * (max 1 |u|) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + |u| ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total 1 |u| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) m]
  have hpsi1 : |psiKer u| ≤ C0 := by simpa using h0 u
  have hpsi2 : |u| ^ m * |psiKer u| ≤ Cm := hm u
  have hprod : (1 + |u| ^ m) * psiKer u ^ 2 ≤ (C0 + Cm) ^ 2 := by
    rw [← sq_abs (psiKer u), add_mul, one_mul]
    have h_a : |psiKer u| ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpsi1 2
    have h_b : |u| ^ m * |psiKer u| ^ 2 ≤ Cm * C0 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul hpsi2 hpsi1 (abs_nonneg _) hCm
    nlinarith [sq_nonneg C0, sq_nonneg Cm]
  unfold ker B
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden]
  calc
    psiKer u ^ 2 * (1 + |u|) ^ m
        ≤ psiKer u ^ 2 * (2 ^ m * (1 + |u| ^ m)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = 2 ^ m * ((1 + |u| ^ m) * psiKer u ^ 2) := by ring
    _ ≤ 2 ^ m * (C0 + Cm) ^ 2 := mul_le_mul_of_nonneg_left hprod (by positivity)

theorem ker_integrable : Integrable ker := by
  obtain ⟨C, hC, hdec⟩ := ker_decay 2
  have hdom : Integrable (fun u : ℝ => C / (1 + |u|) ^ 2) := by
    have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := by
      simpa using integrable_inv_one_add_sq
    refine (h1.const_mul (2 * C)).mono'
      (continuous_const.div ((continuous_const.add continuous_abs).pow 2)
        (fun u => pow_ne_zero 2 (by change 1 + |u| ≠ 0; linarith [abs_nonneg u]))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : 1 + u ^ 2 ≤ 2 * (1 + |u|) ^ 2 := by
      rw [← sq_abs u]; nlinarith [abs_nonneg u]
    have hinv : ((1 + |u|) ^ 2)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      field_simp
      linarith
    calc
      C / (1 + |u|) ^ 2 = C * ((1 + |u|) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ C * (2 * (1 + u ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC
      _ = 2 * C * (1 + u ^ 2)⁻¹ := by ring
  exact hdom.mono' ker_continuous.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (ker_nonneg u)]; exact hdec u)

/-- Exact normalization `∫ k = 1` via Mathlib Plancherel on `ℝ`. -/
theorem ker_integral : (∫ u : ℝ, ker u) = 1 := by
  have hden : 0 < 2 * Real.pi * ∫ s : ℝ, bumpEta s ^ 2 :=
    mul_pos (by positivity) bumpEta_sq_integral_pos
  unfold ker
  rw [integral_div, div_eq_one_iff_eq hden.ne']
  -- Relate psiKer u to Real.fourierIntegral bumpEta (-u / (2π))
  have hrel : ∀ u : ℝ, (psiKer u : ℂ) = 𝓕 (fun t : ℝ => (bumpEta t : ℂ)) (-(u / (2 * Real.pi))) := by
    intro u
    rw [psiKer_eq_exp, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have harg : 2 * Real.pi * -inner ℝ t (-(u / (2 * Real.pi))) = t * u := by
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp [Real.pi_pos.ne']
    rw [harg]
    ring_nf
  let fC : ℝ → ℂ := fun t => (bumpEta t : ℂ)
  have hf_int : Integrable fC := Complex.ofRealCLM.integrable_comp bumpEta_integrable
  have hf_L2 : MemLp fC 2 :=
    (Complex.continuous_ofReal.comp bumpEta_contDiff.continuous).memLp_of_hasCompactSupport
      (bumpEta_hasCompactSupport.comp_left Complex.ofReal_zero)
  have hplanch : (∫ ξ : ℝ, ‖𝓕 fC ξ‖ ^ 2) = ∫ t : ℝ, bumpEta t ^ 2 := by
    have hae : (fun ξ => ‖(𝓕 (hf_L2.toLp fC) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ => ‖𝓕 fC ξ‖ ^ 2 := by
      -- Standard Schwartz/L² agreement via Lp.fourier_toTemperedDistribution_eq
      have hF : (fun ξ => (𝓕 (hf_L2.toLp fC) : Lp ℂ 2 (volume : Measure ℝ)) ξ) =ᵐ[volume] 𝓕 fC := by
        apply ae_eq_of_integral_contDiff_smul_eq
          ((Lp.memLp _).locallyIntegrable (by norm_num))
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf_int).locallyIntegrable
        intro g hg hcg
        let a : ℝ → ℂ := fun x => g x
        have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hg
        have hca : HasCompactSupport a := hcg.comp_left (show Complex.ofReal 0 = 0 from rfl)
        let ψ := hca.toSchwartzMap ha
        have eq := congrArg (fun T => T ψ) (Lp.fourier_toTemperedDistribution_eq (hf_L2.toLp fC))
        simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at eq
        simp only [← Complex.coe_smul]
        change (∫ x, ψ x • (𝓕 (hf_L2.toLp fC) : Lp ℂ 2 (volume : Measure ℝ)) x) = ∫ x, ψ x • 𝓕 fC x
        rw [← eq]
        have hswap : (∫ x, 𝓕 fC x • ψ x) = ∫ x, fC x • 𝓕 ψ x := by
          have hfl := VectorFourier.integral_fourierIntegral_smul_eq_flip
            (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := innerₗ ℝ)
            Real.continuous_fourierChar continuous_inner hf_int ψ.integrable
          have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ :=
            LinearMap.ext₂ fun x y => by simp [mul_comm]
          rw [hflip] at hfl
          rw [show (fun x => fC x • 𝓕 ψ x) = fun x => fC x • 𝓕 (ψ : ℝ → ℂ) x by
            ext x; rw [SchwartzMap.fourier_coe]]
          have h1 : ∀ a b : ℝ, (innerₗ ℝ a) b = inner ℝ a b := fun _ _ => rfl
          simp only [Real.fourier_eq, VectorFourier.fourierIntegral, h1] at hfl ⊢
          exact hfl
        have hswap' : (∫ x, ψ x • 𝓕 fC x) = ∫ x, 𝓕 ψ x • fC x := by
          simpa only [smul_eq_mul, mul_comm] using hswap
        rw [hswap']
        exact integral_congr_ae (hf_L2.coeFn_toLp.mono fun _ h' => by dsimp only; rw [h'])
      exact hF.mono fun _ h => by simp [h]
    rw [← integral_congr_ae hae]
    have hL2 : ∀ u : Lp ℂ 2 (volume : Measure ℝ), (∫ x : ℝ, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
      intro u
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
      rw [L2.inner_def] at h
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simp only [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K] at h ⊢
      exact h
    rw [hL2, Lp.norm_fourier_eq, ← hL2]
    refine integral_congr_ae (hf_L2.coeFn_toLp.mono fun t ht => ?_)
    dsimp only
    rw [ht]
    simp [fC, Complex.norm_real, Real.norm_of_nonneg (bumpEta_nonneg t)]
  -- Change of variables u = -(2π) ξ
  have hchg : (∫ u : ℝ, psiKer u ^ 2) = 2 * Real.pi * ∫ ξ : ℝ, ‖𝓕 fC ξ‖ ^ 2 := by
    have hsq : ∀ u : ℝ, psiKer u ^ 2 = ‖𝓕 fC (-(u / (2 * Real.pi)))‖ ^ 2 := fun u => by
      rw [← hrel u, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hsq]
    have h1 : (∫ u : ℝ, ‖𝓕 fC (-(u / (2 * Real.pi)))‖ ^ 2) =
        ∫ u : ℝ, ‖𝓕 fC (u / (2 * Real.pi))‖ ^ 2 := by
      have := Measure.integral_comp_mul_left (fun u : ℝ => ‖𝓕 fC (u / (2 * Real.pi))‖ ^ 2) (-1)
      simpa [neg_div] using this
    rw [h1]
    have hsm := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 fC ξ‖ ^ 2) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at hsm
    exact hsm
  rw [hchg, hplanch]

/-- Scaled kernel `k_T(u) = T * k(T * u)`. -/
def kT (T u : ℝ) : ℝ := T * ker (T * u)

/-- Primitive `F_T(u) = ∫_{-∞}^u k_T(v) dv`. -/
def FT (T u : ℝ) : ℝ := ∫ v in Iic u, kT T v

theorem kT_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : 0 ≤ kT T u :=
  mul_nonneg hT (ker_nonneg _)

theorem kT_even (T u : ℝ) : kT T (-u) = kT T u := by
  unfold kT; rw [mul_neg, ker_even]

theorem kT_integrable {T : ℝ} (hT : 0 < T) : Integrable (kT T) :=
  (ker_integrable.comp_mul_left' hT.ne').const_mul T

theorem kT_integral {T : ℝ} (hT : 0 < T) : (∫ u : ℝ, kT T u) = 1 := by
  unfold kT
  rw [integral_const_mul, Measure.integral_comp_mul_left ker T,
    abs_of_pos (inv_pos.mpr hT), smul_eq_mul, ker_integral, mul_one, mul_inv_cancel₀ hT.ne']

theorem kT_eq_fourier {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (kT T u : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (kHat (t / T) : ℂ) := by
  unfold kT
  rw [Complex.ofReal_mul, ker_eq_fourier (T * u)]
  have hchg := Measure.integral_comp_div
    (fun s : ℝ => Complex.exp (Complex.I * ((s * (T * u) : ℝ) : ℂ)) * (kHat s : ℂ)) T
  rw [abs_of_pos hT] at hchg
  have hpt : (fun t : ℝ => Complex.exp (Complex.I * ((t / T * (T * u) : ℝ) : ℂ)) * (kHat (t / T) : ℂ)) =
      fun t => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (kHat (t / T) : ℂ) := by
    ext t; congr 2; push_cast; field_simp [hT.ne']
  rw [hpt] at hchg
  rw [hchg, Complex.real_smul]
  ring

theorem FT_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : 0 ≤ FT T u :=
  setIntegral_nonneg measurableSet_Iic fun _ _ => kT_nonneg hT _

theorem FT_le_one {T : ℝ} (hT : 0 < T) (u : ℝ) : FT T u ≤ 1 := by
  unfold FT
  rw [← kT_integral hT]
  exact setIntegral_le_integral (kT_integrable hT) (Eventually.of_forall (kT_nonneg hT.le))

/-- Heaviside step function matching a `Cut` (`closed`: `1` on `[0, ∞)`; `strict`: `1` on `(0, ∞)`). -/
def stepFn (c : Cut) (u : ℝ) : ℝ :=
  match c with
  | .closed => if 0 ≤ u then 1 else 0
  | .strict => if 0 < u then 1 else 0

/-- Rapid decay of `|H(u) - F_T(u)|` away from zero: `≤ C_m / (1 + T |u|)^m` for every `m : ℕ`. -/
theorem step_sub_FT_decay (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Cut) {T : ℝ}, 0 < T → ∀ u : ℝ,
      |stepFn c u - FT T u| ≤ C / (1 + T * |u|) ^ m := by
  obtain ⟨K, hK, hdec⟩ := ker_decay (m + 2)
  refine ⟨K + 1, by positivity, fun c T hT u => ?_⟩
  -- Bound both u ≥ 0 (tail ∫_{u}^∞ k_T) and u < 0 (tail ∫_{-∞}^u k_T) by ∫_{|u|}^∞ k_T
  have htail : ∀ a : ℝ, 0 ≤ a → (∫ v in Ioi a, kT T v) ≤ K / (1 + T * a) ^ m := by
    intro a ha
    have hcomp : (∫ v in Ioi a, kT T v) = ∫ w in Ioi (T * a), ker w := by
      unfold kT
      rw [integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi ker (a) hT]
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    rw [hcomp]
    have hdom : IntegrableOn (fun w : ℝ => K / (1 + w) ^ (m + 2)) (Ioi (T * a)) := by
      have hpos : 0 ≤ T * a := mul_nonneg hT.le ha
      have h1 : IntegrableOn (fun w : ℝ => (1 + w) ^ (-((m + 2 : ℕ) : ℝ))) (Ioi (T * a)) := by
        have hi := (integrableOn_Ioi_rpow_of_lt (a := -((m + 2 : ℕ) : ℝ)) (c := 1 + T * a)
          (by norm_cast; omega) (by linarith)).integrable_indicator measurableSet_Ioi
        have hi' := hi.comp_add_left 1
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine hi'.congr (Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ Ioi (T * a)
        · have hw' : 1 + w ∈ Ioi (1 + T * a) := by rw [mem_Ioi] at hw ⊢; linarith
          simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
        · have hw' : 1 + w ∉ Ioi (1 + T * a) := by rw [mem_Ioi] at hw ⊢; linarith
          simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      refine IntegrableOn.congr_fun (h1.const_mul K) (fun w hw => ?_) measurableSet_Ioi
      have hw0 : 0 < 1 + w := by linarith [mem_Ioi.mp hw]
      rw [div_eq_mul_inv, Real.rpow_neg hw0.le, Real.rpow_natCast]
    have hle := setIntegral_mono_on (ker_integrable.integrableOn) hdom measurableSet_Ioi fun w hw => by
      have hw0 : 0 ≤ w := le_trans (mul_nonneg hT.le ha) (le_of_lt (mem_Ioi.mp hw))
      simpa [abs_of_nonneg hw0] using hdec w
    -- Compute ∫_{T*a}^∞ (1 + w)^{-(m+2)} dw = (1 + T*a)^{-(m+1)} / (m+1) ≤ (1 + T*a)^{-m}
    have hcalc : (∫ w in Ioi (T * a), K / (1 + w) ^ (m + 2)) ≤ K / (1 + T * a) ^ m := by
      have hpos : 0 < 1 + T * a := by linarith [mul_nonneg hT.le ha]
      have hint_rpow : (∫ w in Ioi (T * a), (1 + w) ^ (-((m + 2 : ℕ) : ℝ))) =
          (1 + T * a) ^ (-((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
        have hsub : (∫ w in Ioi (T * a), (1 + w) ^ (-((m + 2 : ℕ) : ℝ))) =
            ∫ y in Ioi (1 + T * a), y ^ (-((m + 2 : ℕ) : ℝ)) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
          conv_rhs => rw [← integral_add_left_eq_self _ (1 : ℝ)]
          congr 1; ext w
          by_cases hw : w ∈ Ioi (T * a)
          · have hw' : 1 + w ∈ Ioi (1 + T * a) := by rw [mem_Ioi] at hw ⊢; linarith
            simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
          · have hw' : 1 + w ∉ Ioi (1 + T * a) := by rw [mem_Ioi] at hw ⊢; linarith
            simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
        have hval := integral_Ioi_rpow_of_lt (a := -((m + 2 : ℕ) : ℝ)) (c := 1 + T * a)
          (by norm_cast; omega) hpos
        rw [hsub, hval]
        have h1 : -((m + 2 : ℕ) : ℝ) + 1 = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, neg_div, div_neg, neg_neg]
      have heq_f : (∫ w in Ioi (T * a), K / (1 + w) ^ (m + 2)) =
          K * ∫ w in Ioi (T * a), (1 + w) ^ (-((m + 2 : ℕ) : ℝ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
        have hw0 : 0 < 1 + w := by linarith [mem_Ioi.mp hw, mul_nonneg hT.le ha]
        rw [div_eq_mul_inv, Real.rpow_neg hw0.le, Real.rpow_natCast]
      rw [heq_f, hint_rpow]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hbase1 : 1 ≤ 1 + T * a := by linarith [mul_nonneg hT.le ha]
      have hrpow_le : (1 + T * a) ^ (-((m + 1 : ℕ) : ℝ)) ≤ (1 + T * a) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 (by push_cast; linarith)
      have hdiv_le : (1 + T * a) ^ (-((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ≤
          (1 + T * a) ^ (-(m : ℝ)) :=
        (div_le_self (Real.rpow_nonneg hpos.le _) hm1).trans hrpow_le
      calc
        K * ((1 + T * a) ^ (-((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ))
            ≤ K * (1 + T * a) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le hK
        _ = K / (1 + T * a) ^ m := by rw [Real.rpow_neg hpos.le, Real.rpow_natCast, div_eq_mul_inv]
    exact hle.trans hcalc
  have h1_sub : ∀ x : ℝ, 1 - FT T x = ∫ v in Ioi x, kT T v := by
    intro x
    have hsplit : (∫ v in Iic x, kT T v) + (∫ v in Ioi x, kT T v) = ∫ v : ℝ, kT T v := by
      have hcompl : (Iic x)ᶜ = Ioi x := compl_Iic
      rw [← hcompl]
      exact integral_add_compl measurableSet_Iic (kT_integrable hT)
    rw [kT_integral hT] at hsplit
    unfold FT
    linarith
  have hneg_FT : ∀ x : ℝ, FT T (-x) = ∫ v in Ioi x, kT T v := by
    intro x
    unfold FT
    have h1 : (∫ v in Iic (-x), kT T v) = ∫ v in Iio (-x), kT T v :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    rw [h1]
    have h2 : (∫ v in Ioi x, kT T (-v)) = ∫ v in Iio (-x), kT T v := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
      have hneg := Measure.integral_comp_mul_left (Set.indicator (Iio (-x)) (kT T)) (-1)
      simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
      rw [← hneg]
      congr 1; ext v
      by_cases hv : v ∈ Ioi x
      · have hv' : -v ∈ Iio (-x) := by rw [mem_Ioi] at hv; rw [mem_Iio]; linarith
        simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
      · have hv' : -v ∉ Iio (-x) := by rw [mem_Ioi] at hv; rw [mem_Iio]; linarith
        simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
    rw [← h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ => kT_even T v
  have hle_K : ∀ a : ℝ, 0 ≤ a → K / (1 + T * a) ^ m ≤ (K + 1) / (1 + T * a) ^ m := fun a ha =>
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hu0 : u = 0
  · subst hu0
    have hab : |stepFn c 0 - FT T 0| ≤ 1 := by
      have h0 := FT_nonneg hT.le 0
      have h1 := FT_le_one hT 0
      cases c <;> simp [stepFn, abs_le] <;> constructor <;> linarith
    simpa [abs_zero, mul_zero, add_zero, one_pow, div_one] using hab.trans (by linarith)
  · rcases lt_or_gt_of_ne hu0 with hlt | hgt
    · have hst : stepFn c u = 0 := by cases c <;> simp [stepFn, not_le.mpr hlt, not_lt.mpr hlt.le]
      rw [hst, zero_sub, abs_neg, abs_of_nonneg (FT_nonneg hT.le u), abs_of_neg hlt]
      have hFT_u : FT T u = FT T (-(-u)) := by rw [neg_neg]
      rw [hFT_u, hneg_FT (-u)]
      exact (htail (-u) (by linarith)).trans (hle_K (-u) (by linarith))
    · have hst : stepFn c u = 1 := by cases c <;> simp [stepFn, hgt, hgt.le]
      rw [hst, abs_of_nonneg (sub_nonneg.mpr (FT_le_one hT u)), h1_sub u, abs_of_pos hgt]
      exact (htail u hgt.le).trans (hle_K u hgt.le)

end Weyl.Dyn
