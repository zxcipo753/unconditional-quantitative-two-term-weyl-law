module

public import TwoTermWeylLawLean.R10DynGaussian
public import TwoTermWeylLawLean.R10DynKernelDiff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal RealInnerProductSpace ComplexConjugate BigOperators

namespace Weyl.Dyn

variable {d : ℕ}

/-! ## Smooth radial cutoff `thetaCut` supported in `(1/2, 3/2)` and equal to `1` on `[3/4, 5/4]` -/

/-- Smooth radial cutoff `0 ≤ thetaCut ≤ 1`, `= 1` on `[3/4, 5/4]`, `= 0` outside `(1/2, 3/2)`. -/
def thetaBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def thetaCut (ρ : ℝ) : ℝ := thetaBump ρ

theorem thetaCut_contDiff : ContDiff ℝ ∞ thetaCut := thetaBump.contDiff

theorem thetaCut_nonneg (ρ : ℝ) : 0 ≤ thetaCut ρ := thetaBump.nonneg

theorem thetaCut_le_one (ρ : ℝ) : thetaCut ρ ≤ 1 := thetaBump.le_one

theorem thetaCut_eq_one {ρ : ℝ} (h1 : 3 / 4 ≤ ρ) (h2 : ρ ≤ 5 / 4) : thetaCut ρ = 1 := by
  apply thetaBump.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, abs_le]
  dsimp only [thetaBump]
  constructor <;> linarith

theorem thetaCut_eq_zero_of_le {ρ : ℝ} (h : ρ ≤ 1 / 2) : thetaCut ρ = 0 := by
  apply thetaBump.zero_of_le_dist
  rw [Real.dist_eq]
  have : 1 / 2 ≤ 1 - ρ := by linarith
  exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)

theorem thetaCut_eq_zero_of_ge {ρ : ℝ} (h : 3 / 2 ≤ ρ) : thetaCut ρ = 0 := by
  apply thetaBump.zero_of_le_dist
  rw [Real.dist_eq]
  have : 1 / 2 ≤ ρ - 1 := by linarith
  exact this.trans (le_abs_self _)

theorem thetaCut_hasCompactSupport : HasCompactSupport thetaCut :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2))
    fun ρ hρ => by
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact hρ (thetaCut_eq_zero_of_le h1.le)
      · exact hρ (thetaCut_eq_zero_of_ge h2.le)

theorem thetaCut_eq_zero_of_notMem_Ioo {ρ : ℝ} (h : ρ ∉ Ioo (1 / 2 : ℝ) (3 / 2)) :
    thetaCut ρ = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h1 | h2
  · exact thetaCut_eq_zero_of_le h1
  · exact thetaCut_eq_zero_of_ge h2

/-! ## Gaussian moments and tail bounds -/

/-- Any polynomial moment `‖Z‖ ^ m * gauss Z ^ 2` is integrable on `V d`. -/
theorem integrable_norm_pow_gauss_sq (d m : ℕ) :
    Integrable (fun Z : V d => ‖Z‖ ^ m * gauss Z ^ 2) := by
  -- Use ‖Z‖^m * exp(-‖Z‖²/2) ≤ C_m so ‖Z‖^m * exp(-‖Z‖²) ≤ C_m * exp(-‖Z‖²/2)
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ m * Real.exp (-r ^ 2 / 2) ≤ C := by
    have htend : Tendsto (fun r : ℝ => r ^ m * Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
      have h2 : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop := by
        have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
        exact hsq.atTop_div_const (by norm_num)
      have hcomp := h1.comp h2
      refine squeeze_zero_norm' ?_ hcomp
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
      have hr0 : 0 ≤ r := by linarith
      have hr_le : r ≤ r ^ 2 / 2 := by nlinarith
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 m) (Real.exp_pos _).le)]
      simp only [Function.comp_apply, neg_div]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr_le m) (Real.exp_pos _).le
    obtain ⟨R, hR⟩ := (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).exists_forall_of_atTop
    have hcont : Continuous (fun r : ℝ => r ^ m * Real.exp (-r ^ 2 / 2)) := by fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max (max M 0) 1, by positivity, fun r hr => ?_⟩
    by_cases hle : r ≤ max R 0
    · have := hM r ⟨hr, hle⟩
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr m) (Real.exp_pos _).le)] at this
      exact this.trans ((le_max_left M 0).trans (le_max_left _ 1))
    · have hRle : R ≤ r := (le_max_left R 0).trans (not_le.mp hle).le
      have hb := hR r hRle
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hr m) (Real.exp_pos _).le)] at hb
      exact hb.le.trans (le_max_right _ 1)
  obtain ⟨C, hC0, hC⟩ := hbound
  -- Integrability of exp(-‖Z‖²/2) via rescaling integrable_gauss_sq
  have hexp_half : Integrable (fun Z : V d => Real.exp (-‖Z‖ ^ 2 / 2)) := by
    have h1 := (integrable_gauss_sq d).comp_smul (show (Real.sqrt 2)⁻¹ ≠ 0 by positivity)
    have h2 : (fun Z : V d => Real.exp (-‖Z‖ ^ 2 / 2)) =
        fun Z => Real.pi ^ ((d : ℝ) / 2) * gauss ((Real.sqrt 2)⁻¹ • Z) ^ 2 := by
      ext Z
      rw [gauss_sq_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← mul_assoc, ← Real.rpow_add Real.pi_pos,
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      congr 1; ring
    rw [h2]
    exact h1.const_mul _
  refine (hexp_half.const_mul (C * Real.pi ^ (-(d : ℝ) / 2))).mono'
    ((continuous_norm.pow m |>.mul (gauss_contDiff.continuous.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg Z) m) (sq_nonneg _)), gauss_sq_eq]
  have hsplit : Real.exp (-‖Z‖ ^ 2) = Real.exp (-‖Z‖ ^ 2 / 2) * Real.exp (-‖Z‖ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have h1 := hC ‖Z‖ (norm_nonneg Z)
  calc
    ‖Z‖ ^ m * (Real.pi ^ (-(d : ℝ) / 2) * (Real.exp (-‖Z‖ ^ 2 / 2) * Real.exp (-‖Z‖ ^ 2 / 2)))
        = (‖Z‖ ^ m * Real.exp (-‖Z‖ ^ 2 / 2)) * (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2 / 2)) := by ring
    _ ≤ C * (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2 / 2) := by ring

/-- Gaussian Markov tail bound: `∫_{‖ζ‖ > R} gauss ζ ^ 2 ≤ M_m * R ^ (-m)`. -/
theorem gauss_sq_tail_bound (d m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      (∫ ζ in {ζ : V d | R < ‖ζ‖}, gauss ζ ^ 2) ≤ C / R ^ m := by
  let C := ∫ ζ : V d, ‖ζ‖ ^ m * gauss ζ ^ 2
  refine ⟨C, integral_nonneg fun ζ => mul_nonneg (pow_nonneg (norm_nonneg ζ) m) (sq_nonneg _),
    fun R hR => ?_⟩
  have hRpow : 0 < R ^ m := pow_pos hR m
  rw [le_div_iff₀ hRpow, mul_comm, ← integral_const_mul]
  have hset : MeasurableSet {ζ : V d | R < ‖ζ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  calc
    (∫ ζ in {ζ : V d | R < ‖ζ‖}, R ^ m * gauss ζ ^ 2)
        ≤ ∫ ζ in {ζ : V d | R < ‖ζ‖}, ‖ζ‖ ^ m * gauss ζ ^ 2 := by
          refine setIntegral_mono_on ((integrable_gauss_sq d).const_mul _).integrableOn
            (integrable_norm_pow_gauss_sq d m).integrableOn hset fun ζ hζ => ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (le_of_lt hζ) m) (sq_nonneg _)
    _ ≤ ∫ ζ : V d, ‖ζ‖ ^ m * gauss ζ ^ 2 :=
          setIntegral_le_integral (integrable_norm_pow_gauss_sq d m)
            (Eventually.of_forall fun ζ => mul_nonneg (pow_nonneg (norm_nonneg ζ) m) (sq_nonneg _))

/-! ## Free Gaussian autocorrelation and exact Fourier convolution identities -/

/-- Exact free Euclidean Gaussian Schrödinger autocorrelation at momentum `p` and time `t`. -/
def corr0 (h : ℝ) (p : V d) (t : ℝ) : ℂ :=
  ∫ ζ : V d, (gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))

theorem norm_corr0_le_one (h : ℝ) (p : V d) (t : ℝ) : ‖corr0 h p t‖ ≤ 1 := by
  calc
    ‖corr0 h p t‖
        ≤ ∫ ζ : V d, ‖(gauss ζ ^ 2 : ℂ) *
            Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ ζ : V d, gauss ζ ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          dsimp only
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le,
            show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
              ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := integral_gauss_sq d

theorem corr0_continuous (h : ℝ) (p : V d) : Continuous (fun t : ℝ => corr0 h p t) := by
  refine continuous_of_dominated (bound := fun ζ : V d => gauss ζ ^ 2) ?_ ?_ (integrable_gauss_sq d) ?_
  · intro t
    have hc : Continuous (fun ζ : V d =>
        (gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) :=
      ((Complex.continuous_ofReal.comp gauss_contDiff.continuous).pow 2).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))
    exact hc.aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun ζ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le,
      show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
        ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine Eventually.of_forall fun ζ => ?_
    fun_prop

/-- Free smoothed spectral density `(k_T * dγ_z^0)(u)` (depends only on direction `v`). -/
def freeConvK (d : ℕ) (h T : ℝ) (v : Dir d) (u : ℝ) : ℝ :=
  ∫ ζ : V d, gauss ζ ^ 2 *
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) * kT T (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)

/-- Free primitive difference `((F_T - F_{s₀}) * dγ_z^0)(u)`. -/
def freeConvDiff (d : ℕ) (h T s₀ : ℝ) (v : Dir d) (u : ℝ) : ℝ :=
  ∫ ζ : V d, gauss ζ ^ 2 *
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
      (FT T (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
       FT s₀ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))

/-- Helper: general Fourier inversion for a bounded integrable window `W : ℝ → ℂ` with real
inverse transform `Φ(w) = (2π)⁻¹ ∫ W(t) e^{itw} dt`. -/
private theorem freeConv_eq_fourier_general {h : ℝ} (v : Dir d) (u : ℝ)
    {W : ℝ → ℂ} (hW_int : Integrable W volume)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |Φ w| ≤ M)
    (hΦ_eq : ∀ w : ℝ, (Φ w : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * w : ℝ) : ℂ))) :
    ((∫ ζ : V d, gauss ζ ^ 2 *
        ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
          Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * corr0 h (ρ • v.val) t := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  -- Restrict ρ to compact interval Icc (1/2) (3/2) since thetaCut vanishes outside it
  have hrho_int_bound : IntegrableOn (fun ρ : ℝ => thetaCut ρ * ρ ^ (d - 1)) (Ioi 0) volume := by
    have hcont : Continuous (fun ρ : ℝ => thetaCut ρ * ρ ^ (d - 1)) :=
      thetaCut_contDiff.continuous.mul (continuous_id.pow _)
    have hcomp : HasCompactSupport (fun ρ : ℝ => thetaCut ρ * ρ ^ (d - 1)) :=
      thetaCut_hasCompactSupport.mul_right
    exact (hcont.integrable_of_hasCompactSupport hcomp).integrableOn
  -- Step 1: Rewrite inner Φ using hΦ_eq and swap t and (ρ, ζ) via Fubini
  have hprod_int : Integrable
      (fun q : ℝ × (ℝ × V d) =>
        W q.1 * Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
          (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
            ((gauss q.2.2 ^ 2 : ℂ) *
              Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ)))))
      (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) := by
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × (ℝ × V d) =>
          W q.1 * Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss q.2.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ)))))
        (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) := by
      have hm1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × V d) => W q.1)
          (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :=
        hW_int.aestronglyMeasurable.comp_fst
      have hc2 : Continuous (fun q : ℝ × (ℝ × V d) =>
          Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss q.2.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))))) := by
        have h1 : Continuous (fun q : ℝ × (ℝ × V d) => thetaCut q.2.1 * q.2.1 ^ (d - 1)) :=
          (thetaCut_contDiff.continuous.comp (continuous_fst.comp continuous_snd)).mul
            ((continuous_fst.comp continuous_snd).pow _)
        have h2 : Continuous (fun q : ℝ × (ℝ × V d) => (gauss q.2.2 : ℂ) ^ 2) :=
          (Complex.continuous_ofReal.comp (gauss_contDiff.continuous.comp (continuous_snd.comp continuous_snd))).pow 2
        have h3 : Continuous (fun q : ℝ × (ℝ × V d) => q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h) := by
          fun_prop
        have h4 : Continuous (fun q : ℝ × (ℝ × V d) => Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ))) := by
          fun_prop
        have h5 : Continuous (fun q : ℝ × (ℝ × V d) =>
            Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h3))
        exact h4.mul ((Complex.continuous_ofReal.comp h1).mul (h2.mul h5))
      have heq : (fun q : ℝ × (ℝ × V d) =>
          W q.1 * Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss q.2.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))))) =
          fun q => W q.1 * (Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss q.2.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))))) := by
        funext q; ring
      rw [heq]
      exact hm1.mul hc2.aestronglyMeasurable
    have hdom : Integrable (fun q : ℝ × (ℝ × V d) =>
        ‖W q.1‖ * ((thetaCut q.2.1 * q.2.1 ^ (d - 1)) * gauss q.2.2 ^ 2))
        (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :=
      hW_int.norm.mul_prod (hrho_int_bound.mul_prod (integrable_gauss_sq d))
    refine hdom.mono' hmeas ?_
    have hae_rho : ∀ᵐ q : ℝ × (ℝ × V d) ∂(volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)),
        0 < q.2.1 := by
      have h1 : ∀ᵐ p : ℝ × V d ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
        Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst) |>.mpr
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => Eventually.of_forall fun _ => hρ)
      exact Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) |>.mpr
        (Eventually.of_forall fun _ => h1)
    filter_upwards [hae_rho] with ⟨t, ρ, ζ⟩ hρ
    dsimp only at hρ ⊢
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show -Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
        ((-(t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)),
      Real.norm_of_nonneg (gauss_pos _).le]
  -- Also integrability on (ℝ × V d) for each fixed t (and on (V d × ℝ) for the LHS)
  have hRHS_inner : ∀ t : ℝ,
      (∫ p : ℝ × V d,
        W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
            ((gauss p.2 ^ 2 : ℂ) *
              Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =
      W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * corr0 h (ρ • v.val) t := by
    intro t
    rw [integral_const_mul]
    congr 1
    have hp_int : Integrable (fun p : ℝ × V d =>
        ((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
          ((gauss p.2 ^ 2 : ℂ) *
            Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hdom := hrho_int_bound.mul_prod (integrable_gauss_sq d)
      refine hdom.mono' (by
        have h1 : Continuous (fun p : ℝ × V d => thetaCut p.1 * p.1 ^ (d - 1)) :=
          (thetaCut_contDiff.continuous.comp continuous_fst).mul (continuous_fst.pow _)
        have h2 : Continuous (fun p : ℝ × V d => (gauss p.2 : ℂ) ^ 2) :=
          (Complex.continuous_ofReal.comp (gauss_contDiff.continuous.comp continuous_snd)).pow 2
        have h3 : Continuous (fun p : ℝ × V d => t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h) := by
          fun_prop
        exact ((Complex.continuous_ofReal.comp h1).mul
          (h2.mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h3))))).aestronglyMeasurable) ?_
      have h1 : ∀ᵐ p : ℝ × V d ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
        Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst) |>.mpr
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => Eventually.of_forall fun _ => hρ)
      filter_upwards [h1] with ⟨ρ, ζ⟩ hρ
      dsimp only at hρ ⊢
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)),
        Real.norm_of_nonneg (gauss_pos _).le,
        show -Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
          ((-(t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [integral_prod _ hp_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    dsimp only
    rw [integral_const_mul]
    rfl
  have hLHS_inner : ∀ p : ℝ × V d,
      ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ t : ℝ,
          W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss p.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))) =
      ((gauss p.2 ^ 2 * (thetaCut p.1 * p.1 ^ (d - 1) *
        Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)) : ℝ) : ℂ) := by
    rintro ⟨ρ, ζ⟩
    have hfactor : (fun t : ℝ =>
        W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          (((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
            ((gauss ζ ^ 2 : ℂ) *
              Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))))) =
        fun t => ((gauss ζ ^ 2 * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
          (W t * Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ))) := by
      funext t
      have hexp : Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      push_cast
      calc
        W t * Complex.exp (Complex.I * ((t : ℂ) * (u : ℂ))) *
            (((thetaCut ρ : ℂ) * (ρ : ℂ) ^ (d - 1)) *
              ((gauss ζ : ℂ) ^ 2 * Complex.exp (-Complex.I * ((t : ℂ) * (‖ρ • v.val + Real.sqrt h • ζ‖ : ℂ) ^ 2 / (h : ℂ)))))
            = (gauss ζ : ℂ) ^ 2 * ((thetaCut ρ : ℂ) * (ρ : ℂ) ^ (d - 1)) *
                (W t * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)))) := by
              push_cast; ring
        _ = (gauss ζ : ℂ) ^ 2 * ((thetaCut ρ : ℂ) * (ρ : ℂ) ^ (d - 1)) *
              (W t * Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ))) := by
              rw [hexp]
        _ = _ := by push_cast; ring
    rw [hfactor, integral_const_mul]
    have hΦ := hΦ_eq (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)
    calc
      ((2 * Real.pi)⁻¹ : ℂ) *
          (((gauss ζ ^ 2 * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
            ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ)))
          = ((gauss ζ ^ 2 * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
              (((2 * Real.pi)⁻¹ : ℂ) *
                ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ))) := by
            ring
      _ = ((gauss ζ ^ 2 * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
            (Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℂ) := by rw [← hΦ]
      _ = _ := by push_cast; ring
  have hLHS_prod_int : Integrable (fun p : ℝ × V d =>
      gauss p.2 ^ 2 * (thetaCut p.1 * p.1 ^ (d - 1) *
        Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hdom := (hrho_int_bound.mul_prod (integrable_gauss_sq d)).const_mul (max M 0)
    have hcont : Continuous (fun p : ℝ × V d =>
        gauss p.2 ^ 2 * (thetaCut p.1 * p.1 ^ (d - 1) *
          Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h))) := by
      have h1 : Continuous (fun p : ℝ × V d => gauss p.2 ^ 2) :=
        (gauss_contDiff.continuous.comp continuous_snd).pow 2
      have h2 : Continuous (fun p : ℝ × V d => thetaCut p.1 * p.1 ^ (d - 1)) :=
        (thetaCut_contDiff.continuous.comp continuous_fst).mul (continuous_fst.pow _)
      have h3 : Continuous (fun p : ℝ × V d => Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)) :=
        hΦ_cont.comp (by fun_prop)
      exact h1.mul (h2.mul h3)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    have h1 : ∀ᵐ p : ℝ × V d ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
      Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst) |>.mpr
        ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => Eventually.of_forall fun _ => hρ)
    filter_upwards [h1] with ⟨ρ, ζ⟩ hρ
    dsimp only at hρ ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le (d - 1)))]
    have hleM : |Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)| ≤ max M 0 :=
      (hM _).trans (le_max_left M 0)
    have hmul := mul_le_mul_of_nonneg_left hleM (mul_nonneg (sq_nonneg (gauss ζ))
      (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le (d - 1))))
    linarith
  have hswap := integral_integral_swap (f := fun (t : ℝ) (p : ℝ × V d) =>
      W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
          ((gauss p.2 ^ 2 : ℂ) *
            Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))) hprod_int
  have hLHS_real : (∫ ζ : V d, gauss ζ ^ 2 *
        ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
          Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)) =
      ∫ p : ℝ × V d, gauss p.2 ^ 2 * (thetaCut p.1 * p.1 ^ (d - 1) *
        Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integral_prod_symm _ hLHS_prod_int]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [integral_const_mul]
  rw [hLHS_real]
  calc
    ((∫ p : ℝ × V d, gauss p.2 ^ 2 * (thetaCut p.1 * p.1 ^ (d - 1) *
          Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) : ℝ) : ℂ)
        = ∫ p : ℝ × V d, ((gauss p.2 ^ 2 * (thetaCut p.1 * p.1 ^ (d - 1) *
            Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)) : ℝ) : ℂ)
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
          simpa using (Complex.ofRealCLM.integral_comp_comm hLHS_prod_int).symm
    _ = ∫ p : ℝ × V d, ((2 * Real.pi)⁻¹ : ℂ) *
          (∫ t : ℝ,
            W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
              (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
                ((gauss p.2 ^ 2 : ℂ) *
                  Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ)))) ∂volume)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
          refine integral_congr_ae (Eventually.of_forall fun p => (hLHS_inner p).symm)
    _ = ((2 * Real.pi)⁻¹ : ℂ) * ∫ p : ℝ × V d, ∫ t : ℝ,
          W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss p.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ)))) ∂volume
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := integral_const_mul _ _
    _ = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, ∫ p : ℝ × V d,
          W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
              ((gauss p.2 ^ 2 : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by rw [← hswap]
    _ = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * corr0 h (ρ • v.val) t := by
          congr 1; refine integral_congr_ae (Eventually.of_forall hRHS_inner)

/-- Continuity of `FT T` for `T > 0`. -/
private theorem FT_continuous {T : ℝ} (hT : 0 < T) : Continuous (FT T) := by
  have hcont : Continuous (kT T) :=
    continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))
  have hint := kT_integrable hT
  have heq : FT T = fun u => FT T 0 + ∫ v in (0 : ℝ)..u, kT T v := by
    funext u
    unfold FT
    rcases le_total 0 u with hu | hu
    · rw [intervalIntegral.integral_of_le hu,
        ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
        Iic_union_Ioc_eq_Iic hu]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu]
      have h1 : (∫ v in Iic (0 : ℝ), kT T v) = (∫ v in Iic u, kT T v) + ∫ v in Ioc u 0, kT T v := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn,
          Iic_union_Ioc_eq_Iic hu]
      linarith
  rw [heq]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0)

theorem freeConvK_eq_fourier {h T : ℝ} (hT : 0 < T) (v : Dir d) (u : ℝ) :
    ((freeConvK d h T v u : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, (kHat (t / T) : ℂ) *
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * corr0 h (ρ • v.val) t := by
  have hW_int : Integrable (fun t : ℝ => (kHat (t / T) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (kHat_contDiff.continuous.comp (continuous_id.div_const T))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun t ht => by
        by_contra hnot
        have habs : T < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hge : 2 / 3 ≤ |t / T| := by
          rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; linarith
        exact ht (by simp [kHat_eq_zero_of_abs_ge hge]))
  have hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |kT T w| ≤ M := by
    obtain ⟨C, _, hC⟩ := ker_decay 0
    refine ⟨T * C, fun w => ?_⟩
    rw [abs_of_nonneg (kT_nonneg hT.le w), kT]
    have := hC (T * w)
    simp only [pow_zero, div_one] at this
    exact mul_le_mul_of_nonneg_left this hT.le
  exact freeConv_eq_fourier_general v u hW_int
    (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))
    hΦ_bdd (fun w => by
      rw [kT_eq_fourier hT w]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))

theorem freeConvDiff_eq_fourier {h T s₀ : ℝ} (hs : 0 < s₀) (hle : s₀ ≤ T) (v : Dir d) (u : ℝ) :
    ((freeConvDiff d h T s₀ v u : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, diffHat T s₀ t *
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * corr0 h (ρ • v.val) t := by
  obtain ⟨_, _, hdiff_int⟩ := diffHat_integrable_and_L1
  have hT : 0 < T := hs.trans_le hle
  have hW_int : Integrable (diffHat T s₀) volume := (hdiff_int hs hle).1
  have hΦ_cont : Continuous (fun w : ℝ => FT T w - FT s₀ w) :=
    (FT_continuous hT).sub (FT_continuous hs)
  have hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |FT T w - FT s₀ w| ≤ M := by
    refine ⟨2, fun w => ?_⟩
    have h1 := FT_nonneg hT.le w
    have h2 := FT_le_one hT w
    have h3 := FT_nonneg hs.le w
    have h4 := FT_le_one hs w
    rw [abs_le]; constructor <;> linarith
  exact freeConv_eq_fourier_general v u hW_int hΦ_cont hΦ_bdd
    (fun w => by
      rw [FT_sub_FT_eq_fourier hs hle w]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))

/-! ## Radial pushforward density `D_ζ(E)` and uniform `eq:freeconv` bounds -/

/-- Radial pushforward density `D_ζ(E)` for `‖δ • ζ‖ ≤ 1/8`.
On `E = ‖ρ v + δ ζ‖² = (ρ + a)² + b²` (where `a = ⟪v, δ ζ⟫`, `b² = ‖δ ζ‖² - a²`),
the inverse is `ρ(E) = -a + √(E - b²)` and `D_ζ(E) = thetaCut(ρ(E)) * ρ(E)^(d-1) / (2 √(E - b²))`. -/
private def radialDensity (d : ℕ) (a bsq E : ℝ) : ℝ :=
  if E ≤ bsq then 0
  else
    let s := Real.sqrt (E - bsq)
    let ρ := s - a
    thetaCut ρ * ρ ^ (d - 1) / (2 * s)

private theorem radialDensity_eq_zero_of_outside {a bsq E : ℝ} (ha : |a| ≤ 1 / 8)
    (hb : 0 ≤ bsq) (hb1 : bsq ≤ 1 / 64)
    (hE : E ≤ 1 / 16 ∨ 3 ≤ E) : radialDensity d a bsq E = 0 := by
  unfold radialDensity
  split_ifs with hle
  · rfl
  · push Not at hle
    have ha' := abs_le.mp ha
    rcases hE with hlo | hhi
    · have hs_le : Real.sqrt (E - bsq) ≤ 1 / 4 := by
        rw [Real.sqrt_le_iff]; constructor; norm_num; linarith
      have hρ_le : Real.sqrt (E - bsq) - a ≤ 1 / 2 := by linarith
      simp [thetaCut_eq_zero_of_le hρ_le]
    · have hs_ge : 13 / 8 ≤ Real.sqrt (E - bsq) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      have hρ_ge : 3 / 2 ≤ Real.sqrt (E - bsq) - a := by linarith
      simp [thetaCut_eq_zero_of_ge hρ_ge]

/-- Uniform `C¹` Lipschitz bound and near-1 approximation for `radialDensity d a bsq`. -/
private theorem radialDensity_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C₀ C₁ C₂ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ a bsq : ℝ, |a| ≤ 1 / 8 → 0 ≤ bsq → bsq ≤ 1 / 64 →
        Continuous (radialDensity d a bsq) ∧
        (∀ E : ℝ, |radialDensity d a bsq E| ≤ C₀) ∧
        (∀ E₁ E₂ : ℝ, |radialDensity d a bsq E₁ - radialDensity d a bsq E₂| ≤ C₁ * |E₁ - E₂|) ∧
        (∀ E ∈ Icc (7 / 8 : ℝ) (9 / 8),
          |radialDensity d a bsq E - (1 / 2 : ℝ) * E ^ ((d : ℝ) / 2 - 1)| ≤ C₂ * (|a| + bsq)) := by
  -- Auxiliary smooth function Ψ(s, a) = thetaCut(s - a) * (s - a)^(d-1) / (2s) on s ≥ 1/4
  -- Note thetaCut(s - a) = 0 whenever s ≤ 3/8 (since |a| ≤ 1/8 → s - a ≤ 1/2) or s ≥ 13/8 (s - a ≥ 3/2)
  have hθ_deriv_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ ρ : ℝ, |deriv thetaCut ρ| ≤ M₁ := by
    have hc : Continuous (deriv thetaCut) := thetaCut_contDiff.continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support thetaCut_hasCompactSupport.deriv
    exact ⟨max M 0, le_max_right M 0, fun ρ => (hM ρ).trans (le_max_left M 0)⟩
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hθ_deriv_bdd
  -- Uniform bound on radialDensity and its derivative in E
  let C₀ : ℝ := 2 ^ d
  let C₁ : ℝ := 8 * (M₁ * 2 ^ d + (d : ℝ) * 2 ^ d + 4 * 2 ^ d)
  -- For near-1 approximation: for E ∈ [7/8, 9/8], |a| ≤ 1/8, 0 ≤ bsq ≤ 1/64:
  -- s = √(E - bsq) ∈ [√(55/64), √(9/8)] ⊂ [0.92, 1.07], so ρ = s - a ∈ [0.79, 1.20] ⊂ [3/4, 5/4], so thetaCut ρ = 1!
  let C₂ : ℝ := 4 * (d : ℝ) * 2 ^ d + 8 * 2 ^ d
  refine ⟨C₀, C₁, C₂, by positivity, by positivity, by positivity, fun a bsq ha hb hb1 => ?_⟩
  have ha' := abs_le.mp ha
  have hsupp_E : ∀ E : ℝ, E ≤ 1 / 16 ∨ 3 ≤ E → radialDensity d a bsq E = 0 :=
    fun E hE => radialDensity_eq_zero_of_outside ha hb hb1 hE
  -- On E > 1/32, E - bsq > 1/64 > 0, so radialDensity agrees with a smooth formula
  have hsmooth_gt : ∀ E : ℝ, 1 / 32 < E →
      HasDerivAt (radialDensity d a bsq)
        (((deriv thetaCut (Real.sqrt (E - bsq) - a) * (Real.sqrt (E - bsq) - a) ^ (d - 1) +
            thetaCut (Real.sqrt (E - bsq) - a) * (((d - 1 : ℕ) : ℝ) * (Real.sqrt (E - bsq) - a) ^ (d - 2))) *
          (2 * Real.sqrt (E - bsq)) -
          thetaCut (Real.sqrt (E - bsq) - a) * (Real.sqrt (E - bsq) - a) ^ (d - 1) * 2) /
          (2 * Real.sqrt (E - bsq)) ^ 2 * (1 / (2 * Real.sqrt (E - bsq)))) E := by
    intro E hE
    have hEbsq : 0 < E - bsq := by linarith
    have hs_pos : 0 < Real.sqrt (E - bsq) := Real.sqrt_pos.mpr hEbsq
    have hev : radialDensity d a bsq =ᶠ[𝓝 E]
        fun x => thetaCut (Real.sqrt (x - bsq) - a) * (Real.sqrt (x - bsq) - a) ^ (d - 1) /
          (2 * Real.sqrt (x - bsq)) := by
      filter_upwards [lt_mem_nhds hE] with x hx
      unfold radialDensity
      rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hs_d : HasDerivAt (fun x => Real.sqrt (x - bsq)) (1 / (2 * Real.sqrt (E - bsq))) E := by
      have hsub : HasDerivAt (fun x => x - bsq) 1 E := (hasDerivAt_id E).sub_const bsq
      simpa using (hsub.sqrt hEbsq.ne')
    have hρ_d : HasDerivAt (fun x => Real.sqrt (x - bsq) - a) (1 / (2 * Real.sqrt (E - bsq))) E :=
      hs_d.sub_const a
    have hθ_d : HasDerivAt (fun x => thetaCut (Real.sqrt (x - bsq) - a))
        (deriv thetaCut (Real.sqrt (E - bsq) - a) * (1 / (2 * Real.sqrt (E - bsq)))) E :=
      ((thetaCut_contDiff.differentiable (by simp) _).hasDerivAt).comp E hρ_d
    have hpow_d : HasDerivAt (fun x => (Real.sqrt (x - bsq) - a) ^ (d - 1))
        (((d - 1 : ℕ) : ℝ) * (Real.sqrt (E - bsq) - a) ^ (d - 2) * (1 / (2 * Real.sqrt (E - bsq)))) E := by
      have hd1 : d - 1 - 1 = d - 2 := by omega
      have h1 := hρ_d.pow (d - 1)
      rw [hd1] at h1
      exact h1
    have hnum_d : HasDerivAt (fun x => thetaCut (Real.sqrt (x - bsq) - a) * (Real.sqrt (x - bsq) - a) ^ (d - 1))
        ((deriv thetaCut (Real.sqrt (E - bsq) - a) * (Real.sqrt (E - bsq) - a) ^ (d - 1) +
          thetaCut (Real.sqrt (E - bsq) - a) * (((d - 1 : ℕ) : ℝ) * (Real.sqrt (E - bsq) - a) ^ (d - 2))) *
          (1 / (2 * Real.sqrt (E - bsq)))) E := by
      have hm := hθ_d.mul hpow_d
      exact hm.congr_deriv (by ring)
    have hden_d : HasDerivAt (fun x => 2 * Real.sqrt (x - bsq)) (2 * (1 / (2 * Real.sqrt (E - bsq)))) E :=
      hs_d.const_mul 2
    have hq := hnum_d.div hden_d (by positivity : 2 * Real.sqrt (E - bsq) ≠ 0)
    exact hq.congr_deriv (by ring)
  have hdiff : Differentiable ℝ (radialDensity d a bsq) := by
    intro E
    by_cases hE : 1 / 32 < E
    · exact (hsmooth_gt E hE).differentiableAt
    · have hev : radialDensity d a bsq =ᶠ[𝓝 E] (fun _ => 0) :=
        Filter.Eventually.mono (Iio_mem_nhds (by linarith : E < 1 / 16)) fun x hx =>
          hsupp_E x (Or.inl (le_of_lt hx))
      exact ((hasDerivAt_const E (0 : ℝ)).congr_of_eventuallyEq hev).differentiableAt
  have hderiv_bdd : ∀ E : ℝ, ‖deriv (radialDensity d a bsq) E‖ ≤ C₁ := by
    intro E
    by_cases hE : E ≤ 1 / 16 ∨ 3 ≤ E
    · -- On open neighborhood of E (except endpoints 1/16, 3 handled by continuity? Wait: if E ≤ 1/16, check E < 1/16!)
      by_cases hlt : E < 1 / 16 ∨ 3 < E
      · have hev : radialDensity d a bsq =ᶠ[𝓝 E] (fun _ => 0) := by
          rcases hlt with h1 | h2
          · exact Filter.Eventually.mono (Iio_mem_nhds h1) fun x hx => hsupp_E x (Or.inl (le_of_lt hx))
          · exact Filter.Eventually.mono (Ioi_mem_nhds h2) fun x hx => hsupp_E x (Or.inr (le_of_lt hx))
        rw [((hasDerivAt_const E (0 : ℝ)).congr_of_eventuallyEq hev).deriv, norm_zero]
        positivity
      · -- E = 1/16 or E = 3; both > 1/32, so hsmooth_gt applies and thetaCut = deriv thetaCut = 0!
        have hgt : 1 / 32 < E := by
          rcases hE with h1 | h2 <;> [have := (not_or.mp hlt).1; have := (not_or.mp hlt).2] <;> linarith
        have hEbsq : 0 < E - bsq := by linarith
        have hs_pos : 0 < Real.sqrt (E - bsq) := Real.sqrt_pos.mpr hEbsq
        have hs_ge : 1 / 8 ≤ Real.sqrt (E - bsq) := by
          rw [Real.le_sqrt (by norm_num) hEbsq.le]; norm_num; linarith
        have hρ_out : Real.sqrt (E - bsq) - a ∉ Ioo (1 / 2 : ℝ) (3 / 2) := by
          rcases hE with h1 | h2
          · have hs_le : Real.sqrt (E - bsq) ≤ 1 / 4 := by
              rw [Real.sqrt_le_iff]; constructor; norm_num; linarith
            intro hmem; linarith [hmem.1]
          · have hs_ge' : 13 / 8 ≤ Real.sqrt (E - bsq) := by
              rw [Real.le_sqrt (by norm_num) hEbsq.le]; norm_num; linarith
            intro hmem; linarith [hmem.2]
        have hθ0 : thetaCut (Real.sqrt (E - bsq) - a) = 0 := thetaCut_eq_zero_of_notMem_Ioo hρ_out
        have hdθ0 : deriv thetaCut (Real.sqrt (E - bsq) - a) = 0 := by
          have hev : thetaCut =ᶠ[𝓝 (Real.sqrt (E - bsq) - a)] (fun _ => 0) := by
            rcases hE with h1 | h2
            · have hs_le : Real.sqrt (E - bsq) ≤ 1 / 4 := by
                rw [Real.sqrt_le_iff]; constructor; norm_num; linarith
              exact Filter.Eventually.mono (Iio_mem_nhds (by linarith : Real.sqrt (E - bsq) - a < 1 / 2))
                fun r hr => thetaCut_eq_zero_of_le (le_of_lt hr)
            · have hs_gt' : 13 / 8 < Real.sqrt (E - bsq) := by
                rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
              exact Filter.Eventually.mono (Ioi_mem_nhds (by linarith : 3 / 2 < Real.sqrt (E - bsq) - a))
                fun r hr => thetaCut_eq_zero_of_ge (le_of_lt hr)
          exact ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        rw [(hsmooth_gt E hgt).deriv, hθ0, hdθ0]
        simp only [zero_mul, add_zero, sub_zero, zero_div, norm_zero]
        positivity
    · push Not at hE
      have hgt : 1 / 32 < E := by linarith [hE.1]
      rw [(hsmooth_gt E hgt).deriv, Real.norm_eq_abs]
      set s := Real.sqrt (E - bsq)
      set ρ := s - a
      by_cases hρ_mem : ρ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      · have hs_ge : 3 / 8 ≤ s := by linarith [hρ_mem.1]
        have hρ_pos : 0 ≤ ρ := by linarith [hρ_mem.1]
        have hρ_le2 : ρ ≤ 2 := by linarith [hρ_mem.2]
        have hpow1 : ρ ^ (d - 1) ≤ 2 ^ d :=
          (pow_le_pow_left₀ hρ_pos hρ_le2 (d - 1)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have hpow2 : ρ ^ (d - 2) ≤ 2 ^ d :=
          (pow_le_pow_left₀ hρ_pos hρ_le2 (d - 2)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have h2s_ge : 3 / 4 ≤ 2 * s := by linarith
        have h2s_pos : 0 < 2 * s := by linarith
        have hfrac : |((deriv thetaCut ρ * ρ ^ (d - 1) +
            thetaCut ρ * (((d - 1 : ℕ) : ℝ) * ρ ^ (d - 2))) * (2 * s) -
            thetaCut ρ * ρ ^ (d - 1) * 2) / (2 * s) ^ 2 * (1 / (2 * s))| ≤
            (|deriv thetaCut ρ * ρ ^ (d - 1)| + |thetaCut ρ * (((d - 1 : ℕ) : ℝ) * ρ ^ (d - 2))|) / (2 * s) ^ 2 +
            |thetaCut ρ * ρ ^ (d - 1) * 2| / (2 * s) ^ 3 := by
          have heq : ((deriv thetaCut ρ * ρ ^ (d - 1) +
              thetaCut ρ * (((d - 1 : ℕ) : ℝ) * ρ ^ (d - 2))) * (2 * s) -
              thetaCut ρ * ρ ^ (d - 1) * 2) / (2 * s) ^ 2 * (1 / (2 * s)) =
              (deriv thetaCut ρ * ρ ^ (d - 1) +
                thetaCut ρ * (((d - 1 : ℕ) : ℝ) * ρ ^ (d - 2))) / (2 * s) ^ 2 -
              (thetaCut ρ * ρ ^ (d - 1) * 2) / (2 * s) ^ 3 := by
            field_simp [h2s_pos.ne']
          rw [heq]
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_div, abs_of_pos (pow_pos h2s_pos 2), abs_of_pos (pow_pos h2s_pos 3)]
          gcongr
          exact abs_add_le _ _
        have h1 : |deriv thetaCut ρ * ρ ^ (d - 1)| ≤ M₁ * 2 ^ d := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hρ_pos _)]
          exact mul_le_mul (hM₁ ρ) hpow1 (pow_nonneg hρ_pos _) hM₁_pos
        have h2 : |thetaCut ρ * (((d - 1 : ℕ) : ℝ) * ρ ^ (d - 2))| ≤ (d : ℝ) * 2 ^ d := by
          rw [abs_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ_pos _)))]
          have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
          have := mul_le_mul (thetaCut_le_one ρ)
            (mul_le_mul hd1 hpow2 (pow_nonneg hρ_pos _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ_pos _)) zero_le_one
          linarith
        have h3 : |thetaCut ρ * ρ ^ (d - 1) * 2| ≤ 2 * 2 ^ d := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ_pos _)) (by norm_num))]
          have := mul_le_mul (thetaCut_le_one ρ) hpow1 (pow_nonneg hρ_pos _) zero_le_one
          linarith
        have hsq_ge : (1 / 2 : ℝ) ≤ (2 * s) ^ 2 := by nlinarith
        have hcu_ge : (1 / 4 : ℝ) ≤ (2 * s) ^ 3 := by nlinarith
        have hterm1 : (|deriv thetaCut ρ * ρ ^ (d - 1)| +
            |thetaCut ρ * (((d - 1 : ℕ) : ℝ) * ρ ^ (d - 2))|) / (2 * s) ^ 2 ≤
            2 * (M₁ * 2 ^ d + (d : ℝ) * 2 ^ d) := by
          rw [div_le_iff₀ (pow_pos h2s_pos 2)]
          have hM : 0 ≤ M₁ * 2 ^ d + (d : ℝ) * 2 ^ d := by positivity
          nlinarith
        have hterm2 : |thetaCut ρ * ρ ^ (d - 1) * 2| / (2 * s) ^ 3 ≤ 8 * 2 ^ d := by
          rw [div_le_iff₀ (pow_pos h2s_pos 3)]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
        dsimp only [C₁]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
      · -- ρ ∉ Ioo (1/2) (3/2): both thetaCut ρ = 0 and deriv thetaCut ρ = 0
        have hθ0 : thetaCut ρ = 0 := thetaCut_eq_zero_of_notMem_Ioo hρ_mem
        have hdθ0 : deriv thetaCut ρ = 0 := by
          have hcl : ∀ r : ℝ, r < 1 / 2 ∨ 3 / 2 < r → deriv thetaCut r = 0 := fun r hr => by
            have hev : thetaCut =ᶠ[𝓝 r] (fun _ => 0) := by
              rcases hr with h1 | h2
              · exact Filter.Eventually.mono (Iio_mem_nhds h1) fun x hx => thetaCut_eq_zero_of_le (le_of_lt hx)
              · exact Filter.Eventually.mono (Ioi_mem_nhds h2) fun x hx => thetaCut_eq_zero_of_ge (le_of_lt hx)
            exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev).deriv
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hρ_mem
          rcases hρ_mem with hle | hge
          · rcases hle.lt_or_eq with hlt | hEq
            · exact hcl ρ (Or.inl hlt)
            · rw [hEq]
              have ht : Tendsto (deriv thetaCut) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (deriv thetaCut (1 / 2))) :=
                (thetaCut_contDiff.continuous_deriv (by simp)).continuousAt.continuousWithinAt
              have h0 : Tendsto (deriv thetaCut) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) :=
                tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun r hr => (hcl r (Or.inl hr)).symm)
              exact tendsto_nhds_unique ht h0
          · rcases hge.lt_or_eq with hgt | hEq
            · exact hcl ρ (Or.inr hgt)
            · rw [← hEq]
              have ht : Tendsto (deriv thetaCut) (𝓝[>] (3 / 2 : ℝ)) (𝓝 (deriv thetaCut (3 / 2))) :=
                (thetaCut_contDiff.continuous_deriv (by simp)).continuousAt.continuousWithinAt
              have h0 : Tendsto (deriv thetaCut) (𝓝[>] (3 / 2 : ℝ)) (𝓝 0) :=
                tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun r hr => (hcl r (Or.inr hr)).symm)
              exact tendsto_nhds_unique ht h0
        rw [hθ0, hdθ0]
        simp only [zero_mul, add_zero, sub_zero, zero_div, abs_zero]
        positivity
  refine ⟨hdiff.continuous, ?_, ?_, ?_⟩
  · -- Uniform bound |radialDensity d a bsq E| ≤ C₀ = 2^d
    intro E
    unfold radialDensity
    split_ifs with hle
    · rw [abs_zero]; positivity
    · dsimp only
      set s := Real.sqrt (E - bsq)
      set ρ := s - a
      by_cases hρ : ρ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      · have hs_ge : 3 / 8 ≤ s := by linarith [hρ.1]
        have hρ_pos : 0 ≤ ρ := by linarith [hρ.1]
        have h2s_ge : 3 / 4 ≤ 2 * s := by linarith
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ_pos _)) (by linarith))]
        have hpow : ρ ^ (d - 1) ≤ (3 / 2 : ℝ) ^ (d - 1) := pow_le_pow_left₀ hρ_pos hρ.2.le (d - 1)
        have h32 : (3 / 2 : ℝ) ^ (d - 1) * (4 / 3) ≤ 2 ^ d := by
          have h1 : (3 / 2 : ℝ) ^ (d - 1) ≤ 2 ^ (d - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have h2 : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            ring
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d - 1)]
        have hnum : thetaCut ρ * ρ ^ (d - 1) ≤ (3 / 2 : ℝ) ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ) hpow (pow_nonneg hρ_pos _) zero_le_one
          linarith
        rw [div_le_iff₀ (by linarith : 0 < 2 * s)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
      · rw [thetaCut_eq_zero_of_notMem_Ioo hρ, zero_mul, zero_div, abs_zero]
        positivity
  · -- Global Lipschitz bound from uniform derivative bound C₁
    intro E₁ E₂
    have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x)
      (fun x _ => hderiv_bdd x) convex_univ (mem_univ E₂) (mem_univ E₁)
    simpa [Real.norm_eq_abs] using hnorm
  · -- Near-1 approximation for E ∈ [7/8, 9/8]
    intro E ⟨hE1, hE2⟩
    have hEbsq : 0 < E - bsq := by linarith
    have hs_pos : 0 < Real.sqrt (E - bsq) := Real.sqrt_pos.mpr hEbsq
    have hs_ge : 7 / 8 ≤ Real.sqrt (E - bsq) := by
      rw [Real.le_sqrt (by norm_num) hEbsq.le]; norm_num; linarith
    have hs_le : Real.sqrt (E - bsq) ≤ 9 / 8 := by
      rw [Real.sqrt_le_iff]; constructor; norm_num; linarith
    have hρ_lo : 3 / 4 ≤ Real.sqrt (E - bsq) - a := by linarith
    have hρ_hi : Real.sqrt (E - bsq) - a ≤ 5 / 4 := by linarith
    have hθ1 : thetaCut (Real.sqrt (E - bsq) - a) = 1 := thetaCut_eq_one hρ_lo hρ_hi
    unfold radialDensity
    rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith)]
    dsimp only
    rw [hθ1, one_mul]
    set s := Real.sqrt (E - bsq)
    set r := Real.sqrt E
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_ge : 7 / 8 ≤ r := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    have hr_le : r ≤ 9 / 8 := by rw [Real.sqrt_le_iff]; constructor; norm_num; linarith
    -- Rewrite (1/2) * E^(d/2 - 1) = r^(d-1) / (2 * r)
    have htarget : (1 / 2 : ℝ) * E ^ ((d : ℝ) / 2 - 1) = r ^ (d - 1) / (2 * r) := by
      have hEpos : 0 < E := by linarith
      have hrpow : r ^ (d - 1) / r = E ^ ((d : ℝ) / 2 - 1) := by
        rw [← Real.rpow_natCast r (d - 1), show r = E ^ ((1 / 2 : ℝ)) from Real.sqrt_eq_rpow E,
          ← Real.rpow_mul hEpos.le, ← Real.rpow_sub hEpos]
        congr 1
        have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [this]; ring
      rw [← hrpow]; ring
    rw [htarget]
    -- Bound |s - r| ≤ bsq / (s + r) ≤ bsq
    have hsr : |s - r| ≤ bsq := by
      have hsq : r ^ 2 - s ^ 2 = bsq := by
        rw [Real.sq_sqrt (by linarith : 0 ≤ E), Real.sq_sqrt hEbsq.le]; ring
      have hsr_le : s ≤ r := Real.sqrt_le_sqrt (by linarith)
      rw [abs_of_nonpos (by linarith : s - r ≤ 0), neg_sub]
      have hfac : (r - s) * (r + s) = bsq := by nlinarith
      nlinarith
    -- Bound |(s - a)^(d-1) - r^(d-1)| ≤ (d - 1) * 2^d * (|a| + bsq)
    have hpow_diff : |(s - a) ^ (d - 1) - r ^ (d - 1)| ≤ (d : ℝ) * 2 ^ d * (|a| + bsq) := by
      -- Induction on m: |x^m - y^m| ≤ m * 2^m * |x - y| for x, y ∈ [0, 2]
      have haux : ∀ m : ℕ, ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 →
          |x ^ m - y ^ m| ≤ (m : ℝ) * 2 ^ m * |x - y| := by
        intro m
        induction m with
        | zero => intro _ _ _ _ _ _; simp
        | succ m ih =>
          intro x y hx0 hx2 hy0 hy2
          have hsplit : x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + (x - y) * y ^ m := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (pow_nonneg hy0 m)]
          have h1 := ih x y hx0 hx2 hy0 hy2
          have h2 : y ^ m ≤ 2 ^ m := pow_le_pow_left₀ hy0 hy2 m
          have h3 : x * |x ^ m - y ^ m| ≤ 2 * ((m : ℝ) * 2 ^ m * |x - y|) :=
            mul_le_mul hx2 h1 (abs_nonneg _) (by norm_num)
          have h4 : |x - y| * y ^ m ≤ |x - y| * 2 ^ m :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          push_cast
          rw [pow_succ]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m, abs_nonneg (x - y)]
      have hbase := haux (d - 1) (s - a) r (by linarith) (by linarith) hr_pos.le (by linarith)
      have hd1 : ((d - 1 : ℕ) : ℝ) * 2 ^ (d - 1) ≤ (d : ℝ) * 2 ^ d :=
        mul_le_mul (by exact_mod_cast Nat.sub_le d 1)
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      have hdiff_sr : |(s - a) - r| ≤ |a| + bsq := by
        have : (s - a) - r = (s - r) - a := by ring
        rw [this]
        exact (abs_sub _ _).trans (by linarith)
      exact hbase.trans ((mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hdiff_sr (by positivity)))
    -- Split (s-a)^(d-1)/(2s) - r^(d-1)/(2r) = ((s-a)^(d-1) - r^(d-1))/(2s) + r^(d-1)*(r - s)/(2sr)
    have hsplit : (s - a) ^ (d - 1) / (2 * s) - r ^ (d - 1) / (2 * r) =
        ((s - a) ^ (d - 1) - r ^ (d - 1)) / (2 * s) + r ^ (d - 1) * (r - s) / (2 * s * r) := by
      field_simp [hs_pos.ne', hr_pos.ne']; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < 2 * s),
      abs_of_pos (by positivity : 0 < 2 * s * r), abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _), abs_sub_comm r s]
    have ht1 : |(s - a) ^ (d - 1) - r ^ (d - 1)| / (2 * s) ≤ (d : ℝ) * 2 ^ d * (|a| + bsq) := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * s)]
      have h2s1 : 1 ≤ 2 * s := by linarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) * 2 ^ d) (add_nonneg (abs_nonneg a) hb)]
    have hrpow_le : r ^ (d - 1) ≤ 2 ^ d :=
      (pow_le_pow_left₀ hr_pos.le (by linarith : r ≤ 2) (d - 1)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have ht2 : r ^ (d - 1) * |s - r| / (2 * s * r) ≤ 2 ^ d * bsq := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * s * r)]
      have h2sr1 : 1 ≤ 2 * s * r := by
        have hsr_prod : (7 / 8 : ℝ) * (7 / 8) ≤ s * r :=
          mul_le_mul hs_ge hr_ge (by norm_num) hs_pos.le
        linarith only [hsr_prod]
      have hmul : r ^ (d - 1) * |s - r| ≤ 2 ^ d * bsq :=
        mul_le_mul hrpow_le hsr (abs_nonneg _) (by positivity)
      exact hmul.trans (le_mul_of_one_le_right (by positivity) h2sr1)
    have hsum : |(s - a) ^ (d - 1) - r ^ (d - 1)| / (2 * s) + r ^ (d - 1) * |s - r| / (2 * s * r) ≤
        ((d : ℝ) * 2 ^ d + 2 ^ d) * (|a| + bsq) := by
      have h2db : 2 ^ d * bsq ≤ 2 ^ d * (|a| + bsq) :=
        mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg a]) (by positivity)
      linarith only [ht1, ht2, h2db]
    have hC2_ge : (d : ℝ) * 2 ^ d + 2 ^ d ≤ C₂ := by
      dsimp only [C₂]
      have h1 : (0 : ℝ) ≤ (d : ℝ) * 2 ^ d := by positivity
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
      linarith only [h1, h2]
    exact hsum.trans (mul_le_mul_of_nonneg_right hC2_ge (add_nonneg (abs_nonneg a) hb))

/-- Exact 1D change of variables: for `‖δ • ζ‖ ≤ 1/8`, pushing forward `thetaCut ρ * ρ^(d-1) dρ`
under `E(ρ) = ‖ρ v + δ ζ‖²` gives `radialDensity d a bsq E dE`. -/
private theorem radial_pushforward {h : ℝ} (_hh : 0 < h) (v : Dir d) (ζ : V d)
    (hsmall : ‖Real.sqrt h • ζ‖ ≤ 1 / 8) (Φ : ℝ → ℝ) (_hΦ_cont : Continuous Φ) :
    (∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) * Φ (‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2)) =
      ∫ E : ℝ, radialDensity d (inner ℝ v.val (Real.sqrt h • ζ))
        (‖Real.sqrt h • ζ‖ ^ 2 - (inner ℝ v.val (Real.sqrt h • ζ)) ^ 2) E * Φ E := by
  set w := Real.sqrt h • ζ
  set a := inner ℝ v.val w
  set bsq := ‖w‖ ^ 2 - a ^ 2
  have hv1 : ‖v.val‖ = 1 := by simp
  have ha : |a| ≤ 1 / 8 := by
    calc |a| ≤ ‖v.val‖ * ‖w‖ := abs_real_inner_le_norm v.val w
      _ = ‖w‖ := by rw [hv1, one_mul]
      _ ≤ 1 / 8 := hsmall
  have hb0 : 0 ≤ bsq := by
    have hcs := abs_real_inner_le_norm v.val w
    rw [hv1, one_mul] at hcs
    have : a ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs a, ← sq_abs ‖w‖]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg (norm_nonneg w)]) 2
    linarith
  have hb1 : bsq ≤ 1 / 64 := by nlinarith [sq_nonneg a, norm_nonneg w]
  have hnorm_sq : ∀ ρ : ℝ, ‖ρ • v.val + w‖ ^ 2 = (ρ + a) ^ 2 + bsq := by
    intro ρ
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hv1, mul_one, sq_abs, real_inner_smul_left]
    dsimp only [a, bsq]; ring
  let g : ℝ → ℝ := fun ρ => (ρ + a) ^ 2 + bsq
  let g' : ℝ → ℝ := fun ρ => 2 * (ρ + a)
  have hg_deriv : ∀ ρ ∈ Ioo (1 / 2 : ℝ) (3 / 2), HasDerivWithinAt g (g' ρ) (Ioo (1 / 2) (3 / 2)) ρ := by
    intro ρ _
    have hd : HasDerivAt g (g' ρ) ρ := by
      have h1 : HasDerivAt (fun r => (r + a) ^ 2) (2 * (ρ + a) ^ 1 * 1) ρ :=
        ((hasDerivAt_id ρ).add_const a).pow 2
      simpa [g, g'] using h1.add_const bsq
    exact hd.hasDerivWithinAt
  have ha' := abs_le.mp ha
  have hg'_pos : ∀ ρ ∈ Ioo (1 / 2 : ℝ) (3 / 2), 0 < g' ρ := fun ρ hρ => by
    dsimp only [g']; linarith [hρ.1]
  have hg_inj : InjOn g (Ioo (1 / 2) (3 / 2)) := by
    intro ρ₁ h₁ ρ₂ h₂ heq
    have hsq : (ρ₁ + a) ^ 2 = (ρ₂ + a) ^ 2 := by dsimp only [g] at heq; linarith
    have hp1 : 0 < ρ₁ + a := by linarith [h₁.1]
    have hp2 : 0 < ρ₂ + a := by linarith [h₂.1]
    nlinarith
  -- Image of Ioo (1/2) (3/2) under g is Ioo (g (1/2)) (g (3/2))
  have hg_img : g '' Ioo (1 / 2 : ℝ) (3 / 2) = Ioo (g (1 / 2)) (g (3 / 2)) := by
    ext E
    constructor
    · rintro ⟨ρ, ⟨h1, h2⟩, rfl⟩
      have hp1 : 0 < 1 / 2 + a := by linarith
      have hp2 : 0 < ρ + a := by linarith
      constructor <;> dsimp only [g] <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hEb : 0 < E - bsq := by dsimp only [g] at h1; nlinarith
      let ρ := Real.sqrt (E - bsq) - a
      have hρ_lo : 1 / 2 < ρ := by
        dsimp only [ρ]
        have : 1 / 2 + a < Real.sqrt (E - bsq) := by
          rw [Real.lt_sqrt (by linarith)]
          dsimp only [g] at h1; linarith
        linarith
      have hρ_hi : ρ < 3 / 2 := by
        dsimp only [ρ]
        have : Real.sqrt (E - bsq) < 3 / 2 + a := by
          rw [Real.sqrt_lt' (by linarith)]
          dsimp only [g] at h2; linarith
        linarith
      refine ⟨ρ, ⟨hρ_lo, hρ_hi⟩, ?_⟩
      dsimp only [g, ρ]
      rw [sub_add_cancel, Real.sq_sqrt hEb.le, sub_add_cancel]
  -- Apply Mathlib 1D change of variables `integral_image_eq_integral_abs_deriv_smul`
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := g) (f' := g') (s := Ioo (1 / 2 : ℝ) (3 / 2)) measurableSet_Ioo hg_deriv hg_inj
    (fun E => radialDensity d a bsq E * Φ E)
  -- First restrict LHS from Ioi 0 to Ioo (1/2) (3/2)
  have hLHS_eq : (∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) * Φ (‖ρ • v.val + w‖ ^ 2)) =
      ∫ ρ in Ioo (1 / 2 : ℝ) (3 / 2),
        |g' ρ| • (radialDensity d a bsq (g ρ) * Φ (g ρ)) := by
    have hsub : Ioo (1 / 2 : ℝ) (3 / 2) ⊆ Ioi (0 : ℝ) := fun ρ hρ => by
      change 0 < ρ; linarith [hρ.1]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    by_cases hρ : ρ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
    · rw [indicator_of_mem (hsub hρ), indicator_of_mem hρ, hnorm_sq ρ]
      have hp : 0 < ρ + a := by linarith [hρ.1, ha'.1]
      have hgt : ¬ g ρ ≤ bsq := by dsimp only [g]; nlinarith
      have hsqrt : Real.sqrt (g ρ - bsq) = ρ + a := by
        dsimp only [g]; rw [add_sub_cancel_right, Real.sqrt_sq hp.le]
      rw [smul_eq_mul, abs_of_pos (hg'_pos ρ hρ)]
      unfold radialDensity
      rw [ite_eq_right_iff.mpr fun h => absurd h hgt]
      dsimp only
      rw [hsqrt, add_sub_cancel_right]
      dsimp only [g']
      have h2p : 2 * (ρ + a) ≠ 0 := by linarith
      field_simp [h2p]
      rfl
    · rw [indicator_of_notMem hρ]
      by_cases hpos : ρ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hpos, thetaCut_eq_zero_of_notMem_Ioo hρ, zero_mul, zero_mul]
      · rw [indicator_of_notMem hpos]
  -- And on RHS, radialDensity vanishes outside g '' Ioo (1/2) (3/2)
  have hRHS_eq : (∫ E in g '' Ioo (1 / 2 : ℝ) (3 / 2), radialDensity d a bsq E * Φ E) =
      ∫ E : ℝ, radialDensity d a bsq E * Φ E := by
    rw [hg_img, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    by_cases hE : E ∈ Ioo (g (1 / 2)) (g (3 / 2))
    · rw [indicator_of_mem hE]
    · rw [indicator_of_notMem hE]
      have hzero : radialDensity d a bsq E = 0 := by
        unfold radialDensity
        split_ifs with hle
        · rfl
        · push Not at hle
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hE
          rcases hE with h1 | h2
          · have : Real.sqrt (E - bsq) ≤ 1 / 2 + a := by
              rw [Real.sqrt_le_iff]; constructor
              · linarith
              · dsimp only [g] at h1; linarith
            simp [thetaCut_eq_zero_of_le (by linarith : Real.sqrt (E - bsq) - a ≤ 1 / 2)]
          · have : 3 / 2 + a ≤ Real.sqrt (E - bsq) := by
              rw [Real.le_sqrt (by linarith) (by linarith)]; dsimp only [g] at h2; linarith
            simp [thetaCut_eq_zero_of_ge (by linarith : 3 / 2 ≤ Real.sqrt (E - bsq) - a)]
      simp [hzero]
  rw [hLHS_eq, ← hchg, hRHS_eq]

/-! ## Moments of `kT` and `FT T - FT s₀` -/

theorem kT_first_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      Integrable (fun w : ℝ => |w| * kT T w) volume ∧
      (∫ w : ℝ, |w| * kT T w) ≤ C / T := by
  obtain ⟨C, _, hC⟩ := ker_decay 3
  have hker1 : Integrable (fun y : ℝ => |y| * ker y) volume := by
    have hdom : Integrable (fun y : ℝ => C * (1 + y ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      exact h1.const_mul C
    refine hdom.mono' ((continuous_abs.mul ker_continuous).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg y) (ker_nonneg y))]
    have hy := hC y
    have h2 : |y| * (1 + y ^ 2) ≤ (1 + |y|) ^ 3 := by
      have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [this]; nlinarith [abs_nonneg y]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)]
    have hy' : (1 + |y|) ^ 3 * ker y ≤ C := by
      rwa [le_div_iff₀ (by positivity : 0 < (1 + |y|) ^ 3), mul_comm] at hy
    have h3 : |y| * ker y * (1 + y ^ 2) ≤ (1 + |y|) ^ 3 * ker y := by
      have := mul_le_mul_of_nonneg_right h2 (ker_nonneg y); linarith
    exact h3.trans hy'
  let I₁ := ∫ y : ℝ, |y| * ker y
  refine ⟨I₁, integral_nonneg fun y => mul_nonneg (abs_nonneg y) (ker_nonneg y), fun T hT => ?_⟩
  have hcomp : Integrable (fun w : ℝ => |T * w| * ker (T * w)) volume :=
    hker1.comp_mul_left' hT.ne'
  have heq : (fun w : ℝ => |w| * kT T w) = fun w => |T * w| * ker (T * w) := by
    funext w
    rw [kT, abs_mul, abs_of_pos hT]; ring
  refine ⟨heq ▸ hcomp, ?_⟩
  rw [heq, Measure.integral_comp_mul_left (fun y => |y| * ker y) T, abs_inv, abs_of_pos hT,
    smul_eq_mul, inv_mul_eq_div]

theorem FT_sub_FT_odd {T s₀ : ℝ} (hT : 0 < T) (hs : 0 < s₀) (w : ℝ) :
    (FT T (-w) - FT s₀ (-w)) = -(FT T w - FT s₀ w) := by
  have hsym : ∀ r : ℝ, 0 < r → FT r (-w) + FT r w = 1 := fun r hr => by
    have h1 : FT r (-w) = ∫ v in Iic (-w), kT r v := rfl
    have h2 : FT r w = ∫ v in Ici (-w), kT r v := by
      unfold FT
      have hneg := Measure.integral_comp_mul_left (fun v => (Iic w).indicator (kT r) v) (-1)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici, ← hneg]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      by_cases hv : -v ≤ w
      · have hv' : -w ≤ v := by linarith
        rw [indicator_of_mem (show -v ∈ Iic w from hv), indicator_of_mem (show v ∈ Ici (-w) from hv'), kT_even]
      · have hv' : ¬ -w ≤ v := by linarith
        rw [indicator_of_notMem (show -v ∉ Iic w from hv), indicator_of_notMem (show v ∉ Ici (-w) from hv')]
    rw [h1, h2]
    have htot := kT_integral hr
    have hint := kT_integrable hr
    have hIci : (∫ v in Ici (-w), kT r v) = ∫ v in Ioi (-w), kT r v :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hIci, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ, htot]
  linarith [hsym T hT, hsym s₀ hs]

theorem FT_sub_FT_moments :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T s₀ : ℝ, 0 < s₀ → s₀ ≤ T →
      Integrable (fun w : ℝ => FT T w - FT s₀ w) volume ∧
      (∫ w : ℝ, FT T w - FT s₀ w) = 0 ∧
      Integrable (fun w : ℝ => |w| * |FT T w - FT s₀ w|) volume ∧
      (∫ w : ℝ, |w| * |FT T w - FT s₀ w|) ≤ C / s₀ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := step_sub_FT_decay 3
  have hpt : ∀ T s₀ : ℝ, 0 < s₀ → s₀ ≤ T → ∀ w : ℝ,
      |FT T w - FT s₀ w| ≤ 2 * C / (1 + s₀ * |w|) ^ 3 := by
    intro T s₀ hs hle w
    have hT : 0 < T := hs.trans_le hle
    have h1 := hC .closed hT w
    have h2 := hC .closed hs w
    have hmono : (1 + s₀ * |w|) ^ 3 ≤ (1 + T * |w|) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg w]) 3
    have h1' : |stepFn .closed w - FT T w| ≤ C / (1 + s₀ * |w|) ^ 3 :=
      h1.trans (div_le_div_of_nonneg_left hC0 (by positivity) hmono)
    have htri : |FT T w - FT s₀ w| ≤ |stepFn .closed w - FT T w| + |stepFn .closed w - FT s₀ w| := by
      have : FT T w - FT s₀ w = (stepFn .closed w - FT s₀ w) - (stepFn .closed w - FT T w) := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    have hsum : C / (1 + s₀ * |w|) ^ 3 + C / (1 + s₀ * |w|) ^ 3 = 2 * C / (1 + s₀ * |w|) ^ 3 := by ring
    linarith
  have hint_dom : Integrable (fun y : ℝ => (1 + |y|) ^ (-(3 : ℝ))) volume := by
    have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have hc : Continuous (fun y : ℝ => (1 + |y|) ^ (-(3 : ℝ))) :=
      (continuous_const.add continuous_abs).rpow_const fun y =>
        Or.inl (show (1 : ℝ) + |y| ≠ 0 by positivity)
    refine h1.mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.rpow_neg (by positivity),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_le_inv₀ (by positivity) (by positivity)]
    have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [this]; nlinarith [abs_nonneg y]
  have hint_dom1 : Integrable (fun y : ℝ => |y| / (1 + |y|) ^ 3) volume := by
    have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have hc : Continuous (fun y : ℝ => |y| / (1 + |y|) ^ 3) :=
      continuous_abs.div ((continuous_const.add continuous_abs).pow 3) fun y => by positivity
    refine h1.mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity : 0 < 1 + y ^ 2)]
    have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [this]; nlinarith [abs_nonneg y]
  let I₁ := ∫ y : ℝ, |y| / (1 + |y|) ^ 3
  refine ⟨2 * C * I₁, mul_nonneg (by positivity) (integral_nonneg fun y => by positivity),
    fun T s₀ hs hle => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  have hcont : Continuous (fun w : ℝ => FT T w - FT s₀ w) := (FT_continuous hT).sub (FT_continuous hs)
  have h0_int : Integrable (fun w : ℝ => FT T w - FT s₀ w) volume := by
    have hdom := (hint_dom.comp_mul_left' hs.ne').const_mul (2 * C)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    have := hpt T s₀ hs hle w
    rw [abs_mul, abs_of_pos hs, Real.rpow_neg (by positivity),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
    exact this
  have h0_zero : (∫ w : ℝ, FT T w - FT s₀ w) = 0 := by
    have hneg := Measure.integral_comp_mul_left (fun w => FT T w - FT s₀ w) (-1)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    have hodd : (∫ w : ℝ, FT T (-w) - FT s₀ (-w)) = -(∫ w : ℝ, FT T w - FT s₀ w) := by
      simp_rw [FT_sub_FT_odd hT hs, integral_neg]
    linarith
  have h1_int : Integrable (fun w : ℝ => |w| * |FT T w - FT s₀ w|) volume := by
    have hdom := (hint_dom1.comp_mul_left' hs.ne').const_mul (2 * C / s₀)
    refine hdom.mono' ((continuous_abs.mul hcont.abs).aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg w) (abs_nonneg _)), abs_mul, abs_of_pos hs]
    have h1 := mul_le_mul_of_nonneg_left (hpt T s₀ hs hle w) (abs_nonneg w)
    have heq : 2 * C / s₀ * (s₀ * |w| / (1 + s₀ * |w|) ^ 3) = |w| * (2 * C / (1 + s₀ * |w|) ^ 3) := by
      field_simp [hs.ne']
    linarith
  have h1_bound : (∫ w : ℝ, |w| * |FT T w - FT s₀ w|) ≤ 2 * C * I₁ / s₀ ^ 2 := by
    have hdom_eq : (∫ w : ℝ, 2 * C / s₀ * (|s₀ * w| / (1 + |s₀ * w|) ^ 3)) = 2 * C * I₁ / s₀ ^ 2 := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => |y| / (1 + |y|) ^ 3) s₀,
        abs_inv, abs_of_pos hs, smul_eq_mul]
      dsimp only [I₁]
      field_simp [hs.ne']
    rw [← hdom_eq]
    refine integral_mono h1_int ((hint_dom1.comp_mul_left' hs.ne').const_mul (2 * C / s₀)) fun w => ?_
    rw [abs_mul, abs_of_pos hs]
    have h1 := mul_le_mul_of_nonneg_left (hpt T s₀ hs hle w) (abs_nonneg w)
    have heq : 2 * C / s₀ * (s₀ * |w| / (1 + s₀ * |w|) ^ 3) = |w| * (2 * C / (1 + s₀ * |w|) ^ 3) := by
      field_simp [hs.ne']
    linarith
  exact ⟨h0_int, h0_zero, h1_int, h1_bound⟩

/-! ## Main Theorem `eq:freeconv`: free spectral density and primitive difference -/

/-- First line of `eq:freeconv`: uniformly for `E ∈ [7/8, 9/8]`, `T ≥ s₀ > 0`, `h ∈ (0, 1/16)`:
`|(k_T * dγ_z^0)(E/h) - (h/2) E^(d/2 - 1)| ≤ C (h^(3/2) + h^2 / s₀ + T h^4)`. -/
theorem freeConvK_asymp (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s₀ h T : ℝ, 0 < s₀ → 0 < h → h < 1 / 16 → s₀ ≤ T →
      ∀ (v : Dir d) (E : ℝ), E ∈ Icc (7 / 8 : ℝ) (9 / 8) →
        |freeConvK d h T v (E / h) - (h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
          C * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4) := by
  obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hD⟩ := radialDensity_bounds d hd
  obtain ⟨Mk, hMk0, hMk⟩ := kT_first_moment
  obtain ⟨Cker, hCker0, hCker⟩ := ker_decay 0
  have hker_sup : ∀ w : ℝ, ker w ≤ Cker := fun w => by
    have := hCker w; simpa using this
  obtain ⟨Mtail, hMtail0, hMtail⟩ := gauss_sq_tail_bound d 8
  have hM1_int : Integrable (fun ζ : V d => ‖ζ‖ * gauss ζ ^ 2) := by
    simpa using integrable_norm_pow_gauss_sq d 1
  have hM2_int : Integrable (fun ζ : V d => ‖ζ‖ ^ 2 * gauss ζ ^ 2) :=
    integrable_norm_pow_gauss_sq d 2
  let I1 := ∫ ζ : V d, ‖ζ‖ * gauss ζ ^ 2
  let I2 := ∫ ζ : V d, ‖ζ‖ ^ 2 * gauss ζ ^ 2
  have hI1 : 0 ≤ I1 := integral_nonneg fun ζ => mul_nonneg (norm_nonneg ζ) (sq_nonneg _)
  have hI2 : 0 ≤ I2 := integral_nonneg fun ζ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Tail factor: (16^8) * Mtail * (2^d * Cker + 2^d)
  let C : ℝ := C₂ * (I1 + I2) + C₁ * Mk + 16 ^ 8 * Mtail * (2 ^ d * Cker + 2 ^ d) + 1
  refine ⟨C, by positivity, fun s₀ h T hs hh hh1 hle v E hE => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let S_good : Set (V d) := {ζ : V d | ‖Real.sqrt h • ζ‖ ≤ 1 / 8}
  let S_bad : Set (V d) := {ζ : V d | 1 / 8 < ‖Real.sqrt h • ζ‖}
  have hSgood_meas : MeasurableSet S_good := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hSbad_eq : S_bad = S_goodᶜ := by ext ζ; simp [S_good, S_bad]
  let innerFn : V d → ℝ := fun ζ =>
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)
  -- Pointwise bound on |innerFn ζ| for all ζ (used on the tail and for integrability)
  have hinner_bdd : ∀ ζ : V d, |innerFn ζ| ≤ 2 ^ d * (T * Cker) := by
    intro ζ
    have hnonneg : 0 ≤ innerFn ζ := setIntegral_nonneg measurableSet_Ioi fun ρ hρ =>
      mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg (le_of_lt hρ) _)) (kT_nonneg hT.le _)
    rw [abs_of_nonneg hnonneg]
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
        thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 ^ (d - 1) * (T * Cker)) ρ := by
      intro ρ _
      by_cases hρ : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hρ]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hρ.1]) (by linarith [hρ.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hρ.1]) _) zero_le_one
          linarith
        have h2 : kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) ≤ T * Cker :=
          mul_le_mul_of_nonneg_left (hker_sup _) hT.le
        exact mul_le_mul h1 h2 (kT_nonneg hT.le _) (by positivity)
      · rw [indicator_of_notMem hρ]
        have hnot : ρ ∉ Ioo (1 / 2 : ℝ) (3 / 2) := fun hm => hρ ⟨hm.1.le, hm.2.le⟩
        rw [thetaCut_eq_zero_of_notMem_Ioo hnot, zero_mul, zero_mul]
    have hintL : IntegrableOn (fun ρ : ℝ =>
        thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)) (Ioi 0) volume := by
      have hc : Continuous (fun ρ : ℝ =>
          thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)) :=
        (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
          ((continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop))
      exact (hc.integrable_of_hasCompactSupport
        ((thetaCut_hasCompactSupport.mul_right).mul_right)).integrableOn
    have hintR : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => 2 ^ (d - 1) * (T * Cker)) (Ioi 0) volume :=
      ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator
        measurableSet_Icc).integrableOn
    calc
      innerFn ζ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 ^ (d - 1) * (T * Cker)) ρ :=
        setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
      _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 ^ (d - 1) * (T * Cker)) ρ :=
        setIntegral_le_integral
          ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
          (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 ^ (d - 1) * (T * Cker) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
      _ ≤ 2 ^ d * (T * Cker) := by
        have : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right this (by positivity)
  -- Pointwise error bound on S_good: |innerFn ζ - (h/2) E^(d/2 - 1)| ≤ h * C₂ * (√h ‖ζ‖ + h ‖ζ‖²) + C₁ * Mk * h² / T
  have hgood_pt : ∀ ζ ∈ S_good,
      |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
        h * C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2) + C₁ * Mk * (h ^ 2 / T) := by
    intro ζ hζ
    have hcontΦ : Continuous (fun E' : ℝ => kT T (E / h - E' / h)) :=
      (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop)
    have hpush := radial_pushforward hh v ζ hζ (fun E' => kT T (E / h - E' / h)) hcontΦ
    have heq_in : innerFn ζ =
        ∫ E' : ℝ, radialDensity d (inner ℝ v.val (Real.sqrt h • ζ))
          (‖Real.sqrt h • ζ‖ ^ 2 - (inner ℝ v.val (Real.sqrt h • ζ)) ^ 2) E' *
          kT T (E / h - E' / h) := by
      dsimp only [innerFn]
      exact hpush
    rw [heq_in]
    set a := inner ℝ v.val (Real.sqrt h • ζ)
    set bsq := ‖Real.sqrt h • ζ‖ ^ 2 - a ^ 2
    have hv1 : ‖v.val‖ = 1 := by simp
    have hζ' : ‖Real.sqrt h • ζ‖ ≤ 1 / 8 := hζ
    have ha : |a| ≤ 1 / 8 := by
      calc |a| ≤ ‖v.val‖ * ‖Real.sqrt h • ζ‖ := abs_real_inner_le_norm _ _
        _ = ‖Real.sqrt h • ζ‖ := by rw [hv1, one_mul]
        _ ≤ 1 / 8 := hζ'
    have hb0 : 0 ≤ bsq := by
      have hcs := abs_real_inner_le_norm v.val (Real.sqrt h • ζ)
      rw [hv1, one_mul] at hcs
      have : a ^ 2 ≤ ‖Real.sqrt h • ζ‖ ^ 2 := by
        rw [← sq_abs a, ← sq_abs ‖Real.sqrt h • ζ‖]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg (norm_nonneg _)]) 2
      linarith
    have hb1 : bsq ≤ 1 / 64 := by nlinarith [sq_nonneg a, norm_nonneg (Real.sqrt h • ζ)]
    obtain ⟨hD_cont, hD_bdd, hD_lip, hD_near⟩ := hD a bsq ha hb0 hb1
    -- Substitute E' = E - h * w (dE' = h dw)
    have hchg : (∫ E' : ℝ, radialDensity d a bsq E' * kT T (E / h - E' / h)) =
        h * ∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w := by
      have hsub1 := MeasureTheory.integral_sub_left_eq_self
        (fun x => radialDensity d a bsq x * kT T (E / h - x / h)) volume E
      have hsub2 := Measure.integral_comp_mul_left
        (fun x => radialDensity d a bsq (E - x) * kT T (E / h - (E - x) / h)) h
      rw [abs_inv, abs_of_pos hh, smul_eq_mul] at hsub2
      have harg : ∀ w : ℝ, E / h - (E - h * w) / h = w := fun w => by field_simp [hh.ne']; ring
      simp_rw [harg] at hsub2
      have hmul := congrArg (fun r => h * r) hsub2
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul
      rw [← hsub1, hmul]
    rw [hchg]
    have hD_int : Integrable (fun w : ℝ => radialDensity d a bsq (E - h * w) * kT T w) volume := by
      refine ((kT_integrable hT).const_mul C₀).mono'
        ((hD_cont.comp (by fun_prop)).mul
          (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kT_nonneg hT.le w)]
      exact mul_le_mul_of_nonneg_right (hD_bdd _) (kT_nonneg hT.le w)
    have hconst_int : Integrable (fun w : ℝ => radialDensity d a bsq E * kT T w) volume :=
      (kT_integrable hT).const_mul _
    have hdiff_conv : |(∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w) - radialDensity d a bsq E| ≤
        C₁ * h * (Mk / T) := by
      have h1 : radialDensity d a bsq E = ∫ w : ℝ, radialDensity d a bsq E * kT T w := by
        rw [integral_const_mul, kT_integral hT, mul_one]
      conv_lhs => rw [h1]
      rw [← integral_sub hD_int hconst_int]
      calc
        |∫ w : ℝ, (radialDensity d a bsq (E - h * w) * kT T w - radialDensity d a bsq E * kT T w)|
            ≤ ∫ w : ℝ, |radialDensity d a bsq (E - h * w) * kT T w - radialDensity d a bsq E * kT T w| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ w : ℝ, C₁ * h * (|w| * kT T w) := by
              refine integral_mono (hD_int.sub hconst_int).abs ((hMk T hT).1.const_mul (C₁ * h)) fun w => ?_
              have hfac : radialDensity d a bsq (E - h * w) * kT T w - radialDensity d a bsq E * kT T w =
                  (radialDensity d a bsq (E - h * w) - radialDensity d a bsq E) * kT T w := by ring
              rw [hfac, abs_mul, abs_of_nonneg (kT_nonneg hT.le w)]
              have hl := hD_lip (E - h * w) E
              have hdist : |(E - h * w) - E| = h * |w| := by
                rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh]
              rw [hdist] at hl
              calc
                |radialDensity d a bsq (E - h * w) - radialDensity d a bsq E| * kT T w
                    ≤ (C₁ * (h * |w|)) * kT T w := mul_le_mul_of_nonneg_right hl (kT_nonneg hT.le w)
                _ = C₁ * h * (|w| * kT T w) := by ring
        _ = C₁ * h * ∫ w : ℝ, |w| * kT T w := integral_const_mul _ _
        _ ≤ C₁ * h * (Mk / T) := mul_le_mul_of_nonneg_left (hMk T hT).2 (by positivity)
    have hnear := hD_near E hE
    have hab_le : |a| + bsq ≤ Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2 := by
      have ha1 : |a| ≤ Real.sqrt h * ‖ζ‖ := by
        calc |a| ≤ ‖v.val‖ * ‖Real.sqrt h • ζ‖ := abs_real_inner_le_norm _ _
          _ = Real.sqrt h * ‖ζ‖ := by rw [hv1, one_mul, norm_smul, Real.norm_of_nonneg hδ.le]
      have hb2 : bsq ≤ h * ‖ζ‖ ^ 2 := by
        have hsq : ‖Real.sqrt h • ζ‖ ^ 2 = h * ‖ζ‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow, Real.sq_sqrt hh.le]
        dsimp only [bsq]; nlinarith [sq_nonneg a]
      linarith
    have htri : |h * (∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w) -
          (h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
        h * |(∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w) - radialDensity d a bsq E| +
        h * |radialDensity d a bsq E - (1 / 2) * E ^ ((d : ℝ) / 2 - 1)| := by
      have hsp : h * (∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w) -
            (h / 2) * E ^ ((d : ℝ) / 2 - 1) =
          h * ((∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w) - radialDensity d a bsq E) +
          h * (radialDensity d a bsq E - (1 / 2) * E ^ ((d : ℝ) / 2 - 1)) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hh]
    have h1 := mul_le_mul_of_nonneg_left hdiff_conv hh.le
    have h2 := mul_le_mul_of_nonneg_left (hnear.trans (mul_le_mul_of_nonneg_left hab_le hC₂)) hh.le
    calc
      |h * (∫ w : ℝ, radialDensity d a bsq (E - h * w) * kT T w) - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|
          ≤ h * (C₁ * h * (Mk / T)) + h * (C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2)) := by linarith
      _ = h * C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2) + C₁ * Mk * (h ^ 2 / T) := by ring
  -- Integrate the difference over V d = S_good ∪ S_bad against gauss ζ ^ 2
  have hL_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * innerFn ζ) volume := by
    have hcont_in : Continuous innerFn := by
      refine continuous_of_dominated
        (bound := (Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => 2 ^ (d - 1) * (T * Cker)) ?_ ?_ ?_ ?_
      · intro ζ
        have hc : Continuous (fun ρ : ℝ =>
            thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)) :=
          (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
            ((continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop))
        exact hc.aestronglyMeasurable
      · intro ζ
        refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (kT_nonneg hT.le _))]
        by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
        · rw [indicator_of_mem hmem]
          have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
            have := mul_le_mul (thetaCut_le_one ρ)
              (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
              (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
            linarith
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (hker_sup _) hT.le) (kT_nonneg hT.le _) (by positivity)
        · rw [indicator_of_notMem hmem,
            thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
      · exact ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator
          measurableSet_Icc).integrableOn
      · refine Eventually.of_forall fun ρ => ?_
        exact continuous_const.mul
          ((continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop))
    refine ((integrable_gauss_sq d).const_mul (2 ^ d * (T * Cker))).mono'
      (((gauss_contDiff.continuous.pow 2).mul hcont_in).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (2 ^ d * (T * Cker))]
    exact mul_le_mul_of_nonneg_left (hinner_bdd ζ) (sq_nonneg _)
  have hconst_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * ((h / 2) * E ^ ((d : ℝ) / 2 - 1))) volume :=
    (integrable_gauss_sq d).mul_const _
  have hrewrite : freeConvK d h T v (E / h) - (h / 2) * E ^ ((d : ℝ) / 2 - 1) =
      ∫ ζ : V d, gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)) := by
    unfold freeConvK
    have h1 : (h / 2) * E ^ ((d : ℝ) / 2 - 1) =
        ∫ ζ : V d, gauss ζ ^ 2 * ((h / 2) * E ^ ((d : ℝ) / 2 - 1)) := by
      rw [integral_mul_const, integral_gauss_sq d, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hL_int hconst_int]
    refine integral_congr_ae (Eventually.of_forall fun ζ => by ring)
  rw [hrewrite]
  have hdiff_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))) volume := by
    have : (fun ζ : V d => gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))) =
        fun ζ => gauss ζ ^ 2 * innerFn ζ - gauss ζ ^ 2 * ((h / 2) * E ^ ((d : ℝ) / 2 - 1)) := by
      funext ζ; ring
    rw [this]; exact hL_int.sub hconst_int
  have hsplit_int : (∫ ζ : V d, |gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))|) =
      (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) +
      (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) := by
    have habs_eq : ∀ ζ : V d,
        |gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))| =
          gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)| := fun ζ => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    simp_rw [habs_eq]
    rw [hSbad_eq, ← integral_add_compl hSgood_meas (hdiff_int.abs.congr (Eventually.of_forall habs_eq))]
  -- Bound the good integral
  have hgood_bound : (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
      C₂ * (I1 + I2) * h ^ (3 / 2 : ℝ) + C₁ * Mk * (h ^ 2 / s₀) := by
    let g_dom : V d → ℝ := fun ζ =>
      gauss ζ ^ 2 * (h * C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2) + C₁ * Mk * (h ^ 2 / T))
    have hg_int : Integrable g_dom volume := by
      have h1 : Integrable (fun ζ : V d => (h * C₂ * Real.sqrt h) * (‖ζ‖ * gauss ζ ^ 2)) volume :=
        hM1_int.const_mul _
      have h2 : Integrable (fun ζ : V d => (h * C₂ * h) * (‖ζ‖ ^ 2 * gauss ζ ^ 2)) volume :=
        hM2_int.const_mul _
      have h3 : Integrable (fun ζ : V d => (C₁ * Mk * (h ^ 2 / T)) * gauss ζ ^ 2) volume :=
        (integrable_gauss_sq d).const_mul _
      have heq : g_dom = fun ζ =>
          (h * C₂ * Real.sqrt h) * (‖ζ‖ * gauss ζ ^ 2) +
          (h * C₂ * h) * (‖ζ‖ ^ 2 * gauss ζ ^ 2) +
          (C₁ * Mk * (h ^ 2 / T)) * gauss ζ ^ 2 := by
        funext ζ; dsimp only [g_dom]; ring
      rw [heq]; exact (h1.add h2).add h3
    have hdiff_abs_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) volume :=
      hdiff_int.abs.congr (Eventually.of_forall fun ζ => by dsimp only; rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
    have hle1 : (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
        ∫ ζ : V d, g_dom ζ := by
      refine (setIntegral_mono_on hdiff_abs_int.integrableOn hg_int.integrableOn hSgood_meas fun ζ hζ =>
        mul_le_mul_of_nonneg_left (hgood_pt ζ hζ) (sq_nonneg _)).trans
        (setIntegral_le_integral hg_int (Eventually.of_forall fun ζ => by dsimp only [g_dom]; positivity))
    have hval : (∫ ζ : V d, g_dom ζ) =
        h * C₂ * Real.sqrt h * I1 + h * C₂ * h * I2 + C₁ * Mk * (h ^ 2 / T) := by
      have h1 : Integrable (fun ζ : V d => (h * C₂ * Real.sqrt h) * (‖ζ‖ * gauss ζ ^ 2)) volume :=
        hM1_int.const_mul _
      have h2 : Integrable (fun ζ : V d => (h * C₂ * h) * (‖ζ‖ ^ 2 * gauss ζ ^ 2)) volume :=
        hM2_int.const_mul _
      have h3 : Integrable (fun ζ : V d => (C₁ * Mk * (h ^ 2 / T)) * gauss ζ ^ 2) volume :=
        (integrable_gauss_sq d).const_mul _
      have h12 : Integrable (fun ζ : V d =>
          (h * C₂ * Real.sqrt h) * (‖ζ‖ * gauss ζ ^ 2) +
          (h * C₂ * h) * (‖ζ‖ ^ 2 * gauss ζ ^ 2)) volume := h1.add h2
      have heq : g_dom = fun ζ =>
          ((h * C₂ * Real.sqrt h) * (‖ζ‖ * gauss ζ ^ 2) +
          (h * C₂ * h) * (‖ζ‖ ^ 2 * gauss ζ ^ 2)) +
          (C₁ * Mk * (h ^ 2 / T)) * gauss ζ ^ 2 := by
        funext ζ; dsimp only [g_dom]; ring
      rw [heq]
      change (∫ ζ : V d,
          ((h * C₂ * Real.sqrt h) * (‖ζ‖ * gauss ζ ^ 2) +
          (h * C₂ * h) * (‖ζ‖ ^ 2 * gauss ζ ^ 2)) +
          (C₁ * Mk * (h ^ 2 / T)) * gauss ζ ^ 2) = _
      rw [integral_add h12 h3, integral_add h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_gauss_sq d, mul_one]
    have h32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh.le (by norm_num)]
      norm_num
    have hh_le_sqrt : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
      rw [← h32]
      have : h ≤ Real.sqrt h := by
        rw [Real.le_sqrt hh.le hh.le]; nlinarith
      nlinarith
    have hT_ge : h ^ 2 / T ≤ h ^ 2 / s₀ :=
      div_le_div_of_nonneg_left (sq_nonneg h) hs hle
    calc
      (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|)
          ≤ h * C₂ * Real.sqrt h * I1 + h * C₂ * h * I2 + C₁ * Mk * (h ^ 2 / T) := hle1.trans_eq hval
      _ = C₂ * I1 * (h * Real.sqrt h) + C₂ * I2 * h ^ 2 + C₁ * Mk * (h ^ 2 / T) := by ring
      _ ≤ C₂ * I1 * h ^ (3 / 2 : ℝ) + C₂ * I2 * h ^ (3 / 2 : ℝ) + C₁ * Mk * (h ^ 2 / s₀) := by
            rw [h32]
            have ha := mul_le_mul_of_nonneg_left hh_le_sqrt (mul_nonneg hC₂ hI2)
            have hb := mul_le_mul_of_nonneg_left hT_ge (mul_nonneg hC₁ hMk0)
            linarith
      _ = C₂ * (I1 + I2) * h ^ (3 / 2 : ℝ) + C₁ * Mk * (h ^ 2 / s₀) := by ring
  -- Bound the bad tail integral via gauss_sq_tail_bound d 8 at R = (8 √h)⁻¹
  have hbad_bound : (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
      16 ^ 8 * Mtail * (2 ^ d * Cker + 2 ^ d) * (T * h ^ 4 + h ^ (3 / 2 : ℝ)) := by
    have hE_bound : |(h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤ 2 ^ d * h := by
      have hEpos : 0 < E := by linarith [hE.1]
      rw [abs_of_nonneg (by positivity)]
      have hpow : E ^ ((d : ℝ) / 2 - 1) ≤ 2 ^ d := by
        have h1 : E ^ ((d : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow hEpos.le (by linarith [hE.2]) (by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith)
        have h2 : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith)
        rw [Real.rpow_natCast] at h2
        exact h1.trans h2
      have hEn : 0 ≤ E ^ ((d : ℝ) / 2 - 1) := Real.rpow_nonneg hEpos.le _
      nlinarith
    have hpt_bad : ∀ ζ : V d, |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
        2 ^ d * (T * Cker) + 2 ^ d * h := fun ζ =>
      (abs_sub _ _).trans (add_le_add (hinner_bdd ζ) hE_bound)
    have hSbad_eq_R : S_bad = {ζ : V d | (8 * Real.sqrt h)⁻¹ < ‖ζ‖} := by
      ext ζ
      simp only [S_bad, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hδ.le]
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      constructor <;> intro h1 <;> linarith
    have htail := hMtail (8 * Real.sqrt h)⁻¹ (by positivity)
    have hR8 : ((8 * Real.sqrt h)⁻¹ : ℝ) ^ 8 = (8 ^ 8 * h ^ 4)⁻¹ := by
      rw [inv_pow, mul_pow, show (Real.sqrt h) ^ 8 = ((Real.sqrt h) ^ 2) ^ 4 by ring,
        Real.sq_sqrt hh.le]
    rw [hR8, div_inv_eq_mul] at htail
    have htail' : (∫ ζ in S_bad, gauss ζ ^ 2) ≤ 16 ^ 8 * Mtail * h ^ 4 := by
      rw [hSbad_eq_R]
      refine htail.trans ?_
      have h816 : (8 : ℝ) ^ 8 ≤ 16 ^ 8 := by norm_num
      nlinarith [pow_nonneg hh.le 4]
    have hdiff_abs_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) volume :=
      hdiff_int.abs.congr (Eventually.of_forall fun ζ => by dsimp only; rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
    have hmono : (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
        (2 ^ d * (T * Cker) + 2 ^ d * h) * ∫ ζ in S_bad, gauss ζ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hdiff_abs_int.integrableOn
        ((integrable_gauss_sq d).const_mul _).integrableOn
        (hSbad_eq ▸ hSgood_meas.compl) fun ζ _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hpt_bad ζ) (sq_nonneg _)
    have hh5 : h * h ^ 4 ≤ h ^ (3 / 2 : ℝ) := by
      have h32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh.le (by norm_num)]; norm_num
      rw [← h32]
      have hle1' : h ^ 4 ≤ Real.sqrt h := by
        have h1 : h ^ 4 ≤ h := by
          calc h ^ 4 = h * h ^ 3 := by ring
            _ ≤ h * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh.le (by linarith)) hh.le
            _ = h := mul_one h
        have h2 : h ≤ Real.sqrt h := by rw [Real.le_sqrt hh.le hh.le]; nlinarith
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hle1' hh.le
    calc
      (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|)
          ≤ (2 ^ d * (T * Cker) + 2 ^ d * h) * (16 ^ 8 * Mtail * h ^ 4) :=
            hmono.trans (mul_le_mul_of_nonneg_left htail' (by positivity))
      _ = 16 ^ 8 * Mtail * (2 ^ d * Cker * (T * h ^ 4) + 2 ^ d * (h * h ^ 4)) := by ring
      _ ≤ 16 ^ 8 * Mtail * (2 ^ d * Cker * (T * h ^ 4) + 2 ^ d * h ^ (3 / 2 : ℝ)) := by
            gcongr
      _ ≤ 16 ^ 8 * Mtail * (2 ^ d * Cker + 2 ^ d) * (T * h ^ 4 + h ^ (3 / 2 : ℝ)) := by
            rw [mul_assoc (16 ^ 8 * Mtail)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : 0 ≤ T * h ^ 4 := by positivity
            have h2 : 0 ≤ h ^ (3 / 2 : ℝ) := by positivity
            have h3 : 0 ≤ 2 ^ d * Cker := by positivity
            have h4 : (0 : ℝ) ≤ 2 ^ d := by positivity
            nlinarith
  -- Combine good and bad bounds
  calc
    |∫ ζ : V d, gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))|
        ≤ ∫ ζ : V d, |gauss ζ ^ 2 * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))| :=
          abs_integral_le_integral_abs
    _ = (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) +
        (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) := hsplit_int
    _ ≤ (C₂ * (I1 + I2) * h ^ (3 / 2 : ℝ) + C₁ * Mk * (h ^ 2 / s₀)) +
        16 ^ 8 * Mtail * (2 ^ d * Cker + 2 ^ d) * (T * h ^ 4 + h ^ (3 / 2 : ℝ)) :=
          add_le_add hgood_bound hbad_bound
    _ ≤ C * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4) := by
          dsimp only [C]
          have h1 : 0 ≤ h ^ (3 / 2 : ℝ) := by positivity
          have h2 : 0 ≤ h ^ 2 / s₀ := by positivity
          have h3 : 0 ≤ T * h ^ 4 := by positivity
          have h4 : 0 ≤ C₂ * (I1 + I2) := by positivity
          have h5 : 0 ≤ C₁ * Mk := by positivity
          have h6 : 0 ≤ 16 ^ 8 * Mtail * (2 ^ d * Cker + 2 ^ d) := by positivity
          nlinarith

/-- Second line of `eq:freeconv`: uniformly for `T ≥ s₀ > 0`, `h ∈ (0, 1/16)`:
`|((F_T - F_{s₀}) * dγ_z^0)(1/h)| ≤ C * (h^2 / s₀^2 + h^4)`. -/
theorem freeConvDiff_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s₀ h T : ℝ, 0 < s₀ → 0 < h → h < 1 / 16 → s₀ ≤ T →
      ∀ v : Dir d, |freeConvDiff d h T s₀ v (1 / h)| ≤ C * (h ^ 2 / s₀ ^ 2 + h ^ 4) := by
  obtain ⟨C₀, C₁, _, hC₀, hC₁, _, hD⟩ := radialDensity_bounds d hd
  obtain ⟨Md, hMd0, hMd⟩ := FT_sub_FT_moments
  obtain ⟨Mtail, hMtail0, hMtail⟩ := gauss_sq_tail_bound d 8
  let C : ℝ := C₁ * Md + 16 ^ 8 * Mtail * (2 * 2 ^ d) + 1
  refine ⟨C, by positivity, fun s₀ h T hs hh hh1 hle v => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let S_good : Set (V d) := {ζ : V d | ‖Real.sqrt h • ζ‖ ≤ 1 / 8}
  let S_bad : Set (V d) := {ζ : V d | 1 / 8 < ‖Real.sqrt h • ζ‖}
  have hSgood_meas : MeasurableSet S_good := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hSbad_eq : S_bad = S_goodᶜ := by ext ζ; simp [S_good, S_bad]
  let innerFn : V d → ℝ := fun ζ =>
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
      (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
       FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))
  -- Global uniform bound |innerFn ζ| ≤ 2 * 2^d
  have hinner_bdd : ∀ ζ : V d, |innerFn ζ| ≤ 2 * 2 ^ d := by
    intro ζ
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
        |thetaCut ρ * ρ ^ (d - 1) *
          (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
           FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))| ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 * 2 ^ (d - 1)) ρ := by
      intro ρ hρ
      rw [abs_mul, abs_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg (le_of_lt hρ) _))]
      by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
          linarith
        have h2 : |FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
            FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)| ≤ 2 := by
          rw [abs_le]; constructor <;>
            linarith [FT_nonneg hT.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
              FT_le_one hT (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
              FT_nonneg hs.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
              FT_le_one hs (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)]
        have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        linarith
      · rw [indicator_of_notMem hmem,
          thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    have hintL : IntegrableOn (fun ρ : ℝ =>
        |thetaCut ρ * ρ ^ (d - 1) *
          (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
           FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))|) (Ioi 0) volume := by
      have hc : Continuous (fun ρ : ℝ =>
          thetaCut ρ * ρ ^ (d - 1) *
            (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
             FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))) :=
        (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
          (((FT_continuous hT).sub (FT_continuous hs)).comp (by fun_prop))
      exact (hc.abs.integrable_of_hasCompactSupport
        (((thetaCut_hasCompactSupport.mul_right).mul_right).comp_left abs_zero)).integrableOn
    have hintR : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => (2 * 2 ^ (d - 1) : ℝ)) (Ioi 0) volume :=
      ((integrableOn_const (C := (2 * 2 ^ (d - 1) : ℝ))
        (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator
        measurableSet_Icc).integrableOn
    calc
      |innerFn ζ| ≤ ∫ ρ in Ioi (0 : ℝ), |thetaCut ρ * ρ ^ (d - 1) *
          (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
           FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))| := abs_integral_le_integral_abs
      _ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 * 2 ^ (d - 1) : ℝ)) ρ :=
            setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
      _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 * 2 ^ (d - 1) : ℝ)) ρ :=
            setIntegral_le_integral
              ((integrableOn_const (C := (2 * 2 ^ (d - 1) : ℝ))
                (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
              (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 * 2 ^ (d - 1) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by norm_num)]
            norm_num
      _ ≤ 2 * 2 ^ d := by
            have : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
  -- Pointwise bound on S_good: |innerFn ζ| ≤ C₁ * Md * (h² / s₀²) via oddness of FT T - FT s₀
  obtain ⟨hFT_int, hFT_zero, hFT1_int, hFT1_bound⟩ := hMd T s₀ hs hle
  have hgood_pt : ∀ ζ ∈ S_good, |innerFn ζ| ≤ C₁ * Md * (h ^ 2 / s₀ ^ 2) := by
    intro ζ hζ
    have hcontΦ : Continuous (fun E' : ℝ => FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h)) :=
      ((FT_continuous hT).sub (FT_continuous hs)).comp (by fun_prop)
    have hpush := radial_pushforward hh v ζ hζ
      (fun E' => FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h)) hcontΦ
    have heq_in : innerFn ζ =
        ∫ E' : ℝ, radialDensity d (inner ℝ v.val (Real.sqrt h • ζ))
          (‖Real.sqrt h • ζ‖ ^ 2 - (inner ℝ v.val (Real.sqrt h • ζ)) ^ 2) E' *
          (FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h)) := hpush
    rw [heq_in]
    set a := inner ℝ v.val (Real.sqrt h • ζ)
    set bsq := ‖Real.sqrt h • ζ‖ ^ 2 - a ^ 2
    have hv1 : ‖v.val‖ = 1 := by simp
    have hζ' : ‖Real.sqrt h • ζ‖ ≤ 1 / 8 := hζ
    have ha : |a| ≤ 1 / 8 := by
      calc |a| ≤ ‖v.val‖ * ‖Real.sqrt h • ζ‖ := abs_real_inner_le_norm _ _
        _ = ‖Real.sqrt h • ζ‖ := by rw [hv1, one_mul]
        _ ≤ 1 / 8 := hζ'
    have hb0 : 0 ≤ bsq := by
      have hcs := abs_real_inner_le_norm v.val (Real.sqrt h • ζ)
      rw [hv1, one_mul] at hcs
      have : a ^ 2 ≤ ‖Real.sqrt h • ζ‖ ^ 2 := by
        rw [← sq_abs a, ← sq_abs ‖Real.sqrt h • ζ‖]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg (norm_nonneg _)]) 2
      linarith
    have hb1 : bsq ≤ 1 / 64 := by nlinarith [sq_nonneg a, norm_nonneg (Real.sqrt h • ζ)]
    obtain ⟨hD_cont, hD_bdd, hD_lip, _⟩ := hD a bsq ha hb0 hb1
    -- Change variables E' = 1 - h * w
    have hchg : (∫ E' : ℝ, radialDensity d a bsq E' * (FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h))) =
        h * ∫ w : ℝ, radialDensity d a bsq (1 - h * w) * (FT T w - FT s₀ w) := by
      have hsub1 := MeasureTheory.integral_sub_left_eq_self
        (fun x => radialDensity d a bsq x * (FT T (1 / h - x / h) - FT s₀ (1 / h - x / h))) volume 1
      have hsub2 := Measure.integral_comp_mul_left
        (fun x => radialDensity d a bsq (1 - x) * (FT T (1 / h - (1 - x) / h) - FT s₀ (1 / h - (1 - x) / h))) h
      rw [abs_inv, abs_of_pos hh, smul_eq_mul] at hsub2
      have harg : ∀ w : ℝ, 1 / h - (1 - h * w) / h = w := fun w => by field_simp [hh.ne']; ring
      simp_rw [harg] at hsub2
      have hmul := congrArg (fun r => h * r) hsub2
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul
      rw [← hsub1, hmul]
    rw [hchg, abs_mul, abs_of_pos hh]
    -- Subtract radialDensity d a bsq 1 * (FT T w - FT s₀ w), whose integral is 0 by oddness!
    have hD_int : Integrable (fun w : ℝ => radialDensity d a bsq (1 - h * w) * (FT T w - FT s₀ w)) volume := by
      refine (hFT_int.norm.const_mul C₀).mono'
        ((hD_cont.comp (by fun_prop)).mul ((FT_continuous hT).sub (FT_continuous hs))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hD_bdd _) (abs_nonneg _)
    have hconst_int : Integrable (fun w : ℝ => radialDensity d a bsq 1 * (FT T w - FT s₀ w)) volume :=
      hFT_int.const_mul _
    have hconst_zero : (∫ w : ℝ, radialDensity d a bsq 1 * (FT T w - FT s₀ w)) = 0 := by
      rw [integral_const_mul, hFT_zero, mul_zero]
    have hsub_eq : (∫ w : ℝ, radialDensity d a bsq (1 - h * w) * (FT T w - FT s₀ w)) =
        ∫ w : ℝ, (radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) * (FT T w - FT s₀ w) := by
      rw [← sub_zero (∫ w : ℝ, radialDensity d a bsq (1 - h * w) * (FT T w - FT s₀ w)),
        ← hconst_zero, ← integral_sub hD_int hconst_int]
      exact integral_congr_ae (Eventually.of_forall fun w => by ring)
    rw [hsub_eq]
    have hinner_le : |∫ w : ℝ, (radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) *
          (FT T w - FT s₀ w)| ≤ C₁ * h * (Md / s₀ ^ 2) := by
      calc
        |∫ w : ℝ, (radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) * (FT T w - FT s₀ w)|
            ≤ ∫ w : ℝ, |(radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) * (FT T w - FT s₀ w)| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ w : ℝ, C₁ * h * (|w| * |FT T w - FT s₀ w|) := by
              have hsub_int : Integrable (fun w : ℝ =>
                  (radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) * (FT T w - FT s₀ w)) volume := by
                have : (fun w : ℝ => (radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) * (FT T w - FT s₀ w)) =
                    fun w => radialDensity d a bsq (1 - h * w) * (FT T w - FT s₀ w) -
                      radialDensity d a bsq 1 * (FT T w - FT s₀ w) := by funext w; ring
                rw [this]; exact hD_int.sub hconst_int
              refine integral_mono hsub_int.abs (hFT1_int.const_mul (C₁ * h)) fun w => ?_
              rw [abs_mul]
              have hl := hD_lip (1 - h * w) 1
              have hdist : |(1 - h * w) - 1| = h * |w| := by
                rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh]
              rw [hdist] at hl
              calc
                |radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1| * |FT T w - FT s₀ w|
                    ≤ (C₁ * (h * |w|)) * |FT T w - FT s₀ w| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
                _ = C₁ * h * (|w| * |FT T w - FT s₀ w|) := by ring
        _ = C₁ * h * ∫ w : ℝ, |w| * |FT T w - FT s₀ w| := integral_const_mul _ _
        _ ≤ C₁ * h * (Md / s₀ ^ 2) := mul_le_mul_of_nonneg_left hFT1_bound (by positivity)
    calc
      h * |∫ w : ℝ, (radialDensity d a bsq (1 - h * w) - radialDensity d a bsq 1) * (FT T w - FT s₀ w)|
          ≤ h * (C₁ * h * (Md / s₀ ^ 2)) := mul_le_mul_of_nonneg_left hinner_le hh.le
      _ = C₁ * Md * (h ^ 2 / s₀ ^ 2) := by ring
  -- Integrate over S_good ∪ S_bad
  have hcont_in : Continuous innerFn := by
    refine continuous_of_dominated
      (bound := (Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => 2 * 2 ^ (d - 1)) ?_ ?_ ?_ ?_
    · intro ζ
      have hc : Continuous (fun ρ : ℝ =>
          thetaCut ρ * ρ ^ (d - 1) *
            (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
             FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))) :=
        (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
          (((FT_continuous hT).sub (FT_continuous hs)).comp (by fun_prop))
      exact hc.aestronglyMeasurable
    · intro ζ
      refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
      by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
          linarith
        have h2 : |FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
            FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)| ≤ 2 := by
          rw [abs_le]; constructor <;>
            linarith [FT_nonneg hT.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
              FT_le_one hT (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
              FT_nonneg hs.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
              FT_le_one hs (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)]
        have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        linarith
      · rw [indicator_of_notMem hmem,
          thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    · exact ((integrableOn_const (C := (2 * 2 ^ (d - 1) : ℝ))
        (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator
        measurableSet_Icc).integrableOn
    · refine Eventually.of_forall fun ρ => ?_
      exact continuous_const.mul (((FT_continuous hT).sub (FT_continuous hs)).comp (by fun_prop))
  have hprod_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * innerFn ζ) volume := by
    refine ((integrable_gauss_sq d).const_mul (2 * 2 ^ d)).mono'
      (((gauss_contDiff.continuous.pow 2).mul hcont_in).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (2 * 2 ^ d)]
    exact mul_le_mul_of_nonneg_left (hinner_bdd ζ) (sq_nonneg _)
  have habs_int : Integrable (fun ζ : V d => gauss ζ ^ 2 * |innerFn ζ|) volume :=
    hprod_int.abs.congr (Eventually.of_forall fun ζ => by dsimp only; rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
  have hgood_bound : (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ|) ≤ C₁ * Md * (h ^ 2 / s₀ ^ 2) := by
    calc
      (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ|)
          ≤ ∫ ζ in S_good, (C₁ * Md * (h ^ 2 / s₀ ^ 2)) * gauss ζ ^ 2 := by
            refine setIntegral_mono_on habs_int.integrableOn
              ((integrable_gauss_sq d).const_mul _).integrableOn hSgood_meas fun ζ hζ => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hgood_pt ζ hζ) (sq_nonneg _)
      _ ≤ ∫ ζ : V d, (C₁ * Md * (h ^ 2 / s₀ ^ 2)) * gauss ζ ^ 2 :=
            setIntegral_le_integral ((integrable_gauss_sq d).const_mul _)
              (Eventually.of_forall fun ζ => by positivity)
      _ = C₁ * Md * (h ^ 2 / s₀ ^ 2) := by
            rw [integral_const_mul, integral_gauss_sq d, mul_one]
  have hbad_bound : (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ|) ≤
      16 ^ 8 * Mtail * (2 * 2 ^ d) * h ^ 4 := by
    have hSbad_eq_R : S_bad = {ζ : V d | (8 * Real.sqrt h)⁻¹ < ‖ζ‖} := by
      ext ζ
      simp only [S_bad, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hδ.le]
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      constructor <;> intro h1 <;> linarith
    have htail := hMtail (8 * Real.sqrt h)⁻¹ (by positivity)
    have hR8 : ((8 * Real.sqrt h)⁻¹ : ℝ) ^ 8 = (8 ^ 8 * h ^ 4)⁻¹ := by
      rw [inv_pow, mul_pow, show (Real.sqrt h) ^ 8 = ((Real.sqrt h) ^ 2) ^ 4 by ring,
        Real.sq_sqrt hh.le]
    rw [hR8, div_inv_eq_mul] at htail
    have htail' : (∫ ζ in S_bad, gauss ζ ^ 2) ≤ 16 ^ 8 * Mtail * h ^ 4 := by
      rw [hSbad_eq_R]
      refine htail.trans ?_
      have h816 : (8 : ℝ) ^ 8 ≤ 16 ^ 8 := by norm_num
      nlinarith [pow_nonneg hh.le 4]
    calc
      (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ|)
          ≤ ∫ ζ in S_bad, (2 * 2 ^ d) * gauss ζ ^ 2 := by
            refine setIntegral_mono_on habs_int.integrableOn
              ((integrable_gauss_sq d).const_mul _).integrableOn
              (hSbad_eq ▸ hSgood_meas.compl) fun ζ _ => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hinner_bdd ζ) (sq_nonneg _)
      _ = (2 * 2 ^ d) * ∫ ζ in S_bad, gauss ζ ^ 2 := integral_const_mul _ _
      _ ≤ (2 * 2 ^ d) * (16 ^ 8 * Mtail * h ^ 4) := mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = 16 ^ 8 * Mtail * (2 * 2 ^ d) * h ^ 4 := by ring
  calc
    |freeConvDiff d h T s₀ v (1 / h)|
        ≤ ∫ ζ : V d, |gauss ζ ^ 2 * innerFn ζ| := abs_integral_le_integral_abs
    _ = ∫ ζ : V d, gauss ζ ^ 2 * |innerFn ζ| :=
          integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only; rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
    _ = (∫ ζ in S_good, gauss ζ ^ 2 * |innerFn ζ|) + (∫ ζ in S_bad, gauss ζ ^ 2 * |innerFn ζ|) := by
          rw [hSbad_eq, ← integral_add_compl hSgood_meas habs_int]
    _ ≤ C₁ * Md * (h ^ 2 / s₀ ^ 2) + 16 ^ 8 * Mtail * (2 * 2 ^ d) * h ^ 4 :=
          add_le_add hgood_bound hbad_bound
    _ ≤ C * (h ^ 2 / s₀ ^ 2 + h ^ 4) := by
          dsimp only [C]
          have h1 : 0 ≤ h ^ 2 / s₀ ^ 2 := by positivity
          have h2 : 0 ≤ h ^ 4 := by positivity
          have h3 : 0 ≤ C₁ * Md := by positivity
          have h4 : 0 ≤ 16 ^ 8 * Mtail * (2 * 2 ^ d) := by positivity
          nlinarith

end Weyl.Dyn
