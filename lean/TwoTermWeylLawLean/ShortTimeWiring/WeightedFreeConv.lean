module

public import TwoTermWeylLawLean.R10DynFree
public import TwoTermWeylLawLean.R10DynSchwartz

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal RealInnerProductSpace ComplexConjugate BigOperators FourierTransform SchwartzMap

namespace Weyl.ShortTime
open Weyl.Dyn

variable {d : ℕ} {Ω : Set (V d)}

/-!
# Weighted Free Packet Convolutions (`main.tex:2115–2159`, Eq. `eq:freeconv`)

Generalizes `R10DynFree.freeConvK_asymp` and `R10DynFree.freeConvDiff_bound` from the
Gaussian profile `gauss ζ ^ 2` to ANY nonnegative continuous Fourier-space density `w : V d → ℝ`
with finite 8th moment `∫ (1 + ‖ζ‖)^8 w(ζ) dζ ≤ M₈`, and verifies these uniform bounds for
the smoothly localized amplitude profile `weightedProfile hΩ φ h x : 𝓢(V d, ℂ)` of any
smooth weight `φ ∈ C^∞(V d, ℂ)`.
-/

/-! ## Section 1: General-Density Free Autocorrelation & Convolutions -/

/-- Free Schrödinger autocorrelation for an arbitrary nonnegative Fourier-space density `w : V d → ℝ`. -/
def freeDensityCorr (w : V d → ℝ) (h : ℝ) (p : V d) (t : ℝ) : ℂ :=
  ∫ ζ : V d, (w ζ : ℂ) * Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))

/-- Free smoothed spectral density `(k_T * dγ_z^0)(u)` for an arbitrary nonnegative density `w`. -/
def freeDensityConvK (d : ℕ) (w : V d → ℝ) (h T : ℝ) (v : Dir d) (u : ℝ) : ℝ :=
  ∫ ζ : V d, w ζ *
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) * kT T (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)

/-- Free primitive difference `((F_T - F_{s₀}) * dγ_z^0)(u)` for an arbitrary nonnegative density `w`. -/
def freeDensityConvDiff (d : ℕ) (w : V d → ℝ) (h T s₀ : ℝ) (v : Dir d) (u : ℝ) : ℝ :=
  ∫ ζ : V d, w ζ *
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
      (FT T (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
       FT s₀ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))

theorem norm_freeDensityCorr_le {w : V d → ℝ} (hw0 : ∀ ζ, 0 ≤ w ζ) (_hwi : Integrable w volume)
    (h : ℝ) (p : V d) (t : ℝ) :
    ‖freeDensityCorr w h p t‖ ≤ ∫ ζ : V d, w ζ := by
  calc ‖freeDensityCorr w h p t‖
      ≤ ∫ ζ : V d, ‖(w ζ : ℂ) *
          Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ζ : V d, w ζ := by
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 ζ),
          show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
            ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Continuity of `FT T` for `T > 0`. -/
private theorem FT_continuous' {T : ℝ} (hT : 0 < T) : Continuous (FT T) := by
  have hcont : Continuous (kT T) :=
    continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))
  have hint := kT_integrable hT
  have heq : FT T = fun u => FT T 0 + ∫ v in (0 : ℝ)..u, kT T v := by
    funext u; unfold FT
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

/-- General Fourier inversion for `freeDensityConv` with any nonnegative continuous integrable `w`. -/
private theorem freeDensityConv_eq_fourier_general {w : V d → ℝ}
    (hw_cont : Continuous w) (hw0 : ∀ ζ, 0 ≤ w ζ) (hwi : Integrable w volume)
    {h : ℝ} (v : Dir d) (u : ℝ)
    {W : ℝ → ℂ} (hW_int : Integrable W volume)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bdd : ∃ M : ℝ, ∀ x : ℝ, |Φ x| ≤ M)
    (hΦ_eq : ∀ x : ℝ, (Φ x : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) :
    ((∫ ζ : V d, w ζ *
        ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
          Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • v.val) t := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  have hrho_int_bound : IntegrableOn (fun ρ : ℝ => thetaCut ρ * ρ ^ (d - 1)) (Ioi 0) volume :=
    ((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).integrable_of_hasCompactSupport
      thetaCut_hasCompactSupport.mul_right).integrableOn
  have hae_rho_prod : ∀ᵐ p : ℝ × V d ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
    Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst) |>.mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => Eventually.of_forall fun _ => hρ)
  have hprod_int : Integrable
      (fun q : ℝ × (ℝ × V d) =>
        W q.1 * Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
          (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
            ((w q.2.2 : ℂ) *
              Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ)))))
      (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) := by
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × (ℝ × V d) =>
          W q.1 * Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((w q.2.2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ)))))
        (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) := by
      have hm1 := hW_int.aestronglyMeasurable.comp_fst (ν := ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (V d))))
      have hc2 : Continuous (fun q : ℝ × (ℝ × V d) =>
          Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((w q.2.2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))))) := by
        have h1 : Continuous (fun q : ℝ × (ℝ × V d) => thetaCut q.2.1 * q.2.1 ^ (d - 1)) :=
          (thetaCut_contDiff.continuous.comp (continuous_fst.comp continuous_snd)).mul
            ((continuous_fst.comp continuous_snd).pow _)
        have h2 : Continuous (fun q : ℝ × (ℝ × V d) => (w q.2.2 : ℂ)) :=
          Complex.continuous_ofReal.comp (hw_cont.comp (continuous_snd.comp continuous_snd))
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
              ((w q.2.2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))))) =
          fun q => W q.1 * (Complex.exp (Complex.I * ((q.1 * u : ℝ) : ℂ)) *
            (((thetaCut q.2.1 * q.2.1 ^ (d - 1) : ℝ) : ℂ) *
              ((w q.2.2 : ℂ) *
                Complex.exp (-Complex.I * ((q.1 * ‖q.2.1 • v.val + Real.sqrt h • q.2.2‖ ^ 2 / h : ℝ) : ℂ))))) := by
        funext q; ring
      rw [heq]; exact hm1.mul hc2.aestronglyMeasurable
    have hdom : Integrable (fun q : ℝ × (ℝ × V d) =>
        ‖W q.1‖ * ((thetaCut q.2.1 * q.2.1 ^ (d - 1)) * w q.2.2))
        (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :=
      hW_int.norm.mul_prod (hrho_int_bound.mul_prod hwi)
    refine hdom.mono' hmeas ?_
    have hae_rho : ∀ᵐ q : ℝ × (ℝ × V d) ∂(volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)),
        0 < q.2.1 :=
      Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) |>.mpr
        (Eventually.of_forall fun _ => hae_rho_prod)
    filter_upwards [hae_rho] with ⟨t, ρ, ζ⟩ hρ
    dsimp only at hρ ⊢
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show -Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
        ((-(t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)),
      Real.norm_of_nonneg (hw0 ζ)]
  have hRHS_inner : ∀ t : ℝ,
      (∫ p : ℝ × V d,
        W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
            ((w p.2 : ℂ) *
              Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =
      W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • v.val) t := by
    intro t; rw [integral_const_mul]; congr 1
    have hp_int : Integrable (fun p : ℝ × V d =>
        ((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
          ((w p.2 : ℂ) *
            Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      refine (hrho_int_bound.mul_prod hwi).mono' (by
        have h1 : Continuous (fun p : ℝ × V d => thetaCut p.1 * p.1 ^ (d - 1)) :=
          (thetaCut_contDiff.continuous.comp continuous_fst).mul (continuous_fst.pow _)
        have h2 : Continuous (fun p : ℝ × V d => (w p.2 : ℂ)) :=
          Complex.continuous_ofReal.comp (hw_cont.comp continuous_snd)
        have h3 : Continuous (fun p : ℝ × V d => t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h) := by
          fun_prop
        exact ((Complex.continuous_ofReal.comp h1).mul
          (h2.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h3))))).aestronglyMeasurable) ?_
      filter_upwards [hae_rho_prod] with ⟨ρ, ζ⟩ hρ
      dsimp only at hρ ⊢
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)),
        Real.norm_of_nonneg (hw0 ζ),
        show -Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
          ((-(t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [integral_prod _ hp_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    dsimp only; rw [integral_const_mul]; rfl
  have hLHS_inner : ∀ p : ℝ × V d,
      ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ t : ℝ,
          W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
              ((w p.2 : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))) =
      ((w p.2 * (thetaCut p.1 * p.1 ^ (d - 1) *
        Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)) : ℝ) : ℂ) := by
    rintro ⟨ρ, ζ⟩
    have hfactor : (fun t : ℝ =>
        W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          (((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
            ((w ζ : ℂ) *
              Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))))) =
        fun t => ((w ζ * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
          (W t * Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ))) := by
      funext t
      have hexp : Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
              ((w ζ : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))))
          = ((w ζ * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
              (W t * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((t * ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = _ := by rw [hexp]
    rw [hfactor, integral_const_mul]
    have hΦ := hΦ_eq (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)
    calc ((2 * Real.pi)⁻¹ : ℂ) * (((w ζ * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) * _)
        = ((w ζ * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) *
            (((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ))) := by ring
      _ = ((w ζ * (thetaCut ρ * ρ ^ (d - 1)) : ℝ) : ℂ) * (Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℂ) := by rw [← hΦ]
      _ = _ := by push_cast; ring
  have hLHS_prod_int : Integrable (fun p : ℝ × V d =>
      w p.2 * (thetaCut p.1 * p.1 ^ (d - 1) *
        Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hdom := (hrho_int_bound.mul_prod hwi).const_mul (max M 0)
    have hcont : Continuous (fun p : ℝ × V d =>
        w p.2 * (thetaCut p.1 * p.1 ^ (d - 1) *
          Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h))) :=
      (hw_cont.comp continuous_snd).mul
        (((thetaCut_contDiff.continuous.comp continuous_fst).mul (continuous_fst.pow _)).mul
          (hΦ_cont.comp (by fun_prop)))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hae_rho_prod] with ⟨ρ, ζ⟩ hρ
    dsimp only at hρ ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw0 ζ),
      abs_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le (d - 1)))]
    have hleM : |Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)| ≤ max M 0 :=
      (hM _).trans (le_max_left M 0)
    have hmul := mul_le_mul_of_nonneg_left hleM (mul_nonneg (hw0 ζ)
      (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le (d - 1))))
    linarith
  have hswap := integral_integral_swap (f := fun (t : ℝ) (p : ℝ × V d) =>
      W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
          ((w p.2 : ℂ) *
            Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))) hprod_int
  have hLHS_real : (∫ ζ : V d, w ζ *
        ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
          Φ (u - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)) =
      ∫ p : ℝ × V d, w p.2 * (thetaCut p.1 * p.1 ^ (d - 1) *
        Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integral_prod_symm _ hLHS_prod_int]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only; rw [integral_const_mul]
  rw [hLHS_real]
  calc ((∫ p : ℝ × V d, w p.2 * (thetaCut p.1 * p.1 ^ (d - 1) *
          Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) : ℝ) : ℂ)
      = ∫ p : ℝ × V d, ((w p.2 * (thetaCut p.1 * p.1 ^ (d - 1) *
          Φ (u - ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h)) : ℝ) : ℂ)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        simpa using (Complex.ofRealCLM.integral_comp_comm hLHS_prod_int).symm
    _ = ∫ p : ℝ × V d, ((2 * Real.pi)⁻¹ : ℂ) *
          (∫ t : ℝ,
            W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
              (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
                ((w p.2 : ℂ) *
                  Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ)))) ∂volume)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        integral_congr_ae (Eventually.of_forall fun p => (hLHS_inner p).symm)
    _ = ((2 * Real.pi)⁻¹ : ℂ) * ∫ p : ℝ × V d, ∫ t : ℝ,
          W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
              ((w p.2 : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ)))) ∂volume
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := integral_const_mul _ _
    _ = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, ∫ p : ℝ × V d,
          W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (((thetaCut p.1 * p.1 ^ (d - 1) : ℝ) : ℂ) *
              ((w p.2 : ℂ) *
                Complex.exp (-Complex.I * ((t * ‖p.1 • v.val + Real.sqrt h • p.2‖ ^ 2 / h : ℝ) : ℂ))))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by rw [← hswap]
    _ = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • v.val) t := by
        congr 1; refine integral_congr_ae (Eventually.of_forall hRHS_inner)

theorem freeDensityConvK_eq_fourier {w : V d → ℝ}
    (hw_cont : Continuous w) (hw0 : ∀ ζ, 0 ≤ w ζ) (hwi : Integrable w volume)
    {h T : ℝ} (hT : 0 < T) (v : Dir d) (u : ℝ) :
    ((freeDensityConvK d w h T v u : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, (kHat (t / T) : ℂ) *
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • v.val) t := by
  have hW_int : Integrable (fun t : ℝ => (kHat (t / T) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (kHat_contDiff.continuous.comp (continuous_id.div_const T))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun t ht => by
        by_contra hnot
        have habs : T < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hge : 2 / 3 ≤ |t / T| := by rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; linarith
        exact ht (by simp [kHat_eq_zero_of_abs_ge hge]))
  have hΦ_bdd : ∃ M : ℝ, ∀ x : ℝ, |kT T x| ≤ M := by
    obtain ⟨C, _, hC⟩ := ker_decay 0
    refine ⟨T * C, fun x => ?_⟩
    rw [abs_of_nonneg (kT_nonneg hT.le x), kT]
    have := hC (T * x); simp only [pow_zero, div_one] at this
    exact mul_le_mul_of_nonneg_left this hT.le
  exact freeDensityConv_eq_fourier_general hw_cont hw0 hwi v u hW_int
    (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))
    hΦ_bdd (fun x => by rw [kT_eq_fourier hT x]; congr 1; exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))

theorem freeDensityConvDiff_eq_fourier {w : V d → ℝ}
    (hw_cont : Continuous w) (hw0 : ∀ ζ, 0 ≤ w ζ) (hwi : Integrable w volume)
    {h T s₀ : ℝ} (hs : 0 < s₀) (hle : s₀ ≤ T) (v : Dir d) (u : ℝ) :
    ((freeDensityConvDiff d w h T s₀ v u : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, diffHat T s₀ t *
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • v.val) t := by
  obtain ⟨_, _, hdiff_int⟩ := diffHat_integrable_and_L1
  have hT : 0 < T := hs.trans_le hle
  have hΦ_bdd : ∃ M : ℝ, ∀ x : ℝ, |FT T x - FT s₀ x| ≤ M :=
    ⟨2, fun x => by rw [abs_le]; constructor <;> linarith [FT_nonneg hT.le x, FT_le_one hT x, FT_nonneg hs.le x, FT_le_one hs x]⟩
  exact freeDensityConv_eq_fourier_general hw_cont hw0 hwi v u (hdiff_int hs hle).1
    ((FT_continuous' hT).sub (FT_continuous' hs)) hΦ_bdd
    (fun x => by
      show ((FT T x - FT s₀ x : ℝ) : ℂ) = _
      rw [FT_sub_FT_eq_fourier hs hle x]; congr 1; exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))

/-! ## Section 2: Radial Pushforward & Uniform General-Density `eq:freeconv` Bounds -/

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


set_option maxHeartbeats 600000 in
/-- Uniform `eq:freeconv` line 1 for ANY nonnegative continuous density `w` with 8th moment `≤ M₈`:
`|(k_T * dγ_w)(E/h) - (h/2) (∫ w) E^(d/2 - 1)| ≤ C * M₈ * (h^(3/2) + h^2 / s₀ + T * h^4)`. -/
theorem freeDensityConvK_asymp (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {w : V d → ℝ} {M₈ : ℝ}, Continuous w → (∀ ζ, 0 ≤ w ζ) → 0 ≤ M₈ →
        Integrable (fun ζ : V d => (1 + ‖ζ‖) ^ 8 * w ζ) volume →
        (∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * w ζ) ≤ M₈ →
        ∀ s₀ h T : ℝ, 0 < s₀ → 0 < h → h < 1 / 16 → s₀ ≤ T →
          ∀ (v : Dir d) (E : ℝ), E ∈ Icc (7 / 8 : ℝ) (9 / 8) →
            |freeDensityConvK d w h T v (E / h) -
              (h / 2) * (∫ ζ : V d, w ζ) * E ^ ((d : ℝ) / 2 - 1)| ≤
              C * M₈ * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4) := by
  obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hD⟩ := radialDensity_bounds d hd
  obtain ⟨Mk, hMk0, hMk⟩ := kT_first_moment
  obtain ⟨Cker, hCker0, hCker⟩ := ker_decay 0
  have hker_sup : ∀ u : ℝ, ker u ≤ Cker := fun u => by have := hCker u; simpa using this
  let C : ℝ := 2 * C₂ + C₁ * Mk + 16 ^ 8 * (2 ^ d * Cker + 2 ^ d) + 1
  refine ⟨C, by positivity, fun {w M₈} hw_cont hw0 hM₈ hmom8 hM₈_le s₀ h T hs hh hh1 hle v E hE => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hwi : Integrable w volume :=
    hmom8.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (hw0 ζ)]
      exact (le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ]))))
  have hM1_int : Integrable (fun ζ : V d => ‖ζ‖ * w ζ) volume :=
    hmom8.mono' (continuous_norm.mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg ζ) (hw0 ζ))]
      have h1 : ‖ζ‖ ≤ (1 + ‖ζ‖) ^ 8 := (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (by linarith [norm_nonneg ζ]) (by norm_num))
      exact mul_le_mul_of_nonneg_right h1 (hw0 ζ))
  have hM2_int : Integrable (fun ζ : V d => ‖ζ‖ ^ 2 * w ζ) volume :=
    hmom8.mono' ((continuous_norm.pow 2).mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 ζ))]
      have h1 : ‖ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ 8 := (pow_le_pow_left₀ (norm_nonneg ζ) (by linarith) 2).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg ζ]) (by norm_num))
      exact mul_le_mul_of_nonneg_right h1 (hw0 ζ))
  have hI0_le : (∫ ζ : V d, w ζ) ≤ M₈ :=
    (integral_mono hwi hmom8 fun ζ => le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ]))).trans hM₈_le
  have hI1_le : (∫ ζ : V d, ‖ζ‖ * w ζ) ≤ M₈ :=
    (integral_mono hM1_int hmom8 fun ζ => mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith [norm_nonneg ζ]) (by norm_num))) (hw0 ζ)).trans hM₈_le
  have hI2_le : (∫ ζ : V d, ‖ζ‖ ^ 2 * w ζ) ≤ M₈ :=
    (integral_mono hM2_int hmom8 fun ζ => mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg ζ) (by linarith) 2).trans (pow_le_pow_right₀ (by linarith [norm_nonneg ζ]) (by norm_num))) (hw0 ζ)).trans hM₈_le
  let S_good : Set (V d) := {ζ : V d | ‖Real.sqrt h • ζ‖ ≤ 1 / 8}
  let S_bad : Set (V d) := {ζ : V d | 1 / 8 < ‖Real.sqrt h • ζ‖}
  have hSgood_meas : MeasurableSet S_good := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hSbad_eq : S_bad = S_goodᶜ := by ext ζ; simp [S_good, S_bad]
  let innerFn : V d → ℝ := fun ζ =>
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)
  have hinner_bdd : ∀ ζ : V d, |innerFn ζ| ≤ 2 ^ d * (T * Cker) := fun ζ => by
    have hnonneg : 0 ≤ innerFn ζ := setIntegral_nonneg measurableSet_Ioi fun ρ hρ =>
      mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg (le_of_lt hρ) _)) (kT_nonneg hT.le _)
    rw [abs_of_nonneg hnonneg]
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
        thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 ^ (d - 1) * (T * Cker)) ρ := fun ρ _ => by
      by_cases hρ : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hρ]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hρ.1]) (by linarith [hρ.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hρ.1]) _) zero_le_one
          linarith
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (hker_sup _) hT.le) (kT_nonneg hT.le _) (by positivity)
      · rw [indicator_of_notMem hρ, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hρ ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    have hintL : IntegrableOn (fun ρ : ℝ =>
        thetaCut ρ * ρ ^ (d - 1) * kT T (E / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)) (Ioi 0) volume :=
      (((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
        ((continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop))).integrable_of_hasCompactSupport
        ((thetaCut_hasCompactSupport.mul_right).mul_right)).integrableOn
    have hintR : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => 2 ^ (d - 1) * (T * Cker)) (Ioi 0) volume :=
      ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
    calc innerFn ζ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 ^ (d - 1) * (T * Cker)) ρ :=
          setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
      _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 ^ (d - 1) * (T * Cker)) ρ :=
          setIntegral_le_integral
            ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
            (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 ^ (d - 1) * (T * Cker) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
      _ ≤ 2 ^ d * (T * Cker) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hgood_pt : ∀ ζ ∈ S_good,
      |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
        h * C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2) + C₁ * Mk * (h ^ 2 / T) := fun ζ hζ => by
    have hcontΦ : Continuous (fun E' : ℝ => kT T (E / h - E' / h)) :=
      (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop)
    have hpush := radial_pushforward hh v ζ hζ (fun E' => kT T (E / h - E' / h)) hcontΦ
    change |innerFn ζ - _| ≤ _; rw [show innerFn ζ = _ from hpush]
    set a := inner ℝ v.val (Real.sqrt h • ζ)
    set bsq := ‖Real.sqrt h • ζ‖ ^ 2 - a ^ 2
    have hv1 : ‖v.val‖ = 1 := by simp
    have ha : |a| ≤ 1 / 8 := (abs_real_inner_le_norm _ _).trans (by rw [hv1, one_mul]; exact hζ)
    have hb0 : 0 ≤ bsq := by
      have hcs := abs_real_inner_le_norm v.val (Real.sqrt h • ζ); rw [hv1, one_mul] at hcs
      have : a ^ 2 ≤ ‖Real.sqrt h • ζ‖ ^ 2 := by
        rw [← sq_abs a, ← sq_abs ‖Real.sqrt h • ζ‖]; exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg (norm_nonneg _)]) 2
      linarith
    have hb1 : bsq ≤ 1 / 64 := by
      have hζ' : ‖Real.sqrt h • ζ‖ ≤ 1 / 8 := hζ
      nlinarith [sq_nonneg a, norm_nonneg (Real.sqrt h • ζ), hζ']
    obtain ⟨hD_cont, hD_bdd, hD_lip, hD_near⟩ := hD a bsq ha hb0 hb1
    have hchg : (∫ E' : ℝ, radialDensity d a bsq E' * kT T (E / h - E' / h)) =
        h * ∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u := by
      have hsub1 := MeasureTheory.integral_sub_left_eq_self
        (fun x => radialDensity d a bsq x * kT T (E / h - x / h)) volume E
      have hsub2 := Measure.integral_comp_mul_left
        (fun x => radialDensity d a bsq (E - x) * kT T (E / h - (E - x) / h)) h
      rw [abs_inv, abs_of_pos hh, smul_eq_mul] at hsub2
      have harg : ∀ u : ℝ, E / h - (E - h * u) / h = u := fun u => by field_simp [hh.ne']; ring
      simp_rw [harg] at hsub2
      have hmul := congrArg (fun r => h * r) hsub2
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul
      rw [← hsub1, hmul]
    rw [hchg]
    have hD_int : Integrable (fun u : ℝ => radialDensity d a bsq (E - h * u) * kT T u) volume :=
      ((kT_integrable hT).const_mul C₀).mono'
        ((hD_cont.comp (by fun_prop)).mul (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kT_nonneg hT.le u)]
          exact mul_le_mul_of_nonneg_right (hD_bdd _) (kT_nonneg hT.le u))
    have hconst_int : Integrable (fun u : ℝ => radialDensity d a bsq E * kT T u) volume :=
      (kT_integrable hT).const_mul _
    have hdiff_conv : |(∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u) - radialDensity d a bsq E| ≤
        C₁ * h * (Mk / T) := by
      have heq : (∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u) - radialDensity d a bsq E =
          ∫ u : ℝ, (radialDensity d a bsq (E - h * u) - radialDensity d a bsq E) * kT T u := by
        have h1 : radialDensity d a bsq E = ∫ u : ℝ, radialDensity d a bsq E * kT T u := by
          rw [integral_const_mul, kT_integral hT, mul_one]
        conv_lhs => rw [h1]
        rw [← integral_sub hD_int hconst_int]
        exact integral_congr_ae (Eventually.of_forall fun u => by ring)
      rw [heq]
      have hsub_int : Integrable (fun u : ℝ => (radialDensity d a bsq (E - h * u) - radialDensity d a bsq E) * kT T u) volume := by
        have : (fun u => (radialDensity d a bsq (E - h * u) - radialDensity d a bsq E) * kT T u) =
            fun u => radialDensity d a bsq (E - h * u) * kT T u - radialDensity d a bsq E * kT T u := by funext u; ring
        rw [this]; exact hD_int.sub hconst_int
      calc |∫ u : ℝ, (radialDensity d a bsq (E - h * u) - radialDensity d a bsq E) * kT T u|
          ≤ ∫ u : ℝ, |(radialDensity d a bsq (E - h * u) - radialDensity d a bsq E) * kT T u| := abs_integral_le_integral_abs
        _ ≤ ∫ u : ℝ, C₁ * h * (|u| * kT T u) := by
            refine integral_mono hsub_int.abs ((hMk T hT).1.const_mul (C₁ * h)) fun u => ?_
            rw [abs_mul, abs_of_nonneg (kT_nonneg hT.le u)]
            have hl := hD_lip (E - h * u) E
            rw [show (E - h * u) - E = -(h * u) by ring, abs_neg, abs_mul, abs_of_pos hh] at hl
            calc _ ≤ (C₁ * (h * |u|)) * kT T u := mul_le_mul_of_nonneg_right hl (kT_nonneg hT.le u)
              _ = _ := by ring
        _ = C₁ * h * ∫ u : ℝ, |u| * kT T u := integral_const_mul _ _
        _ ≤ C₁ * h * (Mk / T) := mul_le_mul_of_nonneg_left (hMk T hT).2 (by positivity)
    have hnear := hD_near E hE
    have hab_le : |a| + bsq ≤ Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2 := by
      have ha1 : |a| ≤ Real.sqrt h * ‖ζ‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [hv1, one_mul, norm_smul, Real.norm_of_nonneg hδ.le])
      have hb2 : bsq ≤ h * ‖ζ‖ ^ 2 := by
        have hsq : ‖Real.sqrt h • ζ‖ ^ 2 = h * ‖ζ‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow, Real.sq_sqrt hh.le]
        dsimp only [bsq]; nlinarith [sq_nonneg a]
      linarith
    have hsp : h * (∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u) - (h / 2) * E ^ ((d : ℝ) / 2 - 1) =
        h * ((∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u) - radialDensity d a bsq E) +
        h * (radialDensity d a bsq E - (1 / 2) * E ^ ((d : ℝ) / 2 - 1)) := by ring
    rw [hsp]
    have htri : |h * ((∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u) - radialDensity d a bsq E) +
          h * (radialDensity d a bsq E - (1 / 2) * E ^ ((d : ℝ) / 2 - 1))| ≤
        h * |(∫ u : ℝ, radialDensity d a bsq (E - h * u) * kT T u) - radialDensity d a bsq E| +
        h * |radialDensity d a bsq E - (1 / 2) * E ^ ((d : ℝ) / 2 - 1)| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hh])
    have h1 := mul_le_mul_of_nonneg_left hdiff_conv hh.le
    have h2 := mul_le_mul_of_nonneg_left (hnear.trans (mul_le_mul_of_nonneg_left hab_le hC₂)) hh.le
    have h1' : h * (C₁ * h * (Mk / T)) = C₁ * Mk * (h ^ 2 / T) := by ring
    have h2' : h * (C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2)) = h * C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2) := by ring
    linarith [htri, h1, h2, h1', h2']
  have hcont_in : Continuous innerFn := by
    refine continuous_of_dominated (bound := (Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => 2 ^ (d - 1) * (T * Cker)) ?_ ?_ ?_ ?_
    · intro ζ
      exact ((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
        ((continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop))).aestronglyMeasurable
    · intro ζ; refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (kT_nonneg hT.le _))]
      by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
          linarith
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (hker_sup _) hT.le) (kT_nonneg hT.le _) (by positivity)
      · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    · exact ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
    · exact Eventually.of_forall fun ρ =>
        continuous_const.mul ((continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))).comp (by fun_prop))
  have hL_int : Integrable (fun ζ : V d => w ζ * innerFn ζ) volume :=
    (hwi.const_mul (2 ^ d * (T * Cker))).mono' (hw_cont.mul hcont_in).aestronglyMeasurable
      (Eventually.of_forall fun ζ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 ζ), mul_comm (2 ^ d * (T * Cker))]
        exact mul_le_mul_of_nonneg_left (hinner_bdd ζ) (hw0 ζ))
  have hconst_int : Integrable (fun ζ : V d => w ζ * ((h / 2) * E ^ ((d : ℝ) / 2 - 1))) volume := hwi.mul_const _
  have hrewrite : freeDensityConvK d w h T v (E / h) - (h / 2) * (∫ ζ : V d, w ζ) * E ^ ((d : ℝ) / 2 - 1) =
      ∫ ζ : V d, w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)) := by
    unfold freeDensityConvK
    have h1 : (h / 2) * (∫ ζ : V d, w ζ) * E ^ ((d : ℝ) / 2 - 1) =
        ∫ ζ : V d, w ζ * ((h / 2) * E ^ ((d : ℝ) / 2 - 1)) := by rw [integral_mul_const]; ring
    conv_lhs => rw [h1]
    rw [← integral_sub hL_int hconst_int]
    exact integral_congr_ae (Eventually.of_forall fun ζ => by ring)
  rw [hrewrite]
  have hdiff_int : Integrable (fun ζ : V d => w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))) volume := by
    have : (fun ζ : V d => w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))) =
        fun ζ => w ζ * innerFn ζ - w ζ * ((h / 2) * E ^ ((d : ℝ) / 2 - 1)) := by funext ζ; ring
    rw [this]; exact hL_int.sub hconst_int
  have hdiff_abs_int : Integrable (fun ζ : V d => w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) volume :=
    hdiff_int.abs.congr (Eventually.of_forall fun ζ => by dsimp only; rw [abs_mul, abs_of_nonneg (hw0 ζ)])
  have hsplit_int : (∫ ζ : V d, |w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))|) =
      (∫ ζ in S_good, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) +
      (∫ ζ in S_bad, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) := by
    have habs_eq : ∀ ζ : V d, |w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))| =
        w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)| := fun ζ => by rw [abs_mul, abs_of_nonneg (hw0 ζ)]
    simp_rw [habs_eq]; rw [hSbad_eq, ← integral_add_compl hSgood_meas hdiff_abs_int]
  have h32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh.le (by norm_num)]; norm_num
  have hh_le_sqrt : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← h32]; have : h ≤ Real.sqrt h := by rw [Real.le_sqrt hh.le hh.le]; nlinarith
    nlinarith
  have hgood_bound : (∫ ζ in S_good, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
      2 * C₂ * M₈ * h ^ (3 / 2 : ℝ) + C₁ * Mk * M₈ * (h ^ 2 / s₀) := by
    let g_dom : V d → ℝ := fun ζ =>
      w ζ * (h * C₂ * (Real.sqrt h * ‖ζ‖ + h * ‖ζ‖ ^ 2) + C₁ * Mk * (h ^ 2 / T))
    have h1i := hM1_int.const_mul (h * C₂ * Real.sqrt h)
    have h2i := hM2_int.const_mul (h * C₂ * h)
    have h3i := hwi.const_mul (C₁ * Mk * (h ^ 2 / T))
    have hgeq : g_dom = fun ζ =>
        ((h * C₂ * Real.sqrt h) * (‖ζ‖ * w ζ) + (h * C₂ * h) * (‖ζ‖ ^ 2 * w ζ)) +
        (C₁ * Mk * (h ^ 2 / T)) * w ζ := by funext ζ; dsimp only [g_dom]; ring
    have hg_int : Integrable g_dom volume := by rw [hgeq]; exact (h1i.add h2i).add h3i
    have hle1 : (∫ ζ in S_good, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤ ∫ ζ : V d, g_dom ζ :=
      (setIntegral_mono_on hdiff_abs_int.integrableOn hg_int.integrableOn hSgood_meas fun ζ hζ =>
        mul_le_mul_of_nonneg_left (hgood_pt ζ hζ) (hw0 ζ)).trans
        (setIntegral_le_integral hg_int (Eventually.of_forall fun ζ => by
          dsimp only [g_dom]; exact mul_nonneg (hw0 ζ) (by positivity)))
    have h12 : Integrable (fun ζ : V d =>
        (h * C₂ * Real.sqrt h) * (‖ζ‖ * w ζ) + (h * C₂ * h) * (‖ζ‖ ^ 2 * w ζ)) volume := h1i.add h2i
    have hval : (∫ ζ : V d, g_dom ζ) =
        h * C₂ * Real.sqrt h * (∫ ζ, ‖ζ‖ * w ζ) + h * C₂ * h * (∫ ζ, ‖ζ‖ ^ 2 * w ζ) +
        C₁ * Mk * (h ^ 2 / T) * (∫ ζ, w ζ) := by
      rw [hgeq]
      change (∫ ζ : V d, ((h * C₂ * Real.sqrt h) * (‖ζ‖ * w ζ) + (h * C₂ * h) * (‖ζ‖ ^ 2 * w ζ)) +
        (C₁ * Mk * (h ^ 2 / T)) * w ζ) = _
      rw [integral_add h12 h3i, integral_add h1i h2i,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hT_ge : h ^ 2 / T ≤ h ^ 2 / s₀ := div_le_div_of_nonneg_left (sq_nonneg h) hs hle
    calc (∫ ζ in S_good, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|)
        ≤ C₂ * (∫ ζ, ‖ζ‖ * w ζ) * (h * Real.sqrt h) + C₂ * (∫ ζ, ‖ζ‖ ^ 2 * w ζ) * h ^ 2 +
            C₁ * Mk * (∫ ζ, w ζ) * (h ^ 2 / T) := by linarith [hle1, hval]
      _ ≤ C₂ * M₈ * h ^ (3 / 2 : ℝ) + C₂ * M₈ * h ^ (3 / 2 : ℝ) + C₁ * Mk * M₈ * (h ^ 2 / s₀) := by
          rw [h32]
          have ha : C₂ * (∫ ζ, ‖ζ‖ * w ζ) * h ^ (3 / 2 : ℝ) ≤ C₂ * M₈ * h ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI1_le hC₂) (by positivity)
          have hb : C₂ * (∫ ζ, ‖ζ‖ ^ 2 * w ζ) * h ^ 2 ≤ C₂ * M₈ * h ^ (3 / 2 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hI2_le hC₂) hh_le_sqrt (sq_nonneg h) (by positivity)
          have hc : C₁ * Mk * (∫ ζ, w ζ) * (h ^ 2 / T) ≤ C₁ * Mk * M₈ * (h ^ 2 / s₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hI0_le (by positivity)) hT_ge (by positivity) (by positivity)
          linarith
      _ = 2 * C₂ * M₈ * h ^ (3 / 2 : ℝ) + C₁ * Mk * M₈ * (h ^ 2 / s₀) := by ring
  have htail_bad : (∫ ζ in S_bad, w ζ) ≤ 16 ^ 8 * M₈ * h ^ 4 := by
    have hpt_bad : ∀ ζ ∈ S_bad, w ζ ≤ 8 ^ 8 * h ^ 4 * ((1 + ‖ζ‖) ^ 8 * w ζ) := fun ζ hζ => by
      have hgt : (8 * Real.sqrt h)⁻¹ < ‖ζ‖ := by
        have h1 : 1 / 8 < Real.sqrt h * ‖ζ‖ := by
          simpa [S_bad, norm_smul, Real.norm_of_nonneg hδ.le] using hζ
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
      have h1 : (1 : ℝ) ≤ 8 * Real.sqrt h * (1 + ‖ζ‖) := by
        have := (inv_lt_iff_one_lt_mul₀ (by positivity)).mp hgt; nlinarith [hδ]
      have h8 := pow_le_pow_left₀ zero_le_one h1 8
      rw [one_pow, mul_pow, mul_pow, show (Real.sqrt h) ^ 8 = ((Real.sqrt h) ^ 2) ^ 4 by ring, Real.sq_sqrt hh.le] at h8
      calc w ζ = 1 * w ζ := (one_mul _).symm
        _ ≤ (8 ^ 8 * h ^ 4 * (1 + ‖ζ‖) ^ 8) * w ζ := mul_le_mul_of_nonneg_right h8 (hw0 ζ)
        _ = _ := by ring
    have hle1 : (∫ ζ in S_bad, w ζ) ≤ 8 ^ 8 * h ^ 4 * ∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * w ζ := by
      rw [← integral_const_mul]
      exact (setIntegral_mono_on hwi.integrableOn (hmom8.const_mul _).integrableOn
        (hSbad_eq ▸ hSgood_meas.compl) hpt_bad).trans
        (setIntegral_le_integral (hmom8.const_mul _) (Eventually.of_forall fun ζ =>
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (hw0 ζ))))
    refine hle1.trans ?_
    have h816 : (8 : ℝ) ^ 8 ≤ 16 ^ 8 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hM₈_le (show 0 ≤ 8 ^ 8 * h ^ 4 by positivity),
      mul_nonneg hM₈ (pow_nonneg hh.le 4)]
  have hbad_bound : (∫ ζ in S_bad, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
      16 ^ 8 * M₈ * (2 ^ d * Cker + 2 ^ d) * (T * h ^ 4 + h ^ (3 / 2 : ℝ)) := by
    have hE_bound : |(h / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤ 2 ^ d * h := by
      have hEpos : 0 < E := by linarith [hE.1]
      rw [abs_of_nonneg (by positivity)]
      have hpow : E ^ ((d : ℝ) / 2 - 1) ≤ 2 ^ d := by
        have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h1 := Real.rpow_le_rpow hEpos.le (by linarith [hE.2] : E ≤ 2) (by linarith : (0 : ℝ) ≤ (d : ℝ) / 2 - 1)
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (d : ℝ) / 2 - 1 ≤ (d : ℝ))
        rw [Real.rpow_natCast] at h2; exact h1.trans h2
      nlinarith [Real.rpow_nonneg hEpos.le ((d : ℝ) / 2 - 1)]
    have hmono : (∫ ζ in S_bad, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|) ≤
        (2 ^ d * (T * Cker) + 2 ^ d * h) * ∫ ζ in S_bad, w ζ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hdiff_abs_int.integrableOn (hwi.const_mul _).integrableOn
        (hSbad_eq ▸ hSgood_meas.compl) fun ζ _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hinner_bdd ζ) hE_bound)) (hw0 ζ)
    have hh5 : h * h ^ 4 ≤ h ^ (3 / 2 : ℝ) := by
      rw [← h32]
      have hle1' : h ^ 4 ≤ Real.sqrt h := by
        have h1 : h ^ 4 ≤ h := by
          calc h ^ 4 = h * h ^ 3 := by ring
            _ ≤ h * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh.le (by linarith)) hh.le
            _ = h := mul_one h
        have h2 : h ≤ Real.sqrt h := by rw [Real.le_sqrt hh.le hh.le]; nlinarith
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hle1' hh.le
    calc (∫ ζ in S_bad, w ζ * |innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1)|)
        ≤ (2 ^ d * (T * Cker) + 2 ^ d * h) * (16 ^ 8 * M₈ * h ^ 4) :=
          hmono.trans (mul_le_mul_of_nonneg_left htail_bad (by positivity))
      _ = 16 ^ 8 * M₈ * (2 ^ d * Cker * (T * h ^ 4) + 2 ^ d * (h * h ^ 4)) := by ring
      _ ≤ 16 ^ 8 * M₈ * (2 ^ d * Cker * (T * h ^ 4) + 2 ^ d * h ^ (3 / 2 : ℝ)) := by gcongr
      _ ≤ 16 ^ 8 * M₈ * (2 ^ d * Cker + 2 ^ d) * (T * h ^ 4 + h ^ (3 / 2 : ℝ)) := by
          rw [mul_assoc (16 ^ 8 * M₈)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [show 0 ≤ T * h ^ 4 by positivity, show 0 ≤ h ^ (3 / 2 : ℝ) by positivity,
            show 0 ≤ (2 : ℝ) ^ d * Cker by positivity, show (0 : ℝ) ≤ 2 ^ d by positivity]
  calc |∫ ζ : V d, w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))|
      ≤ ∫ ζ : V d, |w ζ * (innerFn ζ - (h / 2) * E ^ ((d : ℝ) / 2 - 1))| := abs_integral_le_integral_abs
    _ = _ := hsplit_int
    _ ≤ (2 * C₂ * M₈ * h ^ (3 / 2 : ℝ) + C₁ * Mk * M₈ * (h ^ 2 / s₀)) +
        16 ^ 8 * M₈ * (2 ^ d * Cker + 2 ^ d) * (T * h ^ 4 + h ^ (3 / 2 : ℝ)) := add_le_add hgood_bound hbad_bound
    _ ≤ C * M₈ * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4) := by
        dsimp only [C]
        nlinarith [show 0 ≤ M₈ * h ^ (3 / 2 : ℝ) by positivity, show 0 ≤ M₈ * (h ^ 2 / s₀) by positivity,
          show 0 ≤ M₈ * (T * h ^ 4) by positivity, show 0 ≤ 2 * C₂ by positivity,
          show 0 ≤ C₁ * Mk by positivity, show 0 ≤ 16 ^ 8 * (2 ^ d * Cker + 2 ^ d) by positivity]

/-- Uniform `eq:freeconv` line 2 for ANY nonnegative continuous density `w` with 8th moment `≤ M₈`:
`|((F_T - F_{s₀}) * dγ_w)(1/h)| ≤ C * M₈ * (h^2 / s₀^2 + h^4)`. -/
theorem freeDensityConvDiff_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {w : V d → ℝ} {M₈ : ℝ}, Continuous w → (∀ ζ, 0 ≤ w ζ) → 0 ≤ M₈ →
        Integrable (fun ζ : V d => (1 + ‖ζ‖) ^ 8 * w ζ) volume →
        (∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * w ζ) ≤ M₈ →
        ∀ s₀ h T : ℝ, 0 < s₀ → 0 < h → h < 1 / 16 → s₀ ≤ T →
          ∀ v : Dir d, |freeDensityConvDiff d w h T s₀ v (1 / h)| ≤ C * M₈ * (h ^ 2 / s₀ ^ 2 + h ^ 4) := by
  obtain ⟨C₀, C₁, _, hC₀, hC₁, _, hD⟩ := radialDensity_bounds d hd
  obtain ⟨Md, hMd0, hMd⟩ := FT_sub_FT_moments
  let C : ℝ := C₁ * Md + 16 ^ 8 * (2 * 2 ^ d) + 1
  refine ⟨C, by positivity, fun {w M₈} hw_cont hw0 hM₈ hmom8 hM₈_le s₀ h T hs hh hh1 hle v => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hwi : Integrable w volume :=
    hmom8.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (hw0 ζ)]
      exact le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ])))
  have hI0_le : (∫ ζ : V d, w ζ) ≤ M₈ :=
    (integral_mono hwi hmom8 fun ζ => le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ]))).trans hM₈_le
  let S_good : Set (V d) := {ζ : V d | ‖Real.sqrt h • ζ‖ ≤ 1 / 8}
  let S_bad : Set (V d) := {ζ : V d | 1 / 8 < ‖Real.sqrt h • ζ‖}
  have hSgood_meas : MeasurableSet S_good := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hSbad_eq : S_bad = S_goodᶜ := by ext ζ; simp [S_good, S_bad]
  let innerFn : V d → ℝ := fun ζ =>
    ∫ ρ in Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) *
      (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
       FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))
  have hinner_bdd : ∀ ζ : V d, |innerFn ζ| ≤ 2 * 2 ^ d := fun ζ => by
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
        |thetaCut ρ * ρ ^ (d - 1) *
          (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
           FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))| ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => 2 * 2 ^ (d - 1)) ρ := fun ρ hρ => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
      by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
          linarith
        have h2 : |FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
            FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [FT_nonneg hT.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
            FT_le_one hT (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
            FT_nonneg hs.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
            FT_le_one hs (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)]
        linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
      · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    have hintL : IntegrableOn (fun ρ : ℝ => |thetaCut ρ * ρ ^ (d - 1) *
        (FT T (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h) -
         FT s₀ (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h))|) (Ioi 0) volume :=
      ((((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
        (((FT_continuous' hT).sub (FT_continuous' hs)).comp (by fun_prop))).abs).integrable_of_hasCompactSupport
        (((thetaCut_hasCompactSupport.mul_right).mul_right).comp_left abs_zero)).integrableOn
    have hintR : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => (2 * 2 ^ (d - 1) : ℝ)) (Ioi 0) volume :=
      ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
    calc |innerFn ζ| ≤ ∫ ρ in Ioi (0 : ℝ), _ := abs_integral_le_integral_abs
      _ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 * 2 ^ (d - 1) : ℝ)) ρ :=
          setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
      _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 * 2 ^ (d - 1) : ℝ)) ρ :=
          setIntegral_le_integral
            ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
            (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 * 2 ^ (d - 1) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
      _ ≤ 2 * 2 ^ d := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : d - 1 ≤ d)]
  obtain ⟨hFT_int, hFT_zero, hFT1_int, hFT1_bound⟩ := hMd T s₀ hs hle
  have hgood_pt : ∀ ζ ∈ S_good, |innerFn ζ| ≤ C₁ * Md * (h ^ 2 / s₀ ^ 2) := fun ζ hζ => by
    have hcontΦ : Continuous (fun E' : ℝ => FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h)) :=
      ((FT_continuous' hT).sub (FT_continuous' hs)).comp (by fun_prop)
    have hpush := radial_pushforward hh v ζ hζ (fun E' => FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h)) hcontΦ
    rw [show innerFn ζ = _ from hpush]
    set a := inner ℝ v.val (Real.sqrt h • ζ)
    set bsq := ‖Real.sqrt h • ζ‖ ^ 2 - a ^ 2
    have hv1 : ‖v.val‖ = 1 := by simp
    have ha : |a| ≤ 1 / 8 := (abs_real_inner_le_norm _ _).trans (by rw [hv1, one_mul]; exact hζ)
    have hb0 : 0 ≤ bsq := by
      have hcs := abs_real_inner_le_norm v.val (Real.sqrt h • ζ); rw [hv1, one_mul] at hcs
      have : a ^ 2 ≤ ‖Real.sqrt h • ζ‖ ^ 2 := by
        rw [← sq_abs a, ← sq_abs ‖Real.sqrt h • ζ‖]; exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_nonneg (norm_nonneg _)]) 2
      linarith
    have hb1 : bsq ≤ 1 / 64 := by
      have hζ' : ‖Real.sqrt h • ζ‖ ≤ 1 / 8 := hζ
      nlinarith [sq_nonneg a, norm_nonneg (Real.sqrt h • ζ), hζ']
    obtain ⟨hD_cont, hD_bdd, hD_lip, _⟩ := hD a bsq ha hb0 hb1
    have hchg : (∫ E' : ℝ, radialDensity d a bsq E' * (FT T (1 / h - E' / h) - FT s₀ (1 / h - E' / h))) =
        h * ∫ u : ℝ, radialDensity d a bsq (1 - h * u) * (FT T u - FT s₀ u) := by
      have hsub1 := MeasureTheory.integral_sub_left_eq_self
        (fun x => radialDensity d a bsq x * (FT T (1 / h - x / h) - FT s₀ (1 / h - x / h))) volume 1
      have hsub2 := Measure.integral_comp_mul_left
        (fun x => radialDensity d a bsq (1 - x) * (FT T (1 / h - (1 - x) / h) - FT s₀ (1 / h - (1 - x) / h))) h
      rw [abs_inv, abs_of_pos hh, smul_eq_mul] at hsub2
      have harg : ∀ u : ℝ, 1 / h - (1 - h * u) / h = u := fun u => by field_simp [hh.ne']; ring
      simp_rw [harg] at hsub2
      have hmul := congrArg (fun r => h * r) hsub2
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul
      rw [← hsub1, hmul]
    rw [hchg, abs_mul, abs_of_pos hh]
    have hD_int : Integrable (fun u : ℝ => radialDensity d a bsq (1 - h * u) * (FT T u - FT s₀ u)) volume :=
      (hFT_int.norm.const_mul C₀).mono'
        ((hD_cont.comp (by fun_prop)).mul ((FT_continuous' hT).sub (FT_continuous' hs))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hD_bdd _) (abs_nonneg _))
    have hconst_int : Integrable (fun u : ℝ => radialDensity d a bsq 1 * (FT T u - FT s₀ u)) volume := hFT_int.const_mul _
    have hsub_eq : (∫ u : ℝ, radialDensity d a bsq (1 - h * u) * (FT T u - FT s₀ u)) =
        ∫ u : ℝ, (radialDensity d a bsq (1 - h * u) - radialDensity d a bsq 1) * (FT T u - FT s₀ u) := by
      rw [← sub_zero (∫ u, _), ← show (∫ u, radialDensity d a bsq 1 * (FT T u - FT s₀ u)) = 0 by rw [integral_const_mul, hFT_zero, mul_zero],
        ← integral_sub hD_int hconst_int]
      exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [hsub_eq]
    have hsub_int : Integrable (fun u : ℝ => (radialDensity d a bsq (1 - h * u) - radialDensity d a bsq 1) * (FT T u - FT s₀ u)) volume := by
      have : (fun u => (radialDensity d a bsq (1 - h * u) - radialDensity d a bsq 1) * (FT T u - FT s₀ u)) =
          fun u => radialDensity d a bsq (1 - h * u) * (FT T u - FT s₀ u) - radialDensity d a bsq 1 * (FT T u - FT s₀ u) := by funext u; ring
      rw [this]; exact hD_int.sub hconst_int
    have hinner_le : |∫ u : ℝ, (radialDensity d a bsq (1 - h * u) - radialDensity d a bsq 1) * (FT T u - FT s₀ u)| ≤
        C₁ * h * (Md / s₀ ^ 2) := by
      calc _ ≤ ∫ u : ℝ, |(radialDensity d a bsq (1 - h * u) - radialDensity d a bsq 1) * (FT T u - FT s₀ u)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : ℝ, C₁ * h * (|u| * |FT T u - FT s₀ u|) := by
            refine integral_mono hsub_int.abs (hFT1_int.const_mul (C₁ * h)) fun u => ?_
            rw [abs_mul]
            have hl := hD_lip (1 - h * u) 1
            rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh] at hl
            calc _ ≤ (C₁ * (h * |u|)) * |FT T u - FT s₀ u| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
              _ = _ := by ring
        _ = C₁ * h * ∫ u : ℝ, |u| * |FT T u - FT s₀ u| := integral_const_mul _ _
        _ ≤ C₁ * h * (Md / s₀ ^ 2) := mul_le_mul_of_nonneg_left hFT1_bound (by positivity)
    calc h * _ ≤ h * (C₁ * h * (Md / s₀ ^ 2)) := mul_le_mul_of_nonneg_left hinner_le hh.le
      _ = C₁ * Md * (h ^ 2 / s₀ ^ 2) := by ring
  have hcont_in : Continuous innerFn := by
    refine continuous_of_dominated (bound := (Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => 2 * 2 ^ (d - 1)) ?_ ?_ ?_ ?_
    · intro ζ
      exact ((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
        (((FT_continuous' hT).sub (FT_continuous' hs)).comp (by fun_prop))).aestronglyMeasurable
    · intro ζ; refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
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
          rw [abs_le]; constructor <;> linarith [FT_nonneg hT.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
            FT_le_one hT (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
            FT_nonneg hs.le (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h),
            FT_le_one hs (1 / h - ‖ρ • v.val + Real.sqrt h • ζ‖ ^ 2 / h)]
        linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
      · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    · exact ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
    · exact Eventually.of_forall fun ρ =>
        continuous_const.mul (((FT_continuous' hT).sub (FT_continuous' hs)).comp (by fun_prop))
  have hprod_int : Integrable (fun ζ : V d => w ζ * |innerFn ζ|) volume :=
    (hwi.const_mul (2 * 2 ^ d)).mono' (hw_cont.mul hcont_in.abs).aestronglyMeasurable
      (Eventually.of_forall fun ζ => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw0 ζ) (abs_nonneg _)), mul_comm (2 * 2 ^ d)]
        exact mul_le_mul_of_nonneg_left (hinner_bdd ζ) (hw0 ζ))
  have htail_bad : (∫ ζ in S_bad, w ζ) ≤ 16 ^ 8 * M₈ * h ^ 4 := by
    have hpt_bad : ∀ ζ ∈ S_bad, w ζ ≤ 8 ^ 8 * h ^ 4 * ((1 + ‖ζ‖) ^ 8 * w ζ) := fun ζ hζ => by
      have hgt : (8 * Real.sqrt h)⁻¹ < ‖ζ‖ := by
        have h1 : 1 / 8 < Real.sqrt h * ‖ζ‖ := by simpa [S_bad, norm_smul, Real.norm_of_nonneg hδ.le] using hζ
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
      have h1 : (1 : ℝ) ≤ 8 * Real.sqrt h * (1 + ‖ζ‖) := by
        have := (inv_lt_iff_one_lt_mul₀ (by positivity)).mp hgt; nlinarith [hδ]
      have h8 := pow_le_pow_left₀ zero_le_one h1 8
      rw [one_pow, mul_pow, mul_pow, show (Real.sqrt h) ^ 8 = ((Real.sqrt h) ^ 2) ^ 4 by ring, Real.sq_sqrt hh.le] at h8
      calc w ζ = 1 * w ζ := (one_mul _).symm
        _ ≤ (8 ^ 8 * h ^ 4 * (1 + ‖ζ‖) ^ 8) * w ζ := mul_le_mul_of_nonneg_right h8 (hw0 ζ)
        _ = _ := by ring
    have hle1 : (∫ ζ in S_bad, w ζ) ≤ 8 ^ 8 * h ^ 4 * ∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * w ζ := by
      rw [← integral_const_mul]
      exact (setIntegral_mono_on hwi.integrableOn (hmom8.const_mul _).integrableOn
        (hSbad_eq ▸ hSgood_meas.compl) hpt_bad).trans
        (setIntegral_le_integral (hmom8.const_mul _) (Eventually.of_forall fun ζ =>
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (hw0 ζ))))
    refine hle1.trans ?_
    have h816 : (8 : ℝ) ^ 8 ≤ 16 ^ 8 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hM₈_le (show 0 ≤ 8 ^ 8 * h ^ 4 by positivity),
      mul_nonneg hM₈ (pow_nonneg hh.le 4)]
  have hgood_b : (∫ ζ in S_good, w ζ * |innerFn ζ|) ≤ C₁ * Md * M₈ * (h ^ 2 / s₀ ^ 2) := by
    have hle1 : (∫ ζ in S_good, w ζ * |innerFn ζ|) ≤ (C₁ * Md * (h ^ 2 / s₀ ^ 2)) * ∫ ζ : V d, w ζ := by
      rw [← integral_const_mul]
      exact (setIntegral_mono_on hprod_int.integrableOn (hwi.const_mul _).integrableOn hSgood_meas fun ζ hζ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hgood_pt ζ hζ) (hw0 ζ)).trans
        (setIntegral_le_integral (hwi.const_mul _) (Eventually.of_forall fun ζ => mul_nonneg (by positivity) (hw0 ζ)))
    calc (∫ ζ in S_good, w ζ * |innerFn ζ|)
        ≤ (C₁ * Md * (h ^ 2 / s₀ ^ 2)) * ∫ ζ : V d, w ζ := hle1
      _ ≤ (C₁ * Md * (h ^ 2 / s₀ ^ 2)) * M₈ := mul_le_mul_of_nonneg_left hI0_le (by positivity)
      _ = C₁ * Md * M₈ * (h ^ 2 / s₀ ^ 2) := by ring
  have hbad_b : (∫ ζ in S_bad, w ζ * |innerFn ζ|) ≤ 16 ^ 8 * (2 * 2 ^ d) * M₈ * h ^ 4 := by
    have hle1 : (∫ ζ in S_bad, w ζ * |innerFn ζ|) ≤ (2 * 2 ^ d) * ∫ ζ in S_bad, w ζ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hprod_int.integrableOn (hwi.const_mul _).integrableOn
        (hSbad_eq ▸ hSgood_meas.compl) fun ζ _ => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hinner_bdd ζ) (hw0 ζ)
    calc _ ≤ (2 * 2 ^ d) * (16 ^ 8 * M₈ * h ^ 4) := hle1.trans (mul_le_mul_of_nonneg_left htail_bad (by positivity))
      _ = _ := by ring
  unfold freeDensityConvDiff
  calc |∫ ζ : V d, w ζ * innerFn ζ| ≤ ∫ ζ : V d, |w ζ * innerFn ζ| := abs_integral_le_integral_abs
    _ = ∫ ζ : V d, w ζ * |innerFn ζ| := integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only; rw [abs_mul, abs_of_nonneg (hw0 ζ)])
    _ = (∫ ζ in S_good, w ζ * |innerFn ζ|) + ∫ ζ in S_bad, w ζ * |innerFn ζ| := by
        rw [hSbad_eq, ← integral_add_compl hSgood_meas hprod_int]
    _ ≤ C₁ * Md * M₈ * (h ^ 2 / s₀ ^ 2) + 16 ^ 8 * (2 * 2 ^ d) * M₈ * h ^ 4 := add_le_add hgood_b hbad_b
    _ ≤ C * M₈ * (h ^ 2 / s₀ ^ 2 + h ^ 4) := by
        dsimp only [C]
        nlinarith [show 0 ≤ M₈ * (h ^ 2 / s₀ ^ 2) by positivity, show 0 ≤ M₈ * h ^ 4 by positivity,
          show 0 ≤ C₁ * Md by positivity, show (0 : ℝ) ≤ 16 ^ 8 * (2 * 2 ^ d) by positivity]

/-! ## Section 3: Smooth Amplitude Localization `weightedProfile` & Uniform Moments -/

/-- Radius `R_Ω > 0` enclosing `closure Ω` inside `ball 0 R_Ω`. -/
def domainRadius (hΩ : Domain Ω) : ℝ :=
  ((isBounded_iff_subset_ball (0 : V d)).mp hΩ.2.2.2.1.closure).choose + 1

theorem domainRadius_pos (hΩ : Domain Ω) : 0 < domainRadius hΩ := by
  unfold domainRadius
  have hspec := ((isBounded_iff_subset_ball (0 : V d)).mp hΩ.2.2.2.1.closure).choose_spec
  obtain ⟨x, hx⟩ := hΩ.2.1
  have h1 : dist x 0 < _ := hspec (subset_closure hx)
  linarith [dist_nonneg (x := x) (y := (0 : V d))]

theorem closure_subset_ball_domainRadius (hΩ : Domain Ω) :
    closure Ω ⊆ ball (0 : V d) (domainRadius hΩ) := fun x hx => by
  unfold domainRadius
  have hspec := ((isBounded_iff_subset_ball (0 : V d)).mp hΩ.2.2.2.1.closure).choose_spec
  have h1 : dist x 0 < _ := hspec hx
  rw [Metric.mem_ball]; linarith

/-- Smooth compactly supported cutoff `domainBump hΩ` equal to `1` on `ball 0 (domainRadius hΩ + 1)`,
hence `= 1` on `ball x 1` for EVERY `x ∈ closure Ω`! -/
def domainBump (hΩ : Domain Ω) : ContDiffBump (0 : V d) :=
  ⟨domainRadius hΩ + 1, domainRadius hΩ + 2, by linarith [domainRadius_pos hΩ], by linarith⟩

theorem domainBump_eq_one_of_dist_le_one (hΩ : Domain Ω) {x y : V d} (hx : x ∈ closure Ω)
    (hxy : ‖y - x‖ ≤ 1) : domainBump hΩ y = 1 := by
  apply (domainBump hΩ).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' : ‖x‖ < domainRadius hΩ := by
    simpa [Metric.mem_ball, dist_zero_right] using closure_subset_ball_domainRadius hΩ hx
  have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  change ‖y‖ ≤ domainRadius hΩ + 1; linarith

/-- Smooth compactly supported localization `cutAmp hΩ φ` agreeing with `φ` on `ball x 1` for all `x ∈ closure Ω`. -/
def cutAmp (hΩ : Domain Ω) (φ : Func d) : Func d :=
  fun y => ((domainBump hΩ y : ℝ) : ℂ) * φ y

theorem cutAmp_contDiff (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (cutAmp hΩ φ) :=
  (Complex.ofRealCLM.contDiff.comp (domainBump hΩ).contDiff).mul hφ

theorem cutAmp_hasCompactSupport (hΩ : Domain Ω) (φ : Func d) :
    HasCompactSupport (cutAmp hΩ φ) :=
  ((domainBump hΩ).hasCompactSupport.comp_left Complex.ofReal_zero).mul_right

theorem cutAmp_eq_of_mem (hΩ : Domain Ω) (φ : Func d) {x : V d} (hx : x ∈ closure Ω) :
    cutAmp hΩ φ x = φ x := by
  unfold cutAmp; rw [domainBump_eq_one_of_dist_le_one hΩ hx (by simp), Complex.ofReal_one, one_mul]

/-- Scaled amplitude `Z ↦ cutAmp hΩ φ (x + √h • Z)`. -/
def scaledCutAmp (hΩ : Domain Ω) (φ : Func d) (h : ℝ) (x : V d) : Func d :=
  fun Z => cutAmp hΩ φ (x + Real.sqrt h • Z)

/-- Every compactly supported smooth function has uniform bounded derivatives of every order,
hence `scaledCutAmp` has temperate growth with uniform derivative bounds for `0 ≤ h ≤ 1`. -/
theorem scaledCutAmp_uniform_deriv_bound (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 → ∀ (x Z : V d),
      ‖iteratedFDeriv ℝ k (scaledCutAmp hΩ φ h x) Z‖ ≤ M := by
  have hcd := cutAmp_contDiff hΩ hφ
  have hcs := cutAmp_hasCompactSupport hΩ φ
  have hcd_k : Continuous (iteratedFDeriv ℝ k (cutAmp hΩ φ)) := hcd.continuous_iteratedFDeriv (by simp)
  have hcs_k : HasCompactSupport (iteratedFDeriv ℝ k (cutAmp hΩ φ)) := hcs.iteratedFDeriv k
  obtain ⟨M, hM⟩ := hcd_k.bounded_above_of_compact_support hcs_k
  refine ⟨max M 0, le_max_right M 0, fun {h} hh0 hh1 x Z => ?_⟩
  let A : V d →L[ℝ] V d := (Real.sqrt h) • ContinuousLinearMap.id ℝ (V d)
  have hcomp_eq : scaledCutAmp hΩ φ h x = (fun y => cutAmp hΩ φ (x + y)) ∘ A := by
    ext Z; unfold scaledCutAmp; simp [A]
  rw [hcomp_eq]
  have hcd_add : ContDiff ℝ ∞ (fun y : V d => cutAmp hΩ φ (x + y)) :=
    hcd.comp (contDiff_const.add contDiff_id)
  have hiter : iteratedFDeriv ℝ k ((fun y => cutAmp hΩ φ (x + y)) ∘ A) Z =
      (iteratedFDeriv ℝ k (cutAmp hΩ φ) (x + A Z)).compContinuousLinearMap (fun _ => A) := by
    rw [A.iteratedFDeriv_comp_right hcd_add Z (by simp),
      iteratedFDeriv_comp_add_left k (f := cutAmp hΩ φ) x (A Z)]
  rw [hiter]
  have hAn : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound A zero_le_one fun v => ?_
    change ‖Real.sqrt h • v‖ ≤ 1 * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg v) (Real.sqrt_le_one.mpr hh1)
  have hnorm_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (cutAmp hΩ φ) (x + A Z)) (fun _ : Fin k => A)
  have hprod_le : (∏ _i : Fin k, ‖A‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg A) hAn
  calc ‖(iteratedFDeriv ℝ k (cutAmp hΩ φ) (x + A Z)).compContinuousLinearMap (fun _ => A)‖
      ≤ ‖iteratedFDeriv ℝ k (cutAmp hΩ φ) (x + A Z)‖ * ∏ _i : Fin k, ‖A‖ := hnorm_le
    _ ≤ max M 0 * 1 := mul_le_mul ((hM _).trans (le_max_left M 0)) hprod_le (by positivity) (le_max_right M 0)
    _ = max M 0 := mul_one _

theorem scaledCutAmp_hasTemperateGrowth (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (h : ℝ) (x : V d) : (scaledCutAmp hΩ φ h x).HasTemperateGrowth := by
  have hcd := cutAmp_contDiff hΩ hφ
  have hcs := cutAmp_hasCompactSupport hΩ φ
  refine ⟨hcd.comp ((contDiff_const (c := x)).add ((contDiff_const (c := Real.sqrt h)).smul contDiff_id)), fun n => ?_⟩
  have hcd_n : Continuous (iteratedFDeriv ℝ n (cutAmp hΩ φ)) := hcd.continuous_iteratedFDeriv (by simp)
  obtain ⟨M, hM⟩ := hcd_n.bounded_above_of_compact_support (hcs.iteratedFDeriv n)
  let A : V d →L[ℝ] V d := (Real.sqrt h) • ContinuousLinearMap.id ℝ (V d)
  refine ⟨0, max M 0 * ‖A‖ ^ n, fun Z => ?_⟩
  rw [pow_zero, mul_one]
  have hcomp_eq : scaledCutAmp hΩ φ h x = (fun y => cutAmp hΩ φ (x + y)) ∘ A := by
    ext Z; unfold scaledCutAmp; simp [A]
  rw [hcomp_eq]
  have hcd_add : ContDiff ℝ ∞ (fun y : V d => cutAmp hΩ φ (x + y)) :=
    hcd.comp (contDiff_const.add contDiff_id)
  have hiter : iteratedFDeriv ℝ n ((fun y => cutAmp hΩ φ (x + y)) ∘ A) Z =
      (iteratedFDeriv ℝ n (cutAmp hΩ φ) (x + A Z)).compContinuousLinearMap (fun _ => A) := by
    rw [A.iteratedFDeriv_comp_right hcd_add Z (by simp),
      iteratedFDeriv_comp_add_left n (f := cutAmp hΩ φ) x (A Z)]
  rw [hiter]
  have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n (cutAmp hΩ φ) (x + A Z)) (fun _ : Fin n => A)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (pow_nonneg (norm_nonneg A) n))

/-- Schwartz profile `g_{φ,x,h}(Z) = cutAmp hΩ φ (x + √h Z) * gauss Z`. -/
def weightedProfile (hΩ : Domain Ω) (φ : Func d) (h : ℝ) (x : V d) : 𝓢(V d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (scaledCutAmp hΩ φ h x) gaussSchwartz

theorem weightedProfile_apply (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (h : ℝ) (x Z : V d) :
    weightedProfile hΩ φ h x Z = cutAmp hΩ φ (x + Real.sqrt h • Z) * (gauss Z : ℂ) := by
  unfold weightedProfile
  rw [SchwartzMap.smulLeftCLM_apply_apply (scaledCutAmp_hasTemperateGrowth hΩ hφ h x),
    smul_eq_mul, gaussSchwartz_apply, scaledCutAmp]

/-- Fourier-space density `w_{φ,x,h}(ζ) = (2π)^{-d} |𝓕(weightedProfile)(ζ/(2π))|²`. -/
def profileDens (hΩ : Domain Ω) (φ : Func d) (h : ℝ) (x : V d) (ζ : V d) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * ‖𝓕 (weightedProfile hΩ φ h x) ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2

theorem profileDens_nonneg (hΩ : Domain Ω) (φ : Func d) (h : ℝ) (x ζ : V d) :
    0 ≤ profileDens hΩ φ h x ζ := by unfold profileDens; positivity

theorem profileDens_continuous (hΩ : Domain Ω) (φ : Func d) (h : ℝ) (x : V d) :
    Continuous (profileDens hΩ φ h x) :=
  continuous_const.mul ((((𝓕 (weightedProfile hΩ φ h x)).continuous.comp
    (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))).norm).pow 2)

set_option maxHeartbeats 800000 in
/-- Uniform `schwartzL2 k` bound for multiplying any Schwartz `F` by `g` with bounded derivatives through order `k`. -/
private theorem schwartzL2_smulLeftCLM_le : ∀ (k : ℕ) {g : V d → ℂ}, g.HasTemperateGrowth →
    ∀ {M : ℝ}, 0 ≤ M → (∀ m ≤ k, ∀ Z : V d, ‖iteratedFDeriv ℝ m g Z‖ ≤ M) → ∀ (F : 𝓢(V d, ℂ)),
    schwartzL2 k (SchwartzMap.smulLeftCLM ℂ g F) ≤ (1 + (d : ℝ)) ^ k * M * schwartzL2 k F := by
  intro k
  induction k with
  | zero =>
    intro g hg M hM hbd F
    simp only [schwartzL2, pow_zero, one_mul]
    unfold normL2S
    have h0 : ∀ Z : V d, ‖g Z‖ ≤ M := fun Z => by simpa [norm_iteratedFDeriv_zero] using hbd 0 le_rfl Z
    rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
    refine Real.sqrt_le_sqrt ?_
    rw [← integral_const_mul]
    refine integral_mono (((SchwartzMap.smulLeftCLM ℂ g F).memLp 2 (by norm_num)).norm.integrable_sq)
      (((F.memLp 2 (by norm_num)).norm.integrable_sq).const_mul (M ^ 2)) fun Z => ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h0 Z) 2) (sq_nonneg _)
  | succ k ih =>
    intro g hg M hM hbd F
    have hbd_k : ∀ m ≤ k, ∀ Z : V d, ‖iteratedFDeriv ℝ m g Z‖ ≤ M := fun m hm => hbd m (hm.trans (Nat.le_succ k))
    have hcm : ∀ i : Fin d, coordMul i (SchwartzMap.smulLeftCLM ℂ g F) =
        SchwartzMap.smulLeftCLM ℂ g (coordMul i F) := fun i => by
      ext Z
      have hin : (fun x : V d => ((inner ℝ x (axis i) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
      simp only [coordMul, SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hin,
        smul_eq_mul]; ring
    have hcd : ∀ i : Fin d, coordDeriv i (SchwartzMap.smulLeftCLM ℂ g F) =
        SchwartzMap.smulLeftCLM ℂ (fun Z => fderiv ℝ g Z (axis i)) F +
        SchwartzMap.smulLeftCLM ℂ g (coordDeriv i F) := fun i => lineDerivOp_smulLeftCLM hg (axis i) F
    have hdg_bd : ∀ (i : Fin d) (m : ℕ), m ≤ k → ∀ Z : V d,
        ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ g y (axis i)) Z‖ ≤ M := fun i m hm Z => by
      let ev : (V d →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (axis i)
      have hev_n : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound ev zero_le_one fun L => by
        calc ‖L (axis i)‖ ≤ ‖L‖ * ‖axis i‖ := L.le_opNorm _
          _ = ‖L‖ := by simp [axis]
          _ = 1 * ‖L‖ := (one_mul _).symm
      have h1 : iteratedFDeriv ℝ m (fun y => ev (fderiv ℝ g y)) Z =
          ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ g) Z) :=
        ev.iteratedFDeriv_comp_left ((hg.1.fderiv_right (m := (m : WithTop ℕ∞)) (by simp)).contDiffAt) (by simp)
      rw [show (fun y => fderiv ℝ g y (axis i)) = fun y => ev (fderiv ℝ g y) from rfl, h1]
      calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ g) Z)‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ g) Z‖ := ev.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) g Z‖ :=
            mul_le_mul hev_n (by rw [norm_iteratedFDeriv_fderiv]) (norm_nonneg _) zero_le_one
        _ = ‖iteratedFDeriv ℝ (m + 1) g Z‖ := one_mul _
        _ ≤ M := hbd (m + 1) (by omega) Z
    unfold schwartzL2
    have hA := ih hg hM hbd_k F
    have hB : (∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.smulLeftCLM ℂ g F))) ≤
        (1 + (d : ℝ)) ^ k * M * ∑ i : Fin d, schwartzL2 k (coordMul i F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hcm i]; exact ih hg hM hbd_k (coordMul i F)
    have hC : (∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ g F))) ≤
        (d : ℝ) * ((1 + (d : ℝ)) ^ k * M * schwartzL2 k F) +
        (1 + (d : ℝ)) ^ k * M * ∑ i : Fin d, schwartzL2 k (coordDeriv i F) := by
      have hle_i : ∀ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ g F)) ≤
          (1 + (d : ℝ)) ^ k * M * schwartzL2 k F + (1 + (d : ℝ)) ^ k * M * schwartzL2 k (coordDeriv i F) := fun i => by
        rw [hcd i]
        have hdg : (fun Z : V d => fderiv ℝ g Z (axis i)).HasTemperateGrowth := by
          let ev : (V d →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (axis i)
          have hev_n : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound ev zero_le_one fun L => by
            calc ‖L (axis i)‖ ≤ ‖L‖ * ‖axis i‖ := L.le_opNorm _
              _ = ‖L‖ := by simp [axis]
              _ = 1 * ‖L‖ := (one_mul _).symm
          refine ⟨ev.contDiff.comp (hg.1.fderiv_right (by simp)), fun n => ?_⟩
          obtain ⟨q, Cq, hCq⟩ := hg.2 (n + 1)
          refine ⟨q, Cq, fun Z => ?_⟩
          have h1 : iteratedFDeriv ℝ n (fun y => ev (fderiv ℝ g y)) Z =
              ev.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ g) Z) :=
            ev.iteratedFDeriv_comp_left ((hg.1.fderiv_right (m := (n : WithTop ℕ∞)) (by simp)).contDiffAt) (by simp)
          rw [show (fun y => fderiv ℝ g y (axis i)) = fun y => ev (fderiv ℝ g y) from rfl, h1]
          calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ g) Z)‖
              ≤ ‖ev‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) Z‖ := ev.norm_compContinuousMultilinearMap_le _
            _ ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) g Z‖ :=
                mul_le_mul hev_n (by rw [norm_iteratedFDeriv_fderiv]) (norm_nonneg _) zero_le_one
            _ = ‖iteratedFDeriv ℝ (n + 1) g Z‖ := one_mul _
            _ ≤ Cq * (1 + ‖Z‖) ^ q := hCq Z
        exact (schwartzL2_add k _ _).trans (add_le_add (ih hdg hM (hdg_bd i) F) (ih hg hM hbd_k (coordDeriv i F)))
      refine (Finset.sum_le_sum fun i _ => hle_i i).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have h1d : (1 : ℝ) ≤ 1 + (d : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg d)
    have h1d_mul : ∀ a : ℝ, 0 ≤ a → (1 + (d : ℝ)) ^ k * M * a ≤ (1 + (d : ℝ)) ^ (k + 1) * M * a := fun a ha => by
      have hpow : (1 + (d : ℝ)) ^ k ≤ (1 + (d : ℝ)) ^ (k + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) h1d
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hM) ha
    have hS1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => schwartzL2_nonneg k (coordMul i F)
    have hS2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => schwartzL2_nonneg k (coordDeriv i F)
    calc schwartzL2 k (SchwartzMap.smulLeftCLM ℂ g F) +
            (∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.smulLeftCLM ℂ g F))) +
            (∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ g F)))
        ≤ (1 + (d : ℝ)) ^ k * M * schwartzL2 k F +
            (1 + (d : ℝ)) ^ k * M * (∑ i : Fin d, schwartzL2 k (coordMul i F)) +
            ((d : ℝ) * ((1 + (d : ℝ)) ^ k * M * schwartzL2 k F) +
              (1 + (d : ℝ)) ^ k * M * (∑ i : Fin d, schwartzL2 k (coordDeriv i F))) := by linarith
      _ = (1 + (d : ℝ)) ^ (k + 1) * M * schwartzL2 k F +
            (1 + (d : ℝ)) ^ k * M * (∑ i : Fin d, schwartzL2 k (coordMul i F)) +
            (1 + (d : ℝ)) ^ k * M * (∑ i : Fin d, schwartzL2 k (coordDeriv i F)) := by rw [pow_succ]; ring
      _ ≤ (1 + (d : ℝ)) ^ (k + 1) * M * schwartzL2 k F +
            (1 + (d : ℝ)) ^ (k + 1) * M * (∑ i : Fin d, schwartzL2 k (coordMul i F)) +
            (1 + (d : ℝ)) ^ (k + 1) * M * (∑ i : Fin d, schwartzL2 k (coordDeriv i F)) := by
          linarith [h1d_mul _ hS1, h1d_mul _ hS2]
      _ = _ := by ring

/-- Exact Plancherel identity for `profileDens`: `∫ ζ, profileDens hΩ φ h x ζ = ∫ Z, ‖cutAmp hΩ φ (x + √h Z)‖² gauss(Z)²`. -/
theorem integral_profileDens_eq (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (h : ℝ) (x : V d) :
    (∫ ζ : V d, profileDens hΩ φ h x ζ) =
      ∫ Z : V d, ‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ^ 2 * gauss Z ^ 2 := by
  let F := weightedProfile hΩ φ h x
  have hch := Measure.integral_comp_smul (μ := (volume : Measure (V d))) (fun ξ : V d => ‖𝓕 F ξ‖ ^ 2) ((2 * Real.pi)⁻¹ : ℝ)
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ d), smul_eq_mul] at hch
  have h1 : (∫ ζ : V d, profileDens hΩ φ h x ζ) = ∫ ξ : V d, ‖𝓕 F ξ‖ ^ 2 := by
    unfold profileDens
    rw [integral_const_mul, hch, ← mul_assoc, ← Real.rpow_natCast (2 * Real.pi) d,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [h1, SchwartzMap.integral_norm_sq_fourier F]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  dsimp only [F]
  rw [weightedProfile_apply hΩ hφ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (gauss_pos Z).le]

set_option maxHeartbeats 800000 in
/-- Uniform 8th-moment and `|∫ profileDens - ‖φ x‖²| ≤ C √h` bounds for `weightedProfile`. -/
theorem exists_profileDens_bounds (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    ∃ (M₈ C_diff : ℝ), 0 ≤ M₈ ∧ 0 ≤ C_diff ∧
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ x ∈ Ω,
        Integrable (fun ζ : V d => (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) volume ∧
        (∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) ≤ M₈ ∧
        |(∫ ζ : V d, profileDens hΩ φ h x ζ) - ‖φ x‖ ^ 2| ≤ C_diff * Real.sqrt h := by
  choose M_k hMk0 hMk using fun k : Fin 5 => scaledCutAmp_uniform_deriv_bound hΩ hφ k.1
  let M_all : ℝ := (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun k : Fin 5 => M_k k) + 1
  have hMall_pos : 0 < M_all := by
    have : 0 ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun k : Fin 5 => M_k k :=
      (hMk0 0).trans (Finset.le_sup' (fun k : Fin 5 => M_k k) (Finset.mem_univ 0))
    dsimp only [M_all]; linarith
  have hbd4 : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 → ∀ (x : V d) (m : ℕ), m ≤ 4 → ∀ Z : V d,
      ‖iteratedFDeriv ℝ m (scaledCutAmp hΩ φ h x) Z‖ ≤ M_all := fun {h} hh0 hh1 x m hm Z => by
    have h1 := hMk ⟨m, by omega⟩ hh0 hh1 x Z
    have h2 : M_k ⟨m, by omega⟩ ≤ M_all := by
      dsimp only [M_all]
      linarith [Finset.le_sup' (fun k : Fin 5 => M_k k) (Finset.mem_univ (⟨m, by omega⟩ : Fin 5))]
    exact h1.trans h2
  have hsq_cd : ContDiff ℝ ∞ (fun y : V d => ‖cutAmp hΩ φ y‖ ^ 2) := by
    have h1 : (fun y : V d => ‖cutAmp hΩ φ y‖ ^ 2) = fun y => (cutAmp hΩ φ y).re ^ 2 + (cutAmp hΩ φ y).im ^ 2 := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1]
    exact ((Complex.reCLM.contDiff.comp (cutAmp_contDiff hΩ hφ)).pow 2).add
      ((Complex.imCLM.contDiff.comp (cutAmp_contDiff hΩ hφ)).pow 2)
  have hsq_cs : HasCompactSupport (fun y : V d => ‖cutAmp hΩ φ y‖ ^ 2) :=
    HasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (cutAmp_hasCompactSupport hΩ φ) (by simp)
  obtain ⟨L_sq, hLsq⟩ := (hsq_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support (hsq_cs.fderiv ℝ)
  let L_pos : ℝ := max L_sq 0
  have hLpos : 0 ≤ L_pos := le_max_right _ _
  have hlip_sq : ∀ x y : V d, |‖cutAmp hΩ φ y‖ ^ 2 - ‖cutAmp hΩ φ x‖ ^ 2| ≤ L_pos * ‖y - x‖ := fun x y => by
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (C := L_pos)
      (fun z _ => hsq_cd.differentiable (by simp) z)
      (fun z _ => (hLsq z).trans (le_max_left L_sq 0)) convex_univ (mem_univ x) (mem_univ y)
    simpa [Real.norm_eq_abs] using h1
  have hI1_int : Integrable (fun Z : V d => ‖Z‖ * gauss Z ^ 2) volume := by
    simpa using integrable_norm_pow_gauss_sq d 1
  let I1 : ℝ := ∫ Z : V d, ‖Z‖ * gauss Z ^ 2
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun Z => mul_nonneg (norm_nonneg Z) (sq_nonneg _)
  let S4 : ℝ := (1 + (d : ℝ)) ^ 4 * ((1 + (d : ℝ)) ^ 4 * M_all * schwartzL2 4 (gaussSchwartz (d := d)))
  let M₈ : ℝ := (2 * Real.pi) ^ 8 * S4 ^ 2
  let C_diff : ℝ := L_pos * I1
  refine ⟨M₈, C_diff, by positivity, by positivity, fun {h} hh hh1 x hx => ?_⟩
  let F := weightedProfile hΩ φ h x
  have hF_mom := fourier_weighted_L2_le_schwartzL2 4 F
  have hS4_le : schwartzL2 4 F ≤ (1 + (d : ℝ)) ^ 4 * M_all * schwartzL2 4 (gaussSchwartz (d := d)) :=
    schwartzL2_smulLeftCLM_le 4 (scaledCutAmp_hasTemperateGrowth hΩ hφ h x) hMall_pos.le (hbd4 hh.le hh1 x) gaussSchwartz
  have hfour_sq : (∫ ξ : V d, ((1 + ‖ξ‖) ^ 4 * ‖𝓕 F ξ‖) ^ 2) ≤ S4 ^ 2 := by
    have h1 : Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ 4 * ‖𝓕 F ξ‖) ^ 2) ≤ S4 :=
      hF_mom.2.trans (mul_le_mul_of_nonneg_left hS4_le (by positivity))
    have hnn : 0 ≤ ∫ ξ : V d, ((1 + ‖ξ‖) ^ 4 * ‖𝓕 F ξ‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h2pi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpt_8 : ∀ ζ : V d, (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ ≤
      (2 * Real.pi) ^ 8 * ((2 * Real.pi) ^ (-(d : ℝ)) *
        (((1 + ‖(2 * Real.pi)⁻¹ • ζ‖) ^ 4 * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖) ^ 2)) := fun ζ => by
    have hlin : 1 + ‖ζ‖ ≤ (2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • ζ‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
      have hmul : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ‖ζ‖) = ‖ζ‖ := by field_simp [Real.pi_ne_zero]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hlin 8
    rw [mul_pow] at hpow
    unfold profileDens
    have hsq : ((1 + ‖(2 * Real.pi)⁻¹ • ζ‖) ^ 4 * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖) ^ 2 =
        (1 + ‖(2 * Real.pi)⁻¹ • ζ‖) ^ 8 * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2 := by ring
    rw [hsq]
    calc (1 + ‖ζ‖) ^ 8 * ((2 * Real.pi) ^ (-(d : ℝ)) * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2)
        ≤ ((2 * Real.pi) ^ 8 * (1 + ‖(2 * Real.pi)⁻¹ • ζ‖) ^ 8) *
            ((2 * Real.pi) ^ (-(d : ℝ)) * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hcomp_int : Integrable (fun ζ : V d =>
      ((1 + ‖(2 * Real.pi)⁻¹ • ζ‖) ^ 4 * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖) ^ 2) volume :=
    hF_mom.1.comp_smul (by positivity : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0)
  have hint8 : Integrable (fun ζ : V d => (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) volume :=
    ((hcomp_int.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))).const_mul ((2 * Real.pi) ^ 8)).mono'
      (((continuous_const.add continuous_norm).pow 8).mul (profileDens_continuous hΩ φ h x)).aestronglyMeasurable
      (Eventually.of_forall fun ζ => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (profileDens_nonneg hΩ φ h x ζ))]
        exact hpt_8 ζ)
  have hmom_le : (∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) ≤ M₈ := by
    have hch := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
      (fun ξ : V d => ((1 + ‖ξ‖) ^ 4 * ‖𝓕 F ξ‖) ^ 2) ((2 * Real.pi)⁻¹ : ℝ)
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ d), smul_eq_mul] at hch
    calc (∫ ζ : V d, (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ)
        ≤ ∫ ζ : V d, (2 * Real.pi) ^ 8 * ((2 * Real.pi) ^ (-(d : ℝ)) *
            (((1 + ‖(2 * Real.pi)⁻¹ • ζ‖) ^ 4 * ‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖) ^ 2)) :=
          integral_mono hint8 ((hcomp_int.const_mul _).const_mul _) hpt_8
      _ = (2 * Real.pi) ^ 8 * ((2 * Real.pi) ^ (-(d : ℝ)) *
            ((2 * Real.pi) ^ d * ∫ ξ : V d, ((1 + ‖ξ‖) ^ 4 * ‖𝓕 F ξ‖) ^ 2)) := by
          rw [integral_const_mul, integral_const_mul, hch]
      _ = (2 * Real.pi) ^ 8 * ∫ ξ : V d, ((1 + ‖ξ‖) ^ 4 * ‖𝓕 F ξ‖) ^ 2 := by
          rw [← mul_assoc ((2 * Real.pi) ^ (-(d : ℝ))), ← Real.rpow_natCast (2 * Real.pi) d,
            ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 * Real.pi) ^ 8 * S4 ^ 2 := mul_le_mul_of_nonneg_left hfour_sq (by positivity)
  have hdiff_le : |(∫ ζ : V d, profileDens hΩ φ h x ζ) - ‖φ x‖ ^ 2| ≤ C_diff * Real.sqrt h := by
    rw [integral_profileDens_eq hΩ hφ h x, ← cutAmp_eq_of_mem hΩ φ (subset_closure hx)]
    have h1 : ‖cutAmp hΩ φ x‖ ^ 2 = ∫ Z : V d, ‖cutAmp hΩ φ x‖ ^ 2 * gauss Z ^ 2 := by
      rw [integral_const_mul, integral_gauss_sq d, mul_one]
    have hLHS_i : Integrable (fun Z : V d => ‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ^ 2 * gauss Z ^ 2) volume := by
      have h0 := hbd4 hh.le hh1 x 0 (by omega)
      refine ((integrable_gauss_sq d).const_mul (M_all ^ 2)).mono'
        ((((cutAmp_contDiff hΩ hφ).continuous.comp (continuous_const.add (continuous_const_smul (Real.sqrt h)))).norm.pow 2).mul
          (gauss_contDiff.continuous.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun Z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h0Z : ‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ≤ M_all := by
        simpa [scaledCutAmp, norm_iteratedFDeriv_zero] using h0 Z
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h0Z 2) (sq_nonneg _)
    have hRHS_i : Integrable (fun Z : V d => ‖cutAmp hΩ φ x‖ ^ 2 * gauss Z ^ 2) volume :=
      (integrable_gauss_sq d).const_mul _
    rw [show (∫ Z : V d, ‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ^ 2 * gauss Z ^ 2) - ‖cutAmp hΩ φ x‖ ^ 2 =
        (∫ Z : V d, ‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ^ 2 * gauss Z ^ 2) -
        ∫ Z : V d, ‖cutAmp hΩ φ x‖ ^ 2 * gauss Z ^ 2 by rw [← h1],
      ← integral_sub hLHS_i hRHS_i]
    calc |∫ Z : V d, (‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ^ 2 * gauss Z ^ 2 - ‖cutAmp hΩ φ x‖ ^ 2 * gauss Z ^ 2)|
        ≤ ∫ Z : V d, |‖cutAmp hΩ φ (x + Real.sqrt h • Z)‖ ^ 2 * gauss Z ^ 2 - ‖cutAmp hΩ φ x‖ ^ 2 * gauss Z ^ 2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ Z : V d, (L_pos * Real.sqrt h) * (‖Z‖ * gauss Z ^ 2) := by
          refine integral_mono (hLHS_i.sub hRHS_i).abs (hI1_int.const_mul _) fun Z => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (gauss Z))]
          have hl := hlip_sq x (x + Real.sqrt h • Z)
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)] at hl
          calc _ ≤ (L_pos * (Real.sqrt h * ‖Z‖)) * gauss Z ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
            _ = _ := by ring
      _ = (L_pos * Real.sqrt h) * I1 := integral_const_mul _ _
      _ = C_diff * Real.sqrt h := by dsimp only [C_diff]; ring
  exact ⟨hint8, hmom_le, hdiff_le⟩

set_option maxHeartbeats 800000 in
/-- For `φ ≡ 1`, `freeDensityCorr (profileDens hΩ 1 h x)` agrees with `R10DynFree.corr0` up to `O(h⁴)`
uniformly for all `x ∈ Ω`, `0 < h ≤ 1`, `p`, and `t`. -/
theorem freeDensityCorr_one_sub_corr0 (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ x ∈ Ω, ∀ (p : V d) (t : ℝ),
      ‖freeDensityCorr (profileDens hΩ (fun _ => 1) h x) h p t - corr0 h p t‖ ≤ C * h ^ 4 := by
  obtain ⟨Mtail, hMtail0, hMtail⟩ := gauss_sq_tail_bound d 16
  obtain ⟨M₈, _, _, _, hb1⟩ := exists_profileDens_bounds hΩ (contDiff_const (c := (1 : ℂ)))
  refine ⟨Mtail / 2 + 2, by positivity, fun {h} hh hh1 x hx p t => ?_⟩
  let F := weightedProfile hΩ (fun _ => 1) h x
  let G := gaussSchwartz (d := d)
  have hG_dens : ∀ ζ : V d, (2 * Real.pi) ^ (-(d : ℝ)) * ‖𝓕 G ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2 = gauss ζ ^ 2 := fun ζ => by
    rw [fourier_gaussSchwartz, smul_inv_smul₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (gauss_pos ζ).le),
      mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring,
      ← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
  have hwi : Integrable (profileDens hΩ (fun _ => 1) h x) volume :=
    (hb1 hh hh1 x hx).1.mono' (profileDens_continuous hΩ _ h x).aestronglyMeasurable (Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (profileDens_nonneg _ _ _ _ _)]
      exact le_mul_of_one_le_left (profileDens_nonneg _ _ _ _ _) (one_le_pow₀ (by linarith [norm_nonneg ζ])))
  have hphase_cont : Continuous (fun ζ : V d =>
      Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul ((continuous_const.add (continuous_const_smul (Real.sqrt h))).norm.pow 2)).div_const h)))
  have h1 : Integrable (fun ζ : V d => (profileDens hΩ (fun _ => 1) h x ζ : ℂ) *
      Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) volume :=
    hwi.mono' ((Complex.continuous_ofReal.comp (profileDens_continuous hΩ _ h x)).mul hphase_cont).aestronglyMeasurable
      (Eventually.of_forall fun ζ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (profileDens_nonneg _ _ _ _ _),
          show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
            ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have h2 : Integrable (fun ζ : V d => (gauss ζ ^ 2 : ℂ) *
      Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) volume :=
    (integrable_gauss_sq d).mono'
      (((Complex.continuous_ofReal.comp gauss_contDiff.continuous).pow 2).mul hphase_cont).aestronglyMeasurable
      (Eventually.of_forall fun ζ => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (gauss_pos ζ).le,
          show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
            ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  unfold freeDensityCorr corr0
  rw [← integral_sub h1 h2]
  have hnorm1 : ‖∫ ζ : V d, ((profileDens hΩ (fun _ => 1) h x ζ : ℂ) *
        Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)) -
      (gauss ζ ^ 2 : ℂ) *
        Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)))‖ ≤
      ∫ ζ : V d, |profileDens hΩ (fun _ => 1) h x ζ - gauss ζ ^ 2| := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun ζ => ?_))
    dsimp only
    rw [← sub_mul, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
        ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine hnorm1.trans ?_
  have hch_eq : (∫ ζ : V d, |profileDens hΩ (fun _ => 1) h x ζ - gauss ζ ^ 2|) =
      ∫ ξ : V d, |‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2| := by
    have hpt : ∀ ζ : V d, |profileDens hΩ (fun _ => 1) h x ζ - gauss ζ ^ 2| =
        (2 * Real.pi) ^ (-(d : ℝ)) * |‖𝓕 F ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2 - ‖𝓕 G ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2| := fun ζ => by
      rw [← hG_dens ζ]; unfold profileDens; rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    simp_rw [hpt]; rw [integral_const_mul]
    have hch := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
      (fun ξ : V d => |‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2|) ((2 * Real.pi)⁻¹ : ℝ)
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ d), smul_eq_mul] at hch
    rw [hch, ← mul_assoc, ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add (by positivity),
      neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hch_eq]
  have hL2_FG : (∫ ξ : V d, ‖𝓕 (F - G) ξ‖ ^ 2) ≤ Mtail * h ^ 8 := by
    rw [SchwartzMap.integral_norm_sq_fourier (F - G)]
    have hpt : ∀ Z : V d, ‖(F - G) Z‖ ^ 2 ≤ {Z : V d | (Real.sqrt h)⁻¹ < ‖Z‖}.indicator (fun Z => gauss Z ^ 2) Z := fun Z => by
      change ‖F Z - G Z‖ ^ 2 ≤ _
      dsimp only [F, G]
      rw [weightedProfile_apply hΩ contDiff_const, gaussSchwartz_apply,
        show cutAmp hΩ (fun _ => 1) (x + Real.sqrt h • Z) * (gauss Z : ℂ) - (gauss Z : ℂ) =
          (cutAmp hΩ (fun _ => 1) (x + Real.sqrt h • Z) - 1) * (gauss Z : ℂ) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos Z).le, mul_pow]
      by_cases hZ : (Real.sqrt h)⁻¹ < ‖Z‖
      · rw [indicator_of_mem hZ]
        have hle1 : ‖cutAmp hΩ (fun _ => 1) (x + Real.sqrt h • Z) - 1‖ ≤ 1 := by
          unfold cutAmp
          rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(domainBump hΩ).nonneg (x := x + Real.sqrt h • Z),
            (domainBump hΩ).le_one (x := x + Real.sqrt h • Z)]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hle1) (sq_nonneg _)).trans_eq (one_mul _)
      · rw [indicator_of_notMem hZ]; push Not at hZ
        have hdist : ‖(x + Real.sqrt h • Z) - x‖ ≤ 1 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
          exact (mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg h)).trans_eq (mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne')
        unfold cutAmp
        rw [domainBump_eq_one_of_dist_le_one hΩ (subset_closure hx) hdist, Complex.ofReal_one, one_mul,
          sub_self, norm_zero, zero_pow (by norm_num), zero_mul]
    have hmeas_s : MeasurableSet {Z : V d | (Real.sqrt h)⁻¹ < ‖Z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hle1 : (∫ Z : V d, ‖(F - G) Z‖ ^ 2) ≤ ∫ Z in {Z : V d | (Real.sqrt h)⁻¹ < ‖Z‖}, gauss Z ^ 2 := by
      rw [← integral_indicator hmeas_s]
      exact integral_mono (((F - G).memLp 2 (by norm_num)).norm.integrable_sq)
        ((integrable_gauss_sq d).indicator hmeas_s) hpt
    have ht := hMtail (Real.sqrt h)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hh))
    rw [inv_pow, show (Real.sqrt h) ^ 16 = ((Real.sqrt h) ^ 2) ^ 8 by ring, Real.sq_sqrt hh.le,
      div_inv_eq_mul] at ht
    exact hle1.trans ht
  have hL2_F : (∫ ξ : V d, ‖𝓕 F ξ‖ ^ 2) ≤ 1 := by
    rw [SchwartzMap.integral_norm_sq_fourier F, ← integral_gauss_sq d]
    refine integral_mono ((F.memLp 2 (by norm_num)).norm.integrable_sq) (integrable_gauss_sq d) fun Z => ?_
    dsimp only [F]
    rw [weightedProfile_apply hΩ contDiff_const, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (gauss_pos Z).le]
    unfold cutAmp; rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (domainBump hΩ).nonneg]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (domainBump hΩ).nonneg (domainBump hΩ).le_one) (sq_nonneg _)).trans_eq (one_mul _)
  have hL2_G : (∫ ξ : V d, ‖𝓕 G ξ‖ ^ 2) = 1 := by
    rw [SchwartzMap.integral_norm_sq_fourier G]
    have heq : (fun Z : V d => ‖G Z‖ ^ 2) = fun Z => gauss Z ^ 2 := by
      ext Z; dsimp only [G]; rw [gaussSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (gauss_pos Z).le]
    rw [heq, integral_gauss_sq d]
  have hFi : Integrable (fun ξ : V d => ‖𝓕 F ξ‖ ^ 2) volume := ((𝓕 F).memLp 2 (by norm_num)).norm.integrable_sq
  have hGi : Integrable (fun ξ : V d => ‖𝓕 G ξ‖ ^ 2) volume := ((𝓕 G).memLp 2 (by norm_num)).norm.integrable_sq
  have hFGi : Integrable (fun ξ : V d => ‖𝓕 (F - G) ξ‖ ^ 2) volume := ((𝓕 (F - G)).memLp 2 (by norm_num)).norm.integrable_sq
  -- Elementary AM-GM: `|a² - b²| ≤ |a - b| * (a + b) ≤ (h⁻⁴/2) * ‖𝓕(F-G)‖² + h⁴ * (‖𝓕 F‖² + ‖𝓕 G‖²)`
  have hpt_amgm : ∀ ξ : V d, |‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2| ≤
      ((h ^ 4)⁻¹ / 2) * ‖𝓕 (F - G) ξ‖ ^ 2 + h ^ 4 * (‖𝓕 F ξ‖ ^ 2 + ‖𝓕 G ξ‖ ^ 2) := fun ξ => by
    have hdiff : |‖𝓕 F ξ‖ - ‖𝓕 G ξ‖| ≤ ‖𝓕 (F - G) ξ‖ := by
      have heq : 𝓕 (F - G) ξ = 𝓕 F ξ - 𝓕 G ξ := by
        rw [show 𝓕 (F - G) = 𝓕 F - 𝓕 G from map_sub (SchwartzMap.fourierTransformCLM ℂ) F G]; rfl
      rw [heq]; exact abs_norm_sub_norm_le _ _
    have hfac : |‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2| = |‖𝓕 F ξ‖ - ‖𝓕 G ξ‖| * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) := by
      rw [show ‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2 = (‖𝓕 F ξ‖ - ‖𝓕 G ξ‖) * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (𝓕 F ξ)) (norm_nonneg (𝓕 G ξ)))]
    have h1 : |‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2| ≤ ‖𝓕 (F - G) ξ‖ * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) := by
      rw [hfac]; exact mul_le_mul_of_nonneg_right hdiff (by positivity)
    have ham : ‖𝓕 (F - G) ξ‖ * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) ≤
        ((h ^ 4)⁻¹ / 2) * ‖𝓕 (F - G) ξ‖ ^ 2 + (h ^ 4 / 2) * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) ^ 2 := by
      have hsq : 0 ≤ ((h ^ 2)⁻¹ * ‖𝓕 (F - G) ξ‖ - h ^ 2 * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖)) ^ 2 := sq_nonneg _
      have hne2 : h ^ 2 ≠ 0 := (pow_pos hh 2).ne'
      have hexp : ((h ^ 2)⁻¹ * ‖𝓕 (F - G) ξ‖ - h ^ 2 * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖)) ^ 2 =
          (h ^ 4)⁻¹ * ‖𝓕 (F - G) ξ‖ ^ 2 - 2 * (‖𝓕 (F - G) ξ‖ * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖)) +
          h ^ 4 * (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) ^ 2 := by
        field_simp [hne2]; ring
      linarith
    have h2sq : (‖𝓕 F ξ‖ + ‖𝓕 G ξ‖) ^ 2 ≤ 2 * (‖𝓕 F ξ‖ ^ 2 + ‖𝓕 G ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖𝓕 F ξ‖ - ‖𝓕 G ξ‖)]
    nlinarith [h1, ham, mul_le_mul_of_nonneg_left h2sq (show 0 ≤ h ^ 4 / 2 by positivity)]
  have hint_rhs : Integrable (fun ξ : V d =>
      ((h ^ 4)⁻¹ / 2) * ‖𝓕 (F - G) ξ‖ ^ 2 + h ^ 4 * (‖𝓕 F ξ‖ ^ 2 + ‖𝓕 G ξ‖ ^ 2)) volume :=
    (hFGi.const_mul _).add ((hFi.add hGi).const_mul _)
  calc (∫ ξ : V d, |‖𝓕 F ξ‖ ^ 2 - ‖𝓕 G ξ‖ ^ 2|)
      ≤ ∫ ξ : V d, (((h ^ 4)⁻¹ / 2) * ‖𝓕 (F - G) ξ‖ ^ 2 + h ^ 4 * (‖𝓕 F ξ‖ ^ 2 + ‖𝓕 G ξ‖ ^ 2)) :=
        integral_mono (hFi.sub hGi).abs hint_rhs hpt_amgm
    _ = ((h ^ 4)⁻¹ / 2) * (∫ ξ, ‖𝓕 (F - G) ξ‖ ^ 2) + h ^ 4 * ((∫ ξ, ‖𝓕 F ξ‖ ^ 2) + (∫ ξ, ‖𝓕 G ξ‖ ^ 2)) := by
        rw [integral_add (f := fun ξ => ((h ^ 4)⁻¹ / 2) * ‖𝓕 (F - G) ξ‖ ^ 2)
            (g := fun ξ => h ^ 4 * (‖𝓕 F ξ‖ ^ 2 + ‖𝓕 G ξ‖ ^ 2))
            (hFGi.const_mul _) ((hFi.add hGi).const_mul _),
          integral_const_mul, integral_const_mul, integral_add hFi hGi]
    _ ≤ ((h ^ 4)⁻¹ / 2) * (Mtail * h ^ 8) + h ^ 4 * (1 + 1) := by
        have hA := mul_le_mul_of_nonneg_left hL2_FG (by positivity : 0 ≤ (h ^ 4)⁻¹ / 2)
        have hB := mul_le_mul_of_nonneg_left (show (∫ ξ, ‖𝓕 F ξ‖ ^ 2) + (∫ ξ, ‖𝓕 G ξ‖ ^ 2) ≤ 1 + 1 by linarith) (by positivity : 0 ≤ h ^ 4)
        linarith
    _ = (Mtail / 2 + 2) * h ^ 4 := by
        have hne : h ^ 4 ≠ 0 := (pow_pos hh 4).ne'
        field_simp [hne]; ring

end Weyl.ShortTime
