module

public import TwoTermWeylLawLean.ShortTimeWiring.GammaFourier

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace

namespace Weyl.ShortTime

open Weyl.Dyn

/-!
# Short-Time Heat Trace + Punctured Wave Decay → Weighted Short-Time Spectral Density

This module wires the unconditionally proved modules:
* `Weyl.Dyn.exists_complex_heat_trace_expansion` (`R10DynHeatMain.lean`, `|t| ≤ h^{1-ε}`, error `O(h^{19/10 - d})`),
* `Weyl.Dyn.fourier_dampedWin_eq` and `heat_damp_cubic_remainder` (`R10DynHeatKernel.lean`),
* `Weyl.Dyn.med_time_energy_cutoff_error_band` (`R10DynWaveConv.lean`), and
* `Weyl.ShortTime.shortTime_model_integral_approx` (`ShortTimeWiring/GammaFourier.lean`),

together with the genuinely local microlocal punctured-window non-return hypothesis
`ShortTimePuncturedWaveDecay` (which mentions ZERO Weyl constants `a, b, vol, surf`,
ZERO eigenvalue counts, and ZERO spectral primitives `FT`), to derive the full two-term
weighted short-time smoothed spectral density expansion uniformly on `E ∈ [1/2, 2]` with
remainder `O(h^{5/2 - d})`.
-/

variable {n : ℕ} {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}

/-! ## Section 1: Weighted Spectral Convolutions and Geometric Integrals -/

/-- Weighted spectral mode coefficient `⟨e_j, ψ e_j⟩` for a smooth spatial weight `ψ`. -/
def weightedCoeff (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) (j : ℕ) : ℂ :=
  inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))

/-- Weighted smoothed spectral density `(k_T * dϖ_{h,ψ})(u)`. -/
def weightedConvK (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) (h T u : ℝ) : ℂ :=
  ∑' j : ℕ, ((kT T (u - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j

/-- Weighted smoothed spectral counting primitive `(F_T * dϖ_{h,ψ})(u)`. -/
def weightedConvF (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) (h T u : ℝ) : ℂ :=
  ∑' j : ℕ, ((FT T (u - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j

/-- Weighted bulk volume `∫_Ω ψ dx`. -/
def weightedVol {d : ℕ} (Ω : Set (V d)) (ψ : Func d) : ℂ :=
  ∫ x, ψ x ∂dx Ω

/-- Weighted signed boundary integral `∫_{∂Ω \ D} ψ dS - ∫_D ψ dS`. -/
def weightedSurf {d : ℕ} (Ω D : Set (V d)) (ψ : Func d) : ℂ :=
  (∫ y in frontier Ω \ D, ψ y ∂area Ω) - (∫ y in D, ψ y ∂area Ω)

theorem weightedCoeff_one (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S) (j : ℕ) :
    weightedCoeff hΩ hS (contDiff_const (c := (1 : ℂ))) j = 1 := by
  unfold weightedCoeff
  have hmul : mulOp hΩ (fun _ => (1 : ℂ)) continuous_const (modeVec hS j) = modeVec hS j := by
    apply Lp.ext
    filter_upwards [mulOp_ae hΩ (fun _ => (1 : ℂ)) continuous_const (modeVec hS j)] with x hx
    simpa [one_mul] using hx
  rw [hmul, inner_self_eq_norm_sq_to_K, (modeVec_orthonormal hS).1 j]
  simp

theorem weightedConvK_one (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S) (h T u : ℝ) :
    weightedConvK hΩ hS (contDiff_const (c := (1 : ℂ))) h T u =
      ((totalConvK h S T u : ℝ) : ℂ) := by
  unfold weightedConvK totalConvK
  have heq : (fun j : ℕ => ((kT T (u - h * S.μ j) : ℝ) : ℂ) *
      weightedCoeff hΩ hS (contDiff_const (c := (1 : ℂ))) j) =
      fun j => ((kT T (u - h * S.μ j) : ℝ) : ℂ) := by
    ext j; rw [weightedCoeff_one, mul_one]
  rw [heq, Complex.ofReal_tsum]

theorem weightedConvF_one (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S) (h T u : ℝ) :
    weightedConvF hΩ hS (contDiff_const (c := (1 : ℂ))) h T u =
      ((totalConvF h S T u : ℝ) : ℂ) := by
  unfold weightedConvF totalConvF
  have heq : (fun j : ℕ => ((FT T (u - h * S.μ j) : ℝ) : ℂ) *
      weightedCoeff hΩ hS (contDiff_const (c := (1 : ℂ))) j) =
      fun j => ((FT T (u - h * S.μ j) : ℝ) : ℂ) := by
    ext j; rw [weightedCoeff_one, mul_one]
  rw [heq, Complex.ofReal_tsum]

theorem weightedVol_one {d : ℕ} (Ω : Set (V d)) :
    weightedVol Ω (fun _ => (1 : ℂ)) = (vol Ω : ℂ) := by
  unfold weightedVol vol dx
  rw [integral_const, Complex.real_smul, mul_one]
  simp [Measure.real]

theorem weightedSurf_wall_one {d : ℕ} (Ω : Set (V d)) (w : Wall) :
    weightedSurf Ω (w.D Ω) (fun _ => (1 : ℂ)) = ((w.sign * surf Ω : ℝ) : ℂ) := by
  unfold weightedSurf surf Wall.D Wall.sign area
  cases w with
  | dirichlet =>
    simp only [sdiff_self, Measure.restrict_empty, neg_one_mul]
    rw [integral_zero_measure, zero_sub, integral_const, Complex.real_smul, mul_one,
      Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl, ← Measure.restrict_smul]
    simp only [Measure.real, Complex.ofReal_neg]
  | neumann =>
    simp only [sdiff_empty, Measure.restrict_empty, one_mul]
    rw [integral_zero_measure, sub_zero, integral_const, Complex.real_smul, mul_one,
      Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl, ← Measure.restrict_smul]

theorem exists_norm_weightedCoeff_le (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ‖weightedCoeff hΩ hS hψ j‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun j => ?_⟩
  unfold weightedCoeff
  have h2 : ‖modeVec hS j‖ = 1 := (modeVec_orthonormal hS).1 j
  have h3 : ‖mulOp hΩ ψ hψ.continuous‖ ≤ max M₀ 0 :=
    opNorm_mulOp_le hΩ hψ.continuous (le_max_right _ _) fun x hx =>
      (hM₀ x (subset_closure hx)).trans (le_max_left M₀ 0)
  have h1 : ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ ≤
      ‖modeVec hS j‖ * ‖mulOp hΩ ψ hψ.continuous (modeVec hS j)‖ := norm_inner_le_norm _ _
  have h4 : ‖mulOp hΩ ψ hψ.continuous (modeVec hS j)‖ ≤ max M₀ 0 := by
    have hle := ContinuousLinearMap.le_opNorm (mulOp hΩ ψ hψ.continuous) (modeVec hS j)
    rw [h2, mul_one] at hle
    exact hle.trans h3
  rw [h2, one_mul] at h1
  exact h1.trans h4

/-! ## Section 2: Genuinely Local Punctured-Window Non-Return Wave-Trace Interface -/

/-- Narrow-energy-band punctured-window (`h^{1-ε} ≤ |t| ≤ s₀`) wave-trace integral.
This is the exact non-zero-time remainder left after:
1. the local short-time complex heat expansion (`|t| ≤ h^{1-ε}`, `R10DynHeatMain`), and
2. the off-band super-polynomial cutoff error (`R10DynWaveConv.med_time_energy_cutoff_error_band`).
Via `R10DynWaveConv.schrod_shell_wave_transform`, this reduces to the localized wave trace
on `0 < T/4 ≤ |τ| ≤ 16 T` away from `τ = 0`. -/
def puncturedBandWaveTrace (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) (s₀ ε h E : ℝ) : ℂ :=
  let T₁ : ℝ := h ^ (1 - ε)
  let χ_med : ℝ → ℂ := fun t => ((1 - hsCutoff (t / T₁) : ℝ) : ℂ) * dampedWin s₀ h t
  (2 * Real.pi : ℂ)⁻¹ *
    ∑' j : ℕ, ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ) *
      ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
      weightedCoeff hΩ hS hψ j *
      ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t

/-- **Local Short-Time Microlocal Non-Return Interface (P1-4 Boundary)**:
Classical Ivrii / Hörmander microlocal wave-trace decay on the punctured short-time window
`h^{1-ε} ≤ |t| ≤ s₀` (with `s₀` smaller than half the shortest billiard return, and `t = 0`
excised by `1 - hsCutoff(t / h^{1-ε})`) within the narrow energy shell `h² μ_j / E ∈ [99/100, 101/100]`.

Critically, this interface contains:
* ZERO Weyl coefficients (`a d`, `b d`, `vol`, `surf`, `weightedVol`, `weightedSurf`),
* ZERO eigenvalue counts (`count`),
* ZERO spectral primitives (`FT`, `totalConvF`, `weightedConvF`). -/
def ShortTimePuncturedWaveDecay : Prop :=
  ∀ (n : ℕ) (Ω D : Set (V (n + 1))) (S : Spectrum (n + 1))
    (hΩ : Domain Ω) (_hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    (ψ : Func (n + 1)) (hψ : ContDiff ℝ ∞ ψ),
    ∃ (s₀ ε h₀ C : ℝ), 0 < s₀ ∧ 0 < ε ∧ ((n + 6 : ℕ) : ℝ) * ε ≤ 1 / 10 ∧
      0 < h₀ ∧ 0 < C ∧
      ∀ {h E : ℝ}, 0 < h → h ≤ h₀ → E ∈ Icc (1 / 2 : ℝ) 2 →
        ‖puncturedBandWaveTrace hΩ hS hψ s₀ ε h E‖ ≤
          C * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))

/-- Full weighted two-term short-time smoothed spectral density expansion on `[1/2, 2]`. -/
def WeightedDensityExpansion (hΩ : Domain Ω) (_hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) : Prop :=
  ∃ (s₀ h₀ C : ℝ), 0 < s₀ ∧ 0 < h₀ ∧ 0 < C ∧
    ∀ {h E : ℝ}, 0 < h → h ≤ h₀ → E ∈ Icc (1 / 2 : ℝ) 2 →
      ‖weightedConvK hΩ hS hψ h s₀ (E / h) -
        ((((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
            h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
         (((((n : ℕ) : ℝ) / 2) * b (n + 1) * E ^ (((n : ℕ) : ℝ) / 2 - 1) *
            h ^ (2 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ)‖ ≤
        C * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))

/-! ## Section 3: Auxiliary Heat & Spectral Tail Bounds -/

theorem summable_and_tsum_exp_neg_sq_mul (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      Summable (fun j : ℕ => Real.exp (-h ^ 2 * S.μ j)) ∧
      (∑' j : ℕ, Real.exp (-h ^ 2 * S.μ j)) ≤ C * h ^ (-((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨C_ht, hCht_pos, hht⟩ := cHeatOp_isHS_bound (n + 1) hΩ.1
  refine ⟨C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1, by positivity, fun {h} hh hh1 => ?_⟩
  let α : ℂ := ((h ^ 2 / 2 : ℝ) : ℂ)
  have hα_re : α.re = h ^ 2 / 2 := Complex.ofReal_re (h ^ 2 / 2)
  have hα_pos : 0 < α.re := by rw [hα_re]; positivity
  have hα_le1 : α.re ≤ 1 := by rw [hα_re]; nlinarith [sq_nonneg h]
  obtain ⟨hHS, hbd⟩ := hht hΩ hD hS hB_pos hgrowth hα_pos hα_le1
  have heq : (fun j : ℕ => ‖cHeatOp hS α hα_pos.le (modeVec hS j)‖ ^ 2) =
      fun j => Real.exp (-h ^ 2 * S.μ j) := by
    ext j
    have hnorm : ‖cHeatOp hS α hα_pos.le (modeVec hS j)‖ = ‖cHeatMul S α j‖ := by
      have h1 : cHeatOp hS α hα_pos.le (modeVec hS j) = cHeatMul S α j • modeVec hS j := by
        apply (hilbertBasis hS).repr.injective
        ext k
        change Weyl.Dyn.coeff hS (cHeatOp hS α hα_pos.le (modeVec hS j)) k =
          Weyl.Dyn.coeff hS (cHeatMul S α j • modeVec hS j) k
        rw [coeff_cHeatOp, show Weyl.Dyn.coeff hS (cHeatMul S α j • modeVec hS j) k =
          cHeatMul S α j * Weyl.Dyn.coeff hS (modeVec hS j) k by
          unfold Weyl.Dyn.coeff; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]]
        have hkj : Weyl.Dyn.coeff hS (modeVec hS j) k = if k = j then 1 else 0 := by
          rw [Weyl.Dyn.coeff_eq_inner, orthonormal_iff_ite.mp (modeVec_orthonormal hS)]
        rw [hkj]
        split_ifs with h
        · subst h; ring
        · simp
      rw [h1, norm_smul, (modeVec_orthonormal hS).1 j, mul_one]
    rw [hnorm, norm_cHeatMul, hα_re, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have hsumm : Summable (fun j : ℕ => Real.exp (-h ^ 2 * S.μ j)) := by
    rw [← heq]; exact hHS
  refine ⟨hsumm, ?_⟩
  have hts : (∑' j : ℕ, Real.exp (-h ^ 2 * S.μ j)) = hsNormSq hS (cHeatOp hS α hα_pos.le) := by
    unfold hsNormSq; rw [heq]
  rw [hts]
  refine hbd.trans ?_
  rw [hα_re, div_eq_mul_inv, Real.mul_rpow (sq_nonneg h) (by positivity),
    ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le,
    show ((2 : ℕ) : ℝ) * (-((n + 1 : ℕ) : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    show -(-((n + 1 : ℕ) : ℝ) / 2) = ((n + 1 : ℕ) : ℝ) / 2 by ring]
  have hpow_eq : C_ht * B * (h ^ (-((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) =
      (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ)) := by ring
  rw [hpow_eq]
  nlinarith [Real.rpow_pos_of_pos hh (-((n + 1 : ℕ) : ℝ))]

/-- Comparing the damped spectral trace `e^E * I_total(E, h)` with `weightedConvK(E / h)` via
`fourier_dampedWin_eq` and `heat_damp_cubic_remainder`. -/
theorem weighted_damped_trace_vs_convK (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ C > 0, ∀ {h E : ℝ}, 0 < h → h ≤ 1 → E ∈ Icc (1 / 2 : ℝ) 2 →
      let I_tot : ℂ :=
        (2 * Real.pi : ℂ)⁻¹ *
          ∑' j : ℕ, ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
            ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t
      ‖((Real.exp E : ℝ) : ℂ) * I_tot - weightedConvK hΩ hS hψ h s₀ (E / h)‖ ≤
        C * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨M_ψ, hMψ_nn, hMψ⟩ := exists_norm_weightedCoeff_le hΩ hS hψ
  obtain ⟨C_k1, hCk1_nn, hker1⟩ := ker_decay (n + 9)
  obtain ⟨C_tail, hCtail_pos, htail_g⟩ := summable_and_tail_of_growth (n + 1) hΩ.1
  let d : ℕ := n + 1
  have hker_s0 : ∀ u : ℝ, kT s₀ u ≤ (s₀ * C_k1 * max 1 (s₀⁻¹) ^ (n + 9)) / (1 + |u|) ^ (n + 9) := fun u => by
    unfold kT
    have h1 := mul_le_mul_of_nonneg_left (hker1 (s₀ * u)) hs₀.le
    refine h1.trans ?_
    rw [abs_mul, abs_of_pos hs₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hbase : 1 + |u| ≤ max 1 s₀⁻¹ * (1 + s₀ * |u|) := by
      have h1a : 1 ≤ max 1 s₀⁻¹ := le_max_left 1 s₀⁻¹
      have h1b : s₀⁻¹ ≤ max 1 s₀⁻¹ := le_max_right 1 s₀⁻¹
      have hmul : |u| ≤ max 1 s₀⁻¹ * (s₀ * |u|) := by
        calc |u| = s₀⁻¹ * (s₀ * |u|) := by field_simp [hs₀.ne']
          _ ≤ max 1 s₀⁻¹ * (s₀ * |u|) := mul_le_mul_of_nonneg_right h1b (by positivity)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase (n + 9)
    rw [mul_pow] at hpow
    calc s₀ * C_k1 * (1 + |u|) ^ (n + 9)
        ≤ s₀ * C_k1 * (max 1 s₀⁻¹ ^ (n + 9) * (1 + s₀ * |u|) ^ (n + 9)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = s₀ * C_k1 * max 1 s₀⁻¹ ^ (n + 9) * (1 + s₀ * |u|) ^ (n + 9) := by ring
  let K_s0 : ℝ := s₀ * C_k1 * max 1 (s₀⁻¹) ^ (n + 9) + 1
  have hKs0_pos : 0 < K_s0 := by dsimp only [K_s0]; positivity
  -- Constant combining near-band cubic remainder + far-tail decay
  let C_near : ℝ := M_ψ * (Real.exp 2 / 6) * K_s0 * B * (4 : ℝ) ^ d
  let C_far : ℝ := M_ψ * 6 * K_s0 * C_tail * B * (2 : ℝ) ^ (d + 3)
  refine ⟨C_near + C_far + 1, by dsimp only [C_near, C_far]; positivity, fun {h E} hh hh1 hE => ?_⟩
  intro I_tot
  -- Term-by-term Fourier evaluation of `I_tot`:
  have hterm_eval : ∀ j : ℕ,
      ((Real.exp E : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        (((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t)) =
      ((((Real.exp (E - h ^ 2 * S.μ j) * (1 - (E - h ^ 2 * S.μ j) + (E - h ^ 2 * S.μ j) ^ 2 / 2)) *
          kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ)) * weightedCoeff hΩ hS hψ j := fun j => by
    let u_j : ℝ := E / h - h * S.μ j
    have hu_eq : ∀ t : ℝ, t * (E - h ^ 2 * S.μ j) / h = t * u_j := fun t => by
      dsimp only [u_j]; field_simp [hh.ne']
    have hint_eq : (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t =
        ((((1 - (E - h ^ 2 * S.μ j) + (E - h ^ 2 * S.μ j) ^ 2 / 2) * kT s₀ u_j : ℝ) : ℂ)) := by
      have hcongr : (∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t) =
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * u_j : ℝ) : ℂ)) * dampedWin s₀ h t := by
        congr 1; ext t; rw [hu_eq t]
      rw [hcongr, fourier_dampedWin_eq hs₀ h u_j]
      congr 1
      have hhu : h * u_j = E - h ^ 2 * S.μ j := by dsimp only [u_j]; field_simp [hh.ne']
      rw [show h ^ 2 * u_j ^ 2 = (h * u_j) ^ 2 by ring, hhu]
    have hexp_eq : Real.exp E * Real.exp (-h ^ 2 * S.μ j) = Real.exp (E - h ^ 2 * S.μ j) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((Real.exp E : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          (((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
            ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t))
        = (((Real.exp E * Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ)) *
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t) *
            weightedCoeff hΩ hS hψ j := by push_cast; ring
      _ = _ := by rw [hexp_eq, hint_eq]; push_cast; ring
  -- Pointwise difference bound for each `j`
  let diffTerm : ℕ → ℂ := fun j =>
    (((Real.exp (E - h ^ 2 * S.μ j) * (1 - (E - h ^ 2 * S.μ j) + (E - h ^ 2 * S.μ j) ^ 2 / 2) - 1) *
        kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j
  have hdiff_pt : ∀ j : ℕ, ‖diffTerm j‖ ≤
      (if h ^ 2 * S.μ j ≤ 3 then M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3
       else M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) := fun j => by
    dsimp only [diffTerm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (kT_nonneg hs₀.le _)]
    have hμ_nn : 0 ≤ S.μ j := eigenvalue_nonneg_partition hS j
    let w : ℝ := E - h ^ 2 * S.μ j
    let u : ℝ := E / h - h * S.μ j
    have hw_eq : w = h * u := by dsimp only [w, u]; field_simp [hh.ne']
    have hw_le2 : w ≤ 2 := by dsimp only [w]; nlinarith [hE.2, sq_nonneg h]
    have hku : kT s₀ u ≤ K_s0 / (1 + |u|) ^ (n + 9) :=
      (hker_s0 u).trans (div_le_div_of_nonneg_right (by dsimp only [K_s0]; linarith) (by positivity))
    by_cases hlow : h ^ 2 * S.μ j ≤ 3
    · simp only [hlow, ↓reduceIte]
      have hcub : |(1 - w + w ^ 2 / 2) * Real.exp w - 1| ≤ (Real.exp 2 / 6) * |w| ^ 3 :=
        heat_damp_cubic_remainder hw_le2
      rw [mul_comm (1 - w + w ^ 2 / 2)] at hcub
      have hku3 : |u| ^ 3 * kT s₀ u ≤ K_s0 := by
        have h1 : |u| ^ 3 / (1 + |u|) ^ (n + 9) ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc |u| ^ 3 ≤ (1 + |u|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 3
            _ ≤ (1 + |u|) ^ (n + 9) := pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega)
        calc |u| ^ 3 * kT s₀ u ≤ |u| ^ 3 * (K_s0 / (1 + |u|) ^ (n + 9)) :=
              mul_le_mul_of_nonneg_left hku (by positivity)
          _ = K_s0 * (|u| ^ 3 / (1 + |u|) ^ (n + 9)) := by ring
          _ ≤ K_s0 * 1 := mul_le_mul_of_nonneg_left h1 hKs0_pos.le
          _ = K_s0 := mul_one _
      have hw3 : |w| ^ 3 = h ^ 3 * |u| ^ 3 := by rw [hw_eq, abs_mul, abs_of_pos hh, mul_pow]
      have hk_nn : 0 ≤ kT s₀ u := kT_nonneg hs₀.le u
      calc |Real.exp w * (1 - w + w ^ 2 / 2) - 1| * kT s₀ u * ‖weightedCoeff hΩ hS hψ j‖
          ≤ ((Real.exp 2 / 6) * (h ^ 3 * |u| ^ 3)) * kT s₀ u * M_ψ := by
            rw [← hw3]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hcub hk_nn) (hMψ j)
              (norm_nonneg _) (by positivity)
        _ = M_ψ * (Real.exp 2 / 6) * h ^ 3 * (|u| ^ 3 * kT s₀ u) := by ring
        _ ≤ M_ψ * (Real.exp 2 / 6) * h ^ 3 * K_s0 := mul_le_mul_of_nonneg_left hku3 (by positivity)
        _ = M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3 := by ring
    · simp only [hlow, ↓reduceIte]
      push Not at hlow
      have hw_neg : w < -1 := by dsimp only [w]; linarith [hE.2]
      have hu_big : h⁻¹ < |u| := by
        have h1 : 1 < |w| := by rw [abs_of_neg (by linarith)]; linarith
        rw [hw_eq, abs_mul, abs_of_pos hh] at h1
        exact (inv_lt_iff_one_lt_mul₀ hh).mpr (by linarith)
      have h1u_ge : h⁻¹ ≤ 1 + |u| := by linarith
      have hexp_le1 : Real.exp w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpoly_le : |Real.exp w * (1 - w + w ^ 2 / 2) - 1| ≤ 6 * (1 + |u|) ^ 2 := by
        have h1 : |w| ≤ |u| := by
          rw [hw_eq, abs_mul, abs_of_pos hh]
          exact (mul_le_mul_of_nonneg_right hh1 (abs_nonneg u)).trans_eq (one_mul _)
        have h2 : |1 - w + w ^ 2 / 2| ≤ 1 + |w| + |w| ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          have ha : |1 - w| ≤ 1 + |w| := by simpa using abs_sub (1 : ℝ) w
          have hb : |w ^ 2 / 2| ≤ |w| ^ 2 := by
            rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two, abs_of_nonneg (sq_nonneg w), ← sq_abs]
            nlinarith [sq_nonneg |w|]
          linarith
        have h3 : |Real.exp w * (1 - w + w ^ 2 / 2)| ≤ 1 + |u| + |u| ^ 2 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos w)]
          calc Real.exp w * |1 - w + w ^ 2 / 2| ≤ 1 * (1 + |w| + |w| ^ 2) :=
                mul_le_mul hexp_le1 h2 (abs_nonneg _) zero_le_one
            _ ≤ 1 + |u| + |u| ^ 2 := by nlinarith [abs_nonneg w, abs_nonneg u]
        have h4 : |Real.exp w * (1 - w + w ^ 2 / 2) - 1| ≤ |Real.exp w * (1 - w + w ^ 2 / 2)| + 1 := by
          have := abs_sub (Real.exp w * (1 - w + w ^ 2 / 2)) 1
          rwa [abs_one] at this
        nlinarith [abs_nonneg u]
      have hdiv_le : (1 + |u|) ^ 2 / (1 + |u|) ^ (n + 9) ≤ h ^ 3 * ((1 + |u|) ^ (d + 2))⁻¹ := by
        have hpow_split : (1 + |u|) ^ (n + 9) = (1 + |u|) ^ 2 * (1 + |u|) ^ 3 * (1 + |u|) ^ (d + 2) * (1 + |u|) ^ 1 := by
          dsimp only [d]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        rw [hpow_split]
        have hpos2 : (1 + |u|) ^ 2 ≠ 0 := (pow_pos (by positivity) 2).ne'
        have hpos3 : (0 : ℝ) < (1 + |u|) ^ 3 := pow_pos (by positivity) 3
        have hposd : (0 : ℝ) < (1 + |u|) ^ (d + 2) := pow_pos (by positivity) (d + 2)
        have hpos1 : (1 : ℝ) ≤ (1 + |u|) ^ 1 := by rw [pow_one]; linarith [abs_nonneg u]
        have hinv3 : ((1 + |u|) ^ 3)⁻¹ ≤ h ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) h1u_ge 3
          rw [inv_pow] at this
          exact (inv_anti₀ (by positivity) this).trans_eq (inv_inv _)
        calc (1 + |u|) ^ 2 / ((1 + |u|) ^ 2 * (1 + |u|) ^ 3 * (1 + |u|) ^ (d + 2) * (1 + |u|) ^ 1)
            = ((1 + |u|) ^ 3)⁻¹ * ((1 + |u|) ^ (d + 2))⁻¹ * ((1 + |u|) ^ 1)⁻¹ := by
              field_simp [hpos2, hpos3.ne', hposd.ne', (show (0 : ℝ) < (1 + |u|) ^ 1 by linarith).ne']
          _ ≤ h ^ 3 * ((1 + |u|) ^ (d + 2))⁻¹ * 1 := by
              have hinv1 : ((1 + |u|) ^ 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos1
              exact mul_le_mul (mul_le_mul_of_nonneg_right hinv3 (by positivity)) hinv1 (by positivity) (by positivity)
          _ = h ^ 3 * ((1 + |u|) ^ (d + 2))⁻¹ := mul_one _
      calc |Real.exp w * (1 - w + w ^ 2 / 2) - 1| * kT s₀ u * ‖weightedCoeff hΩ hS hψ j‖
          ≤ (6 * (1 + |u|) ^ 2) * (K_s0 / (1 + |u|) ^ (n + 9)) * M_ψ :=
            mul_le_mul (mul_le_mul hpoly_le hku (kT_nonneg hs₀.le _) (by positivity)) (hMψ j)
              (norm_nonneg _) (by positivity)
        _ = M_ψ * 6 * K_s0 * ((1 + |u|) ^ 2 / (1 + |u|) ^ (n + 9)) := by ring
        _ ≤ M_ψ * 6 * K_s0 * (h ^ 3 * ((1 + |u|) ^ (d + 2))⁻¹) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |u|) ^ (d + 2))⁻¹ := by ring
  -- Summability of the near and far majorants
  have hfin_low : ({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 (3 / h ^ 2 + 1))
    refine (Set.finite_lt_nat N).subset fun j hj => ?_
    by_contra hge
    have hge' : N ≤ j := Nat.not_lt.mp hge
    have h1 := hN j hge'
    have h2 : S.μ j ≤ 3 / h ^ 2 := (le_div_iff₀ (sq_pos_of_pos hh)).mpr (by nlinarith [Set.mem_ofPred.mp hj])
    linarith
  have hncard_low : (({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).ncard : ℝ) ≤ B * (4 / h) ^ d := by
    have hsub : {j : ℕ | h ^ 2 * S.μ j ≤ 3} ⊆ {j : ℕ | Cut.closed.test (S.μ j ^ 1) ((2 / h) ^ (2 * 1))} := fun j hj => by
      show S.μ j ^ 1 ≤ (2 / h) ^ (2 * 1)
      rw [pow_one, show (2 / h) ^ (2 * 1) = 4 / h ^ 2 by ring]
      exact (le_div_iff₀ (sq_pos_of_pos hh)).mpr (by nlinarith [Set.mem_ofPred.mp hj])
    have hfin2 : ({j : ℕ | Cut.closed.test (S.μ j ^ 1) ((2 / h) ^ (2 * 1))} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 ((2 / h) ^ 2 + 1))
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hge
      have hge' : N ≤ j := Nat.not_lt.mp hge
      have := hN j hge'
      have hj' : S.μ j ≤ (2 / h) ^ 2 := by simpa only [Set.mem_ofPred_eq, Cut.test, pow_one, mul_one] using hj
      linarith
    have hle1 : (({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).ncard : ℝ) ≤ count S.μ .closed 1 (2 / h) := by
      unfold count; exact_mod_cast Set.ncard_le_ncard hsub hfin2
    refine hle1.trans ((hgrowth (2 / h) (by positivity)).trans ?_)
    have h12 : 1 + 2 / h ≤ 4 / h := by
      have h1h : (1 : ℝ) ≤ 1 / h := (one_le_div hh).mpr hh1
      have h2h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
      have h4 : 4 / h = 2 / h + 2 * (1 / h) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h12 d) hB_pos.le
  obtain ⟨hsumm_inv, htail_bd⟩ := htail_g (w := fun _ => 1) (B := B) (Wmax := 1) (T := 1) (h := h)
    hB_pos zero_le_one one_pos hh hh1 hS.2.2.2 hgrowth (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hsumm_invE : Summable (fun j : ℕ => ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) := by
    have h1 := hsumm_inv (E / h) (div_nonneg (by linarith [hE.1]) hh.le)
    exact h1.congr fun j => by dsimp only [d]; simp [one_div]
  -- Summability of `weightedConvK` and `I_tot`
  have hsumm_K : Summable (fun j : ℕ => ((kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) := by
    refine Summable.of_norm_bounded (hsumm_invE.mul_left (M_ψ * K_s0)) fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kT_nonneg hs₀.le _)]
    have h1 : kT s₀ (E / h - h * S.μ j) ≤ K_s0 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
      refine (hker_s0 _).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul (by dsimp only [K_s0]; linarith) ?_ (by positivity) hKs0_pos.le
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [abs_nonneg (E / h - h * S.μ j)]) (by dsimp only [d]; omega))
    calc kT s₀ (E / h - h * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖
        ≤ (K_s0 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) * M_ψ :=
          mul_le_mul h1 (hMψ j) (norm_nonneg _) (by positivity)
      _ = M_ψ * K_s0 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ := by ring
  have hsumm_diff : Summable diffTerm := by
    have hsumm_near : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3 else 0) :=
      summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
        have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle)
        simp [hnot]
    have hsumm_far : Summable (fun j : ℕ => M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) :=
      hsumm_invE.mul_left _
    refine Summable.of_norm_bounded (hsumm_near.add hsumm_far) fun j => (hdiff_pt j).trans ?_
    split_ifs <;> linarith [show 0 ≤ M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity]
  have hsumm_tot : Summable (fun j : ℕ => ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
      ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t) := by
    have h1 : Summable (fun j => diffTerm j + ((kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) :=
      hsumm_diff.add hsumm_K
    have hne : ((Real.exp E : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹ ≠ 0 := by
      have h1' : ((Real.exp E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos E).ne'
      have h2' : (2 * Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show 0 < 2 * Real.pi by positivity).ne')
      exact mul_ne_zero h1' h2'
    refine (h1.mul_left (((Real.exp E : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹)⁻¹).congr fun j => ?_
    have heq := hterm_eval j
    have hdt : diffTerm j + ((kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j =
        ((((Real.exp (E - h ^ 2 * S.μ j) * (1 - (E - h ^ 2 * S.μ j) + (E - h ^ 2 * S.μ j) ^ 2 / 2)) *
          kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ)) * weightedCoeff hΩ hS hψ j := by
      dsimp only [diffTerm]; push_cast; ring
    rw [hdt, ← heq]
    let z_j : ℂ := ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
      ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t
    change (((Real.exp E : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹)⁻¹ * (((Real.exp E : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * z_j)) = z_j
    rw [← mul_assoc ((Real.exp E : ℝ) : ℂ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  -- Combine `e^E * I_tot - weightedConvK = ∑' j, diffTerm j`
  have hsub_eq : ((Real.exp E : ℝ) : ℂ) * I_tot - weightedConvK hΩ hS hψ h s₀ (E / h) = ∑' j, diffTerm j := by
    dsimp only [I_tot]; unfold weightedConvK
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsumm_tot.mul_left _ |>.mul_left _).tsum_sub hsumm_K]
    congr 1; ext j
    rw [hterm_eval j]; dsimp only [diffTerm]; push_cast; ring
  rw [hsub_eq]
  -- Bound `∑' j, ‖diffTerm j‖` by splitting into `h² μ_j ≤ 3` and `h² μ_j > 3`
  have htsum_far : (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
      C_tail * B * (2 : ℝ) ^ (d + 3) * h ^ (-(d : ℝ)) := by
    have hpt_far : ∀ j : ℕ,
        (if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
        (2 : ℝ) ^ (d + 2) * (if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) := fun j => by
      by_cases hlow : h ^ 2 * S.μ j ≤ 3
      · simp only [hlow, not_true_eq_false, ↓reduceIte]; split_ifs <;> positivity
      · simp only [hlow, not_false_eq_true, ↓reduceIte]; push Not at hlow
        have h3h : 3 / h < h * S.μ j := (div_lt_iff₀ hh).mpr (by nlinarith)
        have h1h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
        have hsub1 : 2 / h < h * S.μ j - 1 / h := by
          have : 3 / h = 2 / h + 1 / h := by ring
          linarith
        have hgt1 : 1 / (8 * h) < |1 / h - h * S.μ j| := by
          have hneg1 : 1 / h - h * S.μ j < 0 := by
            have : (0 : ℝ) < 2 / h := by positivity
            linarith
          rw [abs_of_neg hneg1]
          have h8 : 1 / (8 * h) < 2 / h := by
            rw [show 1 / (8 * h) = (1 / 8) * (1 / h) by ring, show 2 / h = 2 * (1 / h) by ring]
            linarith
          linarith
        rw [ite_eq_left_iff.mpr (fun hnot => (hnot hgt1).elim), one_mul, one_div]
        have hcomp : 1 + |1 / h - h * S.μ j| ≤ 2 * (1 + |E / h - h * S.μ j|) := by
          have hEh : E / h ≤ 2 / h := div_le_div_of_nonneg_right hE.2 hh.le
          have h2h : (0 : ℝ) < 2 / h := by positivity
          have h2 : 1 / h < h * S.μ j - E / h := by
            have : 3 / h = 2 / h + 1 / h := by ring
            linarith
          have h3 : (E - 1) / h ≤ 1 / h := div_le_div_of_nonneg_right (by linarith [hE.2]) hh.le
          have hneg1 : 1 / h - h * S.μ j < 0 := by linarith
          have hneg2 : E / h - h * S.μ j < 0 := by linarith
          rw [abs_of_neg hneg1, abs_of_neg hneg2]
          have hrel : -(1 / h - h * S.μ j) = -(E / h - h * S.μ j) + (E - 1) / h := by ring
          linarith
        have hpow := pow_le_pow_left₀ (by positivity) hcomp (d + 2)
        rw [mul_pow] at hpow
        have hinv := inv_anti₀ (by positivity) hpow
        rw [mul_inv] at hinv
        calc ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹
            = (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ (d + 2))⁻¹ * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) := by
              field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) (d + 2)).ne']
          _ ≤ (2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
    have hs1 : Summable (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) :=
      hsumm_invE.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by split_ifs <;> first | exact le_rfl | positivity)
    have hs2 : Summable (fun j : ℕ => if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) :=
      (hsumm_inv (1 / h) (by positivity)).of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by dsimp only [d]; split_ifs <;> first | exact le_rfl | positivity)
    refine (hs1.tsum_le_tsum hpt_far (hs2.mul_left _)).trans ?_
    rw [tsum_mul_left]
    have htb : (∑' j : ℕ, if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) ≤
        C_tail * B * h ^ 2 := by
      dsimp only [d]; simpa [one_mul, one_pow, div_one] using htail_bd
    have htb2 : C_tail * B * h ^ 2 ≤ 2 * C_tail * B * h ^ (-(d : ℝ)) := by
      have h2_le : h ^ 2 ≤ h ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast h 2]
        exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
      have hCB : 0 < C_tail * B := mul_pos hCtail_pos hB_pos
      nlinarith [h2_le, hCB, Real.rpow_pos_of_pos hh (-(d : ℝ))]
    calc (2 : ℝ) ^ (d + 2) * (∑' j : ℕ, _)
        ≤ (2 : ℝ) ^ (d + 2) * (2 * C_tail * B * h ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left (htb.trans htb2) (by positivity)
      _ = C_tail * B * (2 : ℝ) ^ (d + 3) * h ^ (-(d : ℝ)) := by rw [pow_succ]; ring
  have hs_near : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3 else 0) :=
    summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
      have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle)
      simp [hnot]
  have hs_far : Summable (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then
      M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) :=
    (hsumm_invE.mul_left (M_ψ * 6 * K_s0 * h ^ 3)).of_nonneg_of_le (fun j => by split_ifs <;> positivity)
      (fun j => by split_ifs <;> first | exact le_rfl | positivity)
  have hnorm_le : ‖∑' j, diffTerm j‖ ≤
      (∑' j : ℕ, if h ^ 2 * S.μ j ≤ 3 then M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3 else 0) +
      (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then
        M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) := by
    rw [← hs_near.tsum_add hs_far]
    refine (norm_tsum_le_tsum_norm hsumm_diff.norm).trans
      (hsumm_diff.norm.tsum_le_tsum (fun j => (hdiff_pt j).trans (by by_cases h : h ^ 2 * S.μ j ≤ 3 <;> simp [h]))
        (hs_near.add hs_far))
  have hnear_eval : (∑' j : ℕ, if h ^ 2 * S.μ j ≤ 3 then M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3 else 0) ≤
      C_near * h ^ ((3 : ℝ) - (d : ℝ)) := by
    rw [tsum_eq_sum (s := hfin_low.toFinset) fun j hj => by
      have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]]
    have hsum_eq : (∑ j ∈ hfin_low.toFinset, if h ^ 2 * S.μ j ≤ 3 then M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3 else 0) =
        (hfin_low.toFinset.card : ℝ) * (M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3) := by
      rw [Finset.sum_congr rfl (g := fun _ => M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3) fun j hj => by
        have hm : h ^ 2 * S.μ j ≤ 3 := Set.mem_ofPred.mp (hfin_low.mem_toFinset.mp hj)
        simp [hm], Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, ← Set.ncard_eq_toFinset_card _ hfin_low]
    have hpow_comb : (4 / h) ^ d * h ^ 3 = (4 : ℝ) ^ d * h ^ ((3 : ℝ) - (d : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast h d, ← Real.rpow_neg hh.le,
        ← Real.rpow_natCast h 3]
      calc (4 : ℝ) ^ d * h ^ (-(d : ℝ)) * h ^ ((3 : ℕ) : ℝ)
          = (4 : ℝ) ^ d * (h ^ ((3 : ℕ) : ℝ) * h ^ (-(d : ℝ))) := by ring
        _ = (4 : ℝ) ^ d * h ^ ((3 : ℝ) - (d : ℝ)) := by
            rw [← Real.rpow_add hh, Nat.cast_ofNat, sub_eq_add_neg]
    calc (({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).ncard : ℝ) * (M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3)
        ≤ (B * (4 / h) ^ d) * (M_ψ * (Real.exp 2 / 6) * K_s0 * h ^ 3) :=
          mul_le_mul_of_nonneg_right hncard_low (by positivity)
      _ = M_ψ * (Real.exp 2 / 6) * K_s0 * B * ((4 / h) ^ d * h ^ 3) := by ring
      _ = C_near * h ^ ((3 : ℝ) - (d : ℝ)) := by rw [hpow_comb]; dsimp only [C_near]; ring
  have hfar_eval : (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then
      M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
      C_far * h ^ ((3 : ℝ) - (d : ℝ)) := by
    have hrew : (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then
          M_ψ * 6 * K_s0 * h ^ 3 * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) =
        fun j => (M_ψ * 6 * K_s0 * h ^ 3) * (if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) := by
      ext j; split_ifs <;> ring
    rw [hrew, tsum_mul_left]
    have hpow_comb : h ^ 3 * h ^ (-(d : ℝ)) = h ^ ((3 : ℝ) - (d : ℝ)) := by
      rw [← Real.rpow_natCast h 3, ← Real.rpow_add hh, Nat.cast_ofNat, sub_eq_add_neg]
    calc (M_ψ * 6 * K_s0 * h ^ 3) * (∑' j : ℕ, _)
        ≤ (M_ψ * 6 * K_s0 * h ^ 3) * (C_tail * B * (2 : ℝ) ^ (d + 3) * h ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum_far (by positivity)
      _ = C_far * (h ^ 3 * h ^ (-(d : ℝ))) := by dsimp only [C_far]; ring
      _ = C_far * h ^ ((3 : ℝ) - (d : ℝ)) := by rw [hpow_comb]
  have h3_le_52 : h ^ ((3 : ℝ) - (d : ℝ)) ≤ h ^ ((5 / 2 : ℝ) - (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  refine hnorm_le.trans ?_
  calc _ ≤ C_near * h ^ ((3 : ℝ) - (d : ℝ)) + C_far * h ^ ((3 : ℝ) - (d : ℝ)) :=
        add_le_add hnear_eval hfar_eval
    _ = (C_near + C_far) * h ^ ((3 : ℝ) - (d : ℝ)) := by ring
    _ ≤ (C_near + C_far) * h ^ ((5 / 2 : ℝ) - (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h3_le_52 (by dsimp only [C_near, C_far]; positivity)
    _ ≤ (C_near + C_far + 1) * h ^ ((5 / 2 : ℝ) - (d : ℝ)) := by
        nlinarith [Real.rpow_pos_of_pos hh ((5 / 2 : ℝ) - (d : ℝ))]

/-! ## Section 4: Main Wiring Theorem — Complex Heat Trace + Punctured Wave Decay → Weighted Density -/

/-- **P1-4 Density Wiring Theorem**:
Combining:
1. `R10DynHeatMain.exists_complex_heat_trace_expansion` (`|t| ≤ h^{1-ε}`, UNCONDITIONAL),
2. `GammaFourier.shortTime_model_integral_approx` + `four_pi_rpow_div_gamma` + `boundary_four_pi_rpow_div_gamma` (UNCONDITIONAL),
3. `R10DynWaveConv.med_time_energy_cutoff_error_band` (`h^{1-ε} ≤ |t| ≤ s₀` off-band decay, UNCONDITIONAL),
4. `weighted_damped_trace_vs_convK` (`fourier_dampedWin_eq` + `heat_damp_cubic_remainder`, UNCONDITIONAL), and
5. `ShortTimePuncturedWaveDecay` (local punctured-window non-return wave-trace bound),

derives `WeightedDensityExpansion hΩ hD hS hψ` with error `O(h^{5/2 - d})` uniformly on `E ∈ [1/2, 2]`! -/
theorem weighted_density_of_punctured_wave_decay (hpunc : ShortTimePuncturedWaveDecay)
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    WeightedDensityExpansion hΩ hD hS hψ := by
  have hn1 : 1 ≤ n := by have := hΩ.1; omega
  obtain ⟨s₀, ε, h₀_p, C_p, hs₀, hε, hε_le, hh0_p, hCp_pos, hpunc_bd⟩ :=
    hpunc n Ω D S hΩ hD hS ψ hψ
  have hε_14 : ε ≤ 1 / 4 := by
    have h6 : (6 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 6 n
    nlinarith
  have h3ε_le : 3 * ε ≤ 1 / 2 := by
    have h6 : (6 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 6 n
    nlinarith
  -- Gather all 5 unconditional analytic inputs
  obtain ⟨h₀_ht, C_ht, hh0_ht, hCht_pos, hht_exp⟩ :=
    exists_complex_heat_trace_expansion hΩ hD hS hψ hε hε_le
  obtain ⟨C_m1, hCm1_pos, hm1_bd⟩ :=
    shortTime_model_integral_approx (n + 1) (by omega) hs₀ hε h3ε_le
  obtain ⟨C_m2, hCm2_pos, hm2_bd⟩ :=
    shortTime_model_integral_approx n hn1 hs₀ hε h3ε_le
  obtain ⟨C_off, hCoff_pos, hoff_bd⟩ :=
    med_time_energy_cutoff_error_band hΩ hD hS hψ hs₀ hε hε_14 3
  obtain ⟨C_damp, hCdamp_pos, hdamp_bd⟩ :=
    weighted_damped_trace_vs_convK hΩ hD hS hψ hs₀
  obtain ⟨M_dw, hMdw_pos, hMdw⟩ := exists_dampedWin_deriv_bound hs₀ 0
  obtain ⟨M_ψ, hMψ_nn, hMψ⟩ := exists_norm_weightedCoeff_le hΩ hS hψ
  obtain ⟨C_exp, hCexp_pos, hexp_sum⟩ := summable_and_tsum_exp_neg_sq_mul hΩ hD hS
  let h₀ : ℝ := min 1 (min h₀_p h₀_ht)
  have hh0_pos : 0 < h₀ := lt_min one_pos (lt_min hh0_p hh0_ht)
  let V_n : ℝ := ‖weightedVol Ω ψ‖
  let S_n : ℝ := ‖weightedSurf Ω D ψ‖
  let C_tot : ℝ := C_damp + Real.exp 2 * (2 * M_dw * C_ht + C_m1 * V_n + (1 / 4) * C_m2 * S_n + C_off + C_p) + 1
  refine ⟨s₀, h₀, C_tot, hs₀, hh0_pos, by dsimp only [C_tot]; positivity, fun {h E} hh hh₀ hE => ?_⟩
  have hh1 : h ≤ 1 := hh₀.trans (min_le_left _ _)
  have hhp : h ≤ h₀_p := hh₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhht : h ≤ h₀_ht := hh₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE_14 : E ∈ Icc (1 / 4 : ℝ) 2 := ⟨by linarith [hE.1], hE.2⟩
  let T₁ : ℝ := h ^ (1 - ε)
  have hT1_pos : 0 < T₁ := Real.rpow_pos_of_pos hh (1 - ε)
  let χ_sm : ℝ → ℂ := fun t => ((hsCutoff (t / T₁) : ℝ) : ℂ) * dampedWin s₀ h t
  let χ_med : ℝ → ℂ := fun t => ((1 - hsCutoff (t / T₁) : ℝ) : ℂ) * dampedWin s₀ h t
  let I_tot : ℂ :=
    (2 * Real.pi : ℂ)⁻¹ *
      ∑' j : ℕ, ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t
  let I_sm : ℂ :=
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
        (∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j *
          weightedCoeff hΩ hS hψ j)
  let I_off : ℂ :=
    (2 * Real.pi : ℂ)⁻¹ *
      ∑' j : ℕ, (1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)) *
        ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t
  let I_punc : ℂ := puncturedBandWaveTrace hΩ hS hψ s₀ ε h E
  -- Step 1: Exact Fubini decomposition `I_tot = I_sm + I_off + I_punc`!
  have hI_decomp : I_tot = I_sm + I_off + I_punc := by
    obtain ⟨hsumm_e, _⟩ := hexp_sum hh hh1
    have hdw_cont : Continuous (dampedWin s₀ h) := by
      have hf : ContDiff ℝ ∞ (fun r : ℝ => kHat (r / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
      have hd1 : Continuous (deriv (fun r : ℝ => kHat (r / s₀))) := by
        have h : deriv (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
        rw [h]; exact ((hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
      have hd2 : Continuous (iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀))) := by
        have h1 : ContDiff ℝ ∞ (deriv (fun r : ℝ => kHat (r / s₀))) := by
          have h : deriv (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
          rw [h]; exact (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
        have h2 : iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (deriv (fun r => kHat (r / s₀))) x 1 := by
          ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
        rw [h2]; exact ((h1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
      unfold dampedWin
      exact ((Complex.continuous_ofReal.comp hf.continuous).sub (continuous_const.mul (Complex.continuous_ofReal.comp hd1))).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hd2))
    have hdw_cs : HasCompactSupport (dampedWin s₀ h) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -s₀) (b := s₀)) fun t ht => by
        by_contra hnot
        have hge : s₀ ≤ |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (dampedWin_eq_zero_of_abs_ge hs₀ h hge)
    have hχsm_cont : Continuous χ_sm :=
      (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_id.div_const T₁))).mul hdw_cont
    have hχmed_cont : Continuous χ_med :=
      (Complex.continuous_ofReal.comp (continuous_const.sub (hsCutoff_contDiff.continuous.comp (continuous_id.div_const T₁)))).mul hdw_cont
    have hχsm_cs : HasCompactSupport χ_sm := hdw_cs.mul_left
    have hχmed_cs : HasCompactSupport χ_med := hdw_cs.mul_left
    have hdw_bd0 : ∀ t : ℝ, ‖dampedWin s₀ h t‖ ≤ M_dw := fun t => by
      simpa [iteratedDeriv_zero] using hMdw hh hh1 t
    -- Swap `∫_t` and `∑' j` in `I_sm` via `integral_tsum`
    have hIsm_swap : I_sm = (2 * Real.pi : ℂ)⁻¹ *
        ∑' j : ℕ, ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_sm t := by
      dsimp only [I_sm]; congr 1
      let F : ℕ → ℝ → ℂ := fun j t =>
        Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
          (cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j)
      have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) volume := fun j => by
        have hc : Continuous (F j) :=
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.mul continuous_const |>.div_const h)))).mul hχsm_cont).mul
            ((Complex.continuous_exp.comp ((continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).neg.mul continuous_const)).mul
              continuous_const)
        exact hc.aestronglyMeasurable
      have hF_norm_le : ∀ j t, ‖F j t‖ ≤
          ((Icc (-s₀) s₀).indicator (fun _ : ℝ => M_dw * M_ψ) t) * Real.exp (-h ^ 2 * S.μ j) := fun j t => by
        dsimp only [F, χ_sm]
        by_cases ht : t ∈ Icc (-s₀) s₀
        · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, norm_mul, norm_mul,
            show Complex.I * ((t * E / h : ℝ) : ℂ) = ((t * E / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (hsCutoff_nonneg _), norm_cHeatMul]
          have hre : (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)).re = h ^ 2 := by
            rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im]; ring
          rw [hre]
          calc hsCutoff (t / T₁) * ‖dampedWin s₀ h t‖ * (Real.exp (-h ^ 2 * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖)
              ≤ 1 * M_dw * (Real.exp (-h ^ 2 * S.μ j) * M_ψ) := by
                refine mul_le_mul (mul_le_mul (hsCutoff_le_one _) (hdw_bd0 t) (norm_nonneg _) zero_le_one)
                  (mul_le_mul_of_nonneg_left (hMψ j) (Real.exp_pos _).le) (by positivity) (by positivity)
            _ = M_dw * M_ψ * Real.exp (-h ^ 2 * S.μ j) := by ring
        · rw [Set.indicator_of_notMem ht, zero_mul]
          have hge : s₀ ≤ |t| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [dampedWin_eq_zero_of_abs_ge hs₀ h hge, mul_zero, mul_zero, zero_mul, norm_zero]
      have hlint : ∑' j : ℕ, ∫⁻ t : ℝ, ‖F j t‖ₑ ∂volume ≠ ⊤ := by
        have hdom_le : ∀ j : ℕ, (∫⁻ t : ℝ, ‖F j t‖ₑ ∂volume) ≤
            ENNReal.ofReal (2 * s₀ * M_dw * M_ψ * Real.exp (-h ^ 2 * S.μ j)) := fun j => by
          have h1 : (∫⁻ t : ℝ, ‖F j t‖ₑ ∂volume) ≤
              ∫⁻ t : ℝ, ENNReal.ofReal (((Icc (-s₀) s₀).indicator (fun _ : ℝ => M_dw * M_ψ) t) * Real.exp (-h ^ 2 * S.μ j)) ∂volume :=
            lintegral_mono fun t => by
              have he : ‖F j t‖ₑ = ENNReal.ofReal ‖F j t‖ := by
                rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
              rw [he]; exact ENNReal.ofReal_le_ofReal (hF_norm_le j t)
          refine h1.trans_eq ?_
          have hrew : (fun t : ℝ => ENNReal.ofReal (((Icc (-s₀) s₀).indicator (fun _ : ℝ => M_dw * M_ψ) t) * Real.exp (-h ^ 2 * S.μ j))) =
              (Icc (-s₀) s₀).indicator (fun _ => ENNReal.ofReal (M_dw * M_ψ * Real.exp (-h ^ 2 * S.μ j))) := by
            ext t; by_cases ht : t ∈ Icc (-s₀) s₀ <;> simp [ht]
          rw [hrew, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hsum_ne : (∑' j : ℕ, ENNReal.ofReal (2 * s₀ * M_dw * M_ψ * Real.exp (-h ^ 2 * S.μ j))) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsumm_e.mul_left _)]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hsum_ne (tsum_le_tsum hdom_le)
      have hswap := MeasureTheory.integral_tsum hF_meas hlint
      have hlhs : (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            (∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j *
              weightedCoeff hΩ hS hψ j)) = ∫ t : ℝ, ∑' j : ℕ, F j t := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [F]; rw [← tsum_mul_left]
      rw [hlhs, hswap]
      congr 1; ext j
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [F, cHeatMul]
      have hexp : Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
            Complex.exp (-(((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) * (S.μ j : ℂ)) =
          ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hh.ne']; ring
      calc Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            (Complex.exp (-(((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) * (S.μ j : ℂ)) * weightedCoeff hΩ hS hψ j)
          = (Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
              Complex.exp (-(((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) * (S.μ j : ℂ))) *
              weightedCoeff hΩ hS hψ j * χ_sm t := by ring
        _ = ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
              (Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_sm t) := by rw [hexp]; ring
    -- Summability of the 3 pieces in `j` (each bounded by `2 * s₀ * M_dw * M_ψ * exp(-h² μ_j)`)
    have hbd_int : ∀ (φ : ℝ → ℂ) (Bφ : ℝ), 0 ≤ Bφ → (∀ t, ‖φ t‖ ≤ (Icc (-s₀) s₀).indicator (fun _ => Bφ) t) →
        Continuous φ → ∀ j : ℕ,
        ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * φ t‖ ≤ 2 * s₀ * Bφ := fun φ Bφ hBφ hφ hφc j => by
      have hdom : Integrable ((Icc (-s₀) s₀).indicator (fun _ : ℝ => Bφ)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hi : Integrable (fun t => ‖Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * φ t‖) volume := by
        refine hdom.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const |>.div_const h)))).mul hφc).norm.aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
          show Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ) = ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hφ t
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hi hdom fun t => by
        rw [norm_mul, show Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ) = ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hφ t).trans_eq ?_)
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    have hχsm_ind : ∀ t, ‖χ_sm t‖ ≤ (Icc (-s₀) s₀).indicator (fun _ => M_dw) t := fun t => by
      dsimp only [χ_sm]
      by_cases ht : t ∈ Icc (-s₀) s₀
      · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsCutoff_nonneg _)]
        exact (mul_le_mul (hsCutoff_le_one _) (hdw_bd0 t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [Set.indicator_of_notMem ht]
        have hge : s₀ ≤ |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [dampedWin_eq_zero_of_abs_ge hs₀ h hge, mul_zero, norm_zero]
    have hχmed_ind : ∀ t, ‖χ_med t‖ ≤ (Icc (-s₀) s₀).indicator (fun _ => M_dw) t := fun t => by
      dsimp only [χ_med]
      by_cases ht : t ∈ Icc (-s₀) s₀
      · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (hsCutoff_le_one _))]
        exact (mul_le_mul (by linarith [hsCutoff_nonneg (t / T₁)]) (hdw_bd0 t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [Set.indicator_of_notMem ht]
        have hge : s₀ ≤ |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [dampedWin_eq_zero_of_abs_ge hs₀ h hge, mul_zero, norm_zero]
    have hs_sm : Summable (fun j : ℕ => ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_sm t) :=
      Summable.of_norm_bounded (hsumm_e.mul_left (M_ψ * (2 * s₀ * M_dw))) fun j => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-h ^ 2 * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖ * ‖∫ t, _‖
            ≤ Real.exp (-h ^ 2 * S.μ j) * M_ψ * (2 * s₀ * M_dw) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMψ j) (Real.exp_pos _).le)
                (hbd_int χ_sm M_dw hMdw_pos.le hχsm_ind hχsm_cont j) (norm_nonneg _) (by positivity)
          _ = M_ψ * (2 * s₀ * M_dw) * Real.exp (-h ^ 2 * S.μ j) := by ring
    have hs_off : Summable (fun j : ℕ => (1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)) *
        ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t) :=
      Summable.of_norm_bounded (hsumm_e.mul_left (M_ψ * (2 * s₀ * M_dw))) fun j => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1e : ‖(1 : ℂ) - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [show (1 : ℂ) - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ) = ((1 - energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (energyWinBand_le_one _))]
          linarith [energyWinBand_nonneg (h ^ 2 * S.μ j / E)]
        calc ‖1 - _‖ * Real.exp (-h ^ 2 * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖ * ‖∫ t, _‖
            ≤ 1 * Real.exp (-h ^ 2 * S.μ j) * M_ψ * (2 * s₀ * M_dw) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h1e (Real.exp_pos _).le) (hMψ j) (norm_nonneg _) (by positivity))
                (hbd_int χ_med M_dw hMdw_pos.le hχmed_ind hχmed_cont j) (norm_nonneg _) (by positivity)
          _ = M_ψ * (2 * s₀ * M_dw) * Real.exp (-h ^ 2 * S.μ j) := by ring
    have hs_punc : Summable (fun j : ℕ => ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ) *
        ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j *
        ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t) :=
      Summable.of_norm_bounded (hsumm_e.mul_left (M_ψ * (2 * s₀ * M_dw))) fun j => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (energyWinBand_nonneg _),
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc energyWinBand _ * Real.exp (-h ^ 2 * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖ * ‖∫ t, _‖
            ≤ 1 * Real.exp (-h ^ 2 * S.μ j) * M_ψ * (2 * s₀ * M_dw) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (energyWinBand_le_one _) (Real.exp_pos _).le) (hMψ j) (norm_nonneg _) (by positivity))
                (hbd_int χ_med M_dw hMdw_pos.le hχmed_ind hχmed_cont j) (norm_nonneg _) (by positivity)
          _ = M_ψ * (2 * s₀ * M_dw) * Real.exp (-h ^ 2 * S.μ j) := by ring
    rw [hIsm_swap]
    dsimp only [I_tot, I_off, I_punc, puncturedBandWaveTrace]
    rw [← mul_add, ← mul_add, ← hs_sm.tsum_add hs_off, ← (hs_sm.add hs_off).tsum_add hs_punc]
    congr 1; congr 1; ext j
    have hi_sm : Integrable (fun t => Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_sm t) volume :=
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const |>.div_const h)))).mul hχsm_cont).integrable_of_hasCompactSupport hχsm_cs.mul_left
    have hi_med : Integrable (fun t => Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t) volume :=
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const |>.div_const h)))).mul hχmed_cont).integrable_of_hasCompactSupport hχmed_cs.mul_left
    have hchi_sum : (∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * dampedWin s₀ h t) =
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_sm t) +
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t) := by
      rw [← integral_add hi_sm hi_med]; congr 1; ext t; dsimp only [χ_sm, χ_med]; push_cast; ring
    rw [hchi_sum]; ring
  -- Step 2: Evaluate `I_sm` against bulk + boundary model integrals using `exists_complex_heat_trace_expansion`!
  let M_bulk : ℂ := (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * ((hsCutoff (t / T₁) : ℝ) : ℂ) *
      dampedWin s₀ h t * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2)
  let M_bdry : ℂ := (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * ((hsCutoff (t / T₁) : ℝ) : ℂ) *
      dampedWin s₀ h t * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2)
  have hIsm_model : ‖I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)‖ ≤
      2 * M_dw * C_ht * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    let errF : ℝ → ℂ := fun t =>
      (∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j) -
        ((4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2) * weightedVol Ω ψ +
         (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2) * weightedSurf Ω D ψ)
    have hIsm_sub : I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t * errF t := by
      -- Integrability of the three pieces (compactly supported on `|t| ≤ T₁`)
      have hcs_t : HasCompactSupport (fun t : ℝ => hsCutoff (t / T₁)) := by
        have h1 := hsCutoff_hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ T₁⁻¹ (inv_ne_zero hT1_pos.ne'))
        simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using h1
      have hdw_cont : Continuous (dampedWin s₀ h) := by
        have hf : ContDiff ℝ ∞ (fun r : ℝ => kHat (r / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
        have hd1 : Continuous (deriv (fun r : ℝ => kHat (r / s₀))) := by
          have h : deriv (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
          rw [h]; exact ((hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
        have hd2 : Continuous (iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀))) := by
          have h1 : ContDiff ℝ ∞ (deriv (fun r : ℝ => kHat (r / s₀))) := by
            have h : deriv (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
            rw [h]; exact (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
          have h2 : iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (deriv (fun r => kHat (r / s₀))) x 1 := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
          rw [h2]; exact ((h1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
        unfold dampedWin
        exact ((Complex.continuous_ofReal.comp hf.continuous).sub (continuous_const.mul (Complex.continuous_ofReal.comp hd1))).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp hd2))
      have hχsm_cont : Continuous χ_sm :=
        (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_id.div_const T₁))).mul hdw_cont
      have hχsm_cs : HasCompactSupport χ_sm := (hcs_t.comp_left Complex.ofReal_zero).mul_right
      have hpow_c : ∀ m : ℕ, Continuous (fun t : ℝ =>
          (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) := fun m =>
        (continuous_const.mul (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const))))).cpow continuous_const fun t => Or.inl (by
            change (0 : ℝ) < (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))).re
            have hre : (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))).re = 4 * Real.pi * h ^ 2 := by
              rw [Complex.mul_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
              simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
              ring
            rw [hre]; positivity)
      have hi_mb : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
          ((4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2) * weightedVol Ω ψ)) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const |>.div_const h)))).mul hχsm_cont).mul
          ((hpow_c (n + 1)).mul continuous_const)).integrable_of_hasCompactSupport ((hχsm_cs.mul_left).mul_right)
      have hi_ms : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
          ((1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2) * weightedSurf Ω D ψ)) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const |>.div_const h)))).mul hχsm_cont).mul
          ((continuous_const.mul (hpow_c n)).mul continuous_const)).integrable_of_hasCompactSupport ((hχsm_cs.mul_left).mul_right)
      have hi_tr : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
          (∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j)) volume := by
        obtain ⟨hsumm_e, _⟩ := hexp_sum hh hh1
        have hdom : Integrable ((Icc (-T₁) T₁).indicator (fun _ : ℝ => M_dw * M_ψ * ∑' j, Real.exp (-h ^ 2 * S.μ j))) volume :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
        · have hm_tr : AEStronglyMeasurable (fun t : ℝ => ∑' j : ℕ,
              cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j) volume :=
            (Measurable.aestronglyMeasurable <| Measurable.tsum fun j =>
              ((Complex.continuous_exp.comp ((continuous_const.add (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).neg.mul continuous_const)).mul
                continuous_const).measurable)
          exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.mul continuous_const |>.div_const h)))).mul hχsm_cont).aestronglyMeasurable.mul hm_tr
        · by_cases ht : t ∈ Icc (-T₁) T₁
          · rw [Set.indicator_of_mem ht, norm_mul, norm_mul,
              show Complex.I * ((t * E / h : ℝ) : ℂ) = ((t * E / h : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            have hχ_bd : ‖χ_sm t‖ ≤ M_dw := by
              dsimp only [χ_sm]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsCutoff_nonneg _)]
              exact (mul_le_mul (hsCutoff_le_one _) (by simpa [iteratedDeriv_zero] using hMdw hh hh1 t)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            have hre_h2 : (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)).re = h ^ 2 := by
              rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                Complex.ofReal_im]; ring
            have hts_bd : ‖∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j‖ ≤
                M_ψ * ∑' j, Real.exp (-h ^ 2 * S.μ j) := by
              have hs_j : Summable (fun j => ‖cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j‖) :=
                Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
                  rw [norm_mul, norm_cHeatMul, hre_h2]
                  exact (mul_le_mul_of_nonneg_left (hMψ j) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
                  (hsumm_e.mul_left M_ψ)
              refine (norm_tsum_le_tsum_norm hs_j).trans ?_
              rw [← tsum_mul_left]
              exact hs_j.tsum_le_tsum (fun j => by
                rw [norm_mul, norm_cHeatMul, hre_h2]
                exact (mul_le_mul_of_nonneg_left (hMψ j) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
                (hsumm_e.mul_left M_ψ)
            calc ‖χ_sm t‖ * ‖∑' j, _‖ ≤ M_dw * (M_ψ * ∑' j, Real.exp (-h ^ 2 * S.μ j)) :=
                  mul_le_mul hχ_bd hts_bd (norm_nonneg _) hMdw_pos.le
              _ = M_dw * M_ψ * ∑' j, Real.exp (-h ^ 2 * S.μ j) := by ring
          · rw [Set.indicator_of_notMem ht]
            have hge : 1 ≤ |t / T₁| := by
              rw [abs_div, abs_of_pos hT1_pos, one_le_div hT1_pos]
              rw [mem_Icc, not_and_or, not_le, not_le] at ht
              rcases ht with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            dsimp only [χ_sm]; rw [hsCutoff_eq_zero_of_abs_ge hge, Complex.ofReal_zero, zero_mul, mul_zero, zero_mul, norm_zero]
      dsimp only [I_sm, M_bulk, M_bdry, errF]
      have hi_mbs : Integrable (fun t : ℝ =>
          Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            ((4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2) * weightedVol Ω ψ) +
          Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            ((1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2) * weightedSurf Ω D ψ)) volume :=
        hi_mb.add hi_ms
      have h1 : (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
          ((∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j) -
            ((4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2) * weightedVol Ω ψ +
             (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2) * weightedSurf Ω D ψ))) =
          (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            (∑' j : ℕ, cHeatMul S (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)) j * weightedCoeff hΩ hS hψ j)) -
          ((∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            ((4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2) * weightedVol Ω ψ)) +
           (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            ((1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2) * weightedSurf Ω D ψ))) := by
        rw [← integral_add hi_mb hi_ms, ← integral_sub hi_tr hi_mbs]
        congr 1; ext t; ring
      rw [h1]
      have hmb_eq : (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            ((4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2) * weightedVol Ω ψ)) =
          (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * ((hsCutoff (t / T₁) : ℝ) : ℂ) *
            dampedWin s₀ h t * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((n + 1 : ℕ) : ℂ) / 2)) *
            weightedVol Ω ψ := by
        rw [← integral_mul_const]; congr 1; ext t; dsimp only [χ_sm]; ring
      have hms_eq : (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t *
            ((1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2) * weightedSurf Ω D ψ)) =
          (1 / 4 : ℂ) * (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * ((hsCutoff (t / T₁) : ℝ) : ℂ) *
            dampedWin s₀ h t * (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-(n : ℂ) / 2)) *
            weightedSurf Ω D ψ := by
        rw [← integral_const_mul, ← integral_mul_const]; congr 1; ext t; dsimp only [χ_sm]; ring
      rw [hmb_eq, hms_eq]; ring
    rw [hIsm_sub, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    let B_err : ℝ := M_dw * C_ht * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ))
    have hpt_err : ∀ t : ℝ, ‖Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t * errF t‖ ≤
        (Icc (-T₁) T₁).indicator (fun _ => B_err) t := fun t => by
      by_cases ht : t ∈ Icc (-T₁) T₁
      · rw [Set.indicator_of_mem ht, norm_mul, norm_mul,
          show Complex.I * ((t * E / h : ℝ) : ℂ) = ((t * E / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        have ht_abs : |t| ≤ T₁ := abs_le.mpr ht
        have hχ_bd : ‖χ_sm t‖ ≤ M_dw := by
          dsimp only [χ_sm]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsCutoff_nonneg _)]
          exact (mul_le_mul (hsCutoff_le_one _) (by simpa [iteratedDeriv_zero] using hMdw hh hh1 t)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have herr_bd : ‖errF t‖ ≤ C_ht * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
          simpa only [errF, weightedCoeff, weightedVol, weightedSurf] using hht_exp hh hhht ht_abs
        calc ‖χ_sm t‖ * ‖errF t‖ ≤ M_dw * (C_ht * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul hχ_bd herr_bd (norm_nonneg _) hMdw_pos.le
          _ = B_err := by dsimp only [B_err]; ring
      · rw [Set.indicator_of_notMem ht]
        have hge : 1 ≤ |t / T₁| := by
          rw [abs_div, abs_of_pos hT1_pos, one_le_div hT1_pos]
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        dsimp only [χ_sm]; rw [hsCutoff_eq_zero_of_abs_ge hge, Complex.ofReal_zero, zero_mul, mul_zero, zero_mul, norm_zero]
    have hdom_err : Integrable ((Icc (-T₁) T₁).indicator (fun _ : ℝ => B_err)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hi_err : Integrable (fun t => ‖Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t * errF t‖) volume := by
      refine hdom_err.mono' ?_ (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_err t)
      have hdw_cont : Continuous (dampedWin s₀ h) := by
        have hf : ContDiff ℝ ∞ (fun r : ℝ => kHat (r / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
        have hd1 : Continuous (deriv (fun r : ℝ => kHat (r / s₀))) := by
          have h : deriv (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
          rw [h]; exact ((hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
        have hd2 : Continuous (iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀))) := by
          have h1 : ContDiff ℝ ∞ (deriv (fun r : ℝ => kHat (r / s₀))) := by
            have h : deriv (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
            rw [h]; exact (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
          have h2 : iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀)) = fun x => fderiv ℝ (deriv (fun r => kHat (r / s₀))) x 1 := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
          rw [h2]; exact ((h1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
        unfold dampedWin
        exact ((Complex.continuous_ofReal.comp hf.continuous).sub (continuous_const.mul (Complex.continuous_ofReal.comp hd1))).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp hd2))
      have hχsm_cont : Continuous χ_sm :=
        (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_id.div_const T₁))).mul hdw_cont
      have hpow_c : ∀ m : ℕ, Continuous (fun t : ℝ =>
          (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) := fun m =>
        (continuous_const.mul (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const))))).cpow continuous_const fun t => Or.inl (by
            change (0 : ℝ) < (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))).re
            have hre : (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))).re = 4 * Real.pi * h ^ 2 := by
              rw [Complex.mul_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
              simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
              ring
            rw [hre]; positivity)
      have hm_err : AEStronglyMeasurable errF volume :=
        (Measurable.aestronglyMeasurable <| Measurable.tsum fun j =>
          ((Complex.continuous_exp.comp ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).neg.mul continuous_const)).mul
            continuous_const).measurable).sub
          (((hpow_c (n + 1)).mul continuous_const).add ((continuous_const.mul (hpow_c n)).mul continuous_const)).aestronglyMeasurable
      exact (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const |>.div_const h)))).mul hχsm_cont).aestronglyMeasurable.mul hm_err).norm
    have hint_le : ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) * χ_sm t * errF t‖ ≤
        2 * M_dw * C_ht * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hi_err hdom_err hpt_err).trans ?_)
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      dsimp only [T₁, B_err]
      have hpow_add : h ^ (1 - ε) * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)) =
          h ^ ((29 / 10 : ℝ) - ε - ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      have hpow_le : h ^ ((29 / 10 : ℝ) - ε - ((n + 1 : ℕ) : ℝ)) ≤ h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
      calc (h ^ (1 - ε) - -h ^ (1 - ε)) * (M_dw * C_ht * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)))
          = 2 * M_dw * C_ht * (h ^ (1 - ε) * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ))) := by ring
        _ = 2 * M_dw * C_ht * h ^ ((29 / 10 : ℝ) - ε - ((n + 1 : ℕ) : ℝ)) := by rw [hpow_add]
        _ ≤ 2 * M_dw * C_ht * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc (2 * Real.pi)⁻¹ * ‖∫ t, _‖
        ≤ 1 * (2 * M_dw * C_ht * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul h2pi hint_le (norm_nonneg _) zero_le_one
      _ = 2 * M_dw * C_ht * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := one_mul _
  -- Step 3: Evaluate `M_bulk` and `M_bdry` via `shortTime_model_integral_approx` + exact constants!
  let T_bulk : ℂ := (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * Real.exp (-E) *
      E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  let T_bdry : ℂ := (((((n : ℕ) : ℝ) / 2) * b (n + 1) * Real.exp (-E) *
      E ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  have hM_bulk : ‖M_bulk - T_bulk‖ ≤ C_m1 * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    have h1 := hm1_bd hh hh1 hE_14
    have hc := four_pi_rpow_div_gamma (d := n + 1) (by omega)
    have hTeq : (((4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-E) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = T_bulk := by
      dsimp only [T_bulk]; rw [hc]
    simpa only [M_bulk, T₁, hTeq] using h1
  have hM_bdry : ‖(1 / 4 : ℂ) * M_bdry - T_bdry‖ ≤ (1 / 4 : ℝ) * C_m2 * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    have h1 := hm2_bd hh hh1 hE_14
    have hc := boundary_four_pi_rpow_div_gamma (d := n + 1) hΩ.1
    have hsub : ((1 / 4 : ℂ) * M_bdry - T_bdry) =
        (1 / 4 : ℂ) * (M_bdry - (((4 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
          Real.exp (-E) * E ^ ((n : ℝ) / 2 - 1) * h ^ (1 - (n : ℝ)) : ℝ) : ℂ)) := by
      have hT_rew : T_bdry = (1 / 4 : ℂ) * (((4 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
          Real.exp (-E) * E ^ ((n : ℝ) / 2 - 1) * h ^ (1 - (n : ℝ)) : ℝ) : ℂ) := by
        dsimp only [T_bdry]
        have hsub1 : (n + 1 - 1 : ℕ) = n := by omega
        rw [hsub1] at hc
        have h2n : (2 : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 - (n : ℝ) := by push_cast; ring
        rw [h2n, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
        congr 1
        calc ((n : ℝ) / 2) * b (n + 1) * Real.exp (-E) * E ^ ((n : ℝ) / 2 - 1) * h ^ (1 - (n : ℝ))
            = (((n : ℝ) / 2) * b (n + 1)) * (Real.exp (-E) * E ^ ((n : ℝ) / 2 - 1) * h ^ (1 - (n : ℝ))) := by ring
          _ = ((1 / 4 : ℝ) * (4 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
                (Real.exp (-E) * E ^ ((n : ℝ) / 2 - 1) * h ^ (1 - (n : ℝ))) := by rw [← hc]
          _ = (1 / 4 : ℝ) * ((4 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
                Real.exp (-E) * E ^ ((n : ℝ) / 2 - 1) * h ^ (1 - (n : ℝ))) := by ring
      rw [hT_rew]; ring
    rw [hsub, norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    have hpow_le : h ^ ((5 / 2 : ℝ) - (n : ℝ)) ≤ h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by push_cast; linarith)
    calc (1 / 4 : ℝ) * ‖M_bdry - _‖
        ≤ (1 / 4 : ℝ) * (C_m2 * h ^ ((5 / 2 : ℝ) - (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by simpa only [M_bdry, T₁] using h1) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (C_m2 * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hCm2_pos.le) (by norm_num)
      _ = (1 / 4 : ℝ) * C_m2 * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by ring
  -- Step 4: Bound `I_off` and `I_punc`
  have hI_off : ‖I_off‖ ≤ C_off * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    dsimp only [I_off]
    rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hoff := hoff_bd hh hh1 hE
    have hpow_le : h ^ (3 : ℕ) ≤ h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast h 3]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by push_cast; linarith)
    calc (2 * Real.pi)⁻¹ * ‖∑' j, _‖
        ≤ 1 * (C_off * h ^ (3 : ℕ)) := mul_le_mul h2pi hoff (norm_nonneg _) zero_le_one
      _ ≤ C_off * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow_le hCoff_pos.le
  have hI_punc : ‖I_punc‖ ≤ C_p * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := hpunc_bd hh hhp hE
  -- Step 5: Assemble all 5 bounds and multiply by `e^E`!
  have hI_tot_err : ‖I_tot - (T_bulk * weightedVol Ω ψ + T_bdry * weightedSurf Ω D ψ)‖ ≤
      (2 * M_dw * C_ht + C_m1 * V_n + (1 / 4) * C_m2 * S_n + C_off + C_p) *
        h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    have hrew : I_tot - (T_bulk * weightedVol Ω ψ + T_bdry * weightedSurf Ω D ψ) =
        (I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)) +
        ((M_bulk - T_bulk) * weightedVol Ω ψ) +
        (((1 / 4 : ℂ) * M_bdry - T_bdry) * weightedSurf Ω D ψ) + I_off + I_punc := by
      rw [hI_decomp]; ring
    rw [hrew]
    have htri : ‖(I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)) +
          ((M_bulk - T_bulk) * weightedVol Ω ψ) +
          (((1 / 4 : ℂ) * M_bdry - T_bdry) * weightedSurf Ω D ψ) + I_off + I_punc‖ ≤
        ‖I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)‖ +
        ‖M_bulk - T_bulk‖ * V_n + ‖(1 / 4 : ℂ) * M_bdry - T_bdry‖ * S_n + ‖I_off‖ + ‖I_punc‖ := by
      have h1 := norm_add_le ((I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)) +
          ((M_bulk - T_bulk) * weightedVol Ω ψ) + (((1 / 4 : ℂ) * M_bdry - T_bdry) * weightedSurf Ω D ψ) + I_off) I_punc
      have h2 := norm_add_le ((I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)) +
          ((M_bulk - T_bulk) * weightedVol Ω ψ) + (((1 / 4 : ℂ) * M_bdry - T_bdry) * weightedSurf Ω D ψ)) I_off
      have h3 := norm_add_le ((I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ)) +
          ((M_bulk - T_bulk) * weightedVol Ω ψ)) (((1 / 4 : ℂ) * M_bdry - T_bdry) * weightedSurf Ω D ψ)
      have h4 := norm_add_le (I_sm - (M_bulk * weightedVol Ω ψ + (1 / 4 : ℂ) * M_bdry * weightedSurf Ω D ψ))
          ((M_bulk - T_bulk) * weightedVol Ω ψ)
      rw [norm_mul (((1 / 4 : ℂ) * M_bdry - T_bdry)) (weightedSurf Ω D ψ)] at h3
      rw [norm_mul (M_bulk - T_bulk) (weightedVol Ω ψ)] at h4
      dsimp only [V_n, S_n]; linarith
    have hV : ‖M_bulk - T_bulk‖ * V_n ≤ C_m1 * V_n * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
      calc ‖M_bulk - T_bulk‖ * V_n ≤ (C_m1 * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))) * V_n :=
            mul_le_mul_of_nonneg_right hM_bulk (norm_nonneg _)
        _ = C_m1 * V_n * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by ring
    have hS_b : ‖(1 / 4 : ℂ) * M_bdry - T_bdry‖ * S_n ≤ (1 / 4) * C_m2 * S_n * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
      calc ‖(1 / 4 : ℂ) * M_bdry - T_bdry‖ * S_n ≤ ((1 / 4) * C_m2 * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))) * S_n :=
            mul_le_mul_of_nonneg_right hM_bdry (norm_nonneg _)
        _ = (1 / 4) * C_m2 * S_n * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by ring
    linarith [htri, hIsm_model, hV, hS_b, hI_off, hI_punc]
  -- Cancel `e^E * e^{-E} = 1` and combine with `hdamp_bd`!
  have hmulE : ((Real.exp E : ℝ) : ℂ) * (T_bulk * weightedVol Ω ψ + T_bdry * weightedSurf Ω D ψ) =
      (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
          h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
       (((((n : ℕ) : ℝ) / 2) * b (n + 1) * E ^ (((n : ℕ) : ℝ) / 2 - 1) *
          h ^ (2 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ := by
    dsimp only [T_bulk, T_bdry]
    have hexp1 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    · congr 1; congr 1
      calc Real.exp E * (((n + 1 : ℕ) : ℝ) / 2 * a (n + 1) * Real.exp (-E) *
            E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)))
          = (Real.exp E * Real.exp (-E)) * (((n + 1 : ℕ) : ℝ) / 2 * a (n + 1) *
            E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hexp1, one_mul]
    · congr 1; congr 1
      calc Real.exp E * (((n : ℕ) : ℝ) / 2 * b (n + 1) * Real.exp (-E) *
            E ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - ((n + 1 : ℕ) : ℝ)))
          = (Real.exp E * Real.exp (-E)) * (((n : ℕ) : ℝ) / 2 * b (n + 1) *
            E ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - ((n + 1 : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hexp1, one_mul]
  rw [← hmulE]
  have hfinal_split : weightedConvK hΩ hS hψ h s₀ (E / h) -
        ((Real.exp E : ℝ) : ℂ) * (T_bulk * weightedVol Ω ψ + T_bdry * weightedSurf Ω D ψ) =
      -((Real.exp E : ℝ) : ℂ) * I_tot + weightedConvK hΩ hS hψ h s₀ (E / h) +
      ((Real.exp E : ℝ) : ℂ) * (I_tot - (T_bulk * weightedVol Ω ψ + T_bdry * weightedSurf Ω D ψ)) := by ring
  rw [hfinal_split]
  have h1 : ‖-((Real.exp E : ℝ) : ℂ) * I_tot + weightedConvK hΩ hS hψ h s₀ (E / h)‖ ≤
      C_damp * h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    rw [show -((Real.exp E : ℝ) : ℂ) * I_tot + weightedConvK hΩ hS hψ h s₀ (E / h) =
        -(((Real.exp E : ℝ) : ℂ) * I_tot - weightedConvK hΩ hS hψ h s₀ (E / h)) by ring, norm_neg]
    exact hdamp_bd hh hh1 hE
  have h2 : ‖((Real.exp E : ℝ) : ℂ) * (I_tot - (T_bulk * weightedVol Ω ψ + T_bdry * weightedSurf Ω D ψ))‖ ≤
      Real.exp 2 * (2 * M_dw * C_ht + C_m1 * V_n + (1 / 4) * C_m2 * S_n + C_off + C_p) *
        h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos E).le]
    calc Real.exp E * ‖I_tot - _‖
        ≤ Real.exp 2 * ((2 * M_dw * C_ht + C_m1 * V_n + (1 / 4) * C_m2 * S_n + C_off + C_p) *
            h ^ ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul (Real.exp_le_exp.mpr hE.2) hI_tot_err (norm_nonneg _) (Real.exp_pos 2).le
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  dsimp only [C_tot]
  nlinarith [h1, h2, Real.rpow_pos_of_pos hh ((5 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))]

end Weyl.ShortTime
