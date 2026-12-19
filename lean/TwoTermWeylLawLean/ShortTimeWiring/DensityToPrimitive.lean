module

public import TwoTermWeylLawLean.ShortTimeWiring.HeatToDensity

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace

namespace Weyl.ShortTime

open Weyl.Dyn

/-!
# Weighted Short-Time Density → Weighted & Unweighted Short-Time Primitive (`ShortTimeExpansion`)

This module implements `main.tex:1993–2046` (fixing the additive constant via dyadic smooth
partitions and primitive averaging), deriving BOTH:
1. `WeightedShortTimeExpansion hΩ hD hS hψ` (for ALL `Partition Ω D`, smooth `ψ`, `BasisFor Ω D 0 S`), and
2. `Weyl.Dyn.ShortTimeExpansion Ω w S` (specializing to `ψ = 1`, `D = w.D Ω`),

purely from `WeightedDensityExpansion` (which in turn follows from the unconditionally proved
complex heat trace + `ShortTimePuncturedWaveDecay`).
-/

variable {n : ℕ} {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}

/-! ## Section 1: Weighted Short-Time Expansion Target & Smooth Dyadic Cutoff -/

/-- Weighted two-term short-time smoothed spectral expansion (density + primitive)
for any `Partition Ω D`, `BasisFor Ω D 0 S`, and smooth weight `ψ`. -/
def WeightedShortTimeExpansion (hΩ : Domain Ω) (_hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) : Prop :=
  ∃ (s₀ h₀ C : ℝ), 0 < s₀ ∧ 0 < h₀ ∧ 0 ≤ C ∧
    ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∀ E ∈ Icc (7 / 8 : ℝ) (9 / 8),
        ‖weightedConvK hΩ hS hψ h s₀ (E / h) -
          (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
            h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ‖ ≤
          C * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h) ∧
      ‖weightedConvF hΩ hS hψ h s₀ (1 / h) -
        (((a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
         ((b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ)‖ ≤
        C * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h

/-- Smooth monotone cutoff rising from `0` on `(-∞, 5/8]` to `1` on `[3/4, ∞)`. -/
def dyadCut (v : ℝ) : ℝ := Real.smoothTransition (8 * (v - 5 / 8))

/-- Smooth dyadic shell bump `dyadBump(v) = dyadCut(v) - dyadCut(v / 2)`, supported in `[5/8, 3/2]`. -/
def dyadBump (v : ℝ) : ℝ := dyadCut v - dyadCut (v / 2)

/-- Smooth low-pass test `fBase(v) = 1 - dyadCut(v)`, equal to `1` on `(-∞, 5/8]` and `0` on `[3/4, ∞)`. -/
def fBase (v : ℝ) : ℝ := 1 - dyadCut v

/-- Smooth probability density `ζ(E) = deriv dyadCut E`, supported in `[5/8, 3/4]` with `∫_{1/2}^1 ζ = 1`. -/
def avgDens (E : ℝ) : ℝ := deriv dyadCut E

lemma dyadCut_contDiff : ContDiff ℝ ∞ dyadCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma dyadCut_zero_of_le {v : ℝ} (hv : v ≤ 5 / 8) : dyadCut v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma dyadCut_one_of_ge {v : ℝ} (hv : 3 / 4 ≤ v) : dyadCut v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma dyadCut_nonneg (v : ℝ) : 0 ≤ dyadCut v := Real.smoothTransition.nonneg _
lemma dyadCut_le_one (v : ℝ) : dyadCut v ≤ 1 := Real.smoothTransition.le_one _

lemma dyadBump_contDiff : ContDiff ℝ ∞ dyadBump :=
  dyadCut_contDiff.sub (dyadCut_contDiff.comp (contDiff_id.div_const 2))

lemma dyadBump_zero_of_le {v : ℝ} (hv : v ≤ 5 / 8) : dyadBump v = 0 := by
  unfold dyadBump; rw [dyadCut_zero_of_le hv, dyadCut_zero_of_le (by linarith), sub_self]

lemma dyadBump_zero_of_ge {v : ℝ} (hv : 3 / 2 ≤ v) : dyadBump v = 0 := by
  unfold dyadBump; rw [dyadCut_one_of_ge (by linarith), dyadCut_one_of_ge (by linarith), sub_self]

lemma fBase_contDiff : ContDiff ℝ ∞ fBase := contDiff_const.sub dyadCut_contDiff

lemma fBase_one_of_le {v : ℝ} (hv : v ≤ 5 / 8) : fBase v = 1 := by
  unfold fBase; rw [dyadCut_zero_of_le hv, sub_zero]

lemma fBase_zero_of_ge {v : ℝ} (hv : 3 / 4 ≤ v) : fBase v = 0 := by
  unfold fBase; rw [dyadCut_one_of_ge hv, sub_self]

lemma fBase_nonneg (v : ℝ) : 0 ≤ fBase v := sub_nonneg.mpr (dyadCut_le_one v)
lemma fBase_le_one (v : ℝ) : fBase v ≤ 1 := by unfold fBase; linarith [dyadCut_nonneg v]

lemma avgDens_contDiff : ContDiff ℝ ∞ avgDens := by
  unfold avgDens
  have hd : deriv dyadCut = fun x => fderiv ℝ dyadCut x 1 := funext fun _ => rfl
  rw [hd]
  exact (dyadCut_contDiff.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma avgDens_zero_of_lt {E : ℝ} (hE : E < 5 / 8) : avgDens E = 0 := by
  unfold avgDens
  have hev : dyadCut =ᶠ[𝓝 E] fun _ => (0 : ℝ) :=
    Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds hE)
      fun y hy => dyadCut_zero_of_le hy.le
  rw [hev.deriv_eq, deriv_const]

lemma avgDens_zero_of_gt {E : ℝ} (hE : 3 / 4 < E) : avgDens E = 0 := by
  unfold avgDens
  have hev : dyadCut =ᶠ[𝓝 E] fun _ => (1 : ℝ) :=
    Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds hE)
      fun y hy => dyadCut_one_of_ge hy.le
  rw [hev.deriv_eq, deriv_const]

lemma integral_avgDens_eq_one : (∫ E in (1 / 2 : ℝ)..1, avgDens E) = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 / 2 : ℝ)) (b := 1)
    (fun E _ => (dyadCut_contDiff.differentiable (by simp) E).hasDerivAt)
    (avgDens_contDiff.continuous.intervalIntegrable _ _)
  unfold avgDens
  rw [hftc, dyadCut_one_of_ge (by norm_num), dyadCut_zero_of_le (by norm_num), sub_zero]

/-- Exact dyadic telescoping identity:
`fBase v = (1 - dyadCut (2 ^ K * v)) + ∑ k ∈ Finset.range K, dyadBump (2 ^ (k + 1) * v)`. -/
lemma fBase_dyadic_telescope (K : ℕ) (v : ℝ) :
    fBase v = (1 - dyadCut ((2 : ℝ) ^ K * v)) +
      ∑ k ∈ Finset.range K, dyadBump ((2 : ℝ) ^ (k + 1) * v) := by
  induction K with
  | zero => simp [fBase]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep : dyadBump ((2 : ℝ) ^ (K + 1) * v) =
        dyadCut ((2 : ℝ) ^ (K + 1) * v) - dyadCut ((2 : ℝ) ^ K * v) := by
      unfold dyadBump
      congr 2; rw [pow_succ]; ring
    rw [hstep]; linarith

/-- Exact model normalization (`main.tex:2043–2044`): for every `α > 0`,
`(∫ E in 0..1, fBase E * (α * E^(α - 1))) + (∫ E in 1/2..1, avgDens E * ∫ u in E..1, α * u^(α - 1)) = 1`. -/
lemma model_primitive_avg_eq_one {α : ℝ} (hα : 0 < α) :
    (∫ E in (0 : ℝ)..1, fBase E * (α * E ^ (α - 1))) +
      (∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, α * u ^ (α - 1)) = 1 := by
  have hpow_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫ u in a..b, α * u ^ (α - 1)) = b ^ α - a ^ α := fun a b ha hab => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun u => u ^ α) (f' := fun u => α * u ^ (α - 1))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        exact Real.hasDerivAt_rpow_const (Or.inl (show u ≠ 0 from (by linarith [hu.1] : 0 < u).ne')))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.mul (continuousOn_id.rpow_const fun u hu => Or.inl (show u ≠ 0 from (by linarith [hu.1] : 0 < u).ne'))))
    exact hftc
  -- Evaluate the second integral: `1 - ∫_{1/2}^1 avgDens E * E^α dE`
  have hsec : (∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, α * u ^ (α - 1)) =
      1 - ∫ E in (1 / 2 : ℝ)..1, avgDens E * E ^ α := by
    have hcongr : (∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, α * u ^ (α - 1)) =
        ∫ E in (1 / 2 : ℝ)..1, (avgDens E - avgDens E * E ^ α) := by
      refine intervalIntegral.integral_congr fun E hE => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hE
      rw [hpow_int E 1 (by linarith [hE.1]) hE.2, Real.one_rpow]; ring
    have hi_prod : IntervalIntegrable (fun E : ℝ => avgDens E * E ^ α) volume (1 / 2) 1 := by
      have hc : ContinuousOn (fun E : ℝ => avgDens E * E ^ α) (Icc (1 / 2 : ℝ) 1) :=
        avgDens_contDiff.continuous.continuousOn.mul
          (continuousOn_id.rpow_const fun u hu => Or.inl (show u ≠ 0 from (by linarith [hu.1] : 0 < u).ne'))
      exact hc.intervalIntegrable_of_Icc (by norm_num)
    rw [hcongr, intervalIntegral.integral_sub
      (avgDens_contDiff.continuous.intervalIntegrable _ _) hi_prod,
      integral_avgDens_eq_one]
  -- Evaluate the first integral: split `[0, 1] = [0, 1/2] ∪ [1/2, 1]` and integrate by parts on `[1/2, 1]`
  have h0_half : (∫ E in (0 : ℝ)..(1 / 2), fBase E * (α * E ^ (α - 1))) = (1 / 2 : ℝ) ^ α := by
    have hcongr : (∫ E in (0 : ℝ)..(1 / 2), fBase E * (α * E ^ (α - 1))) =
        ∫ E in (0 : ℝ)..(1 / 2), α * E ^ (α - 1) := by
      refine intervalIntegral.integral_congr fun E hE => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hE
      rw [fBase_one_of_le (by linarith [hE.2]), one_mul]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1))]
    rw [show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero]
    field_simp [hα.ne']
  have hhalf_one : (∫ E in (1 / 2 : ℝ)..1, fBase E * (α * E ^ (α - 1))) =
      -(1 / 2 : ℝ) ^ α + ∫ E in (1 / 2 : ℝ)..1, avgDens E * E ^ α := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 / 2 : ℝ)) (b := 1)
      (u := fBase) (v := fun E => E ^ α) (u' := fun E => -avgDens E) (v' := fun E => α * E ^ (α - 1))
      (fun E _ => by
        have hd := (hasDerivAt_const E (1 : ℝ)).sub (dyadCut_contDiff.differentiable (by simp) E).hasDerivAt
        have hfn : ((fun _ : ℝ => (1 : ℝ)) - dyadCut) = fBase := rfl
        have hdv : (0 : ℝ) - deriv dyadCut E = -avgDens E := by unfold avgDens; ring
        rwa [hfn, hdv] at hd)
      (fun E hE => by
        rw [Set.uIcc_of_le (by norm_num)] at hE
        exact Real.hasDerivAt_rpow_const (Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))
      (avgDens_contDiff.continuous.neg.intervalIntegrable _ _)
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun E hE =>
        Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne'))).intervalIntegrable_of_Icc (by norm_num))
    rw [fBase_zero_of_ge (by norm_num), zero_mul, fBase_one_of_le (by norm_num), one_mul, zero_sub] at hibp
    have hneg : (∫ E in (1 / 2 : ℝ)..1, (-avgDens E) * E ^ α) =
        -(∫ E in (1 / 2 : ℝ)..1, avgDens E * E ^ α) := by
      simp only [neg_mul, intervalIntegral.integral_neg]
    rw [hibp, hneg]; ring
  have hint_0_half : IntervalIntegrable (fun E : ℝ => fBase E * (α * E ^ (α - 1))) volume 0 (1 / 2) := by
    have h1 : IntervalIntegrable (fun E : ℝ => α * E ^ (α - 1)) volume 0 (1 / 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)).const_mul α
    refine h1.congr fun E hE => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hE
    rw [fBase_one_of_le (by linarith [hE.2]), one_mul]
  have hint_half_1 : IntervalIntegrable (fun E : ℝ => fBase E * (α * E ^ (α - 1))) volume (1 / 2) 1 :=
    (fBase_contDiff.continuous.continuousOn.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun E hE =>
        Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))).intervalIntegrable_of_Icc (by norm_num)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_0_half hint_half_1).symm
  rw [hsplit, h0_half, hhalf_one, hsec]; ring

/-! ## Section 2: Convolution vs Sharp Evaluation for Smooth Functions (`kT` Evenness + Taylor) -/

/-- For ANY `C^∞` function `f : ℝ → ℝ` with bounded `C²` norm (`∀ x, |iteratedDeriv 2 f x| ≤ M₂`),
convolving with `kT s₀` shifts `f(a)` by at most `C * h²`! -/
lemma conv_kT_sub_self_le {s₀ M₂ : ℝ} (hs₀ : 0 < s₀) (hM₂ : 0 ≤ M₂)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hbd2 : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ M₂) :
    ∃ C_k2 > 0, ∀ {h : ℝ}, 0 < h → ∀ a : ℝ,
      |(∫ w : ℝ, f (a + h * w) * kT s₀ w) - f a| ≤ C_k2 * M₂ * h ^ 2 := by
  obtain ⟨C_d, hCd_nn, hker⟩ := ker_decay 4
  have hker_s0 : ∀ w : ℝ, kT s₀ w ≤ (s₀ * C_d * max 1 s₀⁻¹ ^ 4) / (1 + |w|) ^ 4 := fun w => by
    unfold kT
    have h1 := mul_le_mul_of_nonneg_left (hker (s₀ * w)) hs₀.le
    refine h1.trans ?_
    rw [abs_mul, abs_of_pos hs₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hbase : 1 + |w| ≤ max 1 s₀⁻¹ * (1 + s₀ * |w|) := by
      have h1a : 1 ≤ max 1 s₀⁻¹ := le_max_left 1 s₀⁻¹
      have h1b : s₀⁻¹ ≤ max 1 s₀⁻¹ := le_max_right 1 s₀⁻¹
      have hmul : |w| ≤ max 1 s₀⁻¹ * (s₀ * |w|) := by
        calc |w| = s₀⁻¹ * (s₀ * |w|) := by field_simp [hs₀.ne']
          _ ≤ max 1 s₀⁻¹ * (s₀ * |w|) := mul_le_mul_of_nonneg_right h1b (by positivity)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase 4
    rw [mul_pow] at hpow
    calc s₀ * C_d * (1 + |w|) ^ 4 ≤ s₀ * C_d * (max 1 s₀⁻¹ ^ 4 * (1 + s₀ * |w|) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  let K4 : ℝ := s₀ * C_d * max 1 s₀⁻¹ ^ 4 + 1
  have hK4_pos : 0 < K4 := by dsimp only [K4]; positivity
  have hinv2_int : Integrable (fun w : ℝ => (1 + |w|) ^ (-(2 : ℝ))) volume := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)
    exact h.congr (Eventually.of_forall fun v => by dsimp only; rw [Real.norm_eq_abs])
  have hw2_int : Integrable (fun w : ℝ => w ^ 2 * kT s₀ w) volume := by
    refine (hinv2_int.const_mul K4).mono' ((continuous_pow 2).mul (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg w) (kT_nonneg hs₀.le w))]
    have h1 : w ^ 2 * kT s₀ w ≤ w ^ 2 * (K4 / (1 + |w|) ^ 4) :=
      mul_le_mul_of_nonneg_left ((hker_s0 w).trans (div_le_div_of_nonneg_right (by dsimp only [K4]; linarith) (by positivity))) (sq_nonneg w)
    refine h1.trans ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    have hle1 : w ^ 2 / (1 + |w|) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg w) (by linarith) 2
    have hpow4 : (1 + |w|) ^ 4 = (1 + |w|) ^ 2 * (1 + |w|) ^ 2 := by rw [← pow_add]
    rw [hpow4]
    calc w ^ 2 * (K4 / ((1 + |w|) ^ 2 * (1 + |w|) ^ 2))
        = K4 * (w ^ 2 / (1 + |w|) ^ 2) * ((1 + |w|) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ K4 * 1 * ((1 + |w|) ^ 2)⁻¹ := by gcongr
      _ = K4 * ((1 + |w|) ^ 2)⁻¹ := by ring
  have hw1_int : Integrable (fun w : ℝ => w * kT s₀ w) volume := by
    refine (hw2_int.add (kT_integrable hs₀)).mono'
      (continuous_id.mul (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kT_nonneg hs₀.le w)]
    have h1 : |w| ≤ w ^ 2 + 1 := by rw [← sq_abs]; nlinarith [sq_nonneg (|w| - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (kT_nonneg hs₀.le w)
    rw [add_mul, one_mul] at h2
    have h3 : ‖w ^ 2 * kT s₀ w + kT s₀ w‖ = w ^ 2 * kT s₀ w + kT s₀ w :=
      Real.norm_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg w) (kT_nonneg hs₀.le w)) (kT_nonneg hs₀.le w))
    simpa only [Pi.add_apply, h3] using h2
  have hw1_zero : (∫ w : ℝ, w * kT s₀ w) = 0 := by
    have hneg := Measure.integral_comp_mul_left (fun w : ℝ => w * kT s₀ w) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    have hodd : (fun w : ℝ => (-w) * kT s₀ (-w)) = fun w => -(w * kT s₀ w) := by
      ext w; rw [kT_even]; ring
    rw [hodd, integral_neg] at hneg
    linarith
  let I2 : ℝ := ∫ w : ℝ, w ^ 2 * kT s₀ w
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun w => mul_nonneg (sq_nonneg w) (kT_nonneg hs₀.le w)
  refine ⟨I2 + 1, by positivity, fun {h} hh a => ?_⟩
  -- Pointwise 2nd-order Taylor remainder: `|f(a + δ) - f(a) - f'(a) * δ| ≤ M₂ * δ²`
  have htay2 : ∀ δ : ℝ, |f (a + δ) - f a - deriv f a * δ| ≤ M₂ * δ ^ 2 := fun δ => by
    have hcd1 : ContDiff ℝ ∞ (deriv f) := by
      have hd : deriv f = fun x => fderiv ℝ f x 1 := funext fun _ => rfl
      rw [hd]; exact (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have hcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 f) := by
      have h2 : iteratedDeriv 2 f = fun x => fderiv ℝ (deriv f) x 1 := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      rw [h2]; exact (hcd1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have hstep1 : ∀ y : ℝ, |deriv f (a + y) - deriv f a| ≤ M₂ * |y| := fun y => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := a + y)
        (f := deriv f) (f' := iteratedDeriv 2 f)
        (fun x _ => by
          have := (hcd1.differentiable (by simp) x).hasDerivAt
          rwa [show deriv (deriv f) x = iteratedDeriv 2 f x by rw [iteratedDeriv_succ, iteratedDeriv_one]] at this)
        (hcd2.continuous.intervalIntegrable _ _)
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂)
        (f := iteratedDeriv 2 f) (a := a) (b := a + y) fun x _ => by simpa [Real.norm_eq_abs] using hbd2 x
      simpa [Real.norm_eq_abs, add_sub_cancel_left, mul_comm] using hle
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := δ)
      (f := fun y => f (a + y) - deriv f a * y) (f' := fun y => deriv f (a + y) - deriv f a)
      (fun y _ => by
        have h1 : HasDerivAt (fun x => f (a + x)) (deriv f (a + y)) y := by
          simpa [Function.comp_def, mul_one] using (hf.differentiable (by simp) (a + y)).hasDerivAt.comp y ((hasDerivAt_id y).const_add a)
        have h2 : HasDerivAt (fun x => deriv f a * x) (deriv f a) y := by
          simpa [mul_one] using (hasDerivAt_id y).const_mul (deriv f a)
        exact h1.sub h2)
      ((hcd1.continuous.comp (continuous_const.add continuous_id)).sub continuous_const |>.intervalIntegrable _ _)
    simp only [add_zero, mul_zero, sub_zero] at hftc2
    have hlhs : f (a + δ) - f a - deriv f a * δ = (f (a + δ) - deriv f a * δ) - f a := by ring
    rw [hlhs, ← hftc2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂ * |δ|)
      (f := fun y => deriv f (a + y) - deriv f a) (a := 0) (b := δ) fun y hy => by
        have hy_le : |y| ≤ |δ| := by
          rcases le_or_gt 0 δ with hδ0 | hδ0
          · rw [Set.uIoc_of_le hδ0] at hy; rw [abs_of_pos hy.1, abs_of_nonneg hδ0]; exact hy.2
          · rw [Set.uIoc_of_ge hδ0.le] at hy; rw [abs_of_nonpos hy.2, abs_of_neg hδ0]; linarith [hy.1]
        rw [Real.norm_eq_abs]
        exact (hstep1 y).trans (mul_le_mul_of_nonneg_left hy_le hM₂)
    simpa [Real.norm_eq_abs, sq_abs, mul_assoc, sq] using hle
  -- Integrate the pointwise Taylor bound against `kT s₀ w`
  have hlin_int : Integrable (fun w : ℝ => (f a + deriv f a * (h * w)) * kT s₀ w) volume := by
    have h1 : Integrable (fun w : ℝ => f a * kT s₀ w) volume := (kT_integrable hs₀).const_mul _
    have h2 : Integrable (fun w : ℝ => (deriv f a * h) * (w * kT s₀ w)) volume := hw1_int.const_mul _
    exact (h1.add h2).congr (Eventually.of_forall fun w => by simp only [Pi.add_apply]; ring)
  have hf_int : Integrable (fun w : ℝ => f (a + h * w) * kT s₀ w) volume := by
    have hdom : Integrable (fun w : ℝ => ‖(f a + deriv f a * (h * w)) * kT s₀ w‖ +
        (M₂ * h ^ 2) * (w ^ 2 * kT s₀ w)) volume :=
      hlin_int.norm.add (hw2_int.const_mul _)
    refine hdom.mono' ((hf.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have hrew : f (a + h * w) * kT s₀ w = (f a + deriv f a * (h * w)) * kT s₀ w +
        (f (a + h * w) - f a - deriv f a * (h * w)) * kT s₀ w := by ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kT_nonneg hs₀.le w)]
    have ht := htay2 (h * w)
    rw [mul_pow] at ht
    calc |f (a + h * w) - f a - deriv f a * (h * w)| * kT s₀ w
        ≤ (M₂ * (h ^ 2 * w ^ 2)) * kT s₀ w := mul_le_mul_of_nonneg_right ht (kT_nonneg hs₀.le w)
      _ = M₂ * h ^ 2 * (w ^ 2 * kT s₀ w) := by ring
  have hlin_eval : (∫ w : ℝ, (f a + deriv f a * (h * w)) * kT s₀ w) = f a := by
    have hrew : (fun w : ℝ => (f a + deriv f a * (h * w)) * kT s₀ w) =
        fun w => f a * kT s₀ w + (deriv f a * h) * (w * kT s₀ w) := by ext w; ring
    rw [hrew, integral_add ((kT_integrable hs₀).const_mul _) (hw1_int.const_mul _),
      integral_const_mul, integral_const_mul, kT_integral hs₀, hw1_zero, mul_one, mul_zero, add_zero]
  rw [← hlin_eval, ← integral_sub hf_int hlin_int]
  have hsub_pt : ∀ w : ℝ, ‖f (a + h * w) * kT s₀ w - (f a + deriv f a * (h * w)) * kT s₀ w‖ ≤
      (M₂ * h ^ 2) * (w ^ 2 * kT s₀ w) := fun w => by
    rw [show f (a + h * w) * kT s₀ w - (f a + deriv f a * (h * w)) * kT s₀ w =
        (f (a + h * w) - f a - deriv f a * (h * w)) * kT s₀ w by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (kT_nonneg hs₀.le w)]
    have ht := htay2 (h * w); rw [mul_pow] at ht
    calc _ ≤ (M₂ * (h ^ 2 * w ^ 2)) * kT s₀ w := mul_le_mul_of_nonneg_right ht (kT_nonneg hs₀.le w)
      _ = M₂ * h ^ 2 * (w ^ 2 * kT s₀ w) := by ring
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (integral_mono (hf_int.sub hlin_int).norm (hw2_int.const_mul (M₂ * h ^ 2)) hsub_pt)
  rw [Real.norm_eq_abs, integral_const_mul] at hnorm_le
  refine hnorm_le.trans ?_
  dsimp only [I2]; nlinarith [sq_nonneg h, hM₂]

/-! ## Section 3: Compactly Supported Smooth Test Functional (`eq:smtest`) -/

set_option maxHeartbeats 800000 in
/-- Integrating `WeightedDensityExpansion` against any smooth `f` supported in `[5/8, 3/2]`
yields the sharp functional trace `∑' j, f(h² μ_j) weightedCoeff j` up to `O(h^{3/2 - d})`! -/
theorem smooth_test_of_weighted_density (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    (hdens : WeightedDensityExpansion hΩ hD hS hψ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ E : ℝ, E ∉ Icc (5 / 8 : ℝ) (3 / 2) → f E = 0) :
    ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 < C ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        ‖(∑' j : ℕ, (f (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) -
          (((a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) *
              ∫ E in (1 / 2 : ℝ)..2, f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
           ((b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
              ∫ E in (1 / 2 : ℝ)..2, f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ)‖ ≤
          C * h ^ ((3 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨s₀, h₀_d, C_d, hs₀, hh0_d, hCd_pos, hdens_bd⟩ := hdens
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨M_ψ, hMψ_nn, hMψ⟩ := exists_norm_weightedCoeff_le hΩ hS hψ
  obtain ⟨C_tail, hCtail_pos, htail_g⟩ := summable_and_tail_of_growth (n + 1) hΩ.1
  obtain ⟨C_k, hCk_nn, hker⟩ := ker_decay (n + 7)
  let d : ℕ := n + 1
  -- Uniform `C⁰` and `C²` bounds for `f`
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (5 / 8 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn hf.continuous.continuousOn
  let Bf0 : ℝ := max M₀ 0 + 1
  have hBf0_pos : 0 < Bf0 := by dsimp only [Bf0]; positivity
  have hf_bd0 : ∀ E : ℝ, |f E| ≤ Bf0 := fun E => by
    by_cases hE : E ∈ Icc (5 / 8 : ℝ) (3 / 2)
    · have := hM₀ E hE; rw [Real.norm_eq_abs] at this; dsimp only [Bf0]; linarith [le_max_left M₀ 0]
    · rw [hsupp E hE, abs_zero]; exact hBf0_pos.le
  have hcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 f) := by
    have h1 : ContDiff ℝ ∞ (deriv f) := by
      have hd : deriv f = fun x => fderiv ℝ f x 1 := funext fun _ => rfl
      rw [hd]; exact (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have h2 : iteratedDeriv 2 f = fun x => fderiv ℝ (deriv f) x 1 := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    rw [h2]; exact (h1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcd2.continuous.continuousOn
  let Bf2 : ℝ := max M₂ 0 + 1
  have hBf2_pos : 0 < Bf2 := by dsimp only [Bf2]; positivity
  have hf_bd2 : ∀ E : ℝ, |iteratedDeriv 2 f E| ≤ Bf2 := fun E => by
    by_cases hE : E ∈ Icc (1 / 2 : ℝ) 2
    · have := hM₂ E hE; rw [Real.norm_eq_abs] at this; dsimp only [Bf2]; linarith [le_max_left M₂ 0]
    · have hev : f =ᶠ[𝓝 E] fun _ => (0 : ℝ) := by
        have hopen : IsOpen ((Icc (5 / 8 : ℝ) (3 / 2))ᶜ) := isClosed_Icc.isOpen_compl
        have hmem : E ∈ (Icc (5 / 8 : ℝ) (3 / 2))ᶜ := fun hm => hE ⟨by linarith [hm.1], by linarith [hm.2]⟩
        exact Filter.Eventually.mono (hopen.mem_nhds hmem) fun y hy => hsupp y hy
      have h1 : deriv f =ᶠ[𝓝 E] fun _ => 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy; rw [hy.deriv_eq, deriv_const]
      have h2 : iteratedDeriv 2 f =ᶠ[𝓝 E] fun _ => 0 := by
        filter_upwards [h1.eventuallyEq_nhds] with y hy
        rw [iteratedDeriv_succ, iteratedDeriv_one, hy.deriv_eq, deriv_const]
      rw [h2.eq_of_nhds, abs_zero]; exact hBf2_pos.le
  obtain ⟨C_k2, hCk2_pos, hconv_f⟩ := conv_kT_sub_self_le hs₀ hBf2_pos.le hf hf_bd2
  have hker_s0 : ∀ u : ℝ, kT s₀ u ≤ (s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7)) / (1 + |u|) ^ (n + 7) := fun u => by
    unfold kT
    have h1 := mul_le_mul_of_nonneg_left (hker (s₀ * u)) hs₀.le
    refine h1.trans ?_
    rw [abs_mul, abs_of_pos hs₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hbase : 1 + |u| ≤ max 1 s₀⁻¹ * (1 + s₀ * |u|) := by
      have h1a : 1 ≤ max 1 s₀⁻¹ := le_max_left 1 s₀⁻¹
      have h1b : s₀⁻¹ ≤ max 1 s₀⁻¹ := le_max_right 1 s₀⁻¹
      have hmul : |u| ≤ max 1 s₀⁻¹ * (s₀ * |u|) := by
        calc |u| = s₀⁻¹ * (s₀ * |u|) := by field_simp [hs₀.ne']
          _ ≤ max 1 s₀⁻¹ * (s₀ * |u|) := mul_le_mul_of_nonneg_right h1b (by positivity)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase (n + 7)
    rw [mul_pow] at hpow
    calc s₀ * C_k * (1 + |u|) ^ (n + 7) ≤ s₀ * C_k * (max 1 s₀⁻¹ ^ (n + 7) * (1 + s₀ * |u|) ^ (n + 7)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  let K_s0 : ℝ := s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7) + 1
  have hKs0_pos : 0 < K_s0 := by dsimp only [K_s0]; positivity
  let h₀ : ℝ := min 1 h₀_d
  let C_int : ℝ := (3 / 2) * Bf0 * C_d
  let C_near : ℝ := M_ψ * C_k2 * Bf2 * B * (4 : ℝ) ^ d
  let C_far : ℝ := M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * (2 * C_tail * B)
  refine ⟨h₀, C_int + C_near + C_far + 1, lt_min one_pos hh0_d,
    by dsimp only [C_int, C_near, C_far]; positivity, fun {h} hh hh₀ => ?_⟩
  have hh1 : h ≤ 1 := hh₀.trans (min_le_left _ _)
  have hhd : h ≤ h₀_d := hh₀.trans (min_le_right _ _)
  let ModelE : ℝ → ℂ := fun E =>
    (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
    (((((n : ℕ) : ℝ) / 2) * b (n + 1) * E ^ (((n : ℕ) : ℝ) / 2 - 1) *
        h ^ (2 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ
  obtain ⟨hsumm_inv, htail_bd⟩ := htail_g (w := fun _ => 1) (B := B) (Wmax := 1) (T := 1) (h := h)
    hB_pos zero_le_one one_pos hh hh1 hS.2.2.2 hgrowth (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hsumm_inv1 : Summable (fun j : ℕ => ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) :=
    (hsumm_inv (1 / h) (by positivity)).congr fun j => by dsimp only [d]; simp [one_div]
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
  -- Uniform majorant for `kT s₀ (E/h - h μ_j)` for `h² μ_j > 3`, `E ∈ [1/2, 2]`
  have hfar_kT : ∀ j : ℕ, ¬ h ^ 2 * S.μ j ≤ 3 → ∀ E ∈ Icc (1 / 2 : ℝ) 2,
      kT s₀ (E / h - h * S.μ j) ≤ K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 3 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := fun j hlow E hE => by
    push Not at hlow
    have h3h : 3 / h < h * S.μ j := (div_lt_iff₀ hh).mpr (by nlinarith)
    have h1h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
    have h2h : (0 : ℝ) < 2 / h := by positivity
    have hEh : E / h ≤ 2 / h := div_le_div_of_nonneg_right hE.2 hh.le
    have h2 : 1 / h < h * S.μ j - E / h := by
      have : 3 / h = 2 / h + 1 / h := by ring
      linarith
    have hcomp : 1 + |1 / h - h * S.μ j| ≤ 2 * (1 + |E / h - h * S.μ j|) := by
      have h3 : (E - 1) / h ≤ 1 / h := div_le_div_of_nonneg_right (by linarith [hE.2]) hh.le
      have hneg1 : 1 / h - h * S.μ j < 0 := by
        have : 3 / h = 2 / h + 1 / h := by ring
        linarith
      have hneg2 : E / h - h * S.μ j < 0 := by linarith
      rw [abs_of_neg hneg1, abs_of_neg hneg2]
      have hrel : -(1 / h - h * S.μ j) = -(E / h - h * S.μ j) + (E - 1) / h := by ring
      linarith
    have h1u : h⁻¹ ≤ 1 + |E / h - h * S.μ j| := by
      have hneg2 : E / h - h * S.μ j < 0 := by linarith
      rw [abs_of_neg hneg2]; rw [one_div] at h2; linarith
    refine (hker_s0 _).trans ?_
    have hpow_split : (1 + |E / h - h * S.μ j|) ^ (n + 7) =
        (1 + |E / h - h * S.μ j|) ^ 3 * (1 + |E / h - h * S.μ j|) ^ (d + 2) * (1 + |E / h - h * S.μ j|) ^ 1 := by
      dsimp only [d]; rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow_split]
    have hinv3 : ((1 + |E / h - h * S.μ j|) ^ 3)⁻¹ ≤ h ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) h1u 3; rw [inv_pow] at this
      exact (inv_anti₀ (by positivity) this).trans_eq (inv_inv _)
    have hinvd : ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ ≤ (2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
      have := pow_le_pow_left₀ (by positivity) hcomp (d + 2); rw [mul_pow] at this
      have hi := inv_anti₀ (by positivity) this; rw [mul_inv] at hi
      calc ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹
          = (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ (d + 2))⁻¹ * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) := by
            field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) (d + 2)).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
    have hinv1 : ((1 + |E / h - h * S.μ j|) ^ 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [pow_one]; linarith [abs_nonneg (E / h - h * S.μ j)])
    have hK_le : s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7) ≤ K_s0 := by dsimp only [K_s0]; linarith
    calc s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7) /
          ((1 + |E / h - h * S.μ j|) ^ 3 * (1 + |E / h - h * S.μ j|) ^ (d + 2) * (1 + |E / h - h * S.μ j|) ^ 1)
        = (s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7)) *
            (((1 + |E / h - h * S.μ j|) ^ 3)⁻¹ * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ *
              ((1 + |E / h - h * S.μ j|) ^ 1)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv]
      _ ≤ K_s0 * (h ^ 3 * ((2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * 1) := by
          refine mul_le_mul hK_le ?_ (by positivity) hKs0_pos.le
          exact mul_le_mul (mul_le_mul hinv3 hinvd (by positivity) (by positivity)) hinv1 (by positivity) (by positivity)
      _ = K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 3 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by ring
  -- Helper tail bound on `∑'_{h² μ_j > 3} ((1 + |1/h - h μ_j|)^(d+2))⁻¹`
  have htsum_far : (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
      2 * C_tail * B * h ^ (-(d : ℝ)) := by
    have hpt : ∀ j : ℕ, (if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
        if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0 := fun j => by
      by_cases hlow : h ^ 2 * S.μ j ≤ 3
      · simp only [hlow, not_true_eq_false, ↓reduceIte]; split_ifs <;> positivity
      · simp only [hlow, not_false_eq_true, ↓reduceIte]; push Not at hlow
        have h3h : 3 / h < h * S.μ j := (div_lt_iff₀ hh).mpr (by nlinarith)
        have h1h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
        have h2h : (0 : ℝ) < 2 / h := by positivity
        have hgt : 1 / (8 * h) < |1 / h - h * S.μ j| := by
          have hsub1 : 2 / h < h * S.μ j - 1 / h := by
            have : 3 / h = 2 / h + 1 / h := by ring
            linarith
          have hneg1 : 1 / h - h * S.μ j < 0 := by linarith
          rw [abs_of_neg hneg1]
          have h8 : 1 / (8 * h) < 2 / h := by
            rw [show 1 / (8 * h) = (1 / 8) * (1 / h) by ring, show 2 / h = 2 * (1 / h) by ring]
            linarith
          linarith
        rw [ite_eq_left_iff.mpr (fun hnot => (hnot hgt).elim), one_mul]
        exact (one_div _).symm.le
    have hs1 : Summable (fun j => if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) :=
      hsumm_inv1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
    have hs2 : Summable (fun j => if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) :=
      (hsumm_inv (1 / h) (by positivity)).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by dsimp only [d]; split_ifs <;> first | exact le_rfl | positivity)
    refine (hs1.tsum_le_tsum hpt hs2).trans ?_
    have htb : (∑' j, if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) ≤
        C_tail * B * h ^ 2 := by
      dsimp only [d]; simpa [one_mul, one_pow, div_one] using htail_bd
    refine htb.trans ?_
    have h2_le : h ^ 2 ≤ h ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast h 2]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
    have hCB : 0 < C_tail * B := mul_pos hCtail_pos hB_pos
    nlinarith [h2_le, hCB, Real.rpow_pos_of_pos hh (-(d : ℝ))]
  -- Swap `h⁻¹ ∫_{1/2}^2 f E * weightedConvK (E / h)` with `∑' j`
  let F_j : ℕ → ℝ → ℂ := fun j E =>
    ((h⁻¹ * f E * kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F_j j) (volume.restrict (Ioc (1 / 2 : ℝ) 2)) := fun j =>
    ((Complex.continuous_ofReal.comp ((continuous_const.mul hf.continuous).mul
      (continuous_const.mul (ker_continuous.comp (continuous_const.mul
        ((continuous_id.div_const h).sub continuous_const)))))).mul continuous_const).aestronglyMeasurable
  have hlint_F : ∑' j : ℕ, ∫⁻ E in Ioc (1 / 2 : ℝ) 2, ‖F_j j E‖ₑ ∂volume ≠ ⊤ := by
    let B_j : ℕ → ℝ := fun j =>
      if h ^ 2 * S.μ j ≤ 3 then (3 / 2) * h⁻¹ * Bf0 * K_s0 * M_ψ
      else (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹
    have hBj_summ : Summable B_j := by
      have hs_near : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then (3 / 2) * h⁻¹ * Bf0 * K_s0 * M_ψ else 0) :=
        summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
          have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
      have hs_far : Summable (fun j : ℕ => (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ *
          ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) := hsumm_inv1.mul_left _
      exact (hs_near.add hs_far).of_nonneg_of_le (fun j => by dsimp only [B_j]; split_ifs <;> positivity)
        (fun j => by dsimp only [B_j]; split_ifs <;> linarith [show 0 ≤ (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity])
    have hdom_le : ∀ j : ℕ, (∫⁻ E in Ioc (1 / 2 : ℝ) 2, ‖F_j j E‖ₑ ∂volume) ≤ ENNReal.ofReal (B_j j) := fun j => by
      have hpt : ∀ E ∈ Ioc (1 / 2 : ℝ) 2, ‖F_j j E‖ ≤ (2 / 3) * B_j j := fun E hE => by
        dsimp only [F_j, B_j]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hh), abs_of_nonneg (kT_nonneg hs₀.le _)]
        by_cases hlow : h ^ 2 * S.μ j ≤ 3
        · simp only [hlow, ↓reduceIte]
          have hk_le : kT s₀ (E / h - h * S.μ j) ≤ K_s0 := by
            refine (hker_s0 _).trans ?_
            have h1 : (1 : ℝ) ≤ (1 + |E / h - h * S.μ j|) ^ (n + 7) :=
              one_le_pow₀ (by linarith [abs_nonneg (E / h - h * S.μ j)])
            exact (div_le_self (by positivity) h1).trans (by dsimp only [K_s0]; linarith)
          calc h⁻¹ * |f E| * kT s₀ (E / h - h * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖
              ≤ h⁻¹ * Bf0 * K_s0 * M_ψ :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd0 E) (by positivity)) hk_le
                  (kT_nonneg hs₀.le _) (by positivity)) (hMψ j) (norm_nonneg _) (by positivity)
            _ = (2 / 3) * ((3 / 2) * h⁻¹ * Bf0 * K_s0 * M_ψ) := by ring
        · simp only [hlow, ↓reduceIte]
          have hfk := hfar_kT j hlow E ⟨hE.1.le, hE.2⟩
          calc h⁻¹ * |f E| * kT s₀ (E / h - h * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖
              ≤ h⁻¹ * Bf0 * (K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 3 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * M_ψ :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd0 E) (by positivity)) hfk
                  (kT_nonneg hs₀.le _) (by positivity)) (hMψ j) (norm_nonneg _) (by positivity)
            _ = (2 / 3) * ((3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ *
                  ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) := by field_simp [hh.ne']
      have h1 : (∫⁻ E in Ioc (1 / 2 : ℝ) 2, ‖F_j j E‖ₑ ∂volume) ≤
          ∫⁻ _ in Ioc (1 / 2 : ℝ) 2, ENNReal.ofReal ((2 / 3) * B_j j) ∂volume :=
        setLIntegral_mono' measurableSet_Ioc fun E hE => by
          have he : ‖F_j j E‖ₑ = ENNReal.ofReal ‖F_j j E‖ := by
            rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
          rw [he]; exact ENNReal.ofReal_le_ofReal (hpt E hE)
      refine h1.trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by dsimp only [B_j]; split_ifs <;> positivity)]
      congr 1; ring
    have hsum_ne : (∑' j : ℕ, ENNReal.ofReal (B_j j)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp only [B_j]; split_ifs <;> positivity) hBj_summ]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_ne (tsum_le_tsum hdom_le)
  have hswap := MeasureTheory.integral_tsum hF_meas hlint_F
  -- Step 1a: Integrate `hdens_bd` against `h⁻¹ * f E` over `Ioc (1/2) 2`
  have hint_dens : ‖(∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h)) -
      (∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E)‖ ≤ C_int * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
    have hM_int : Integrable (fun E => ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E)
        (volume.restrict (Ioc (1 / 2 : ℝ) 2)) := by
      have hMc : ContinuousOn ModelE (Icc (1 / 2 : ℝ) 2) := by
        dsimp only [ModelE]
        have h1 : ContinuousOn (fun E : ℝ => E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) (Icc (1 / 2 : ℝ) 2) :=
          continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')
        have h2 : ContinuousOn (fun E : ℝ => E ^ (((n : ℕ) : ℝ) / 2 - 1)) (Icc (1 / 2 : ℝ) 2) :=
          continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')
        exact ((Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_const.mul h1).mul continuousOn_const)) (mapsTo_univ _ _)).mul continuousOn_const).add
          ((Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_const.mul h2).mul continuousOn_const)) (mapsTo_univ _ _)).mul continuousOn_const)
      have hc : ContinuousOn (fun E => ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E) (Icc (1 / 2 : ℝ) 2) :=
        (Complex.continuous_ofReal.comp (continuous_const.mul hf.continuous)).continuousOn.mul hMc
      exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hK_int : Integrable (fun E => ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h))
        (volume.restrict (Ioc (1 / 2 : ℝ) 2)) := by
      have hmeas_K : AEStronglyMeasurable (fun E => ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h))
          (volume.restrict (Ioc (1 / 2 : ℝ) 2)) := by
        unfold weightedConvK
        refine (Complex.continuous_ofReal.comp (continuous_const.mul hf.continuous)).aestronglyMeasurable.mul ?_
        exact Measurable.aestronglyMeasurable (Measurable.tsum fun j =>
          (Complex.continuous_ofReal.comp (continuous_const.mul (ker_continuous.comp (continuous_const.mul
            ((continuous_id.div_const h).sub continuous_const))))).measurable.mul measurable_const)
      have hdiff_i : Integrable (fun E => ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h) -
          ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E) (volume.restrict (Ioc (1 / 2 : ℝ) 2)) := by
        refine (integrableOn_const (C := Bf0 * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ))) (hs := measure_Ioc_lt_top.ne)).mono'
          (hmeas_K.sub hM_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh)]
        have hd_bd := hdens_bd hh hhd ⟨hE.1.le, hE.2⟩
        have hpow_comb : h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ)) = h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
          rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
        calc h⁻¹ * |f E| * ‖weightedConvK hΩ hS hψ h s₀ (E / h) - ModelE E‖
            ≤ h⁻¹ * Bf0 * (C_d * h ^ ((5 / 2 : ℝ) - (d : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd0 E) (by positivity)) hd_bd (norm_nonneg _) (by positivity)
          _ = Bf0 * C_d * (h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := by ring
          _ = Bf0 * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by rw [hpow_comb]
      exact (hdiff_i.add hM_int).congr (Eventually.of_forall fun E => by simp only [Pi.add_apply]; ring)
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
      ← integral_sub hK_int hM_int]
    have hpt : ∀ E ∈ Ioc (1 / 2 : ℝ) 2, ‖((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h) -
        ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E‖ ≤ Bf0 * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := fun E hE => by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hd_bd := hdens_bd hh hhd ⟨hE.1.le, hE.2⟩
      have hpow_comb : h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ)) = h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
        rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
      calc h⁻¹ * |f E| * ‖weightedConvK hΩ hS hψ h s₀ (E / h) - ModelE E‖
          ≤ h⁻¹ * Bf0 * (C_d * h ^ ((5 / 2 : ℝ) - (d : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd0 E) (by positivity)) hd_bd (norm_nonneg _) (by positivity)
        _ = Bf0 * C_d * (h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := by ring
        _ = Bf0 * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by rw [hpow_comb]
    have hdom : Integrable (fun _ : ℝ => Bf0 * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ))) (volume.restrict (Ioc (1 / 2 : ℝ) 2)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hK_int.sub hM_int).norm hdom ?_).trans_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE; exact hpt E hE
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
      dsimp only [C_int]; ring
  -- Evaluate the model integral explicitly
  have hModel_eval : (∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E) =
      (((a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) *
          ∫ E in (1 / 2 : ℝ)..2, f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
       ((b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
          ∫ E in (1 / 2 : ℝ)..2, f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ) := by
    have h1_int : IntervalIntegrable (fun E : ℝ => f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1))) volume (1 / 2) 2 :=
      (hf.continuous.continuousOn.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))).intervalIntegrable_of_Icc (by norm_num)
    have h2_int : IntervalIntegrable (fun E : ℝ => f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1))) volume (1 / 2) 2 :=
      (hf.continuous.continuousOn.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))).intervalIntegrable_of_Icc (by norm_num)
    have h1_c : IntervalIntegrable (fun E : ℝ => ((f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ)) volume (1 / 2) 2 :=
      (Complex.continuous_ofReal.continuousOn.comp (hf.continuous.continuousOn.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))) (mapsTo_univ _ _)).intervalIntegrable_of_Icc (by norm_num)
    have h2_c : IntervalIntegrable (fun E : ℝ => ((f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ)) volume (1 / 2) 2 :=
      (Complex.continuous_ofReal.continuousOn.comp (hf.continuous.continuousOn.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))) (mapsTo_univ _ _)).intervalIntegrable_of_Icc (by norm_num)
    have hpow1 : h⁻¹ * h ^ (1 - ((n + 1 : ℕ) : ℝ)) = h ^ (-((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
    have hpow2 : h⁻¹ * h ^ (2 - ((n + 1 : ℕ) : ℝ)) = h ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
    have hrew : (fun E : ℝ => ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E) = fun E =>
        ((a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ *
          ((f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) +
        ((b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ *
          ((f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) := by
      ext E; dsimp only [ModelE]
      have h1r : (h⁻¹ * f E) * ((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ))) =
          (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ))) * (f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1))) := by
        calc _ = a (n + 1) * (h⁻¹ * h ^ (1 - ((n + 1 : ℕ) : ℝ))) * (f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1))) := by ring
          _ = _ := by rw [hpow1]
      have h2r : (h⁻¹ * f E) * ((((n : ℕ) : ℝ) / 2) * b (n + 1) * E ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - ((n + 1 : ℕ) : ℝ))) =
          (b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ))) * (f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1))) := by
        calc _ = b (n + 1) * (h⁻¹ * h ^ (2 - ((n + 1 : ℕ) : ℝ))) * (f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1))) := by ring
          _ = _ := by rw [hpow2]
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1r, h2r]
      push_cast; ring
    rw [hrew, intervalIntegral.integral_add (h1_c.const_mul _) (h2_c.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hci1 : (∫ E in (1 / 2 : ℝ)..2, ((f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ)) =
        ((∫ E in (1 / 2 : ℝ)..2, f E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm h1_int
    have hci2 : (∫ E in (1 / 2 : ℝ)..2, ((f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ)) =
        ((∫ E in (1 / 2 : ℝ)..2, f E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm h2_int
    rw [hci1, hci2]; push_cast; ring
  -- Step 2: Compare `∫ E in (1/2)..2, (h⁻¹ * f E) * weightedConvK (E / h)` with `∑' j, f(h² μ_j) * weightedCoeff j`
  have hspec_eq : (∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h)) =
      ∑' j : ℕ, ((∫ E in (1 / 2 : ℝ)..2, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
        weightedCoeff hΩ hS hψ j := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hlhs : (∫ E in Ioc (1 / 2 : ℝ) 2, ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h)) =
        ∫ E in Ioc (1 / 2 : ℝ) 2, ∑' j, F_j j E := by
      refine setIntegral_congr_fun measurableSet_Ioc fun E _ => ?_
      dsimp only [F_j]; unfold weightedConvK; rw [← tsum_mul_left]; congr 1; ext j; push_cast; ring
    rw [hlhs, hswap]
    congr 1; ext j
    dsimp only [F_j]
    rw [integral_mul_const, intervalIntegral.integral_of_le (by norm_num)]
    have hri : Integrable (fun E => h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)) (volume.restrict (Ioc (1 / 2 : ℝ) 2)) :=
      (((continuous_const.mul hf.continuous).mul (continuous_const.mul (ker_continuous.comp (continuous_const.mul
        ((continuous_id.div_const h).sub continuous_const))))).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hcomp := Complex.ofRealCLM.integral_comp_comm hri
    change (∫ E in Ioc (1 / 2 : ℝ) 2, Complex.ofRealCLM (h⁻¹ * f E * kT s₀ (E / h - h * S.μ j))) * _ = _
    rw [hcomp]; rfl
  -- For EVERY `j`, `∫ E in (1/2)..2, h⁻¹ * f E * kT s₀ (E/h - h μ_j) = ∫ w : ℝ, f (h² μ_j + h w) * kT s₀ w`!
  have hconv_id : ∀ j : ℕ, (∫ E in (1 / 2 : ℝ)..2, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)) =
      ∫ w : ℝ, f (h ^ 2 * S.μ j + h * w) * kT s₀ w := fun j => by
    have h1 : (∫ E in (1 / 2 : ℝ)..2, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)) =
        ∫ E : ℝ, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j) := by
      rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      by_cases hE : E ∈ Icc (1 / 2 : ℝ) 2
      · rw [Set.indicator_of_mem hE]
      · rw [Set.indicator_of_notMem hE]; dsimp only
        rw [hsupp E (fun hm => hE ⟨by linarith [hm.1], by linarith [hm.2]⟩), mul_zero, zero_mul]
    rw [h1]
    have hch := Measure.integral_comp_mul_left (fun E : ℝ => h⁻¹ * f (h ^ 2 * S.μ j + E) * kT s₀ (E / h)) h
    rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul] at hch
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun E : ℝ => h⁻¹ * f E * kT s₀ ((E - h ^ 2 * S.μ j) / h)) (h ^ 2 * S.μ j)
    have hrew1 : (fun E : ℝ => h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)) =
        fun E => h⁻¹ * f E * kT s₀ ((E - h ^ 2 * S.μ j) / h) := by
      ext E; congr 2; field_simp [hh.ne']
    rw [hrew1, ← htr]
    have hrew2 : (fun x : ℝ => h⁻¹ * f (h ^ 2 * S.μ j + x) * kT s₀ ((h ^ 2 * S.μ j + x - h ^ 2 * S.μ j) / h)) =
        fun x => h⁻¹ * f (h ^ 2 * S.μ j + x) * kT s₀ (x / h) := by ext x; congr 2; ring
    rw [hrew2]
    have hmul : (∫ x : ℝ, h⁻¹ * f (h ^ 2 * S.μ j + x) * kT s₀ (x / h)) =
        h * ∫ w : ℝ, h⁻¹ * f (h ^ 2 * S.μ j + h * w) * kT s₀ ((h * w) / h) := by
      rw [hch, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    rw [hmul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have hhw : h * w / h = w := by field_simp [hh.ne']
    rw [hhw, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  -- Bound `∑' j, ‖((∫ E in 1/2..2, ...) - f(h² μ_j)) * weightedCoeff j‖`
  let tailD : ℕ → ℂ := fun j =>
    ((((∫ E in (1 / 2 : ℝ)..2, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)) - f (h ^ 2 * S.μ j) : ℝ) : ℂ)) *
      weightedCoeff hΩ hS hψ j
  have htailD_pt : ∀ j : ℕ, ‖tailD j‖ ≤
      (if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2
       else M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) := fun j => by
    dsimp only [tailD]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hlow : h ^ 2 * S.μ j ≤ 3
    · simp only [hlow, ↓reduceIte]; rw [hconv_id j]
      have h1 := hconv_f hh (h ^ 2 * S.μ j)
      calc |(∫ w, f (h ^ 2 * S.μ j + h * w) * kT s₀ w) - f (h ^ 2 * S.μ j)| * ‖weightedCoeff hΩ hS hψ j‖
          ≤ (C_k2 * Bf2 * h ^ 2) * M_ψ := mul_le_mul h1 (hMψ j) (norm_nonneg _) (by positivity)
        _ = M_ψ * C_k2 * Bf2 * h ^ 2 := by ring
    · simp only [hlow, ↓reduceIte]
      have hf0 : f (h ^ 2 * S.μ j) = 0 := hsupp _ fun hm => hlow (by linarith [hm.2])
      rw [hf0, sub_zero]
      have hint_le : |∫ E in (1 / 2 : ℝ)..2, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)| ≤
          (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 2)
          (C := Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹)
          (f := fun E => h⁻¹ * f E * kT s₀ (E / h - h * S.μ j)) fun E hE => by
            rw [Set.uIoc_of_le (by norm_num)] at hE
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh), abs_of_nonneg (kT_nonneg hs₀.le _)]
            have hfk := hfar_kT j hlow E ⟨hE.1.le, hE.2⟩
            calc h⁻¹ * |f E| * kT s₀ (E / h - h * S.μ j)
                ≤ h⁻¹ * Bf0 * (K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 3 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd0 E) (by positivity)) hfk (kT_nonneg hs₀.le _) (by positivity)
              _ = Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
                  field_simp [hh.ne']
        rw [Real.norm_eq_abs, show |(2 : ℝ) - 1 / 2| = 3 / 2 by norm_num] at hle
        linarith
      calc |∫ E in (1 / 2 : ℝ)..2, _| * ‖weightedCoeff hΩ hS hψ j‖
          ≤ ((3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * M_ψ :=
            mul_le_mul hint_le (hMψ j) (norm_nonneg _) (by positivity)
        _ = M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by ring
  have hs_near : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
      have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
  have hs_far : Summable (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then
      M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) :=
    (hsumm_inv1.mul_left (M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2)).of_nonneg_of_le
      (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
  have hsumm_tailD : Summable tailD :=
    Summable.of_norm_bounded (hs_near.add hs_far) fun j => (htailD_pt j).trans (by by_cases h : h ^ 2 * S.μ j ≤ 3 <;> simp [h])
  have hsumm_fsharp : Summable (fun j : ℕ => (f (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) :=
    summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
      have hgt : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle)
      rw [hsupp _ fun hm => hgt (by linarith [hm.2]), Complex.ofReal_zero, zero_mul]
  have hsumm_fconv : Summable (fun j : ℕ => ((∫ E in (1 / 2 : ℝ)..2, h⁻¹ * f E * kT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
      weightedCoeff hΩ hS hψ j) :=
    (hsumm_tailD.add hsumm_fsharp).congr fun j => by dsimp only [tailD]; push_cast; ring
  have hspec_sub : (∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h)) -
      (∑' j : ℕ, (f (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) = ∑' j, tailD j := by
    rw [hspec_eq, ← hsumm_fconv.tsum_sub hsumm_fsharp]
    congr 1; ext j; dsimp only [tailD]; push_cast; ring
  have htailD_norm : ‖∑' j, tailD j‖ ≤ (C_near + C_far) * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
    have hnorm1 : ‖∑' j, tailD j‖ ≤
        (∑' j : ℕ, if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2 else 0) +
        (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then
          M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) := by
      rw [← hs_near.tsum_add hs_far]
      exact (norm_tsum_le_tsum_norm hsumm_tailD.norm).trans
        (hsumm_tailD.norm.tsum_le_tsum (fun j => (htailD_pt j).trans (by by_cases h : h ^ 2 * S.μ j ≤ 3 <;> simp [h]))
          (hs_near.add hs_far))
    have hpow2 : h ^ ((2 : ℝ) - (d : ℝ)) ≤ h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    have hnear_ev : (∑' j : ℕ, if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2 else 0) ≤
        C_near * h ^ ((2 : ℝ) - (d : ℝ)) := by
      rw [tsum_eq_sum (s := hfin_low.toFinset) fun j hj => by have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]]
      rw [Finset.sum_congr rfl (g := fun _ => M_ψ * C_k2 * Bf2 * h ^ 2) fun j hj => by have hm : h ^ 2 * S.μ j ≤ 3 := Set.mem_ofPred.mp (hfin_low.mem_toFinset.mp hj); simp [hm], Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ hfin_low]
      have hpow_comb : (4 / h) ^ d * h ^ 2 = (4 : ℝ) ^ d * h ^ ((2 : ℝ) - (d : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast h d, ← Real.rpow_neg hh.le, ← Real.rpow_natCast h 2]
        calc (4 : ℝ) ^ d * h ^ (-(d : ℝ)) * h ^ ((2 : ℕ) : ℝ)
            = (4 : ℝ) ^ d * (h ^ ((2 : ℕ) : ℝ) * h ^ (-(d : ℝ))) := by ring
          _ = (4 : ℝ) ^ d * h ^ ((2 : ℝ) - (d : ℝ)) := by rw [← Real.rpow_add hh, Nat.cast_ofNat, sub_eq_add_neg]
      calc (({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).ncard : ℝ) * (M_ψ * C_k2 * Bf2 * h ^ 2)
          ≤ (B * (4 / h) ^ d) * (M_ψ * C_k2 * Bf2 * h ^ 2) := mul_le_mul_of_nonneg_right hncard_low (by positivity)
        _ = M_ψ * C_k2 * Bf2 * B * ((4 / h) ^ d * h ^ 2) := by ring
        _ = C_near * h ^ ((2 : ℝ) - (d : ℝ)) := by rw [hpow_comb]; dsimp only [C_near]; ring
    have hfar_ev : (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then
        M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
        C_far * h ^ ((2 : ℝ) - (d : ℝ)) := by
      have hrew : (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then
            M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) =
          fun j => (M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2) *
            (if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) := by
        ext j; split_ifs <;> ring
      rw [hrew, tsum_mul_left]
      have hpow_comb : h ^ 2 * h ^ (-(d : ℝ)) = h ^ ((2 : ℝ) - (d : ℝ)) := by
        rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh, Nat.cast_ofNat, sub_eq_add_neg]
      calc (M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2) * (∑' j, _)
          ≤ (M_ψ * (3 / 2) * Bf0 * K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2) * (2 * C_tail * B * h ^ (-(d : ℝ))) :=
            mul_le_mul_of_nonneg_left htsum_far (by positivity)
        _ = C_far * (h ^ 2 * h ^ (-(d : ℝ))) := by dsimp only [C_far]; ring
        _ = C_far * h ^ ((2 : ℝ) - (d : ℝ)) := by rw [hpow_comb]
    refine hnorm1.trans ?_
    calc _ ≤ (C_near + C_far) * h ^ ((2 : ℝ) - (d : ℝ)) := by linarith [hnear_ev, hfar_ev]
      _ ≤ (C_near + C_far) * h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow2 (by dsimp only [C_near, C_far]; positivity)
  -- Combine `hspec_sub` and `hint_dens`!
  rw [← hModel_eval]
  have htri_eq : (∑' j : ℕ, (f (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) -
        (∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E) =
      -((∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h)) -
          (∑' j : ℕ, (f (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j)) +
      ((∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (E / h)) -
          (∫ E in (1 / 2 : ℝ)..2, ((h⁻¹ * f E : ℝ) : ℂ) * ModelE E)) := by ring
  rw [htri_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, hspec_sub]
  nlinarith [htailD_norm, hint_dens, Real.rpow_pos_of_pos hh ((3 / 2 : ℝ) - (d : ℝ))]

/-! ## Section 4: Dyadic Telescoping for `fBase` (`main.tex:2012–2019`) -/

/-- Exact dyadic evaluation of `∑' j, fBase (h² μ_j) weightedCoeff j` up to `O(h^{3/2 - d})`
with ZERO logarithmic loss even at `d = 2`! -/
theorem dyadic_fBase_of_weighted_density (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    (hdens : WeightedDensityExpansion hΩ hD hS hψ) :
    ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 < C ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        ‖(∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) -
          (((a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) *
              ∫ E in (0 : ℝ)..1, fBase E * (((n + 1 : ℕ) : ℝ) / 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
           ((b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
              ∫ E in (0 : ℝ)..1, fBase E * (((n : ℕ) : ℝ) / 2 * E ^ (((n : ℕ) : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ)‖ ≤
          C * h ^ ((3 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  have hn1 : 1 ≤ n := by have := hΩ.1; omega
  let d : ℕ := n + 1
  obtain ⟨h₀_b, C_b, hh0_b, hCb_pos, hbump⟩ :=
    smooth_test_of_weighted_density hΩ hD hS hψ hdens dyadBump_contDiff (fun E hE => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hE
      rcases hE with h1 | h2
      · exact dyadBump_zero_of_le h1.le
      · exact dyadBump_zero_of_ge h2.le)
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨M_ψ, hMψ_nn, hMψ⟩ := exists_norm_weightedCoeff_le hΩ hS hψ
  let h₀ : ℝ := min 1 h₀_b
  have hh0_pos : 0 < h₀ := lt_min one_pos hh0_b
  -- Geometric ratio `r := 2 ^ (-(1/4 : ℝ)) < 1`
  let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let G_r : ℝ := (1 - r)⁻¹
  have hGr_pos : 0 < G_r := inv_pos.mpr (by linarith)
  -- Low-cutoff constant (`μ_j ≤ 3 / (2 * h₀²)`)
  let R_low : ℝ := Real.sqrt (3 / (2 * h₀ ^ 2)) + 1
  let C_low : ℝ := M_ψ * B * (1 + R_low) ^ d +
    |a d| * ‖weightedVol Ω ψ‖ * (2 / h₀ ^ 2) ^ ((d : ℝ) / 2) +
    |b d| * ‖weightedSurf Ω D ψ‖ * (2 / h₀ ^ 2) ^ ((n : ℝ) / 2)
  refine ⟨h₀, C_b * G_r + C_low + 1, hh0_pos, by dsimp only [C_low]; positivity, ?_⟩
  intro h hh hh₀
  have hh1 : h ≤ 1 := hh₀.trans (min_le_left _ _)
  have hhb : h ≤ h₀_b := hh₀.trans (min_le_right _ _)
  -- Choose `K : ℕ` with `(√2)^K * h ≤ h₀ < (√2)^(K + 1) * h`!
  let K : ℕ := Nat.floor (2 * Real.log (h₀ / h) / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_le_real : (K : ℝ) ≤ 2 * Real.log (h₀ / h) / Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hh).mpr hh₀))) hlog2.le)
  have hK_gt_real : 2 * Real.log (h₀ / h) / Real.log 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2K_le : (2 : ℝ) ^ ((K : ℝ) / 2) * h ≤ h₀ := by
    have h1 : ((K : ℝ) / 2) * Real.log 2 ≤ Real.log (h₀ / h) := by
      have := (le_div_iff₀ hlog2).mp hK_le_real; linarith
    have h2 : (2 : ℝ) ^ ((K : ℝ) / 2) ≤ h₀ / h := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hh0_pos hh))
    exact (le_div_iff₀ hh).mp h2
  have h2K_gt : h₀ ^ 2 / 2 < (2 : ℝ) ^ K * h ^ 2 := by
    have h1 : Real.log (h₀ / h) < (((K : ℝ) + 1) / 2) * Real.log 2 := by
      have := (div_lt_iff₀ hlog2).mp hK_gt_real; linarith
    have h2 : h₀ / h < (2 : ℝ) ^ (((K : ℝ) + 1) / 2) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      exact (Real.exp_log (div_pos hh0_pos hh)).symm.trans_lt (Real.exp_lt_exp.mpr h1)
    have hsq : (h₀ / h) ^ 2 < ((2 : ℝ) ^ (((K : ℝ) + 1) / 2)) ^ 2 :=
      pow_lt_pow_left₀ h2 (div_pos hh0_pos hh).le (by norm_num)
    have hrhs : ((2 : ℝ) ^ (((K : ℝ) + 1) / 2)) ^ 2 = 2 * (2 : ℝ) ^ K := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        show (((K : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring,
        Real.rpow_add zero_lt_two, Real.rpow_natCast, Real.rpow_one]; ring
    rw [div_pow, hrhs, div_lt_iff₀ (sq_pos_of_pos hh)] at hsq
    linarith
  -- Step 1: Shell-by-shell scaling of `dyadBump (2^(k+1) * h² * μ_j)` for `k ∈ Finset.range K`!
  let h_sh : ℕ → ℝ := fun k => (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * h
  have hhsh_pos : ∀ k : ℕ, 0 < h_sh k := fun k => by dsimp only [h_sh]; positivity
  have hhsh_sq : ∀ k : ℕ, h_sh k ^ 2 = (2 : ℝ) ^ (k + 1) * h ^ 2 := fun k => by
    dsimp only [h_sh]; rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
      show (((k + 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hhsh_le : ∀ k ∈ Finset.range K, h_sh k ≤ h₀_b := fun k hk => by
    have hk1 : k + 1 ≤ K := Finset.mem_range.mp hk
    have h1 : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ ((K : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk1) zero_le_two))
    exact ((mul_le_mul_of_nonneg_right h1 hh.le).trans h2K_le).trans (min_le_right _ _)
  -- Scaling of model integrals for each shell `k < K`
  have hmod_scale : ∀ (α : ℝ) (hα : 0 < α) (k : ℕ),
      (h_sh k) ^ (-2 * α) * (∫ E in (1 / 2 : ℝ)..2, dyadBump E * (α * E ^ (α - 1))) =
        h ^ (-2 * α) * (∫ E in (0 : ℝ)..1, dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1))) := fun α hα k => by
    let c : ℝ := (2 : ℝ) ^ (k + 1)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hch := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := c)
      (fun u => dyadBump u * (α * (u / c) ^ (α - 1)))
    simp only [mul_zero, mul_one, smul_eq_mul] at hch
    have hrew1 : (∫ E in (0 : ℝ)..1, dyadBump (c * E) * (α * E ^ (α - 1))) =
        c⁻¹ * ∫ u in (0 : ℝ)..c, dyadBump u * (α * (u / c) ^ (α - 1)) := by
      have hpt : (fun E : ℝ => dyadBump (c * E) * (α * E ^ (α - 1))) =
          fun E => dyadBump (c * E) * (α * ((c * E) / c) ^ (α - 1)) := by
        ext E; congr 3; field_simp [hc_pos.ne']
      rw [hpt]; exact hch hc_pos.ne'
    have hrew2 : (∫ u in (0 : ℝ)..c, dyadBump u * (α * (u / c) ^ (α - 1))) =
        c ^ (1 - α) * ∫ u in (1 / 2 : ℝ)..2, dyadBump u * (α * u ^ (α - 1)) := by
      -- Since `dyadBump` is supported in `[5/8, 3/2] ⊆ [1/2, 2] ⊆ [0, c]` (`c ≥ 2`)!
      have hc_ge2 : (2 : ℝ) ≤ c := by
        dsimp only [c]; exact le_self_pow₀ (by norm_num) (Nat.succ_ne_zero k)
      have h0_12 : (∫ u in (0 : ℝ)..(1 / 2), dyadBump u * (α * (u / c) ^ (α - 1))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
          rw [Set.uIcc_of_le (by norm_num)] at hu
          rw [dyadBump_zero_of_le (by linarith [hu.2]), zero_mul]]
        simp
      have h2_c : (∫ u in (2 : ℝ)..c, dyadBump u * (α * (u / c) ^ (α - 1))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
          rw [Set.uIcc_of_le hc_ge2] at hu
          rw [dyadBump_zero_of_ge (by linarith [hu.1]), zero_mul]]
        simp
      have hi1 : IntervalIntegrable (fun u : ℝ => dyadBump u * (α * (u / c) ^ (α - 1))) volume 0 (1 / 2) := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu => ?_
        rw [Set.uIoc_of_le (by norm_num)] at hu
        rw [dyadBump_zero_of_le (by linarith [hu.2]), zero_mul]
      have hi2 : IntervalIntegrable (fun u : ℝ => dyadBump u * (α * (u / c) ^ (α - 1))) volume (1 / 2) 2 :=
        (dyadBump_contDiff.continuous.continuousOn.mul (continuousOn_const.mul
          ((continuousOn_id.div_const c).rpow_const fun u hu => by
            dsimp only [id]; exact Or.inl (div_pos (by linarith [hu.1]) hc_pos).ne'))).intervalIntegrable_of_Icc (by norm_num)
      have hi3 : IntervalIntegrable (fun u : ℝ => dyadBump u * (α * (u / c) ^ (α - 1))) volume 2 c := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu => ?_
        rw [Set.uIoc_of_le hc_ge2] at hu
        rw [dyadBump_zero_of_ge (by linarith [hu.1]), zero_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h0_12, h2_c, zero_add, add_zero,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hu_pos : 0 < u := by linarith [hu.1]
      rw [Real.div_rpow hu_pos.le hc_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le,
        show -(α - 1) = 1 - α by ring]; ring
    have hpow_sh : (h_sh k) ^ (-2 * α) = h ^ (-2 * α) * c ^ (-α) := by
      dsimp only [h_sh, c]
      rw [Real.mul_rpow (by positivity) hh.le, ← Real.rpow_mul zero_le_two,
        show (((k + 1 : ℕ) : ℝ) / 2) * (-2 * α) = ((k + 1 : ℕ) : ℝ) * (-α) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]; ring
    rw [hrew1, hrew2, hpow_sh]
    have hc_comb : c⁻¹ * c ^ (1 - α) = c ^ (-α) := by
      rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]; congr 1; ring
    rw [← hc_comb]; ring
  -- Step 2: Sum shell errors for `k < K`
  let shellErr : ℕ → ℂ := fun k =>
    (∑' j : ℕ, (dyadBump ((2 : ℝ) ^ (k + 1) * (h ^ 2 * S.μ j)) : ℂ) * weightedCoeff hΩ hS hψ j) -
      (((a d * h ^ (-(d : ℝ)) *
          ∫ E in (0 : ℝ)..1, dyadBump ((2 : ℝ) ^ (k + 1) * E) * ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
       ((b d * h ^ (1 - (d : ℝ)) *
          ∫ E in (0 : ℝ)..1, dyadBump ((2 : ℝ) ^ (k + 1) * E) * ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ)
  have hshell_bd : ∀ k ∈ Finset.range K, ‖shellErr k‖ ≤ C_b * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * r ^ (k + 1) := fun k hk => by
    have h1 := hbump (hhsh_pos k) (hhsh_le k hk)
    have hts_eq : (∑' j : ℕ, (dyadBump ((2 : ℝ) ^ (k + 1) * (h ^ 2 * S.μ j)) : ℂ) * weightedCoeff hΩ hS hψ j) =
        ∑' j : ℕ, (dyadBump (h_sh k ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j := by
      congr 1; ext j; rw [hhsh_sq k, mul_assoc]
    have hm1 := hmod_scale ((d : ℝ) / 2) (by dsimp only [d]; positivity) k
    have hm2 := hmod_scale ((n : ℝ) / 2) (div_pos (by exact_mod_cast (show 0 < n by omega)) zero_lt_two) k
    have h2d : -2 * ((d : ℝ) / 2) = -(d : ℝ) := by ring
    have h2n : -2 * ((n : ℝ) / 2) = 1 - (d : ℝ) := by dsimp only [d]; push_cast; ring
    rw [h2d] at hm1; rw [h2n] at hm2
    have hse_eq : shellErr k =
        (∑' j : ℕ, (dyadBump (h_sh k ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) -
        (((a d * (h_sh k) ^ (-(d : ℝ)) *
            ∫ E in (1 / 2 : ℝ)..2, dyadBump E * ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
         ((b d * (h_sh k) ^ (1 - (d : ℝ)) *
            ∫ E in (1 / 2 : ℝ)..2, dyadBump E * ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ) := by
      dsimp only [shellErr]; rw [hts_eq, mul_assoc (a d), ← hm1, mul_assoc (b d), ← hm2]
      simp only [mul_assoc]
    rw [hse_eq]
    refine h1.trans ?_
    dsimp only [h_sh]
    rw [Real.mul_rpow (by positivity) hh.le, ← Real.rpow_mul zero_le_two]
    have hexp_le : (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) / 2) * ((3 / 2 : ℝ) - (d : ℝ))) ≤ r ^ (k + 1) := by
      dsimp only [r]
      rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hΩ.1
      nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity]
    calc C_b * ((2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) / 2) * ((3 / 2 : ℝ) - (d : ℝ))) * h ^ ((3 / 2 : ℝ) - (d : ℝ)))
        = C_b * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) / 2) * ((3 / 2 : ℝ) - (d : ℝ))) := by ring
      _ ≤ C_b * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * r ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hsum_shells : ‖∑ k ∈ Finset.range K, shellErr k‖ ≤ C_b * G_r * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hshell_bd).trans ?_)
    rw [← Finset.mul_sum]
    have hgeom : (∑ k ∈ Finset.range K, r ^ (k + 1)) ≤ G_r := by
      have h1 : (∑ k ∈ Finset.range K, r ^ (k + 1)) = r * ∑ k ∈ Finset.range K, r ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [h1, geom_sum_eq hr_lt1.ne]
      have h2 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        field_simp [hne, (show 1 - r ≠ 0 by linarith)]; ring
      rw [h2, div_eq_mul_inv]
      have h3 : 1 - r ^ K ≤ 1 := by linarith [pow_nonneg hr_pos.le K]
      dsimp only [G_r]
      calc r * ((1 - r ^ K) * (1 - r)⁻¹) ≤ 1 * (1 * (1 - r)⁻¹) :=
            mul_le_mul hr_lt1.le (mul_le_mul_of_nonneg_right h3 hGr_pos.le)
              (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt1.le)) hGr_pos.le) zero_le_one
        _ = (1 - r)⁻¹ := by ring
    calc C_b * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * ∑ k ∈ Finset.range K, r ^ (k + 1)
        ≤ C_b * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * G_r := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_b * G_r * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by ring
  -- Step 3: Low-cutoff spectral + model remainder (`1 - dyadCut (2^K * v)` is `O(1) ≤ O(h^{3/2 - d})`)!
  let lowErr : ℂ :=
    (∑' j : ℕ, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) -
      (((a d * h ^ (-(d : ℝ)) *
          ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
       ((b d * h ^ (1 - (d : ℝ)) *
          ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ)
  have hlow_bd : ‖lowErr‖ ≤ C_low * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
    have h1_le_pow : (1 : ℝ) ≤ h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hΩ.1
      have : h ^ ((3 / 2 : ℝ) - (d : ℝ)) ≥ h ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
      rwa [Real.rpow_zero] at this
    -- Spectral low sum is supported on `S.μ j ≤ 3 / (2 * h₀²) ≤ R_low^2`
    have hfin_l : ({j : ℕ | S.μ j ≤ R_low ^ 2} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 (R_low ^ 2 + 1))
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hge
      have hge' : N ≤ j := Nat.not_lt.mp hge
      have := hN j hge'
      linarith [Set.mem_ofPred.mp hj]
    have hlow_zero : ∀ j ∉ hfin_l.toFinset, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) *
        weightedCoeff hΩ hS hψ j = 0 := fun j hj => by
      have hgt : R_low ^ 2 < S.μ j := by
        by_contra hle; push Not at hle; exact hj (hfin_l.mem_toFinset.mpr hle)
      have hR_ge : 3 / (2 * h₀ ^ 2) < S.μ j := by
        have h1 : 3 / (2 * h₀ ^ 2) ≤ R_low ^ 2 := by
          dsimp only [R_low]
          have hsq : Real.sqrt (3 / (2 * h₀ ^ 2)) ^ 2 = 3 / (2 * h₀ ^ 2) := Real.sq_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (3 / (2 * h₀ ^ 2))]
        linarith
      have harg : 3 / 4 ≤ (2 : ℝ) ^ K * (h ^ 2 * S.μ j) := by
        have h1 : (h₀ ^ 2 / 2) * (3 / (2 * h₀ ^ 2)) = 3 / 4 := by field_simp [hh0_pos.ne']; ring
        have h2 : (h₀ ^ 2 / 2) * (3 / (2 * h₀ ^ 2)) ≤ ((2 : ℝ) ^ K * h ^ 2) * S.μ j :=
          mul_le_mul h2K_gt.le hR_ge.le (by positivity) (by positivity)
        linarith
      rw [dyadCut_one_of_ge harg, sub_self, Complex.ofReal_zero, zero_mul]
    have hspec_low : ‖∑' j : ℕ, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j‖ ≤
        M_ψ * B * (1 + R_low) ^ d := by
      rw [tsum_eq_sum hlow_zero]
      refine (norm_sum_le _ _).trans ?_
      have hle_sum : (∑ j ∈ hfin_l.toFinset, ‖((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j‖) ≤
          ∑ _ ∈ hfin_l.toFinset, M_ψ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (dyadCut_le_one _))]
        exact (mul_le_mul (by linarith [dyadCut_nonneg ((2 : ℝ) ^ K * (h ^ 2 * S.μ j))]) (hMψ j)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine hle_sum.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin_l]
      have hcard : (({j : ℕ | S.μ j ≤ R_low ^ 2} : Set ℕ).ncard : ℝ) ≤ B * (1 + R_low) ^ d := by
        have h1 : (({j : ℕ | S.μ j ≤ R_low ^ 2} : Set ℕ).ncard : ℝ) = count S.μ .closed 1 R_low := by
          unfold count; congr 1; congr 1; ext j; simp [Cut.test]
        rw [h1]; exact hgrowth R_low (by dsimp only [R_low]; positivity)
      calc _ ≤ (B * (1 + R_low) ^ d) * M_ψ := mul_le_mul_of_nonneg_right hcard hMψ_nn
        _ = M_ψ * B * (1 + R_low) ^ d := by ring
    -- Model low integrals: supported on `[0, min 1 (2 / h₀² * h²)]`!
    have hmod_low : ∀ (α : ℝ) (hα : 0 < α),
        |∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))| ≤
          ((2 / h₀ ^ 2) * h ^ 2) ^ α := fun α hα => by
      let u_cut : ℝ := min 1 ((2 / h₀ ^ 2) * h ^ 2)
      have huc_pos : 0 < u_cut := lt_min one_pos (by positivity)
      have huc_le1 : u_cut ≤ 1 := min_le_left _ _
      have hcut_gt : ∀ E : ℝ, u_cut < E → E ≤ 1 → 1 - dyadCut ((2 : ℝ) ^ K * E) = 0 := fun E hE hE1 => by
        have hE_gt : (2 / h₀ ^ 2) * h ^ 2 < E := by
          rcases min_lt_iff.mp hE with h1 | h2
          · linarith
          · exact h2
        have harg : 3 / 4 ≤ (2 : ℝ) ^ K * E := by
          have h1 : (2 : ℝ) ^ K * ((2 / h₀ ^ 2) * h ^ 2) = (2 / h₀ ^ 2) * ((2 : ℝ) ^ K * h ^ 2) := by ring
          have h2 : 1 < (2 / h₀ ^ 2) * ((2 : ℝ) ^ K * h ^ 2) := by
            have := mul_lt_mul_of_pos_left h2K_gt (show 0 < 2 / h₀ ^ 2 by positivity)
            rwa [show (2 / h₀ ^ 2) * (h₀ ^ 2 / 2) = 1 by field_simp [hh0_pos.ne']] at this
          have h3 : (2 : ℝ) ^ K * ((2 / h₀ ^ 2) * h ^ 2) < (2 : ℝ) ^ K * E :=
            mul_lt_mul_of_pos_left hE_gt (by positivity)
          linarith
        rw [dyadCut_one_of_ge harg, sub_self]
      have hint_a : IntervalIntegrable (fun E => (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))) volume 0 u_cut := by
        have hdom : IntervalIntegrable (fun E : ℝ => α * E ^ (α - 1)) volume 0 u_cut :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)).const_mul α
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huc_pos.le] at hdom ⊢
        refine hdom.mono' ((continuous_const.sub (dyadCut_contDiff.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
          ((continuousOn_const.mul (continuousOn_id.rpow_const fun E hE => Or.inl (mem_Ioc.mp hE).1.ne')).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
        have hpow_nn : 0 ≤ α * E ^ (α - 1) := mul_nonneg hα.le (Real.rpow_nonneg hE.1.le _)
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (dyadCut_le_one _)) hpow_nn)]
        exact (mul_le_mul_of_nonneg_right (by linarith [dyadCut_nonneg ((2 : ℝ) ^ K * E)]) hpow_nn).trans_eq (one_mul _)
      have hint_b : IntervalIntegrable (fun E => (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))) volume u_cut 1 := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun E hE => ?_
        rw [Set.uIoc_of_le huc_le1] at hE
        rw [hcut_gt E hE.1 hE.2, zero_mul]
      have hzero_b : (∫ E in u_cut..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))) = 0 := by
        rw [intervalIntegral.integral_of_le huc_le1]
        refine setIntegral_eq_zero_of_forall_eq_zero fun E hE => by rw [hcut_gt E hE.1 hE.2, zero_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b, hzero_b, add_zero]
      have hnn : 0 ≤ ∫ E in (0 : ℝ)..u_cut, (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1)) :=
        intervalIntegral.integral_nonneg huc_pos.le fun E hE =>
          mul_nonneg (sub_nonneg.mpr (dyadCut_le_one _)) (mul_nonneg hα.le (Real.rpow_nonneg hE.1 _))
      rw [abs_of_nonneg hnn]
      have hle_dom : (∫ E in (0 : ℝ)..u_cut, (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))) ≤
          ∫ E in (0 : ℝ)..u_cut, α * E ^ (α - 1) := by
        refine intervalIntegral.integral_mono_on huc_pos.le hint_a
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)).const_mul α) fun E hE => ?_
        exact (mul_le_mul_of_nonneg_right (by linarith [dyadCut_nonneg ((2 : ℝ) ^ K * E)])
          (mul_nonneg hα.le (Real.rpow_nonneg hE.1 _))).trans_eq (one_mul _)
      refine hle_dom.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)),
        show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero]
      have hsimp : α * (u_cut ^ α / α) = u_cut ^ α := by field_simp [hα.ne']
      rw [hsimp]
      exact Real.rpow_le_rpow huc_pos.le (min_le_right _ _) hα.le
    have hlow_1 : ‖lowErr‖ ≤ C_low := by
      dsimp only [lowErr]
      have htri1 := norm_sub_le
        (∑' j : ℕ, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j)
        (((a d * h ^ (-(d : ℝ)) *
            ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
         ((b d * h ^ (1 - (d : ℝ)) *
            ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ)
      have htri2 := norm_add_le
        (((a d * h ^ (-(d : ℝ)) *
            ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ)
        (((b d * h ^ (1 - (d : ℝ)) *
            ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ)
      have hm1 := hmod_low ((d : ℝ) / 2) (by dsimp only [d]; positivity)
      have hm2 := hmod_low ((n : ℝ) / 2) (div_pos (by exact_mod_cast (show 0 < n by omega)) zero_lt_two)
      have h1 : ‖((a d * h ^ (-(d : ℝ)) * ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) *
            ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ‖ ≤
          |a d| * ‖weightedVol Ω ψ‖ * (2 / h₀ ^ 2) ^ ((d : ℝ) / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hh (-(d : ℝ)))]
        rw [Real.mul_rpow (by positivity) (sq_nonneg h), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le,
          show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring] at hm1
        have hcancel : h ^ (-(d : ℝ)) * h ^ (d : ℝ) = 1 := by
          rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
        calc |a d| * h ^ (-(d : ℝ)) * |∫ E in (0 : ℝ)..1, _| * ‖weightedVol Ω ψ‖
            ≤ |a d| * h ^ (-(d : ℝ)) * ((2 / h₀ ^ 2) ^ ((d : ℝ) / 2) * h ^ (d : ℝ)) * ‖weightedVol Ω ψ‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by positivity)) (norm_nonneg _)
          _ = |a d| * ‖weightedVol Ω ψ‖ * (2 / h₀ ^ 2) ^ ((d : ℝ) / 2) * (h ^ (-(d : ℝ)) * h ^ (d : ℝ)) := by ring
          _ = |a d| * ‖weightedVol Ω ψ‖ * (2 / h₀ ^ 2) ^ ((d : ℝ) / 2) := by rw [hcancel, mul_one]
      have h2 : ‖((b d * h ^ (1 - (d : ℝ)) * ∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) *
            ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ‖ ≤
          |b d| * ‖weightedSurf Ω D ψ‖ * (2 / h₀ ^ 2) ^ ((n : ℝ) / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hh (1 - (d : ℝ)))]
        rw [Real.mul_rpow (by positivity) (sq_nonneg h), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le,
          show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring] at hm2
        have hcancel : h ^ (1 - (d : ℝ)) * h ^ (n : ℝ) = 1 := by
          rw [← Real.rpow_add hh, show 1 - (d : ℝ) + (n : ℝ) = 0 by dsimp only [d]; push_cast; ring, Real.rpow_zero]
        calc |b d| * h ^ (1 - (d : ℝ)) * |∫ E in (0 : ℝ)..1, _| * ‖weightedSurf Ω D ψ‖
            ≤ |b d| * h ^ (1 - (d : ℝ)) * ((2 / h₀ ^ 2) ^ ((n : ℝ) / 2) * h ^ (n : ℝ)) * ‖weightedSurf Ω D ψ‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by positivity)) (norm_nonneg _)
          _ = |b d| * ‖weightedSurf Ω D ψ‖ * (2 / h₀ ^ 2) ^ ((n : ℝ) / 2) * (h ^ (1 - (d : ℝ)) * h ^ (n : ℝ)) := by ring
          _ = |b d| * ‖weightedSurf Ω D ψ‖ * (2 / h₀ ^ 2) ^ ((n : ℝ) / 2) := by rw [hcancel, mul_one]
      dsimp only [C_low]; linarith [htri1, htri2, hspec_low, h1, h2]
    calc ‖lowErr‖ ≤ C_low := hlow_1
      _ = C_low * 1 := (mul_one _).symm
      _ ≤ C_low * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := mul_le_mul_of_nonneg_left h1_le_pow (by dsimp only [C_low]; positivity)
  -- Step 4: Combine telescoping identity `targetErr = lowErr + ∑ k < K, shellErr k`!
  have htel : (∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) -
        (((a d * h ^ (-(d : ℝ)) *
            ∫ E in (0 : ℝ)..1, fBase E * ((d : ℝ) / 2 * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
         ((b d * h ^ (1 - (d : ℝ)) *
            ∫ E in (0 : ℝ)..1, fBase E * ((n : ℝ) / 2 * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ) =
      lowErr + ∑ k ∈ Finset.range K, shellErr k := by
    -- Finite-support summability of `fBase`, low piece, and every shell
    have hfin_all : ({j : ℕ | h ^ 2 * S.μ j ≤ 2} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 (2 / h ^ 2 + 1))
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hge
      have hge' : N ≤ j := Nat.not_lt.mp hge
      have := hN j hge'
      have : S.μ j ≤ 2 / h ^ 2 := (le_div_iff₀ (sq_pos_of_pos hh)).mpr (by nlinarith [Set.mem_ofPred.mp hj])
      linarith
    have hts_tel : (∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) =
        (∑' j : ℕ, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) +
        ∑ k ∈ Finset.range K, ∑' j : ℕ, (dyadBump ((2 : ℝ) ^ (k + 1) * (h ^ 2 * S.μ j)) : ℂ) * weightedCoeff hΩ hS hψ j := by
      have hS_f : (∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) =
          ∑ j ∈ hfin_all.toFinset, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j :=
        tsum_eq_sum fun j hj => by
          have hgt : 2 < h ^ 2 * S.μ j := by by_contra hle; push Not at hle; exact hj (hfin_all.mem_toFinset.mpr hle)
          rw [fBase_zero_of_ge (by linarith), Complex.ofReal_zero, zero_mul]
      have hS_l : (∑' j : ℕ, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) =
          ∑ j ∈ hfin_all.toFinset, ((1 - dyadCut ((2 : ℝ) ^ K * (h ^ 2 * S.μ j)) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j :=
        tsum_eq_sum fun j hj => by
          have hgt : 2 < h ^ 2 * S.μ j := by by_contra hle; push Not at hle; exact hj (hfin_all.mem_toFinset.mpr hle)
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
          have harg : 3 / 4 ≤ (2 : ℝ) ^ K * (h ^ 2 * S.μ j) := by nlinarith
          rw [dyadCut_one_of_ge harg, sub_self, Complex.ofReal_zero, zero_mul]
      have hS_k : ∀ k ∈ Finset.range K,
          (∑' j : ℕ, (dyadBump ((2 : ℝ) ^ (k + 1) * (h ^ 2 * S.μ j)) : ℂ) * weightedCoeff hΩ hS hψ j) =
          ∑ j ∈ hfin_all.toFinset, (dyadBump ((2 : ℝ) ^ (k + 1) * (h ^ 2 * S.μ j)) : ℂ) * weightedCoeff hΩ hS hψ j := fun k _ =>
        tsum_eq_sum fun j hj => by
          have hgt : 2 < h ^ 2 * S.μ j := by by_contra hle; push Not at hle; exact hj (hfin_all.mem_toFinset.mpr hle)
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          rw [dyadBump_zero_of_ge (by nlinarith), Complex.ofReal_zero, zero_mul]
      rw [hS_f, hS_l, Finset.sum_congr rfl hS_k, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add, ← fBase_dyadic_telescope K]
    -- Integral telescoping on `[0, 1]` for any `α > 0`
    have hint_tel : ∀ (α : ℝ), 0 < α →
        (∫ E in (0 : ℝ)..1, fBase E * (α * E ^ (α - 1))) =
        (∫ E in (0 : ℝ)..1, (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))) +
        ∑ k ∈ Finset.range K, ∫ E in (0 : ℝ)..1, dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1)) := fun α hα => by
      have hi_dom : IntervalIntegrable (fun E : ℝ => α * E ^ (α - 1)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)).const_mul α
      have hi_bdd : ∀ (g : ℝ → ℝ), Continuous g → (∀ E, |g E| ≤ 2) →
          IntervalIntegrable (fun E => g E * (α * E ^ (α - 1))) volume 0 1 := fun g hg hgb => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi_dom ⊢
        refine (hi_dom.const_mul 2).mono' (hg.aestronglyMeasurable.mul
          ((continuousOn_const.mul (continuousOn_id.rpow_const fun E hE => Or.inl (mem_Ioc.mp hE).1.ne')).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hE.1.le _))]
        exact mul_le_mul_of_nonneg_right (hgb E) (mul_nonneg hα.le (Real.rpow_nonneg hE.1.le _))
      have hi_l : IntervalIntegrable (fun E => (1 - dyadCut ((2 : ℝ) ^ K * E)) * (α * E ^ (α - 1))) volume 0 1 :=
        hi_bdd _ (continuous_const.sub (dyadCut_contDiff.continuous.comp (continuous_const.mul continuous_id)))
          fun E => by rw [abs_of_nonneg (sub_nonneg.mpr (dyadCut_le_one _))]; linarith [dyadCut_nonneg ((2 : ℝ) ^ K * E)]
      have hi_k : ∀ k : ℕ,
          IntervalIntegrable (fun E => dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1))) volume 0 1 := fun k =>
        hi_bdd _ (dyadBump_contDiff.continuous.comp (continuous_const.mul continuous_id)) fun E => by
          unfold dyadBump
          have := abs_sub (dyadCut ((2 : ℝ) ^ (k + 1) * E)) (dyadCut ((2 : ℝ) ^ (k + 1) * E / 2))
          rw [abs_of_nonneg (dyadCut_nonneg _), abs_of_nonneg (dyadCut_nonneg _)] at this
          linarith [dyadCut_le_one ((2 : ℝ) ^ (k + 1) * E), dyadCut_le_one ((2 : ℝ) ^ (k + 1) * E / 2)]
      have hsum_int : ∀ M : ℕ,
          (IntervalIntegrable (fun E => ∑ k ∈ Finset.range M, dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1))) volume 0 1) ∧
          (∫ E in (0 : ℝ)..1, ∑ k ∈ Finset.range M, dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1))) =
            ∑ k ∈ Finset.range M, ∫ E in (0 : ℝ)..1, dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1)) := by
        intro M; induction M with
        | zero => simp [intervalIntegrable_const]
        | succ m ih =>
          have h1 : IntervalIntegrable (fun E => ∑ k ∈ Finset.range (m + 1), dyadBump ((2 : ℝ) ^ (k + 1) * E) * (α * E ^ (α - 1))) volume 0 1 := by
            simp_rw [Finset.sum_range_succ]; exact ih.1.add (hi_k m)
          refine ⟨h1, ?_⟩
          simp_rw [Finset.sum_range_succ]
          rw [intervalIntegral.integral_add ih.1 (hi_k m), ih.2]
      rw [← (hsum_int K).2, ← intervalIntegral.integral_add hi_l (hsum_int K).1]
      refine intervalIntegral.integral_congr fun E _ => ?_
      rw [← Finset.sum_mul, ← add_mul, ← fBase_dyadic_telescope K E]
    have hI1 := hint_tel ((d : ℝ) / 2) (by dsimp only [d]; positivity)
    have hI2 := hint_tel ((n : ℝ) / 2) (div_pos (by exact_mod_cast (show 0 < n by omega)) zero_lt_two)
    dsimp only [lowErr, shellErr]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Finset.mul_sum, hts_tel, hI1, hI2]
    push_cast; ring
  rw [htel]
  refine (norm_add_le _ _).trans ?_
  nlinarith [hlow_bd, hsum_shells, Real.rpow_pos_of_pos hh ((3 / 2 : ℝ) - (d : ℝ))]

/-! ## Section 5: Primitive Averaging (`main.tex:2033–2045`) → `WeightedShortTimeExpansion` & `ShortTimeExpansion` -/

set_option maxHeartbeats 1600000 in
/-- **P1-4 Full Primitive Wiring Theorem**:
`WeightedDensityExpansion` → `WeightedShortTimeExpansion` for ALL `Partition Ω D`,
`BasisFor Ω D 0 S`, and smooth weights `ψ`! -/
theorem weighted_shortTimeExpansion_of_density (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    (hdens : WeightedDensityExpansion hΩ hD hS hψ) :
    WeightedShortTimeExpansion hΩ hD hS hψ := by
  have hn1 : 1 ≤ n := by have := hΩ.1; omega
  let d : ℕ := n + 1
  obtain ⟨s₀, h₀_d, C_d, hs₀, hh0_d, hCd_pos, hdens_bd⟩ := hdens
  obtain ⟨h₀_f, C_f, hh0_f, hCf_pos, hfbase_bd⟩ :=
    dyadic_fBase_of_weighted_density hΩ hD hS hψ ⟨s₀, h₀_d, C_d, hs₀, hh0_d, hCd_pos, hdens_bd⟩
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨M_ψ, hMψ_nn, hMψ⟩ := exists_norm_weightedCoeff_le hΩ hS hψ
  obtain ⟨C_tail, hCtail_pos, htail_g⟩ := summable_and_tail_of_growth (n + 1) hΩ.1
  obtain ⟨C_k, hCk_nn, hker⟩ := ker_decay (n + 7)
  -- Uniform `C⁰` bound on `avgDens` and `C²` bound on `fBase`
  obtain ⟨M_z, hMz⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn avgDens_contDiff.continuous.continuousOn
  let Bz : ℝ := max M_z 0 + 1
  have hBz_pos : 0 < Bz := by dsimp only [Bz]; positivity
  have havg_bd : ∀ E ∈ Icc (1 / 2 : ℝ) 1, |avgDens E| ≤ Bz := fun E hE => by
    have := hMz E hE; rw [Real.norm_eq_abs] at this; dsimp only [Bz]; linarith [le_max_left M_z 0]
  have hfcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 fBase) := by
    have h1 : ContDiff ℝ ∞ (deriv fBase) := by
      have hd : deriv fBase = fun x => fderiv ℝ fBase x 1 := funext fun _ => rfl
      rw [hd]; exact (fBase_contDiff.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have h2 : iteratedDeriv 2 fBase = fun x => fderiv ℝ (deriv fBase) x 1 := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    rw [h2]; exact (h1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  obtain ⟨M_f2, hMf2⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn hfcd2.continuous.continuousOn
  let Bf2 : ℝ := max M_f2 0 + 1
  have hBf2_pos : 0 < Bf2 := by dsimp only [Bf2]; positivity
  have hf_bd2 : ∀ x : ℝ, |iteratedDeriv 2 fBase x| ≤ Bf2 := fun x => by
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 1
    · have := hMf2 x hx; rw [Real.norm_eq_abs] at this; dsimp only [Bf2]; linarith [le_max_left M_f2 0]
    · have hev : deriv fBase =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2
        · have hconst : fBase =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds (by linarith : x < 5 / 8))
              fun y hy => fBase_one_of_le hy.le
          filter_upwards [hconst.eventuallyEq_nhds] with y hy; rw [hy.deriv_eq, deriv_const]
        · have hconst : fBase =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds (by linarith : 3 / 4 < x))
              fun y hy => fBase_zero_of_ge hy.le
          filter_upwards [hconst.eventuallyEq_nhds] with y hy; rw [hy.deriv_eq, deriv_const]
      have h2 : iteratedDeriv 2 fBase =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [iteratedDeriv_succ, iteratedDeriv_one, hy.deriv_eq, deriv_const]
      rw [h2.eq_of_nhds, abs_zero]; exact hBf2_pos.le
  obtain ⟨C_k2, hCk2_pos, hconv_fb⟩ := conv_kT_sub_self_le hs₀ hBf2_pos.le fBase_contDiff hf_bd2
  obtain ⟨C_FT, hCFT_nn, hFT_dec⟩ := step_sub_FT_decay (d + 4)
  have hker_s0 : ∀ u : ℝ, kT s₀ u ≤ (s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7)) / (1 + |u|) ^ (n + 7) := fun u => by
    unfold kT
    have h1 := mul_le_mul_of_nonneg_left (hker (s₀ * u)) hs₀.le
    refine h1.trans ?_
    rw [abs_mul, abs_of_pos hs₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hbase : 1 + |u| ≤ max 1 s₀⁻¹ * (1 + s₀ * |u|) := by
      have h1a : 1 ≤ max 1 s₀⁻¹ := le_max_left 1 s₀⁻¹
      have h1b : s₀⁻¹ ≤ max 1 s₀⁻¹ := le_max_right 1 s₀⁻¹
      have hmul : |u| ≤ max 1 s₀⁻¹ * (s₀ * |u|) := by
        calc |u| = s₀⁻¹ * (s₀ * |u|) := by field_simp [hs₀.ne']
          _ ≤ max 1 s₀⁻¹ * (s₀ * |u|) := mul_le_mul_of_nonneg_right h1b (by positivity)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase (n + 7)
    rw [mul_pow] at hpow
    calc s₀ * C_k * (1 + |u|) ^ (n + 7) ≤ s₀ * C_k * (max 1 s₀⁻¹ ^ (n + 7) * (1 + s₀ * |u|) ^ (n + 7)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  let K_s0 : ℝ := s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7) + 1
  have hKs0_pos : 0 < K_s0 := by dsimp only [K_s0]; positivity
  -- Constant for density clause (`bdry_density * h^{2-d}` absorbed into `h^{1-d} √h`)
  let C_dens_bdry : ℝ := ((n : ℝ) / 2) * |b d| * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖weightedSurf Ω D ψ‖ + C_d
  -- Constants for primitive clause
  let C_FT_s0 : ℝ := C_FT * max 1 s₀⁻¹ ^ (d + 4) + 1
  let C_qnear : ℝ := M_ψ * C_k2 * Bf2 * B * (4 : ℝ) ^ d
  let C_qfar : ℝ := M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * (2 * C_tail * B)
  let C_q2 : ℝ := (1 / 4) * Bz * C_d
  let C_all : ℝ := max C_dens_bdry (C_f + C_qnear + C_qfar + C_q2) + 1
  let h₀ : ℝ := min 1 (min h₀_d h₀_f)
  refine ⟨s₀, h₀, C_all, hs₀, lt_min one_pos (lt_min hh0_d hh0_f), by dsimp only [C_all]; positivity, fun h hh hh₀ => ?_⟩
  have hh1 : h ≤ 1 := hh₀.trans (min_le_left _ _)
  have hhd : h ≤ h₀_d := hh₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhf : h ≤ h₀_f := hh₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrt_eq : h ^ (1 - (d : ℝ)) * Real.sqrt h = h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]; congr 1; ring
  constructor
  · -- Clause 1: Density on `[7/8, 9/8]`
    intro E hE
    have hE_12 : E ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hd_bd := hdens_bd hh hhd hE_12
    have hbdry_norm : ‖(((((n : ℕ) : ℝ) / 2) * b d * E ^ (((n : ℕ) : ℝ) / 2 - 1) *
          h ^ (2 - (d : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ‖ ≤
        ((n : ℝ) / 2) * |b d| * (2 : ℝ) ^ ((n : ℝ) / 2) * ‖weightedSurf Ω D ψ‖ * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith [hE.1]) _),
        abs_of_pos (Real.rpow_pos_of_pos hh _)]
      have hE_pow : E ^ ((n : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
        have h1 : E ^ ((n : ℝ) / 2 - 1) ≤ E ^ ((n : ℝ) / 2) * (1 / 2 : ℝ)⁻¹ := by
          have hE_pos : 0 < E := by linarith [hE.1]
          rw [sub_eq_add_neg, Real.rpow_add hE_pos, Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith [hE.1])) (by positivity)
        have h2 : E ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by linarith [hE.1]) (by linarith [hE.2]) (by positivity)
        -- Actually on `[7/8, 9/8]`, `E ≤ 9/8 ≤ 2` and `E ≥ 7/8 ≥ 1/2`: check `n = 1` gives `E^{-1/2} ≤ √2 = 2^{1/2}`!
        have hE_ge : (2 : ℝ)⁻¹ ≤ E := by linarith [hE.1]
        by_cases hn2 : 2 ≤ n
        · have hexp_nn : 0 ≤ (n : ℝ) / 2 - 1 := by
            have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          calc E ^ ((n : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) :=
                Real.rpow_le_rpow (by linarith [hE.1]) (by linarith [hE.2]) hexp_nn
            _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        · have hn_eq : n = 1 := by omega
          rw [hn_eq, Nat.cast_one]
          have hinv : E ^ ((1 : ℝ) / 2 - 1) = (E ^ (1 / 2 : ℝ))⁻¹ := by
            rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith [hE.1])]
          have h2inv : (2 : ℝ) ^ ((1 : ℝ) / 2) = ((2 : ℝ)⁻¹ ^ (1 / 2 : ℝ))⁻¹ := by
            rw [Real.inv_rpow zero_le_two, inv_inv]
          rw [hinv, h2inv]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hE_ge (by norm_num))
      have hh_pow : h ^ (2 - (d : ℝ)) ≤ h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
      calc (n : ℝ) / 2 * |b d| * E ^ ((n : ℝ) / 2 - 1) * h ^ (2 - (d : ℝ)) * ‖weightedSurf Ω D ψ‖
          ≤ (n : ℝ) / 2 * |b d| * (2 : ℝ) ^ ((n : ℝ) / 2) * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * ‖weightedSurf Ω D ψ‖ := by
            gcongr
        _ = _ := by ring
    have h52 : h ^ ((5 / 2 : ℝ) - (d : ℝ)) ≤ h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    have hsplit_d : weightedConvK hΩ hS hψ h s₀ (E / h) -
          (((((n + 1 : ℕ) : ℝ) / 2) * a d * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ =
        (weightedConvK hΩ hS hψ h s₀ (E / h) -
          ((((((n + 1 : ℕ) : ℝ) / 2) * a d * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
           (((((n : ℕ) : ℝ) / 2) * b d * E ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - (d : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ)) +
        (((((n : ℕ) : ℝ) / 2) * b d * E ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - (d : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ := by ring
    rw [mul_assoc C_all, show h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h = h ^ ((3 / 2 : ℝ) - (d : ℝ)) from hsqrt_eq,
      show weightedConvK hΩ hS hψ h s₀ (E / h) -
          (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ = _ from hsplit_d]
    refine (norm_add_le _ _).trans ?_
    have hd_bd' : ‖weightedConvK hΩ hS hψ h s₀ (E / h) - _‖ ≤ C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
      hd_bd.trans (mul_le_mul_of_nonneg_left h52 hCd_pos.le)
    have hleC : C_dens_bdry ≤ C_all := by dsimp only [C_all]; linarith [le_max_left C_dens_bdry (C_f + C_qnear + C_qfar + C_q2)]
    dsimp only [d, C_dens_bdry] at hd_bd' hbdry_norm hleC ⊢
    nlinarith [hd_bd', hbdry_norm, hleC, Real.rpow_pos_of_pos hh ((3 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ))]
  · -- Clause 2: Primitive `weightedConvF (1 / h)` via `main.tex:2040`!
    rw [mul_assoc C_all, show h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h = h ^ ((3 / 2 : ℝ) - (d : ℝ)) from hsqrt_eq]
    obtain ⟨hsumm_inv, htail_bd⟩ := htail_g (w := fun _ => 1) (B := B) (Wmax := 1) (T := 1) (h := h)
      hB_pos zero_le_one one_pos hh hh1 hS.2.2.2 hgrowth (fun _ => ⟨zero_le_one, le_rfl⟩)
    have hsumm_inv1 : Summable (fun j : ℕ => ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) :=
      (hsumm_inv (1 / h) (by positivity)).congr fun j => by dsimp only [d]; simp [one_div]
    have hfin_low : ({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 (3 / h ^ 2 + 1))
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hge
      have hge' : N ≤ j := Nat.not_lt.mp hge
      have := hN j hge'
      have : S.μ j ≤ 3 / h ^ 2 := (le_div_iff₀ (sq_pos_of_pos hh)).mpr (by nlinarith [Set.mem_ofPred.mp hj])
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
    have htsum_far : (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
        2 * C_tail * B * h ^ (-(d : ℝ)) := by
      have hpt : ∀ j : ℕ, (if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
          if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0 := fun j => by
        by_cases hlow : h ^ 2 * S.μ j ≤ 3
        · simp only [hlow, not_true_eq_false, ↓reduceIte]; split_ifs <;> positivity
        · simp only [hlow, not_false_eq_true, ↓reduceIte]; push Not at hlow
          have h3h : 3 / h < h * S.μ j := (div_lt_iff₀ hh).mpr (by nlinarith)
          have h1h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
          have h2h : (0 : ℝ) < 2 / h := by positivity
          have hgt : 1 / (8 * h) < |1 / h - h * S.μ j| := by
            have hsub1 : 2 / h < h * S.μ j - 1 / h := by
              have : 3 / h = 2 / h + 1 / h := by ring
              linarith
            have hneg1 : 1 / h - h * S.μ j < 0 := by linarith
            rw [abs_of_neg hneg1]
            have h8 : 1 / (8 * h) < 2 / h := by
              rw [show 1 / (8 * h) = (1 / 8) * (1 / h) by ring, show 2 / h = 2 * (1 / h) by ring]
              linarith
            linarith
          rw [ite_eq_left_iff.mpr (fun hnot => (hnot hgt).elim), one_mul]
          exact (one_div _).symm.le
      have hs1 : Summable (fun j => if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) :=
        hsumm_inv1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
      have hs2 : Summable (fun j => if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) :=
        (hsumm_inv (1 / h) (by positivity)).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by dsimp only [d]; split_ifs <;> first | exact le_rfl | positivity)
      refine (hs1.tsum_le_tsum hpt hs2).trans ?_
      have htb : (∑' j, if 1 / (8 * h) < |1 / h - h * S.μ j| then (1 : ℝ) / (1 + 1 * |1 / h - h * S.μ j|) ^ (d + 2) else 0) ≤
          C_tail * B * h ^ 2 := by
        dsimp only [d]; simpa [one_mul, one_pow, div_one] using htail_bd
      refine htb.trans ?_
      have h2_le : h ^ 2 ≤ h ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast h 2]
        exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
      have hCB : 0 < C_tail * B := mul_pos hCtail_pos hB_pos
      nlinarith [h2_le, hCB, Real.rpow_pos_of_pos hh (-(d : ℝ))]
    -- Uniform far bound for `FT s₀ (E/h - h μ_j)` for `h² μ_j > 3`, `E ∈ [1/2, 1]`!
    have hFT_far : ∀ j : ℕ, ¬ h ^ 2 * S.μ j ≤ 3 → ∀ E ∈ Icc (1 / 2 : ℝ) 1,
        FT s₀ (E / h - h * S.μ j) ≤ C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := fun j hlow E hE => by
      push Not at hlow
      have h3h : 3 / h < h * S.μ j := (div_lt_iff₀ hh).mpr (by nlinarith)
      have h1h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
      have h2h : (0 : ℝ) < 2 / h := by positivity
      have hEh : E / h ≤ 1 / h := div_le_div_of_nonneg_right hE.2 hh.le
      have hu_neg : E / h - h * S.μ j < 0 := by
        have : 3 / h = 2 / h + 1 / h := by ring
        linarith
      have hstep0 : stepFn .closed (E / h - h * S.μ j) = 0 := by unfold stepFn; simp [not_le.mpr hu_neg]
      have hdec := hFT_dec .closed hs₀ (E / h - h * S.μ j)
      rw [hstep0, zero_sub, abs_neg, abs_of_nonneg (FT_nonneg hs₀.le _)] at hdec
      have hbase : 1 + |E / h - h * S.μ j| ≤ max 1 s₀⁻¹ * (1 + s₀ * |E / h - h * S.μ j|) := by
        have h1a : 1 ≤ max 1 s₀⁻¹ := le_max_left 1 s₀⁻¹
        have h1b : s₀⁻¹ ≤ max 1 s₀⁻¹ := le_max_right 1 s₀⁻¹
        have hmul : |E / h - h * S.μ j| ≤ max 1 s₀⁻¹ * (s₀ * |E / h - h * S.μ j|) := by
          calc |E / h - h * S.μ j| = s₀⁻¹ * (s₀ * |E / h - h * S.μ j|) := by field_simp [hs₀.ne']
            _ ≤ max 1 s₀⁻¹ * (s₀ * |E / h - h * S.μ j|) := mul_le_mul_of_nonneg_right h1b (by positivity)
        linarith
      have h2 : 1 / h < h * S.μ j - E / h := by
        have : 3 / h = 2 / h + 1 / h := by ring
        have : 2 / h = 1 / h + 1 / h := by ring
        linarith
      have hcomp : 1 + |1 / h - h * S.μ j| ≤ 2 * (1 + |E / h - h * S.μ j|) := by
        have h3 : (1 - E) / h ≤ 1 / h := div_le_div_of_nonneg_right (by linarith [hE.1]) hh.le
        have hneg1 : 1 / h - h * S.μ j < 0 := by
          have : 3 / h = 2 / h + 1 / h := by ring
          linarith
        rw [abs_of_neg hneg1, abs_of_neg hu_neg]
        have hrel : -(1 / h - h * S.μ j) = -(E / h - h * S.μ j) - (1 - E) / h := by ring
        linarith
      have h1u : h⁻¹ ≤ 1 + |E / h - h * S.μ j| := by
        rw [abs_of_neg hu_neg]; rw [one_div] at h2; linarith
      have h1 : FT s₀ (E / h - h * S.μ j) ≤ C_FT_s0 / (1 + |E / h - h * S.μ j|) ^ (d + 4) := by
        refine hdec.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow := pow_le_pow_left₀ (by positivity) hbase (d + 4); rw [mul_pow] at hpow
        have hCle : C_FT * max 1 s₀⁻¹ ^ (d + 4) ≤ C_FT_s0 := by dsimp only [C_FT_s0]; linarith
        calc C_FT * (1 + |E / h - h * S.μ j|) ^ (d + 4)
            ≤ C_FT * (max 1 s₀⁻¹ ^ (d + 4) * (1 + s₀ * |E / h - h * S.μ j|) ^ (d + 4)) :=
              mul_le_mul_of_nonneg_left hpow hCFT_nn
          _ = (C_FT * max 1 s₀⁻¹ ^ (d + 4)) * (1 + s₀ * |E / h - h * S.μ j|) ^ (d + 4) := by ring
          _ ≤ C_FT_s0 * (1 + s₀ * |E / h - h * S.μ j|) ^ (d + 4) :=
              mul_le_mul_of_nonneg_right hCle (by positivity)
      refine h1.trans ?_
      have hpow_sp : (1 + |E / h - h * S.μ j|) ^ (d + 4) =
          (1 + |E / h - h * S.μ j|) ^ (d + 2) * (1 + |E / h - h * S.μ j|) ^ 2 := by
        rw [← pow_add]
      rw [hpow_sp, div_eq_mul_inv, mul_inv]
      have hinv2 : ((1 + |E / h - h * S.μ j|) ^ 2)⁻¹ ≤ h ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1u 2; rw [inv_pow] at this
        exact (inv_anti₀ (by positivity) this).trans_eq (inv_inv _)
      have hinvd : ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ ≤ (2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
        have := pow_le_pow_left₀ (by positivity) hcomp (d + 2); rw [mul_pow] at this
        have hi := inv_anti₀ (by positivity) this; rw [mul_inv] at hi
        calc ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹
            = (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ (d + 2))⁻¹ * ((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹) := by
              field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) (d + 2)).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
      have h2le : (2 : ℝ) ^ (d + 2) ≤ (2 : ℝ) ^ (d + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc C_FT_s0 * (((1 + |E / h - h * S.μ j|) ^ (d + 2))⁻¹ * ((1 + |E / h - h * S.μ j|) ^ 2)⁻¹)
          ≤ C_FT_s0 * (((2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * h ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hinvd hinv2 (by positivity) (by positivity)) (by dsimp only [C_FT_s0]; positivity)
        _ ≤ C_FT_s0 * (((2 : ℝ) ^ (d + 4) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * h ^ 2) := by
            gcongr
        _ = C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by ring
    -- Exact `Q(1) = Q_avg + Q_int` decomposition (`main.tex:2040`)!
    -- Per-mode FTC: `FT s₀ (1/h - h μ_j) - FT s₀ (E/h - h μ_j) = ∫ u in E..1, h⁻¹ * kT s₀ (u/h - h μ_j)`
    have hFT_diff : ∀ (j : ℕ) (E : ℝ), E ∈ Icc (1 / 2 : ℝ) 1 →
        FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j) =
        ∫ u in E..1, h⁻¹ * kT s₀ (u / h - h * S.μ j) := fun j E hE => by
      have hftc_v : ∀ a b : ℝ, a ≤ b → FT s₀ b - FT s₀ a = ∫ v in a..b, kT s₀ v := fun a b hab => by
        unfold FT
        rw [intervalIntegral.integral_of_le hab]
        have hdisj : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2.1
        have hunion : Iic a ∪ Ioc a b = Iic b := Set.Iic_union_Ioc_eq_Iic hab
        have hi1 : IntegrableOn (kT s₀) (Iic a) volume := (kT_integrable hs₀).integrableOn
        have hi2 : IntegrableOn (kT s₀) (Ioc a b) volume := (kT_integrable hs₀).integrableOn
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]; ring
      rw [hftc_v (E / h - h * S.μ j) (1 / h - h * S.μ j) (by gcongr; exact hE.2)]
      have hch := intervalIntegral.integral_comp_sub_right (f := kT s₀) (a := E / h) (b := 1 / h) (d := h * S.μ j)
      rw [← hch]
      have hch2 := intervalIntegral.integral_comp_div (f := fun x => kT s₀ (x - h * S.μ j)) (a := E) (b := 1) (c := h)
      rw [smul_eq_mul] at hch2
      rw [intervalIntegral.integral_const_mul]
      calc (∫ x in E / h..1 / h, kT s₀ (x - h * S.μ j))
          = h⁻¹ * (h * ∫ x in E / h..1 / h, kT s₀ (x - h * S.μ j)) := by field_simp [hh.ne']
        _ = h⁻¹ * ∫ x in E..1, kT s₀ (x / h - h * S.μ j) := by rw [← hch2 hh.ne']
    -- Per-mode derivative of `E ↦ FT s₀ (E / h - h * S.μ j)`
    have hFT_deriv_all : ∀ (j : ℕ) (E : ℝ), HasDerivAt (fun x => FT s₀ (x / h - h * S.μ j))
        (h⁻¹ * kT s₀ (E / h - h * S.μ j)) E := fun j E => by
      have h1 : HasDerivAt (FT s₀) (kT s₀ (E / h - h * S.μ j)) (E / h - h * S.μ j) := by
        have hftc : ∀ x : ℝ, FT s₀ x = FT s₀ 0 + ∫ v in (0 : ℝ)..x, kT s₀ v := fun x => by
          rcases le_or_gt 0 x with hx | hx
          · unfold FT; rw [intervalIntegral.integral_of_le hx]
            have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1 h2.1
            rw [← Set.Iic_union_Ioc_eq_Iic hx, setIntegral_union hdisj measurableSet_Ioc
              (kT_integrable hs₀).integrableOn (kT_integrable hs₀).integrableOn]
          · unfold FT; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le]
            have hdisj : Disjoint (Iic x) (Ioc x (0 : ℝ)) := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1 h2.1
            have hu := setIntegral_union hdisj measurableSet_Ioc
              (kT_integrable hs₀).integrableOn (kT_integrable hs₀).integrableOn
            rw [Set.Iic_union_Ioc_eq_Iic hx.le] at hu; linarith
        have hcont_k : Continuous (kT s₀) := continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id))
        have h2 := intervalIntegral.integral_hasDerivAt_right (hcont_k.intervalIntegrable 0 (E / h - h * S.μ j))
          (hcont_k.stronglyMeasurableAtFilter _ _) hcont_k.continuousAt
        have h3 := h2.const_add (FT s₀ 0)
        have heq : (fun x : ℝ => FT s₀ 0 + ∫ v in (0 : ℝ)..x, kT s₀ v) = FT s₀ :=
          funext fun x => (hftc x).symm
        rw [← heq]; exact h3
      have h2 : HasDerivAt (fun x => x / h - h * S.μ j) h⁻¹ E := by
        have h2a := ((hasDerivAt_id E).div_const h).sub_const (h * S.μ j)
        rwa [one_div] at h2a
      have h3 := h1.comp E h2
      rw [mul_comm (kT s₀ _)] at h3
      exact h3
    -- Per-mode IBP on `[1/2, 1]`: `∫ E in (1/2)..1, avgDens E * FT s₀ (E/h - h μ_j) = ∫ w, fBase (h² μ_j + h w) * kT s₀ w`!
    have hFT_ibp : ∀ j : ℕ,
        (∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j)) =
        ∫ w : ℝ, fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w := fun j => by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 / 2 : ℝ)) (b := 1)
        (u := fun E => -fBase E) (v := fun E => FT s₀ (E / h - h * S.μ j))
        (u' := avgDens) (v' := fun E => h⁻¹ * kT s₀ (E / h - h * S.μ j))
        (fun E _ => by
          have hd := ((hasDerivAt_const E (1 : ℝ)).sub (dyadCut_contDiff.differentiable (by simp) E).hasDerivAt).neg
          have hfn : -((fun _ : ℝ => (1 : ℝ)) - dyadCut) = fun x => -fBase x := rfl
          have hdv : -((0 : ℝ) - deriv dyadCut E) = avgDens E := by unfold avgDens; ring
          rwa [hfn, hdv] at hd)
        (fun E _ => hFT_deriv_all j E)
        (avgDens_contDiff.continuous.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.mul (ker_continuous.comp (continuous_const.mul
          ((continuous_id.div_const h).sub continuous_const))))).intervalIntegrable _ _)
      rw [fBase_zero_of_ge (by norm_num), neg_zero, zero_mul, fBase_one_of_le (by norm_num),
        neg_one_mul, zero_sub, neg_neg] at hibp
      have hneg_l : (∫ E in (1 / 2 : ℝ)..1, (-fBase E) * (h⁻¹ * kT s₀ (E / h - h * S.μ j))) =
          -(∫ E in (1 / 2 : ℝ)..1, fBase E * (h⁻¹ * kT s₀ (E / h - h * S.μ j))) := by
        simp only [neg_mul, intervalIntegral.integral_neg]
      have hibp2 : (∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j)) =
          FT s₀ ((1 / 2) / h - h * S.μ j) + ∫ E in (1 / 2 : ℝ)..1, h⁻¹ * fBase E * kT s₀ (E / h - h * S.μ j) := by
        have h1 : (∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j)) =
            FT s₀ ((1 / 2) / h - h * S.μ j) + ∫ E in (1 / 2 : ℝ)..1, fBase E * (h⁻¹ * kT s₀ (E / h - h * S.μ j)) := by
          linarith [hibp, hneg_l]
        rw [h1]; congr 1; refine intervalIntegral.integral_congr fun E _ => by ring
      -- Rewrite `FT s₀ ((1/2)/h - h μ_j) + ∫_{1/2}^1 h⁻¹ fBase E kT s₀ (E/h - h μ_j) = ∫ w, fBase (h² μ_j + h w) kT s₀ w`!
      rw [hibp2]
      have hint_w : Integrable (fun w : ℝ => fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w) volume := by
        refine (kT_integrable hs₀).mono'
          ((fBase_contDiff.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (continuous_const.mul (ker_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
          (Eventually.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (fBase_nonneg _) (kT_nonneg hs₀.le _))]
        exact (mul_le_mul_of_nonneg_right (fBase_le_one _) (kT_nonneg hs₀.le _)).trans_eq (one_mul _)
      have hsplit_w : (∫ w : ℝ, fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w) =
          (∫ w in Iic ((1 / 2) / h - h * S.μ j), fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w) +
          (∫ w in Ioc ((1 / 2) / h - h * S.μ j) (1 / h - h * S.μ j), fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w) := by
        have hzero_hi : (∫ w in Ioi (1 / h - h * S.μ j), fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
          have h1 : 1 < h ^ 2 * S.μ j + h * w := by
            have := sub_lt_iff_lt_add.mp (mem_Ioi.mp hw)
            have := mul_lt_mul_of_pos_left this hh
            have hhl : h * (1 / h) = 1 := by field_simp [hh.ne']
            linarith [show h * (w + h * S.μ j) = h ^ 2 * S.μ j + h * w by ring]
          rw [fBase_zero_of_ge (by linarith), zero_mul]
        have hu1 : Iic (1 / h - h * S.μ j) ∪ Ioi (1 / h - h * S.μ j) = univ := Iic_union_Ioi
        have hd1 : Disjoint (Iic (1 / h - h * S.μ j)) (Ioi (1 / h - h * S.μ j)) := Iic_disjoint_Ioi le_rfl
        have hu2 : Iic ((1 / 2) / h - h * S.μ j) ∪ Ioc ((1 / 2) / h - h * S.μ j) (1 / h - h * S.μ j) = Iic (1 / h - h * S.μ j) :=
          Iic_union_Ioc_eq_Iic (by gcongr; norm_num)
        have hd2 : Disjoint (Iic ((1 / 2) / h - h * S.μ j)) (Ioc ((1 / 2) / h - h * S.μ j) (1 / h - h * S.μ j)) :=
          Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2.1
        rw [← setIntegral_univ, ← hu1, setIntegral_union hd1 measurableSet_Ioi hint_w.integrableOn hint_w.integrableOn,
          hzero_hi, add_zero, ← hu2, setIntegral_union hd2 measurableSet_Ioc hint_w.integrableOn hint_w.integrableOn]
      rw [hsplit_w]
      congr 1
      · unfold FT
        refine setIntegral_congr_fun measurableSet_Iic fun w hw => ?_
        have h1 : h ^ 2 * S.μ j + h * w ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left (mem_Iic.mp hw) hh.le
          have hhl : h * ((1 / 2) / h - h * S.μ j) = 1 / 2 - h ^ 2 * S.μ j := by field_simp [hh.ne']
          linarith
        rw [fBase_one_of_le (by linarith), one_mul]
      · rw [← intervalIntegral.integral_of_le (by gcongr; norm_num : (1 / 2 : ℝ) / h - h * S.μ j ≤ 1 / h - h * S.μ j)]
        have hch1 := intervalIntegral.integral_comp_sub_right
          (f := fun x => fBase (h ^ 2 * S.μ j + h * (x - h * S.μ j)) * kT s₀ (x - h * S.μ j))
          (a := (1 / 2) / h) (b := 1 / h) (d := h * S.μ j)
        have hch2 := intervalIntegral.integral_comp_div
          (f := fun x => fBase (h * x) * kT s₀ (x - h * S.μ j)) (a := (1 / 2 : ℝ)) (b := 1) (c := h)
        rw [smul_eq_mul] at hch2
        have hrew : (∫ x in (1 / 2 : ℝ)..1, h⁻¹ * fBase x * kT s₀ (x / h - h * S.μ j)) =
            h⁻¹ * ∫ x in (1 / 2 : ℝ)..1, fBase (h * (x / h)) * kT s₀ (x / h - h * S.μ j) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [mul_div_cancel₀ x hh.ne']; ring
        rw [hrew, hch2 hh.ne', ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
        have hpt : (fun x : ℝ => fBase (h * x) * kT s₀ (x - h * S.μ j)) =
            fun x => fBase (h ^ 2 * S.μ j + h * (x - h * S.μ j)) * kT s₀ (x - h * S.μ j) := by
          ext x; congr 2; ring
        rw [hpt]
        have hch3 := intervalIntegral.integral_comp_sub_right
          (f := fun w => fBase (h ^ 2 * S.μ j + h * w) * kT s₀ w)
          (a := (1 / 2) / h) (b := 1 / h) (d := h * S.μ j)
        exact hch3
    -- Now assemble `Q(1) = Q_avg + Q_int` at the spectral level!
    let Q_avg : ℂ := ∑' j : ℕ, ((∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
      weightedCoeff hΩ hS hψ j
    let Q_int : ℂ := ∫ E in (1 / 2 : ℝ)..1, (avgDens E : ℂ) *
      (∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h))
    -- Prove `weightedConvF (1 / h) = Q_avg + Q_int`
    have hQ_decomp : weightedConvF hΩ hS hψ h s₀ (1 / h) = Q_avg + Q_int := by
      -- First prove `∫ u in E..1, h⁻¹ * weightedConvK(u/h) = ∑' j, (FT(1/h - h μ_j) - FT(E/h - h μ_j)) weightedCoeff j`
      have hQ_diff : ∀ E ∈ Icc (1 / 2 : ℝ) 1,
          (∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) =
          ∑' j : ℕ, ((FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
            weightedCoeff hΩ hS hψ j := fun E hE => by
        let G_j : ℕ → ℝ → ℂ := fun j u => ((h⁻¹ * kT s₀ (u / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j
        have hG_meas : ∀ j, AEStronglyMeasurable (G_j j) (volume.restrict (Ioc E 1)) := fun j =>
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul (ker_continuous.comp
            (continuous_const.mul ((continuous_id.div_const h).sub continuous_const)))))).mul continuous_const).aestronglyMeasurable
        have hG_lint : ∑' j : ℕ, ∫⁻ u in Ioc E 1, ‖G_j j u‖ₑ ∂volume ≠ ⊤ := by
          have hfar_k : ∀ j, ¬ h ^ 2 * S.μ j ≤ 3 → ∀ u ∈ Ioc E 1,
              kT s₀ (u / h - h * S.μ j) ≤ K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 3 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := fun j hlow u hu => by
            push Not at hlow
            have hu12 : u ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hE.1, hu.1], by linarith [hu.2]⟩
            have h3h : 3 / h < h * S.μ j := (div_lt_iff₀ hh).mpr (by nlinarith)
            have h1h : (0 : ℝ) < 1 / h := one_div_pos.mpr hh
            have h2h : (0 : ℝ) < 2 / h := by positivity
            have h2 : 1 / h < h * S.μ j - u / h := by
              have : u / h ≤ 2 / h := div_le_div_of_nonneg_right hu12.2 hh.le
              have : 3 / h = 2 / h + 1 / h := by ring
              linarith
            have hcomp : 1 + |1 / h - h * S.μ j| ≤ 2 * (1 + |u / h - h * S.μ j|) := by
              have h3 : (u - 1) / h ≤ 1 / h := div_le_div_of_nonneg_right (by linarith [hu12.2]) hh.le
              have hneg1 : 1 / h - h * S.μ j < 0 := by
                have : 3 / h = 2 / h + 1 / h := by ring
                linarith
              have hneg2 : u / h - h * S.μ j < 0 := by linarith
              rw [abs_of_neg hneg1, abs_of_neg hneg2]
              have hrel : -(1 / h - h * S.μ j) = -(u / h - h * S.μ j) + (u - 1) / h := by ring
              linarith
            have h1u : h⁻¹ ≤ 1 + |u / h - h * S.μ j| := by
              have hneg2 : u / h - h * S.μ j < 0 := by linarith
              rw [abs_of_neg hneg2]; rw [one_div] at h2; linarith
            refine (hker_s0 _).trans ?_
            have hpow_split : (1 + |u / h - h * S.μ j|) ^ (n + 7) =
                (1 + |u / h - h * S.μ j|) ^ 3 * (1 + |u / h - h * S.μ j|) ^ (d + 2) * (1 + |u / h - h * S.μ j|) ^ 1 := by
              dsimp only [d]; rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpow_split]
            have hinv3 : ((1 + |u / h - h * S.μ j|) ^ 3)⁻¹ ≤ h ^ 3 := by
              have := pow_le_pow_left₀ (by positivity) h1u 3; rw [inv_pow] at this
              exact (inv_anti₀ (by positivity) this).trans_eq (inv_inv _)
            have hinvd : ((1 + |u / h - h * S.μ j|) ^ (d + 2))⁻¹ ≤ (2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
              have := pow_le_pow_left₀ (by positivity) hcomp (d + 2); rw [mul_pow] at this
              have hi := inv_anti₀ (by positivity) this; rw [mul_inv] at hi
              calc ((1 + |u / h - h * S.μ j|) ^ (d + 2))⁻¹
                  = (2 : ℝ) ^ (d + 2) * (((2 : ℝ) ^ (d + 2))⁻¹ * ((1 + |u / h - h * S.μ j|) ^ (d + 2))⁻¹) := by
                    field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) (d + 2)).ne']
                _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
            have hinv1 : ((1 + |u / h - h * S.μ j|) ^ 1)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by rw [pow_one]; linarith [abs_nonneg (u / h - h * S.μ j)])
            calc s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7) /
                  ((1 + |u / h - h * S.μ j|) ^ 3 * (1 + |u / h - h * S.μ j|) ^ (d + 2) * (1 + |u / h - h * S.μ j|) ^ 1)
                = (s₀ * C_k * max 1 s₀⁻¹ ^ (n + 7)) *
                    (((1 + |u / h - h * S.μ j|) ^ 3)⁻¹ * ((1 + |u / h - h * S.μ j|) ^ (d + 2))⁻¹ *
                      ((1 + |u / h - h * S.μ j|) ^ 1)⁻¹) := by rw [div_eq_mul_inv, mul_inv, mul_inv]
              _ ≤ K_s0 * (h ^ 3 * ((2 : ℝ) ^ (d + 2) * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * 1) := by
                  refine mul_le_mul (by dsimp only [K_s0]; linarith) ?_ (by positivity) hKs0_pos.le
                  exact mul_le_mul (mul_le_mul hinv3 hinvd (by positivity) (by positivity)) hinv1 (by positivity) (by positivity)
              _ = _ := by ring
          let B_g : ℕ → ℝ := fun j =>
            if h ^ 2 * S.μ j ≤ 3 then h⁻¹ * K_s0 * M_ψ
            else K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹
          have hBg_summ : Summable B_g := by
            have hs1 : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then h⁻¹ * K_s0 * M_ψ else 0) :=
              summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
                have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
            have hs2 : Summable (fun j => K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) :=
              hsumm_inv1.mul_left _
            exact (hs1.add hs2).of_nonneg_of_le (fun j => by dsimp only [B_g]; split_ifs <;> positivity)
              (fun j => by dsimp only [B_g]; split_ifs <;> linarith [show 0 ≤ K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity])
          have hdom_le : ∀ j, (∫⁻ u in Ioc E 1, ‖G_j j u‖ₑ ∂volume) ≤ ENNReal.ofReal (B_g j) := fun j => by
            have hpt : ∀ u ∈ Ioc E 1, ‖G_j j u‖ ≤ B_g j := fun u hu => by
              dsimp only [G_j, B_g]
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (kT_nonneg hs₀.le _))]
              by_cases hlow : h ^ 2 * S.μ j ≤ 3
              · simp only [hlow, ↓reduceIte]
                have hk_le : kT s₀ (u / h - h * S.μ j) ≤ K_s0 :=
                  (hker_s0 _).trans ((div_le_self (by positivity) (one_le_pow₀ (by linarith [abs_nonneg (u / h - h * S.μ j)]))).trans (by dsimp only [K_s0]; linarith))
                exact mul_le_mul (mul_le_mul_of_nonneg_left hk_le (by positivity)) (hMψ j) (norm_nonneg _) (by positivity)
              · simp only [hlow, ↓reduceIte]
                have hfk := hfar_k j hlow u hu
                calc h⁻¹ * kT s₀ (u / h - h * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖
                    ≤ h⁻¹ * (K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 3 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * M_ψ :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hfk (by positivity)) (hMψ j) (norm_nonneg _) (by positivity)
                  _ = K_s0 * (2 : ℝ) ^ (d + 2) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
                      field_simp [hh.ne']
            have h1 : (∫⁻ u in Ioc E 1, ‖G_j j u‖ₑ ∂volume) ≤ ∫⁻ _ in Ioc E 1, ENNReal.ofReal (B_g j) ∂volume :=
              setLIntegral_mono' measurableSet_Ioc fun u hu => by
                have he : ‖G_j j u‖ₑ = ENNReal.ofReal ‖G_j j u‖ := by
                  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
                rw [he]; exact ENNReal.ofReal_le_ofReal (hpt u hu)
            refine h1.trans ?_
            rw [setLIntegral_const, Real.volume_Ioc]
            have hvol_le : ENNReal.ofReal (1 - E) ≤ 1 := by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hE.1])
            calc ENNReal.ofReal (B_g j) * ENNReal.ofReal (1 - E)
                ≤ ENNReal.ofReal (B_g j) * 1 := by gcongr
              _ = ENNReal.ofReal (B_g j) := mul_one _
          have hsum_ne : (∑' j, ENNReal.ofReal (B_g j)) ≠ ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp only [B_g]; split_ifs <;> positivity) hBg_summ]
            exact ENNReal.ofReal_ne_top
          exact ne_top_of_le_ne_top hsum_ne (tsum_le_tsum hdom_le)
        rw [intervalIntegral.integral_of_le hE.2]
        have hlhs : (∫ u in Ioc E 1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) =
            ∫ u in Ioc E 1, ∑' j, G_j j u := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          dsimp only [G_j]; unfold weightedConvK; rw [← tsum_mul_left]; congr 1; ext j; push_cast; ring
        rw [hlhs, MeasureTheory.integral_tsum hG_meas hG_lint]
        congr 1; ext j
        dsimp only [G_j]; rw [integral_mul_const]
        have hri : Integrable (fun u => h⁻¹ * kT s₀ (u / h - h * S.μ j)) (volume.restrict (Ioc E 1)) :=
          ((continuous_const.mul (continuous_const.mul (ker_continuous.comp (continuous_const.mul
            ((continuous_id.div_const h).sub continuous_const))))).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hcomp := Complex.ofRealCLM.integral_comp_comm hri
        change (∫ u in Ioc E 1, Complex.ofRealCLM (h⁻¹ * kT s₀ (u / h - h * S.μ j))) * _ = _
        rw [hcomp, ← intervalIntegral.integral_of_le hE.2, ← hFT_diff j E hE]; rfl
      -- Swap `∫ E in (1/2)..1, avgDens E * ∑' j, (FT(1/h - h μ_j) - FT(E/h - h μ_j)) * weightedCoeff j`!
      let H_j : ℕ → ℝ → ℂ := fun j E =>
        ((avgDens E * (FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)) : ℝ) : ℂ) *
          weightedCoeff hΩ hS hψ j
      have hFT_cont : ∀ j, Continuous (fun E : ℝ => FT s₀ (E / h - h * S.μ j)) := fun j =>
        continuous_iff_continuousAt.mpr fun E => (hFT_deriv_all j E).differentiableAt.continuousAt
      have hH_meas : ∀ j, AEStronglyMeasurable (H_j j) (volume.restrict (Ioc (1 / 2 : ℝ) 1)) := fun j =>
        ((Complex.continuous_ofReal.comp (avgDens_contDiff.continuous.mul
          (continuous_const.sub (hFT_cont j)))).mul continuous_const).aestronglyMeasurable
      have hH_lint : ∑' j : ℕ, ∫⁻ E in Ioc (1 / 2 : ℝ) 1, ‖H_j j E‖ₑ ∂volume ≠ ⊤ := by
        let B_h : ℕ → ℝ := fun j =>
          if h ^ 2 * S.μ j ≤ 3 then Bz * M_ψ
          else Bz * (2 * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2) * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹
        have hBh_summ : Summable B_h := by
          have hs1 : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then Bz * M_ψ else 0) :=
            summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
              have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
          have hs2 : Summable (fun j => Bz * (2 * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2) * M_ψ *
              ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) := hsumm_inv1.mul_left _
          exact (hs1.add hs2).of_nonneg_of_le (fun j => by dsimp only [B_h]; split_ifs <;> positivity)
            (fun j => by dsimp only [B_h]; split_ifs <;> linarith [show 0 ≤ Bz * (2 * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2) * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity])
        have hdom_le : ∀ j, (∫⁻ E in Ioc (1 / 2 : ℝ) 1, ‖H_j j E‖ₑ ∂volume) ≤ ENNReal.ofReal (B_h j) := fun j => by
          have hpt : ∀ E ∈ Ioc (1 / 2 : ℝ) 1, ‖H_j j E‖ ≤ B_h j := fun E hE => by
            dsimp only [H_j, B_h]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            by_cases hlow : h ^ 2 * S.μ j ≤ 3
            · simp only [hlow, ↓reduceIte]
              have hdiff1 : |FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [FT_nonneg hs₀.le (1 / h - h * S.μ j), FT_le_one hs₀ (1 / h - h * S.μ j),
                  FT_nonneg hs₀.le (E / h - h * S.μ j), FT_le_one hs₀ (E / h - h * S.μ j)]
              calc |avgDens E| * |FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)| * ‖weightedCoeff hΩ hS hψ j‖
                  ≤ Bz * 1 * M_ψ := mul_le_mul (mul_le_mul (havg_bd E ⟨hE.1.le, hE.2⟩) hdiff1 (abs_nonneg _) hBz_pos.le)
                    (hMψ j) (norm_nonneg _) (by positivity)
                _ = Bz * M_ψ := by ring
            · simp only [hlow, ↓reduceIte]
              have hf1 := hFT_far j hlow 1 ⟨by norm_num, le_rfl⟩
              have hfE := hFT_far j hlow E ⟨hE.1.le, hE.2⟩
              have hdiff2 : |FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)| ≤
                  2 * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
                refine (abs_sub _ _).trans ?_
                rw [abs_of_nonneg (FT_nonneg hs₀.le _), abs_of_nonneg (FT_nonneg hs₀.le _)]; linarith
              calc |avgDens E| * |FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)| * ‖weightedCoeff hΩ hS hψ j‖
                  ≤ Bz * (2 * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * M_ψ :=
                    mul_le_mul (mul_le_mul (havg_bd E ⟨hE.1.le, hE.2⟩) hdiff2 (abs_nonneg _) hBz_pos.le)
                      (hMψ j) (norm_nonneg _) (by positivity)
                _ = _ := by ring
          have h1 : (∫⁻ E in Ioc (1 / 2 : ℝ) 1, ‖H_j j E‖ₑ ∂volume) ≤ ∫⁻ _ in Ioc (1 / 2 : ℝ) 1, ENNReal.ofReal (B_h j) ∂volume :=
            setLIntegral_mono' measurableSet_Ioc fun E hE => by
              have he : ‖H_j j E‖ₑ = ENNReal.ofReal ‖H_j j E‖ := by
                rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
              rw [he]; exact ENNReal.ofReal_le_ofReal (hpt E hE)
          refine h1.trans ?_
          rw [setLIntegral_const, Real.volume_Ioc]
          have hvol_le : ENNReal.ofReal (1 - 1 / 2 : ℝ) ≤ 1 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
          calc ENNReal.ofReal (B_h j) * ENNReal.ofReal (1 - 1 / 2 : ℝ)
              ≤ ENNReal.ofReal (B_h j) * 1 := by gcongr
            _ = ENNReal.ofReal (B_h j) := mul_one _
        have hsum_ne : (∑' j, ENNReal.ofReal (B_h j)) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp only [B_h]; split_ifs <;> positivity) hBh_summ]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hsum_ne (tsum_le_tsum hdom_le)
      have hQint_eval : Q_int = ∑' j : ℕ,
          ((FT s₀ (1 / h - h * S.μ j) - ∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
            weightedCoeff hΩ hS hψ j := by
        dsimp only [Q_int]; rw [intervalIntegral.integral_of_le (by norm_num)]
        have hlhs : (∫ E in Ioc (1 / 2 : ℝ) 1, (avgDens E : ℂ) * ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) =
            ∫ E in Ioc (1 / 2 : ℝ) 1, ∑' j, H_j j E := by
          refine setIntegral_congr_fun measurableSet_Ioc fun E hE => ?_
          rw [hQ_diff E ⟨hE.1.le, hE.2⟩, ← tsum_mul_left]
          congr 1; ext j; dsimp only [H_j]; push_cast; ring
        rw [hlhs, MeasureTheory.integral_tsum hH_meas hH_lint]
        congr 1; ext j
        dsimp only [H_j]; rw [integral_mul_const]
        have hri : Integrable (fun E => avgDens E * (FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)))
            (volume.restrict (Ioc (1 / 2 : ℝ) 1)) :=
          ((avgDens_contDiff.continuous.mul (continuous_const.sub (hFT_cont j))).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hcomp := Complex.ofRealCLM.integral_comp_comm hri
        change (∫ E in Ioc (1 / 2 : ℝ) 1, Complex.ofRealCLM (avgDens E * (FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j)))) * _ = _
        rw [hcomp, ← intervalIntegral.integral_of_le (by norm_num)]
        have hsub_i : (∫ E in (1 / 2 : ℝ)..1, avgDens E * (FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j))) =
            FT s₀ (1 / h - h * S.μ j) - ∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j) := by
          have hrew : (fun E => avgDens E * (FT s₀ (1 / h - h * S.μ j) - FT s₀ (E / h - h * S.μ j))) =
              fun E => avgDens E * FT s₀ (1 / h - h * S.μ j) - avgDens E * FT s₀ (E / h - h * S.μ j) := by ext E; ring
          have hi_a : IntervalIntegrable (fun E => avgDens E * FT s₀ (1 / h - h * S.μ j)) volume (1 / 2) 1 :=
            (avgDens_contDiff.continuous.mul continuous_const).intervalIntegrable _ _
          have hi_b : IntervalIntegrable (fun E => avgDens E * FT s₀ (E / h - h * S.μ j)) volume (1 / 2) 1 :=
            (avgDens_contDiff.continuous.mul (hFT_cont j)).intervalIntegrable _ _
          rw [hrew, intervalIntegral.integral_sub hi_a hi_b,
            intervalIntegral.integral_mul_const, integral_avgDens_eq_one, one_mul]
        rw [hsub_i]; rfl
      -- Summability of `Q_avg` and `weightedConvF (1 / h)`
      have hs_avg : Summable (fun j : ℕ => ((∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
          weightedCoeff hΩ hS hψ j) := by
        have hs1 : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then Bz * M_ψ else 0) :=
          summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
            have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
        have hs2 : Summable (fun j => Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * M_ψ *
            ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) := hsumm_inv1.mul_left _
        refine Summable.of_norm_bounded (hs1.add hs2) fun j => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hlow : h ^ 2 * S.μ j ≤ 3
        · simp only [hlow, ↓reduceIte]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
            (C := Bz) (f := fun E => avgDens E * FT s₀ (E / h - h * S.μ j)) fun E hE => by
              rw [Set.uIoc_of_le (by norm_num)] at hE
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FT_nonneg hs₀.le _)]
              exact (mul_le_mul (havg_bd E ⟨hE.1.le, hE.2⟩) (FT_le_one hs₀ _) (FT_nonneg hs₀.le _) hBz_pos.le).trans_eq (mul_one _)
          rw [Real.norm_eq_abs, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at h1
          have h2 : |∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j)| * ‖weightedCoeff hΩ hS hψ j‖ ≤ Bz * M_ψ := by
            calc _ ≤ (Bz * (1 / 2)) * M_ψ := mul_le_mul h1 (hMψ j) (norm_nonneg _) (by positivity)
              _ ≤ Bz * M_ψ := by nlinarith [hBz_pos, hMψ_nn]
          linarith [show 0 ≤ Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity]
        · simp only [hlow, ↓reduceIte, zero_add]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
            (C := Bz * (C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹))
            (f := fun E => avgDens E * FT s₀ (E / h - h * S.μ j)) fun E hE => by
              rw [Set.uIoc_of_le (by norm_num)] at hE
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FT_nonneg hs₀.le _)]
              exact mul_le_mul (havg_bd E ⟨hE.1.le, hE.2⟩) (hFT_far j hlow E ⟨hE.1.le, hE.2⟩) (FT_nonneg hs₀.le _) hBz_pos.le
          rw [Real.norm_eq_abs, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at h1
          calc _ ≤ (Bz * (C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * (1 / 2)) * M_ψ :=
                mul_le_mul h1 (hMψ j) (norm_nonneg _) (by positivity)
            _ ≤ Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ := by
                nlinarith [show 0 ≤ Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity]
      have hs_diff : Summable (fun j : ℕ => ((FT s₀ (1 / h - h * S.μ j) -
          ∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) := by
        have hs_F : Summable (fun j : ℕ => ((FT s₀ (1 / h - h * S.μ j) : ℝ) : ℂ) * weightedCoeff hΩ hS hψ j) := by
          have hs1 : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then M_ψ else 0) :=
            summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
              have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
          have hs2 : Summable (fun j => C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) :=
            hsumm_inv1.mul_left _
          refine Summable.of_norm_bounded (hs1.add hs2) fun j => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (FT_nonneg hs₀.le _)]
          by_cases hlow : h ^ 2 * S.μ j ≤ 3
          · simp only [hlow, ↓reduceIte]
            have h1 : FT s₀ (1 / h - h * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖ ≤ M_ψ :=
              (mul_le_mul (FT_le_one hs₀ _) (hMψ j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            linarith [show 0 ≤ C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * M_ψ * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ by positivity]
          · simp only [hlow, ↓reduceIte, zero_add]
            calc FT s₀ (1 / h - h * S.μ j) * ‖weightedCoeff hΩ hS hψ j‖
                ≤ (C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * M_ψ :=
                  mul_le_mul (hFT_far j hlow 1 ⟨by norm_num, le_rfl⟩) (hMψ j) (norm_nonneg _) (by positivity)
              _ = _ := by ring
        exact (hs_F.sub hs_avg).congr fun j => by push_cast; ring
      rw [hQint_eval]
      dsimp only [Q_avg]; unfold weightedConvF
      rw [← hs_avg.tsum_add hs_diff]
      congr 1; ext j; push_cast; ring
    -- Bound 1: `‖Q_avg - ∑' j, fBase (h² μ_j) weightedCoeff j‖ ≤ (C_qnear + C_qfar) * h^{3/2 - d}`
    have hQavg_vs_fb : ‖Q_avg - ∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j‖ ≤
        (C_qnear + C_qfar) * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
      let dQ : ℕ → ℂ := fun j =>
        (((∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j)) - fBase (h ^ 2 * S.μ j) : ℝ) : ℂ) *
          weightedCoeff hΩ hS hψ j
      have hdQ_pt : ∀ j : ℕ, ‖dQ j‖ ≤
          (if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2
           else M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) := fun j => by
        dsimp only [dQ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hlow : h ^ 2 * S.μ j ≤ 3
        · simp only [hlow, ↓reduceIte]; rw [hFT_ibp j]
          calc _ ≤ (C_k2 * Bf2 * h ^ 2) * M_ψ := mul_le_mul (hconv_fb hh (h ^ 2 * S.μ j)) (hMψ j) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        · simp only [hlow, ↓reduceIte]
          have hfb0 : fBase (h ^ 2 * S.μ j) = 0 := fBase_zero_of_ge (by push Not at hlow; linarith)
          rw [hfb0, sub_zero]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
            (C := Bz * (C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹))
            (f := fun E => avgDens E * FT s₀ (E / h - h * S.μ j)) fun E hE => by
              rw [Set.uIoc_of_le (by norm_num)] at hE
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FT_nonneg hs₀.le _)]
              exact mul_le_mul (havg_bd E ⟨hE.1.le, hE.2⟩) (hFT_far j hlow E ⟨hE.1.le, hE.2⟩) (FT_nonneg hs₀.le _) hBz_pos.le
          rw [Real.norm_eq_abs, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at h1
          calc _ ≤ (Bz * (C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹) * (1 / 2)) * M_ψ :=
                mul_le_mul h1 (hMψ j) (norm_nonneg _) (by positivity)
            _ = _ := by ring
      have hs1 : Summable (fun j : ℕ => if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
          have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]
      have hs2 : Summable (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then
          M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) :=
        (hsumm_inv1.mul_left (M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2)).of_nonneg_of_le
          (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> first | exact le_rfl | positivity)
      have hs_dQ : Summable dQ :=
        Summable.of_norm_bounded (hs1.add hs2) fun j => (hdQ_pt j).trans (by by_cases h : h ^ 2 * S.μ j ≤ 3 <;> simp [h])
      have hs_fb : Summable (fun j : ℕ => (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) :=
        summable_of_ne_finset_zero (s := hfin_low.toFinset) fun j hj => by
          have hgt : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle)
          rw [fBase_zero_of_ge (by push Not at hgt; linarith), Complex.ofReal_zero, zero_mul]
      have hs_avg2 : Summable (fun j : ℕ => ((∫ E in (1 / 2 : ℝ)..1, avgDens E * FT s₀ (E / h - h * S.μ j) : ℝ) : ℂ) *
          weightedCoeff hΩ hS hψ j) := (hs_dQ.add hs_fb).congr fun j => by dsimp only [dQ]; push_cast; ring
      have hsub : Q_avg - ∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j = ∑' j, dQ j := by
        dsimp only [Q_avg]; rw [← hs_avg2.tsum_sub hs_fb]; congr 1; ext j; dsimp only [dQ]; push_cast; ring
      rw [hsub]
      have hnorm1 : ‖∑' j, dQ j‖ ≤
          (∑' j : ℕ, if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2 else 0) +
          (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then
            M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) := by
        rw [← hs1.tsum_add hs2]
        exact (norm_tsum_le_tsum_norm hs_dQ.norm).trans
          (hs_dQ.norm.tsum_le_tsum (fun j => (hdQ_pt j).trans (by by_cases h : h ^ 2 * S.μ j ≤ 3 <;> simp [h]))
            (hs1.add hs2))
      have hpow2 : h ^ ((2 : ℝ) - (d : ℝ)) ≤ h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
      have hnear_ev : (∑' j : ℕ, if h ^ 2 * S.μ j ≤ 3 then M_ψ * C_k2 * Bf2 * h ^ 2 else 0) ≤
          C_qnear * h ^ ((2 : ℝ) - (d : ℝ)) := by
        rw [tsum_eq_sum (s := hfin_low.toFinset) fun j hj => by have hnot : ¬ h ^ 2 * S.μ j ≤ 3 := fun hle => hj (hfin_low.mem_toFinset.mpr hle); simp [hnot]]
        rw [Finset.sum_congr rfl (g := fun _ => M_ψ * C_k2 * Bf2 * h ^ 2) fun j hj => by have hm : h ^ 2 * S.μ j ≤ 3 := Set.mem_ofPred.mp (hfin_low.mem_toFinset.mp hj); simp [hm], Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card _ hfin_low]
        have hpow_comb : (4 / h) ^ d * h ^ 2 = (4 : ℝ) ^ d * h ^ ((2 : ℝ) - (d : ℝ)) := by
          rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast h d, ← Real.rpow_neg hh.le, ← Real.rpow_natCast h 2]
          calc (4 : ℝ) ^ d * h ^ (-(d : ℝ)) * h ^ ((2 : ℕ) : ℝ)
              = (4 : ℝ) ^ d * (h ^ ((2 : ℕ) : ℝ) * h ^ (-(d : ℝ))) := by ring
            _ = (4 : ℝ) ^ d * h ^ ((2 : ℝ) - (d : ℝ)) := by rw [← Real.rpow_add hh, Nat.cast_ofNat, sub_eq_add_neg]
        calc (({j : ℕ | h ^ 2 * S.μ j ≤ 3} : Set ℕ).ncard : ℝ) * (M_ψ * C_k2 * Bf2 * h ^ 2)
            ≤ (B * (4 / h) ^ d) * (M_ψ * C_k2 * Bf2 * h ^ 2) := mul_le_mul_of_nonneg_right hncard_low (by positivity)
          _ = M_ψ * C_k2 * Bf2 * B * ((4 / h) ^ d * h ^ 2) := by ring
          _ = C_qnear * h ^ ((2 : ℝ) - (d : ℝ)) := by rw [hpow_comb]; dsimp only [C_qnear]; ring
      have hfar_ev : (∑' j : ℕ, if ¬ h ^ 2 * S.μ j ≤ 3 then
          M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) ≤
          C_qfar * h ^ ((2 : ℝ) - (d : ℝ)) := by
        have hrew : (fun j : ℕ => if ¬ h ^ 2 * S.μ j ≤ 3 then
              M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2 * ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) =
            fun j => (M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2) *
              (if ¬ h ^ 2 * S.μ j ≤ 3 then ((1 + |1 / h - h * S.μ j|) ^ (d + 2))⁻¹ else 0) := by
          ext j; split_ifs <;> ring
        rw [hrew, tsum_mul_left]
        have hpow_comb : h ^ 2 * h ^ (-(d : ℝ)) = h ^ ((2 : ℝ) - (d : ℝ)) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh, Nat.cast_ofNat, sub_eq_add_neg]
        calc (M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2) * (∑' j, _)
            ≤ (M_ψ * (1 / 2) * Bz * C_FT_s0 * (2 : ℝ) ^ (d + 4) * h ^ 2) * (2 * C_tail * B * h ^ (-(d : ℝ))) :=
              mul_le_mul_of_nonneg_left htsum_far (by positivity)
          _ = C_qfar * (h ^ 2 * h ^ (-(d : ℝ))) := by dsimp only [C_qfar]; ring
          _ = C_qfar * h ^ ((2 : ℝ) - (d : ℝ)) := by rw [hpow_comb]
      refine hnorm1.trans ?_
      calc _ ≤ (C_qnear + C_qfar) * h ^ ((2 : ℝ) - (d : ℝ)) := by linarith [hnear_ev, hfar_ev]
        _ ≤ (C_qnear + C_qfar) * h ^ ((3 / 2 : ℝ) - (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow2 (by dsimp only [C_qnear, C_qfar]; positivity)
    -- Bound 2: `Q_int` vs model integral `Q_int_model` (`O(C_q2 * h^{3/2 - d})`)!
    let ModelU : ℝ → ℂ := fun u =>
      (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * u ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
          h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
      (((((n : ℕ) : ℝ) / 2) * b (n + 1) * u ^ (((n : ℕ) : ℝ) / 2 - 1) *
          h ^ (2 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ
    let Q_int_model : ℂ :=
      (((a d * h ^ (-(d : ℝ)) *
          ∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * weightedVol Ω ψ +
       ((b d * h ^ (1 - (d : ℝ)) *
          ∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) * weightedSurf Ω D ψ)
    have hQint_vs_model : ‖Q_int - Q_int_model‖ ≤ C_q2 * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
      -- First evaluate `∫ E in (1/2)..1, avgDens E * ∫ u in E..1, h⁻¹ * ModelU u = Q_int_model`
      have hpow1 : h⁻¹ * h ^ (1 - (d : ℝ)) = h ^ (-(d : ℝ)) := by
        rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
      have hpow2 : h⁻¹ * h ^ (2 - (d : ℝ)) = h ^ (1 - (d : ℝ)) := by
        rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
      have hModelU_cont : ContinuousOn ModelU (Icc (1 / 2 : ℝ) 2) := by
        dsimp only [ModelU]
        have h1 : ContinuousOn (fun u : ℝ => u ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) (Icc (1 / 2 : ℝ) 2) :=
          continuousOn_id.rpow_const fun u hu => Or.inl (show u ≠ 0 from (by linarith [hu.1] : 0 < u).ne')
        have h2 : ContinuousOn (fun u : ℝ => u ^ (((n : ℕ) : ℝ) / 2 - 1)) (Icc (1 / 2 : ℝ) 2) :=
          continuousOn_id.rpow_const fun u hu => Or.inl (show u ≠ 0 from (by linarith [hu.1] : 0 < u).ne')
        exact ((Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_const.mul h1).mul continuousOn_const)) (mapsTo_univ _ _)).mul continuousOn_const).add
          ((Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_const.mul h2).mul continuousOn_const)) (mapsTo_univ _ _)).mul continuousOn_const)
      have hinner_model : ∀ E ∈ Icc (1 / 2 : ℝ) 1,
          (∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u) =
            ((a d * h ^ (-(d : ℝ)) * ∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * weightedVol Ω ψ +
            ((b d * h ^ (1 - (d : ℝ)) * ∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) * weightedSurf Ω D ψ := fun E hE => by
        have h1_i : IntervalIntegrable (fun u : ℝ => ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1)) volume E 1 :=
          (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu =>
            Or.inl (show u ≠ 0 from (by linarith [hE.1, hu.1] : 0 < u).ne'))).intervalIntegrable_of_Icc hE.2
        have h2_i : IntervalIntegrable (fun u : ℝ => ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1)) volume E 1 :=
          (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu =>
            Or.inl (show u ≠ 0 from (by linarith [hE.1, hu.1] : 0 < u).ne'))).intervalIntegrable_of_Icc hE.2
        have h1_c : IntervalIntegrable (fun u : ℝ => ((((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) volume E 1 :=
          (Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu =>
            Or.inl (show u ≠ 0 from (by linarith [hE.1, hu.1] : 0 < u).ne'))) (mapsTo_univ _ _)).intervalIntegrable_of_Icc hE.2
        have h2_c : IntervalIntegrable (fun u : ℝ => ((((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ)) volume E 1 :=
          (Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu =>
            Or.inl (show u ≠ 0 from (by linarith [hE.1, hu.1] : 0 < u).ne'))) (mapsTo_univ _ _)).intervalIntegrable_of_Icc hE.2
        have hrew : (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * ModelU u) = fun u =>
            ((a d * h ^ (-(d : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ *
              ((((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) +
            ((b d * h ^ (1 - (d : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ *
              ((((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) := by
          ext u; dsimp only [ModelU, d]
          have h1r : h⁻¹ * ((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * u ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ))) =
              (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ))) * ((((n + 1 : ℕ) : ℝ) / 2) * u ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) := by
            calc _ = a (n + 1) * (h⁻¹ * h ^ (1 - ((n + 1 : ℕ) : ℝ))) * ((((n + 1 : ℕ) : ℝ) / 2) * u ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) := by ring
              _ = _ := by rw [show h⁻¹ * h ^ (1 - ((n + 1 : ℕ) : ℝ)) = h ^ (-((n + 1 : ℕ) : ℝ)) from hpow1]
          have h2r : h⁻¹ * ((((n : ℕ) : ℝ) / 2) * b (n + 1) * u ^ (((n : ℕ) : ℝ) / 2 - 1) * h ^ (2 - ((n + 1 : ℕ) : ℝ))) =
              (b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ))) * ((((n : ℕ) : ℝ) / 2) * u ^ (((n : ℕ) : ℝ) / 2 - 1)) := by
            calc _ = b (n + 1) * (h⁻¹ * h ^ (2 - ((n + 1 : ℕ) : ℝ))) * ((((n : ℕ) : ℝ) / 2) * u ^ (((n : ℕ) : ℝ) / 2 - 1)) := by ring
              _ = _ := by rw [show h⁻¹ * h ^ (2 - ((n + 1 : ℕ) : ℝ)) = h ^ (1 - ((n + 1 : ℕ) : ℝ)) from hpow2]
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1r, h2r]
          push_cast; ring
        rw [hrew, intervalIntegral.integral_add (h1_c.const_mul _) (h2_c.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hci1 : (∫ u in E..1, ((((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) =
            ((∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) :=
          Complex.ofRealCLM.intervalIntegral_comp_comm h1_i
        have hci2 : (∫ u in E..1, ((((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ)) =
            ((∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) :=
          Complex.ofRealCLM.intervalIntegral_comp_comm h2_i
        rw [hci1, hci2]; push_cast; ring
      have hQint_m_eq : Q_int_model = ∫ E in (1 / 2 : ℝ)..1, (avgDens E : ℂ) * ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u := by
        have hcongr : (∫ E in (1 / 2 : ℝ)..1, (avgDens E : ℂ) * ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u) =
            ∫ E in (1 / 2 : ℝ)..1,
              (((a d * h ^ (-(d : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ *
                ((avgDens E * ∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) +
               ((b d * h ^ (1 - (d : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ *
                ((avgDens E * ∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ)) := by
          refine intervalIntegral.integral_congr fun E hE => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hE
          rw [hinner_model E hE]; push_cast; ring
        have hpow_eval : ∀ (α : ℝ), 0 < α → ∀ E ∈ Icc (1 / 2 : ℝ) 1,
            (∫ u in E..1, α * u ^ (α - 1)) = 1 - E ^ α := fun α hα E hE => by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := E) (b := 1)
            (f := fun u => u ^ α) (f' := fun u => α * u ^ (α - 1))
            (fun u hu => by rw [Set.uIcc_of_le hE.2] at hu; exact Real.hasDerivAt_rpow_const (Or.inl (show u ≠ 0 from (by linarith [hE.1, hu.1] : 0 < u).ne')))
            ((continuousOn_const.mul (continuousOn_id.rpow_const fun u hu =>
              Or.inl (show u ≠ 0 from (by linarith [hE.1, hu.1] : 0 < u).ne'))).intervalIntegrable_of_Icc hE.2)
          simpa [Real.one_rpow] using hftc
        have hi_outer : ∀ (α : ℝ), 0 < α →
            IntervalIntegrable (fun E : ℝ => avgDens E * ∫ u in E..1, α * u ^ (α - 1)) volume (1 / 2) 1 ∧
            IntervalIntegrable (fun E : ℝ => ((avgDens E * ∫ u in E..1, α * u ^ (α - 1) : ℝ) : ℂ)) volume (1 / 2) 1 := fun α hα => by
          have hcont : ContinuousOn (fun E : ℝ => avgDens E * (1 - E ^ α)) (Icc (1 / 2 : ℝ) 1) :=
            avgDens_contDiff.continuous.continuousOn.mul
              (continuousOn_const.sub (continuousOn_id.rpow_const fun E hE => Or.inl (show E ≠ 0 from (by linarith [hE.1] : 0 < E).ne')))
          constructor
          · refine (hcont.intervalIntegrable_of_Icc (by norm_num)).congr fun E hE => ?_
            rw [Set.uIoc_of_le (by norm_num)] at hE
            rw [hpow_eval α hα E ⟨hE.1.le, hE.2⟩]
          · refine ((Complex.continuous_ofReal.continuousOn.comp hcont (mapsTo_univ _ _)).intervalIntegrable_of_Icc (by norm_num)).congr fun E hE => ?_
            rw [Set.uIoc_of_le (by norm_num)] at hE
            simp only [Function.comp_apply, hpow_eval α hα E ⟨hE.1.le, hE.2⟩]
        obtain ⟨hi1, hi1c⟩ := hi_outer ((d : ℝ) / 2) (by dsimp only [d]; positivity)
        obtain ⟨hi2, hi2c⟩ := hi_outer ((n : ℝ) / 2) (div_pos (by exact_mod_cast (show 0 < n by omega)) zero_lt_two)
        rw [hcongr, intervalIntegral.integral_add (hi1c.const_mul _) (hi2c.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hci1 : (∫ E in (1 / 2 : ℝ)..1, ((avgDens E * ∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) =
            ((∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) :=
          Complex.ofRealCLM.intervalIntegral_comp_comm hi1
        have hci2 : (∫ E in (1 / 2 : ℝ)..1, ((avgDens E * ∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ)) =
            ((∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) :=
          Complex.ofRealCLM.intervalIntegral_comp_comm hi2
        rw [hci1, hci2]; dsimp only [Q_int_model]; push_cast; ring
      -- Pointwise bound on `E ∈ [1/2, 1]` for the inner integral difference
      have hinner_diff : ∀ E ∈ Icc (1 / 2 : ℝ) 1,
          ‖(∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) -
           (∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u)‖ ≤ (1 / 2) * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := fun E hE => by
        -- Integrability of `weightedConvK(u/h)` on `Ioc E 1`: use `integrable_tsum` just as in `hQ_diff`
        have hK_int : IntervalIntegrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) volume E 1 := by
          -- Directly continuous on `[E, 1]` via uniform Weierstrass M-test or integrable via `hM_int` + `hdens_bd`!
          -- Wait: `u ↦ weightedConvK(u/h)` is continuous because `∑' j` converges uniformly on `[1/2, 2]`!
          -- Even simpler: `weightedConvK(u/h) = ModelU u + (weightedConvK(u/h) - ModelU u)` where `weightedConvK` is a tsum of continuous functions!
          have hmeas_K : AEStronglyMeasurable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h))
              (volume.restrict (Ioc E 1)) := by
            unfold weightedConvK
            refine AEStronglyMeasurable.const_mul ?_ _
            exact Measurable.aestronglyMeasurable (Measurable.tsum fun j =>
              (Complex.continuous_ofReal.comp (continuous_const.mul (ker_continuous.comp (continuous_const.mul
                ((continuous_id.div_const h).sub continuous_const))))).measurable.mul measurable_const)
          have hM_i : Integrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * ModelU u) (volume.restrict (Ioc E 1)) :=
            ((continuousOn_const.mul (hModelU_cont.mono fun u hu => ⟨by linarith [hE.1, hu.1], by linarith [hu.2]⟩)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have hdiff_i : Integrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h) -
              ((h⁻¹ : ℝ) : ℂ) * ModelU u) (volume.restrict (Ioc E 1)) := by
            refine (integrableOn_const (C := C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ))) (hs := measure_Ioc_lt_top.ne)).mono'
              (hmeas_K.sub hM_i.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
            have hd_bd := hdens_bd (E := u) hh hhd ⟨by linarith [hE.1, hu.1], by linarith [hu.2]⟩
            have hpc : h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ)) = h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
              rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
            calc h⁻¹ * ‖weightedConvK hΩ hS hψ h s₀ (u / h) - ModelU u‖
                ≤ h⁻¹ * (C_d * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := mul_le_mul_of_nonneg_left hd_bd (by positivity)
              _ = C_d * (h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := by ring
              _ = C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by rw [hpc]
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hE.2]
          exact (hdiff_i.add hM_i).congr (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
        have hM_int : IntervalIntegrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * ModelU u) volume E 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hE.2]
          exact ((continuousOn_const.mul (hModelU_cont.mono fun u hu => ⟨by linarith [hE.1, hu.1], by linarith [hu.2]⟩)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        rw [← intervalIntegral.integral_sub hK_int hM_int]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := E) (b := 1)
          (C := C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)))
          (f := fun u => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h) - ((h⁻¹ : ℝ) : ℂ) * ModelU u) fun u hu => by
            rw [Set.uIoc_of_le hE.2] at hu
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
            have hd_bd := hdens_bd (E := u) hh hhd ⟨by linarith [hE.1, hu.1], by linarith [hu.2]⟩
            have hpc : h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ)) = h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
              rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
            calc h⁻¹ * ‖weightedConvK hΩ hS hψ h s₀ (u / h) - ModelU u‖
                ≤ h⁻¹ * (C_d * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := mul_le_mul_of_nonneg_left hd_bd (by positivity)
              _ = C_d * (h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := by ring
              _ = C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by rw [hpc]
        refine hle.trans ?_
        have hlen : |(1 : ℝ) - E| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith [hE.2])]; linarith [hE.1]
        calc C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * |(1 : ℝ) - E|
            ≤ C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = (1 / 2) * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by ring
      -- Outer integral over `E ∈ [1/2, 1]`
      have hQint_i : IntervalIntegrable (fun E : ℝ => (avgDens E : ℂ) *
          ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) volume (1 / 2) 1 := by
        -- Equal to `∑' j, H_j j E` on `Ioc (1/2) 1`? Even simpler: `E ↦ ∫ u in E..1, ...` is continuous because integrand is integrable on `Ioc (1/2) 1`!
        have hK_full : IntervalIntegrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) volume (1 / 2) 1 := by
          have hmeas_K : AEStronglyMeasurable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h))
              (volume.restrict (Ioc (1 / 2 : ℝ) 1)) := by
            unfold weightedConvK
            refine AEStronglyMeasurable.const_mul ?_ _
            exact Measurable.aestronglyMeasurable (Measurable.tsum fun j =>
              (Complex.continuous_ofReal.comp (continuous_const.mul (ker_continuous.comp (continuous_const.mul
                ((continuous_id.div_const h).sub continuous_const))))).measurable.mul measurable_const)
          have hM_i : Integrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * ModelU u) (volume.restrict (Ioc (1 / 2 : ℝ) 1)) :=
            ((continuousOn_const.mul (hModelU_cont.mono fun u (hu : u ∈ Icc (1 / 2 : ℝ) 1) => ⟨hu.1, by linarith [hu.2]⟩)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have hdiff_i : Integrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h) -
              ((h⁻¹ : ℝ) : ℂ) * ModelU u) (volume.restrict (Ioc (1 / 2 : ℝ) 1)) := by
            refine (integrableOn_const (C := C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ))) (hs := measure_Ioc_lt_top.ne)).mono'
              (hmeas_K.sub hM_i.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
            have hd_bd := hdens_bd (E := u) hh hhd ⟨hu.1.le, by linarith [hu.2]⟩
            have hpc : h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ)) = h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by
              rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
            calc h⁻¹ * ‖weightedConvK hΩ hS hψ h s₀ (u / h) - ModelU u‖
                ≤ h⁻¹ * (C_d * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := mul_le_mul_of_nonneg_left hd_bd (by positivity)
              _ = C_d * (h⁻¹ * h ^ ((5 / 2 : ℝ) - (d : ℝ))) := by ring
              _ = C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := by rw [hpc]
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact (hdiff_i.add hM_i).congr (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
        have hprim_cont : ContinuousOn (fun E : ℝ => ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) (Icc (1 / 2 : ℝ) 1) := by
          have hK_on : IntegrableOn (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) (uIcc (1 / 2 : ℝ) 1) volume := by
            rw [Set.uIcc_of_le (by norm_num), integrableOn_Icc_iff_integrableOn_Ioc]
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hK_full
          have hc := intervalIntegral.continuousOn_primitive_interval (a := (1 / 2 : ℝ)) (b := 1) hK_on
          have heq : EqOn (fun E : ℝ => ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h))
              (fun E : ℝ => (∫ u in (1 / 2 : ℝ)..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) -
                ∫ u in (1 / 2 : ℝ)..E, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) (Icc (1 / 2 : ℝ) 1) := fun E hE => by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hK_full.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (Set.mem_uIcc_of_le hE.1 hE.2)))
              (hK_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hE.1 hE.2) right_mem_uIcc))
            exact eq_sub_of_add_eq' h1
          exact (continuousOn_const.sub (hc.mono (by rw [Set.uIcc_of_le (by norm_num)]))).congr heq
        exact ((Complex.continuous_ofReal.comp avgDens_contDiff.continuous).continuousOn.mul hprim_cont).intervalIntegrable_of_Icc (by norm_num)
      have hQintm_i : IntervalIntegrable (fun E : ℝ => (avgDens E : ℂ) *
          ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u) volume (1 / 2) 1 := by
        have hM_on : IntegrableOn (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * ModelU u) (Icc (1 / 2 : ℝ) 1) volume :=
          (continuousOn_const.mul (hModelU_cont.mono fun u (hu : u ∈ Icc (1 / 2 : ℝ) 1) => ⟨hu.1, by linarith [hu.2]⟩)).integrableOn_Icc
        have hM_full : IntervalIntegrable (fun u : ℝ => ((h⁻¹ : ℝ) : ℂ) * ModelU u) volume (1 / 2) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact hM_on.mono_set Ioc_subset_Icc_self
        have hprim_cont : ContinuousOn (fun E : ℝ => ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u) (Icc (1 / 2 : ℝ) 1) := by
          have hc := intervalIntegral.continuousOn_primitive_interval (a := (1 / 2 : ℝ)) (b := 1)
            (by rwa [Set.uIcc_of_le (by norm_num)])
          have heq : EqOn (fun E : ℝ => ∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u)
              (fun E : ℝ => (∫ u in (1 / 2 : ℝ)..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u) -
                ∫ u in (1 / 2 : ℝ)..E, ((h⁻¹ : ℝ) : ℂ) * ModelU u) (Icc (1 / 2 : ℝ) 1) := fun E hE => by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hM_full.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (Set.mem_uIcc_of_le hE.1 hE.2)))
              (hM_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hE.1 hE.2) right_mem_uIcc))
            exact eq_sub_of_add_eq' h1
          exact (continuousOn_const.sub (hc.mono (by rw [Set.uIcc_of_le (by norm_num)]))).congr heq
        exact ((Complex.continuous_ofReal.comp avgDens_contDiff.continuous).continuousOn.mul hprim_cont).intervalIntegrable_of_Icc (by norm_num)
      rw [hQint_m_eq]
      dsimp only [Q_int]
      rw [← intervalIntegral.integral_sub hQint_i hQintm_i]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
        (C := Bz * ((1 / 2) * C_d * h ^ ((3 / 2 : ℝ) - (d : ℝ))))
        (f := fun E => (avgDens E : ℂ) * (∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * weightedConvK hΩ hS hψ h s₀ (u / h)) -
          (avgDens E : ℂ) * (∫ u in E..1, ((h⁻¹ : ℝ) : ℂ) * ModelU u)) fun E hE => by
          rw [Set.uIoc_of_le (by norm_num)] at hE
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (havg_bd E ⟨hE.1.le, hE.2⟩) (hinner_diff E ⟨hE.1.le, hE.2⟩) (norm_nonneg _) hBz_pos.le
      rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at hle
      refine hle.trans_eq ?_; dsimp only [C_q2]; ring
    -- Final assembly using `model_primitive_avg_eq_one` for `α = d/2` and `α = n/2`!
    have hfb_ev := hfbase_bd hh hhf
    have hnorm_d := model_primitive_avg_eq_one (α := (d : ℝ) / 2) (by dsimp only [d]; positivity)
    have hnorm_n := model_primitive_avg_eq_one (α := (n : ℝ) / 2)
      (div_pos (by exact_mod_cast (show 0 < n by omega)) zero_lt_two)
    let M_fb : ℂ :=
      ((a d * h ^ (-(d : ℝ)) *
          ∫ E in (0 : ℝ)..1, fBase E * (((d : ℝ) / 2) * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedVol Ω ψ +
       ((b d * h ^ (1 - (d : ℝ)) *
          ∫ E in (0 : ℝ)..1, fBase E * (((n : ℝ) / 2) * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) * weightedSurf Ω D ψ
    have hsum_models : M_fb + Q_int_model =
        ((a d * h ^ (-(d : ℝ)) : ℝ) : ℂ) * weightedVol Ω ψ +
        ((b d * h ^ (1 - (d : ℝ)) : ℝ) : ℂ) * weightedSurf Ω D ψ := by
      dsimp only [M_fb, Q_int_model]
      have h1 : ((a d * h ^ (-(d : ℝ)) * ∫ E in (0 : ℝ)..1, fBase E * (((d : ℝ) / 2) * E ^ ((d : ℝ) / 2 - 1)) : ℝ) : ℂ) +
          ((a d * h ^ (-(d : ℝ)) * ∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) =
          ((a d * h ^ (-(d : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ← mul_add, hnorm_d, mul_one]
      have h2 : ((b d * h ^ (1 - (d : ℝ)) * ∫ E in (0 : ℝ)..1, fBase E * (((n : ℝ) / 2) * E ^ ((n : ℝ) / 2 - 1)) : ℝ) : ℂ) +
          ((b d * h ^ (1 - (d : ℝ)) * ∫ E in (1 / 2 : ℝ)..1, avgDens E * ∫ u in E..1, ((n : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) =
          ((b d * h ^ (1 - (d : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ← mul_add, hnorm_n, mul_one]
      linear_combination h1 * weightedVol Ω ψ + h2 * weightedSurf Ω D ψ
    rw [hQ_decomp, ← hsum_models]
    have hsplit_all : (Q_avg + Q_int) - (M_fb + Q_int_model) =
        (Q_avg - ∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) +
        ((∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) - M_fb) +
        (Q_int - Q_int_model) := by ring
    rw [hsplit_all]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have hleC : C_f + C_qnear + C_qfar + C_q2 ≤ C_all := by
      dsimp only [C_all]; linarith [le_max_right C_dens_bdry (C_f + C_qnear + C_qfar + C_q2)]
    have hfb_ev' : ‖(∑' j : ℕ, (fBase (h ^ 2 * S.μ j) : ℂ) * weightedCoeff hΩ hS hψ j) - M_fb‖ ≤
        C_f * h ^ ((3 / 2 : ℝ) - (d : ℝ)) := hfb_ev
    nlinarith [hQavg_vs_fb, hfb_ev', hQint_vs_model, hleC, Real.rpow_pos_of_pos hh ((3 / 2 : ℝ) - (d : ℝ))]

/-- **P1-4 Full Weighted Short-Time Expansion Corollary**:
Derives `WeightedShortTimeExpansion` for ALL `Partition Ω D`, `BasisFor Ω D 0 S`, and smooth `ψ`
directly from `ShortTimePuncturedWaveDecay` + the unconditionally proved complex heat trace! -/
theorem weighted_shortTimeExpansion_of_punctured_wave_decay (hpunc : ShortTimePuncturedWaveDecay)
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    WeightedShortTimeExpansion hΩ hD hS hψ :=
  weighted_shortTimeExpansion_of_density hΩ hD hS hψ
    (weighted_density_of_punctured_wave_decay hpunc hΩ hD hS hψ)

/-- **P1-4 Closing Theorem (`ShortTimeExpansion` from `ShortTimePuncturedWaveDecay`)**:
Derives the exact `Weyl.Dyn.ShortTimeExpansion Ω w S` interface required by `R10DynTauber`
and `R10DynAssembly` by specializing `weighted_shortTimeExpansion_of_punctured_wave_decay`
to `ψ = 1` and `D = w.D Ω`! -/
theorem shortTimeExpansion_of_punctured_wave_decay (hpunc : ShortTimePuncturedWaveDecay)
    {w : Wall} (hΩ : Domain Ω) (hS : BasisFor Ω (w.D Ω) 0 S) :
    Weyl.Dyn.ShortTimeExpansion Ω w S := by
  have hD : Partition Ω (w.D Ω) := by
    cases w <;> simp [Wall.D, Partition, isClosed_frontier]
  have hψ1 : ContDiff ℝ ∞ (fun _ : V (n + 1) => (1 : ℂ)) := contDiff_const
  obtain ⟨s₀, h₀, C, hs₀, hh₀, hC_nn, hbd⟩ :=
    weighted_shortTimeExpansion_of_punctured_wave_decay hpunc hΩ hD hS hψ1
  refine ⟨s₀, h₀, C, hs₀, hh₀, hC_nn, fun h hh hh₀ => ?_⟩
  obtain ⟨hdens, hprim⟩ := hbd h hh hh₀
  constructor
  · intro E hE
    have h1 := hdens E hE
    rw [weightedConvK_one hΩ hS, weightedVol_one Ω, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have hrw : (((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) * vol Ω =
        (((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * vol Ω * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) := by ring
    rwa [hrw] at h1
  · have h2 := hprim
    rw [weightedConvF_one hΩ hS, weightedVol_one Ω, weightedSurf_wall_one Ω w,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
    have hrw : a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * vol Ω +
        b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (w.sign * surf Ω) =
        a (n + 1) * vol Ω * h ^ (-((n + 1 : ℕ) : ℝ)) +
        w.sign * b (n + 1) * surf Ω * h ^ (1 - ((n + 1 : ℕ) : ℝ)) := by ring
    rw [hrw] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg hh.le (by positivity : (0 : ℝ) ≤ 1 + |Real.log h|)]) (by positivity))

end Weyl.ShortTime

