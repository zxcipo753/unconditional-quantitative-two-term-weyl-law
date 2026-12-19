module
public import TwoTermWeylLawLean.ShortTimeWiring.LocalKernels
public import TwoTermWeylLawLean.Upgrade58.CountableMaximal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped ContDiff Topology ENNReal

namespace Weyl
open Window Upgrade58

variable {dim : ℕ}

def chainSource (Ω : Set (V dim)) (spectrum : Spectrum dim) (center : V dim) (freq : ℝ)
    (rows : ℕ) (charts : ℕ → Aperture dim) (row : ℕ) : ℕ → ℂ :=
  if row = 0 then 0 else if rows < row then point spectrum center
  else (charts row).source Ω spectrum center freq

def angularSymbol (rows : ℕ) (charts : ℕ → Aperture dim) (row : ℕ) (direction : Dir dim) : ℂ :=
  if row = 0 then 0 else if rows < row then 1 else (charts row).symbol direction.val

def angularMass (rows : ℕ) (charts : ℕ → Aperture dim) (row : ℕ) : ℝ :=
  ∫ direction, ‖angularSymbol rows charts (row + 1) direction -
    angularSymbol rows charts row direction‖ ^ 2 ∂directions dim

def angularScale (dim : ℕ) : ℝ := 1 + (directions dim).real univ

structure AngularSmoothing (dim : ℕ) (freq : ℝ) where
  kernel : Dir dim → Dir dim → ℝ
  continuous : Continuous (Function.uncurry kernel)
  nonneg : ∀ target source, 0 ≤ kernel target source
  support : ∀ target source, freq ^ (-(1 : ℝ) / 6) < dist target source → kernel target source = 0
  normalized : ∀ target, (∫ source, kernel target source ∂directions dim) = 1
  preserves : ∀ source, (∫ target, kernel target source ∂directions dim) = 1

def AngularSmoothing.layer {freq : ℝ} (smoothing : AngularSmoothing dim freq)
    (region : Set (Dir dim)) (target : Dir dim) : ℝ :=
  ∫ source in region, smoothing.kernel target source ∂directions dim

theorem AngularSmoothing.layer_mass {freq : ℝ} (smoothing : AngularSmoothing dim freq)
    (region : Set (Dir dim)) :
    (∫ direction, ‖(smoothing.layer region direction : ℂ)‖ ^ 2 ∂directions dim) ≤
      (directions dim).real region := by
  have : IsFiniteMeasure (directions dim) := by unfold directions; infer_instance
  have : CompactSpace (Dir dim) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have finite : Integrable (Function.uncurry smoothing.kernel)
      ((directions dim).prod ((directions dim).restrict region)) :=
    smoothing.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have size : (∫ target, smoothing.layer region target ∂directions dim) = (directions dim).real region := by
    unfold layer
    rw [integral_integral_swap (f := smoothing.kernel) finite]
    simp only [smoothing.preserves, setIntegral_const, smul_eq_mul, mul_one]
  refine le_trans ?_ size.le
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) finite.integral_prod_left
    (Eventually.of_forall fun target => ?_)
  have continuous : Continuous (smoothing.kernel target) :=
    smoothing.continuous.comp (continuous_const.prodMk continuous_id)
  have positive : 0 ≤ smoothing.layer region target := integral_nonneg (smoothing.nonneg target)
  have unit : smoothing.layer region target ≤ 1 :=
    (setIntegral_le_integral (s := region) (continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall (smoothing.nonneg target))).trans_eq
        (smoothing.normalized target)
  change ‖(smoothing.layer region target : ℂ)‖ ^ 2 ≤ smoothing.layer region target
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg positive, sq]
  exact mul_le_of_le_one_left positive unit

def SmoothedLayer (rows : ℕ) (charts : ℕ → Aperture dim) (row : ℕ) {freq : ℝ}
    (smoothing : AngularSmoothing dim freq) (Ω : Set (V dim)) (center : V dim) (scale : ℝ)
    (length : ℕ) (time : ℝ) : Prop :=
  ∃ region : Set (Dir dim), MeasurableSet region ∧
    (time ≤ length → region ⊆ (goodDirections Ω (loopExclusion Ω scale) length time center)ᶜ) ∧
    ∀ direction, angularSymbol rows charts (row + 1) direction - angularSymbol rows charts row direction =
      (smoothing.layer region direction : ℂ)

theorem angularMass_le {rows row length : ℕ} {charts : ℕ → Aperture dim} {Ω : Set (V dim)}
    {center : V dim} {scale time freq : ℝ} {smoothing : AngularSmoothing dim freq}
    (localized : SmoothedLayer rows charts row smoothing Ω center scale length time) :
    angularMass rows charts row / angularScale dim ≤ rowLoss Ω scale length time center := by
  have : IsFiniteMeasure (directions dim) := by unfold directions; infer_instance
  obtain ⟨region, _, lost, agrees⟩ := localized
  have estimate : angularMass rows charts row ≤ (directions dim).real region := by
    simp only [angularMass, agrees]
    exact smoothing.layer_mass region
  rw [div_le_iff₀ (by unfold angularScale; positivity), rowLoss]
  split
  · rw [one_mul, angularScale]
    exact estimate.trans ((measureReal_mono (subset_univ region)).trans (le_add_of_nonneg_left one_pos.le))
  next short =>
    exact estimate.trans ((measureReal_mono (lost (le_of_not_gt short))).trans
      (le_mul_of_one_le_right measureReal_nonneg (le_add_of_nonneg_right measureReal_nonneg)))

def DyadicWindows (Ω : Set (V dim)) (spectrum : Spectrum dim) (center : V dim)
    (t scale short bound size : ℝ) : Prop :=
  ∃ (length rows : ℕ) (times : ℕ → ℚ) (indices : Finset ℕ) (charts : ℕ → Aperture dim)
    (smoothing : AngularSmoothing dim t),
    1 ≤ length ∧ doubleLog t ≤ size * length ∧ (rows : ℝ) + 1 ≤ size * doubleLog t ∧
    Covers spectrum.μ t indices ∧
    ShortExpansion dim spectrum.μ t indices (weights dim spectrum.μ t (point spectrum center))
      short (Weyl.a dim) 0 (bound / √t) ∧
    ∀ row ≤ rows, let time := (times row : ℝ)
      let sources := chainSource Ω spectrum center t rows charts
      let loss := √(angularMass rows charts row / angularScale dim) / time + 1 / √t
      let first := sources row
      let second := sources (row + 1)
      let band := weights dim spectrum.μ t
      short ≤ time ∧ time * 2 ^ row ≤ 2 * length ∧
      (row ≠ 0 → Metric.ball center (charts row).radius ⊆ Ω) ∧
      SmoothedLayer rows charts row smoothing Ω center scale length time ∧
      TimeCancellation spectrum.μ t indices (band first) (time / 2) short (bound / √t) ∧
      TimeCancellation spectrum.μ t indices (band second) (time / 2) short (bound / √t) ∧
      ResolventBand spectrum.μ t indices (band (first - second)) (time / 2) (bound * time * loss ^ 2) ∧
      ResolventBand spectrum.μ t indices (band (first + second)) (time / 2) (bound / time)

def DyadicWaveParametrix : Prop :=
  ∀ (dim : ℕ) (Ω D : Set (V dim)) (σ : V dim → ℝ) (spectrum : Spectrum dim),
    Domain Ω → Partition Ω D → ContDiff ℝ ∞ σ → BasisFor Ω D σ spectrum →
    ∀ compact : Set (V dim), IsCompact compact → compact ⊆ Ω → ∀ scale : ℝ, 1 ≤ scale →
      ∃ short bound size threshold : ℝ, 0 < short ∧ 0 < bound ∧ 0 < size ∧
        ∀ᵐ center ∂dx compact, ∀ t ≥ threshold, DyadicWindows Ω spectrum center t scale short bound size

variable {dim : ℕ} {Ω D : Set (V dim)} {σ : V dim → ℝ} {spectrum : Spectrum dim}

theorem rationalRows_of_windows (waves : DyadicWaveParametrix) (hΩ : Domain Ω)
    (hD : Partition Ω D) (hσ : ContDiff ℝ ∞ σ) (basis : BasisFor Ω D σ spectrum)
    (compact : Set (V dim)) (hk : IsCompact compact) (hi : compact ⊆ Ω)
    (scale : ℝ) (hscale : 1 ≤ scale) :
    ∃ short : ℝ, 0 < short ∧ RationalRows Ω spectrum compact scale short := by
  obtain ⟨constant, hc, transfer⟩ := transfer_exists
  obtain ⟨short, bound, size, threshold, hs, hb, hm, data⟩ :=
    waves dim Ω D σ spectrum hΩ hD hσ basis compact hk hi scale hscale
  refine ⟨short, hs, constant * bound + 3 * bound, size, max threshold 1, by positivity, hm, ?_⟩
  filter_upwards [data] with center raw
  intro freq hfreq
  let t : ℝ := freq
  have ht : 0 < t := zero_lt_one.trans_le (max_le_iff.mp hfreq).2
  obtain ⟨length, rows, times, indices, charts, smoothing, hl, hl', hr, cover, expansion, bands⟩ :=
    raw t (max_le_iff.mp hfreq).1
  let sources := chainSource Ω spectrum center t rows charts
  have last : sources (rows + 1) = point spectrum center := by simp [sources, chainSource]
  have anchor := expansion.anchor ht
  rw [add_zero] at anchor
  refine ⟨length, rows, times, hl, hl', hr, fun row hrow =>
    ⟨(bands row hrow).1, (bands row hrow).2.1⟩, ?_⟩
  let value := fun row => jump dim spectrum.μ t indices (sources row) .closed short
  have hzero : value 0 = 0 := by simp [value, sources, chainSource, jump, moment, weights]
  have telescope : |value (rows + 1)| ≤ ∑ row ∈ Finset.range (rows + 1), |value (row + 1) - value row| := by
    simpa only [Finset.sum_range_sub, hzero, sub_zero] using
      Finset.abs_sum_le_sum_abs (fun row => value (row + 1) - value row) (Finset.range (rows + 1))
  have base := point_bound hΩ.1 ht cover .closed center short
  rw [timePrimitive_eq hs] at anchor
  rw [← last] at base anchor
  apply le_trans (base.trans (add_le_add telescope anchor))
  have many : bound / √t ≤ ∑ _row ∈ Finset.range (rows + 1), bound / √t := by
    exact Finset.single_le_sum (f := fun _ => bound / √t) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.zero_lt_succ rows))
  apply le_trans (add_le_add le_rfl many)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro row hrow
  obtain ⟨lower, _, _, localized, firstChange, secondChange, minus, plus⟩ :=
    bands row (Nat.le_of_lt_succ (Finset.mem_range.mp hrow))
  have firstSmooth := firstChange.change
  have secondSmooth := secondChange.change
  let time := (times row : ℝ)
  let loss := rowCost Ω scale length time center t
  have hp : 0 < time := hs.trans_le lower
  rw [timeChange_eq (half_pos hp) hs] at firstSmooth secondSmooth
  have hn : 1 / √t ≤ loss := le_add_of_nonneg_left (div_nonneg (sqrt_nonneg _) hp.le)
  have hn' : 0 ≤ loss := le_trans (by positivity) hn
  have angular := angularMass_le localized
  have budget : bound * time * (√(angularMass rows charts row / angularScale dim) / time + 1 / √t) ^ 2 ≤
      bound * time * loss ^ 2 := by
    unfold loss rowCost
    gcongr
  have mixed := transfer.mixed hc ht (minus.enlarge budget).density plus.density .closed
  rw [show bound * time * loss ^ 2 * (bound / time) = (bound * loss) ^ 2 by field_simp,
    Real.sqrt_sq (by positivity)] at mixed
  have delta := (jump_change .closed short (time / 2)).trans
    (add_le_add (add_le_add mixed firstSmooth) secondSmooth)
  rw [abs_sub_comm]
  refine le_trans (add_le_add_left delta _) (le_trans ?_ (le_mul_of_one_le_left
    (show 0 ≤ (constant * bound + 3 * bound) * loss by positivity) (by simp)))
  have htail : bound / √t ≤ bound * loss := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hn hb.le
  change constant * (bound * loss) + bound / √t + bound / √t + bound / √t ≤ _
  linarith

def rationalMaximal (spectrum : Spectrum dim) (cut : Cut) (center : V dim) : ℝ≥0∞ :=
  ⨆ freq : {freq : ℝ // exp (exp 1) ≤ freq ∧
      (freq = exp (exp 1) ∨ freq ∈ range ((↑) : ℚ → ℝ))},
    ENNReal.ofReal (doubleLog freq / freq.val ^ (dim - 1) *
      |diagonal spectrum cut freq center - Weyl.a dim * freq.val ^ dim|)

theorem maximal_eq_rational (basis : BasisFor Ω D σ spectrum) (cut : Cut) (center : V dim) :
    maximal spectrum cut center = rationalMaximal spectrum cut center := by
  have test (freq : ℝ) (lower : exp (exp 1) ≤ freq)
      (member : freq = exp (exp 1) ∨ freq ∈ range ((↑) : ℚ → ℝ)) :
      ENNReal.ofReal (doubleLog freq / freq ^ (dim - 1) *
        |diagonal spectrum cut freq center - Weyl.a dim * freq ^ dim|) ≤
      rationalMaximal spectrum cut center := le_iSup_of_le ⟨freq, lower, member⟩ le_rfl
  apply le_antisymm
  · apply iSup_le
    rintro ⟨freq, lower⟩
    rcases (show exp (exp 1) ≤ freq from lower).eq_or_lt with eq | lt
    · exact test freq lower (Or.inl eq.symm)
    have hp := (exp_pos _).trans lt
    have hlog := log_pos ((one_lt_exp_iff.mpr (exp_pos _)).trans lt)
    let value := fun arg : ℝ => ENNReal.ofReal (doubleLog arg / arg ^ (dim - 1) *
      |diagonal spectrum cut freq center - Weyl.a dim * arg ^ dim|)
    have cont : ContinuousAt value freq := by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      unfold doubleLog
      fun_prop (disch := positivity)
    change value freq ≤ _
    by_contra! failure
    have near := (cont.eventually (lt_mem_nhds failure)).and (lt_mem_nhds lt)
    have contra (arg : ℚ) (bad : rationalMaximal spectrum cut center < value arg ∧
        exp (exp 1) < (arg : ℝ)) (same : diagonal spectrum cut arg = diagonal spectrum cut freq) :
        False := by
      have bound := test arg bad.2.le (Or.inr ⟨arg, rfl⟩)
      rw [same] at bound
      exact bad.1.not_ge bound
    cases cut with
    | closed =>
      obtain ⟨high, hh, subset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((near.filter_mono nhdsWithin_le_nhds).and (diagonal_right basis hp))
      obtain ⟨arg, ha, ha'⟩ := exists_rat_btwn (show freq < high from hh)
      exact (subset (show (arg : ℝ) ∈ Ioo freq high from ⟨ha, ha'⟩)).elim (contra arg)
    | strict =>
      have stable : ∀ᶠ arg in 𝓝[<] freq, diagonal spectrum .strict arg = diagonal spectrum .strict freq := by
        have inside : ∀ᶠ arg in 𝓝 freq, ∀ index ∈ below spectrum .strict freq,
            spectrum.μ index < arg ^ 2 := by
          apply (eventually_all_finite (finite_below basis _ _)).mpr
          intro index hin
          exact (continuousAt_id.pow 2).eventually (lt_mem_nhds hin)
        filter_upwards [inside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
          (lt_mem_nhds hp).filter_mono nhdsWithin_le_nhds] with arg heq ha hpos
        funext loc
        rw [diagonal_finite _ _ _ (finite_below basis .strict arg),
          diagonal_finite _ _ _ (finite_below basis .strict freq)]
        congr 1
        ext index
        simp only [Set.Finite.mem_toFinset]
        exact ⟨fun hin => below_subset spectrum .strict .strict hpos ha hin, heq index⟩
      obtain ⟨low, hh, subset⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        ((near.filter_mono nhdsWithin_le_nhds).and stable)
      obtain ⟨arg, ha, ha'⟩ := exists_rat_btwn (show low < freq from hh)
      exact (subset (show (arg : ℝ) ∈ Ioo low freq from ⟨ha, ha'⟩)).elim (contra arg)
  · apply iSup_le
    intro freq
    exact le_iSup_of_le (⟨freq.val, freq.property.1⟩ : Ici (exp (exp 1))) le_rfl

end Weyl
