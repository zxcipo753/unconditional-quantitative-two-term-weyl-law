module
public import TwoTermWeylLawLean.ShortTimeWiring.HeatToDensity
public import TwoTermWeylLawLean.R10DynWaveLoc
public import TwoTermWeylLawLean.R10DynMedIBP

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff ComplexConjugate Topology

namespace Weyl.ShortTime
open Dirichlet Dyn

variable {n : ℕ} {Ω D : Set (V (n + 1))} {spectrum : Spectrum (n + 1)}
  {ψ : Func (n + 1)} {short h energy ε : ℝ}

structure LocalSources (domain : Domain Ω) (basis : BasisFor Ω D 0 spectrum)
    (smooth : ContDiff ℝ ∞ ψ) (short : ℝ) where
  size : ℕ
  center : Fin size → V (n + 1)
  cutoff : Fin size → V (n + 1) → ℝ
  smoothCutoff : ∀ label, ContDiff ℝ ∞ (cutoff label)
  localized : ∀ label, tsupport (cutoff label) ⊆ closedBall (center label) short
  source : Fin size → ℕ → Space Ω
  product : ∀ label index, ∀ᵐ pos ∂dx Ω, source label index pos =
    (cutoff label pos : ℂ) * ψ pos * (spectrum.φ index).f pos
  resolution : ∀ index, ∑ label, source label index =
    mulOp domain ψ smooth.continuous (modeVec basis index)

variable {domain : Domain Ω} {basis : BasisFor Ω D 0 spectrum} {smooth : ContDiff ℝ ∞ ψ}

theorem LocalSources.support (atlas : LocalSources domain basis smooth short) (label index) :
    ∀ᵐ pos ∂dx Ω, pos ∉ closedBall (atlas.center label) short → atlas.source label index pos = 0 := by
  filter_upwards [atlas.product label index] with pos product outside
  have zero : atlas.cutoff label pos = 0 := by
    by_contra nonzero
    exact outside (atlas.localized label (subset_tsupport _ nonzero))
  simp [product, zero]

def LocalSources.wave (atlas : LocalSources domain basis smooth short)
    (index : ℕ) (time : ℝ) : ℂ :=
  ∑ label, ∫ pos in closedBall (atlas.center label) (short + |time|),
    cosWaveOp basis time (atlas.source label index) pos * conj ((spectrum.φ index).f pos) ∂dx Ω

theorem LocalSources.wave_eq (atlas : LocalSources domain basis smooth short)
    (partition : Partition Ω D) (index : ℕ) (time : ℝ) :
    atlas.wave index time = cosWaveMul spectrum time index * weightedCoeff domain basis smooth index := by
  unfold LocalSources.wave weightedCoeff
  rw [← atlas.resolution, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro label _
  rw [← coeff_eq_inner, ← coeff_cosWaveOp, coeff_eq_pair, pair]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(waveOp_support_expand domain partition basis (atlas.center label) time
    (atlas.support label index)).1] with pos vanishes outside
  rw [vanishes outside, zero_mul]

def bandCut (energy freq : ℝ) : ℝ := energyWinBand (freq ^ 2 / energy)

theorem bandCut_support (he : energy ∈ Icc (1 / 2 : ℝ) 2) :
    tsupport (bandCut energy) ⊆ {freq : ℝ | 1 / 2 ≤ |freq| ∧ |freq| ≤ 2} := by
  have hp : 0 < energy := by linarith [he.1]
  apply closure_minimal _ ((isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const))
  intro freq hf
  have nonzero : energyWinBand (freq ^ 2 / energy) ≠ 0 := hf
  change 1 / 2 ≤ |freq| ∧ |freq| ≤ 2
  constructor
  · by_contra! small
    apply nonzero
    apply energyWinBand_eq_zero_of_le
    rw [div_le_iff₀ hp]
    nlinarith [he.1, sq_abs freq, abs_nonneg freq]
  · by_contra! large
    apply nonzero
    apply energyWinBand_eq_zero_of_ge
    rw [le_div_iff₀ hp]
    nlinarith [he.2, sq_abs freq]

def shellTime (h ε : ℝ) (level : ℕ) := (2 : ℝ) ^ level * h ^ (1 - ε)

def shellPhase (h energy value time : ℝ) :=
  Complex.exp (Complex.I * ((time * (energy - h ^ 2 * value) / h : ℝ) : ℂ))

def shellTerm (short h energy ε value : ℝ) (level : ℕ) (time : ℝ) :=
  shellPhase h energy value time *
    ((shellCut (shellTime h ε level) time : ℂ) * dampedWin short h time)

theorem shell_levels (small : 0 < h) (ε short : ℝ) :
    ∃ levels : ℕ, 2 * short ≤ shellTime h ε levels ∧
      ∀ level < levels, shellTime h ε level ≤ 2 * short := by
  have positive : 0 < h ^ (1 - ε) := by positivity
  have reached : ∃ level, 2 * short ≤ shellTime h ε level := by
    obtain ⟨level, large⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop (2 * short / h ^ (1 - ε)))).exists
    exact ⟨level, (div_le_iff₀ positive).mp large⟩
  exact ⟨Nat.find reached, Nat.find_spec reached, fun _ before => le_of_not_ge (Nat.find_min reached before)⟩

theorem shell_cover (escape : Tendsto spectrum.μ atTop atTop) (small : 0 < h)
    (inside : energy ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ indices : Finset ℕ, ∀ index ∉ indices, energyWinBand (h ^ 2 * spectrum.μ index / energy) = 0 := by
  obtain ⟨last, high⟩ := eventually_atTop.mp (escape.eventually (eventually_ge_atTop (4 / h ^ 2)))
  refine ⟨Finset.range last, fun index outside => energyWinBand_eq_zero_of_ge ?_⟩
  have large := (div_le_iff₀' (sq_pos_of_pos small)).mp (high index (le_of_not_gt
    (mt Finset.mem_range.mpr outside)))
  rw [le_div_iff₀ (by linarith [inside.1] : 0 < energy)]
  linarith [inside.2]

theorem shell_integrable (hs : 0 < short) (h energy ε value : ℝ) (level : ℕ) :
    Integrable (shellTerm short h energy ε value level) := by
  have smooth : ContDiff ℝ ∞ (fun time : ℝ => kHat (time / short)) :=
    kHat_contDiff.comp (contDiff_id.div_const short)
  have window : Continuous (dampedWin short h) := by
    unfold dampedWin
    exact ((Complex.continuous_ofReal.comp smooth.continuous).sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (smooth.continuous_deriv (by simp))))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (smooth.continuous_iteratedDeriv 2 (by simp))))
  have phase : Continuous (shellPhase h energy value) := by unfold shellPhase; fun_prop
  have cutoff := (shellCut_contDiff (shellTime h ε level)).continuous
  have continuous : Continuous (shellTerm short h energy ε value level) :=
    phase.mul ((Complex.continuous_ofReal.comp cutoff).mul window)
  apply continuous.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -short) (b := short)) ?_
  intro time active
  by_contra outside
  have large : short ≤ |time| := le_of_not_ge fun small => outside (abs_le.mp small)
  exact active (by simp [shellTerm, dampedWin_eq_zero_of_abs_ge hs h large])

def LocalSources.response (atlas : LocalSources domain basis smooth short)
    (h energy ε : ℝ) (level index : ℕ) :=
  let kernel := waveKernel h (schrodShellMul short h energy (shellTime h ε level) (bandCut energy))
  (Real.exp (-h ^ 2 * spectrum.μ index) : ℂ) *
    ∫ time, kernel time * atlas.wave index time

theorem LocalSources.response_eq (atlas : LocalSources domain basis smooth short)
    (partition : Partition Ω D) (hs : 0 < short) (heps : 0 < ε) (heps' : ε ≤ 1 / 4)
    (hh : 0 < h) (hh' : h ≤ 1) (he : energy ∈ Icc (1 / 2 : ℝ) 2)
    (level index : ℕ) (hl : shellTime h ε level ≤ 2 * short) :
    atlas.response h energy ε level index =
      (energyWinBand (h ^ 2 * spectrum.μ index / energy) : ℂ) *
      (Real.exp (-h ^ 2 * spectrum.μ index) : ℂ) * weightedCoeff domain basis smooth index *
      ∫ time, shellTerm short h energy ε (spectrum.μ index) level time := by
  have reg : ContDiff ℝ ∞ (bandCut energy) :=
    energyWinBand_contDiff.comp ((contDiff_id.pow 2).div_const energy)
  obtain ⟨_, _, transform⟩ := schrod_shell_wave_transform reg
    (fun freq => by simp [bandCut]) (bandCut_support he) hs heps heps' 2
  have low : h ^ (1 - ε) ≤ shellTime h ε level :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hn := eigenvalue_nonneg_partition basis index
  have identity := (transform hh hh' he low hl).2.1 _ hn
  unfold LocalSources.response
  simp_rw [atlas.wave_eq partition, cosWaveMul, ← mul_assoc, integral_mul_const, ← identity]
  unfold schrodShellMul bandCut shellTerm shellPhase
  rw [mul_pow, Real.sq_sqrt hn]
  ring

def LocalSources.amplitude (atlas : LocalSources domain basis smooth short) (h energy : ℝ)
    (label : Fin atlas.size) (index : ℕ) :=
  (2 * Real.pi : ℂ)⁻¹ * ((energyWinBand (h ^ 2 * spectrum.μ index / energy) : ℂ) *
    (Real.exp (-h ^ 2 * spectrum.μ index) : ℂ) *
    inner ℂ (modeVec basis index) (atlas.source label index))

def LocalSources.localTrace (atlas : LocalSources domain basis smooth short) (h energy ε : ℝ)
    (indices : Finset ℕ) (level : ℕ) (label : Fin atlas.size) (time : ℝ) :=
  ∑ index ∈ indices, atlas.amplitude h energy label index *
    shellTerm short h energy ε (spectrum.μ index) level time

theorem LocalSources.response_sum (atlas : LocalSources domain basis smooth short)
    (partition : Partition Ω D) (hs : 0 < short) (heps : 0 < ε) (heps' : ε ≤ 1 / 4)
    (hh : 0 < h) (hh' : h ≤ 1) (he : energy ∈ Icc (1 / 2 : ℝ) 2)
    (level : ℕ) (hl : shellTime h ε level ≤ 2 * short) (indices : Finset ℕ)
    (integrable : ∀ index ∈ indices, Integrable (shellTerm short h energy ε (spectrum.μ index) level)) :
    (2 * Real.pi : ℂ)⁻¹ * ∑ index ∈ indices, atlas.response h energy ε level index =
      ∑ label, ∫ time in Icc (-short) short, atlas.localTrace h energy ε indices level label time := by
  have local_eq (label) : (∫ time in Icc (-short) short,
      atlas.localTrace h energy ε indices level label time) =
      ∑ index ∈ indices, atlas.amplitude h energy label index *
        ∫ time, shellTerm short h energy ε (spectrum.μ index) level time := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · unfold LocalSources.localTrace
      rw [integral_finsetSum _ (fun index hi => (integrable index hi).const_mul
        (atlas.amplitude h energy label index))]
      simp only [integral_const_mul]
    intro time outside
    have large : short ≤ |time| := le_of_not_ge (fun small => outside (abs_le.mp small))
    simp [LocalSources.localTrace, shellTerm, dampedWin_eq_zero_of_abs_ge hs h large]
  simp_rw [local_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [atlas.response_eq partition hs heps heps' hh hh' he level index hl, weightedCoeff,
    ← atlas.resolution, inner_sum, ← Finset.sum_mul]
  simp only [LocalSources.amplitude, ← Finset.mul_sum, mul_assoc]

theorem sum_patch_shells {labels levels : ℕ} {short bound : ℝ}
    (source : ℕ → Fin labels → ℝ → ℂ) (positive : 0 ≤ bound)
    (localBound : ∀ level < levels, ∀ label, ∀ time ∈ Icc (-short) short,
      ‖source level label time‖ ≤ bound * (1 / 2 : ℝ) ^ level) :
    ∑ level ∈ Finset.range levels, ‖∑ label, ∫ time in Icc (-short) short, source level label time‖ ≤
      2 * (labels + 1 : ℝ) * (volume.real (Icc (-short) short) + 1) * bound := by
  have geometric : (∑ level ∈ Finset.range levels, (1 / 2 : ℝ) ^ level) ≤ 2 := by
    have identity (count : ℕ) : (∑ level ∈ Finset.range count, (1 / 2 : ℝ) ^ level) =
        2 - 2 * (1 / 2 : ℝ) ^ count := by
      induction count with
      | zero => simp
      | succ count previous => rw [Finset.sum_range_succ, previous, pow_succ]; ring
    rw [identity]
    exact sub_le_self _ (by positivity)
  let length := volume.real (Icc (-short) short)
  calc
    _ ≤ ∑ level ∈ Finset.range levels, (1 / 2 : ℝ) ^ level * (labels * length * bound) := by
      refine Finset.sum_le_sum fun level member => (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun label _ => norm_setIntegral_le_of_norm_le_const
        (μ := volume) measure_Icc_lt_top (localBound level (Finset.mem_range.mp member) label)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, length]
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
      have nonneg : 0 ≤ length := measureReal_nonneg
      gcongr
      · exact le_add_of_nonneg_right one_pos.le
      · exact le_add_of_nonneg_right one_pos.le

def LocalSources.bandTrace (atlas : LocalSources domain basis smooth short) (h energy : ℝ)
    (indices : Finset ℕ) (label : Fin atlas.size) (time : ℝ) :=
  ∑ index ∈ indices, atlas.amplitude h energy label index *
    shellPhase h energy (spectrum.μ index) time

def BandSymbol (trace : ℝ → ℂ) (short h : ℝ) (size : ℕ → ℝ) : Prop :=
  ∃ symbol : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry symbol) ∧
    ∀ time ∈ Icc (-short) short, ContDiff ℝ ∞ (symbol time) ∧
      tsupport (symbol time) ⊆ Icc (-4) 4 ∧
      (∀ order, (∫ arg, ‖iteratedDeriv order (symbol time) arg‖) ≤ size order) ∧
      trace time = ∫ arg : ℝ, Complex.exp (Complex.I * ((arg * (2 * time / h) : ℝ) : ℂ)) *
        symbol time arg

theorem shell_gain {order level : ℕ} {time dim power : ℝ} (small : 0 < h) (high : h ≤ 1)
    (depth : 1 ≤ order) (gain : power ≤ ε * (order : ℝ))
    (away : shellTime h ε level / 2 < |time|) :
    |2 * time / h|⁻¹ ^ order * h ^ (-dim) ≤ h ^ (power - dim) * (1 / 2 : ℝ) ^ level := by
  have shift : 0 < shellTime h ε level := by unfold shellTime; positivity
  have active : 0 < 2 * |time| := by linarith
  have inverse : |2 * time / h|⁻¹ ≤ h ^ ε * (1 / 2 : ℝ) ^ level := by
    rw [abs_div, abs_mul, abs_of_pos small, abs_of_pos (by norm_num : (0 : ℝ) < 2), inv_div,
      div_le_iff₀ active]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show shellTime h ε level ≤ 2 * |time| by
      linarith) (by positivity))
    rw [shellTime, ← mul_assoc, mul_assoc (h ^ ε), ← mul_pow, one_div, inv_mul_cancel₀
      (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one, ← Real.rpow_add small]
    simp
  have geometric : ((1 / 2 : ℝ) ^ level) ^ order ≤ (1 / 2 : ℝ) ^ level := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ (1 / 2 : ℝ) ^ level)
      (pow_le_one₀ (by norm_num) (by norm_num)) depth
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) inverse order)
    (by positivity : 0 ≤ h ^ (-dim))).trans ?_
  rw [mul_pow, mul_right_comm, ← Real.rpow_natCast (h ^ ε), ← Real.rpow_mul small.le,
    ← Real.rpow_add small]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge small high (by linarith)) geometric
    (by positivity) (by positivity)

theorem LocalSources.decay (atlas : LocalSources domain basis smooth short) {bound : ℕ → ℝ}
    {damp time power : ℝ}
    {order : ℕ} {indices : Finset ℕ} {label : Fin atlas.size} (level : ℕ)
    (small : 0 < h) (high : h ≤ 1) (depth : 1 ≤ order) (gain : power ≤ ε * (order : ℝ))
    (positive : 0 < bound order) (window : ‖dampedWin short h time‖ ≤ damp)
    (parametrix : BandSymbol (atlas.bandTrace h energy indices label) short h
      (fun depth => bound depth * h ^ (-((n + 1 : ℕ) : ℝ)))) (inside : time ∈ Icc (-short) short) :
    ‖atlas.localTrace h energy ε indices level label time‖ ≤
      damp * bound order * h ^ (power - ((n + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ level := by
  have nonneg := (norm_nonneg _).trans window
  let scale := shellTime h ε level
  have pos : 0 < scale := by unfold scale shellTime; positivity
  have factor : atlas.localTrace h energy ε indices level label time =
      atlas.bandTrace h energy indices label time * ((shellCut scale time : ℂ) * dampedWin short h time) := by
    simp only [LocalSources.localTrace, LocalSources.bandTrace, shellTerm, scale, Finset.sum_mul, mul_assoc]
  rw [factor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |time| (scale / 2) with near | away
  · rw [shellCut_eq_zero_of_abs_le pos near, abs_zero, zero_mul, mul_zero]
    positivity
  have cut : |shellCut scale time| ≤ 1 := by
    unfold shellCut
    rw [abs_le]
    constructor <;> linarith [hsCutoff_nonneg (time / (2 * scale)), hsCutoff_le_one (time / (2 * scale)),
      hsCutoff_nonneg (time / scale), hsCutoff_le_one (time / scale)]
  obtain ⟨symbol, _, data⟩ := parametrix
  obtain ⟨regular, support, budget, identity⟩ := data time inside
  have freq : 2 * time / h ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num)
    (abs_pos.mp (by linarith))) small.ne'
  have estimate := (norm_ibp_1d_exp_le order regular
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) support) freq).trans
      (mul_le_mul_of_nonneg_left (budget order) (by positivity))
  rw [identity]
  refine (mul_le_mul estimate ((mul_le_of_le_one_left (norm_nonneg _) cut).trans window)
    (by positivity) (by positivity)).trans ?_
  apply le_trans _ (le_of_eq (by ring : damp * bound order *
    (h ^ (power - ((n + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ level) = _))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (shell_gain (dim := ((n + 1 : ℕ) : ℝ)) small high depth gain away) (by positivity))

def LocalizedShellSymbols : Prop :=
  ∀ (n : ℕ) (Ω D : Set (V (n + 1))) (spectrum : Spectrum (n + 1))
    (domain : Domain Ω), Partition Ω D → ∀ (basis : BasisFor Ω D 0 spectrum),
    ∃ short ε : ℝ, 0 < short ∧ 0 < ε ∧ ((n + 6 : ℕ) : ℝ) * ε ≤ 1 / 10 ∧
    ∀ (ψ : Func (n + 1)) (smooth : ContDiff ℝ ∞ ψ),
    ∃ (limit : ℝ) (bound : ℕ → ℝ) (atlas : LocalSources domain basis smooth short),
    0 < limit ∧ (∀ order, 0 < bound order) ∧
    ∀ {h energy : ℝ}, 0 < h → h ≤ limit → energy ∈ Icc (1 / 2 : ℝ) 2 →
      ∀ indices : Finset ℕ, (∀ index ∉ indices, energyWinBand (h ^ 2 * spectrum.μ index / energy) = 0) →
      ∀ label, BandSymbol (atlas.bandTrace h energy indices label) short h
        (fun order => bound order * h ^ (-((n + 1 : ℕ) : ℝ)))

theorem shell_partition (hs : 0 < short) (levels : ℕ) (high : 2 * short ≤ shellTime h ε levels)
    (value time : ℝ) :
    shellPhase h energy value time *
      (((1 - hsCutoff (time / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin short h time) =
    ∑ level ∈ Finset.range levels, shellTerm short h energy ε value level time := by
  unfold shellTerm shellTime
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, dyadic_shellCut_sum]
  by_cases far : short ≤ |time|
  · rw [dampedWin_eq_zero_of_abs_ge hs h far]; ring
  have pos : 0 < shellTime h ε levels := by linarith
  have small : |time / shellTime h ε levels| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]; linarith
  unfold shellTime at small
  rw [hsCutoff_eq_one_of_abs_le small]

theorem rapid_of_localized (waves : LocalizedShellSymbols) (valid : Domain Ω)
    (partition : Partition Ω D) (realized : BasisFor Ω D 0 spectrum) :
    ∃ short ε : ℝ, 0 < short ∧ 0 < ε ∧ ((n + 6 : ℕ) : ℝ) * ε ≤ 1 / 10 ∧
      ∀ (weight : Func (n + 1)) (regular : ContDiff ℝ ∞ weight) (power : ℝ),
      ∃ limit bound : ℝ, 0 < limit ∧ 0 < bound ∧
        ∀ {h energy : ℝ}, 0 < h → h ≤ limit → energy ∈ Icc (1 / 2 : ℝ) 2 →
          ‖puncturedBandWaveTrace valid realized regular short ε h energy‖ ≤
            bound * h ^ (power - ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨short, ε, hs, heps, hsmall, patches⟩ := waves n Ω D spectrum valid partition realized
  refine ⟨short, ε, hs, heps, hsmall, ?_⟩
  intro ψ smooth power
  obtain ⟨limit, bound, atlas, hlim, positive, data⟩ := patches ψ smooth
  obtain ⟨order, large⟩ := exists_nat_gt (max 1 (power / ε))
  have depth : 1 ≤ order := by exact_mod_cast (le_max_left _ _).trans large.le
  have gain : power ≤ ε * (order : ℝ) := (div_le_iff₀' heps).mp ((le_max_right _ _).trans large.le)
  have hb := positive order
  obtain ⟨damp, hd, window⟩ := exists_dampedWin_deriv_bound hs 0
  refine ⟨min limit 1,
    2 * (atlas.size + 1 : ℝ) * (volume.real (Icc (-short) short) + 1) * (damp * bound order),
    by positivity, by positivity, ?_⟩
  intro h energy hh hmax he
  obtain ⟨hlo, hhi⟩ := le_min_iff.mp hmax
  obtain ⟨levels, high, upper⟩ := shell_levels hh ε short
  obtain ⟨indices, covers⟩ := shell_cover realized.2.2.2 hh he
  have symbols := data hh hlo he indices covers
  have heps' : ε ≤ 1 / 4 := by push_cast at hsmall; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_assoc (_ * _ * _) (damp * bound order)]
  have damping (time) : ‖dampedWin short h time‖ ≤ damp := by
    simpa only [iteratedDeriv_zero] using window hh hhi time
  refine le_trans ?_ (sum_patch_shells (levels := levels) (atlas.localTrace h energy ε indices) (by positivity)
    (fun level _ label time inside => atlas.decay level hh hhi depth gain hb
      (damping time) (symbols label) inside))
  have identity (level) (member : level ∈ Finset.range levels) := atlas.response_sum partition
    hs heps heps' hh hhi he level (upper level (Finset.mem_range.mp member)) indices
      (fun index _ => shell_integrable hs h energy ε (spectrum.μ index) level)
  refine le_trans ?_ (le_of_eq (Finset.sum_congr rfl fun level member => congrArg norm (identity level member)))
  refine le_trans ?_ (norm_sum_le _ _)
  apply le_of_eq
  congr 1
  unfold puncturedBandWaveTrace
  dsimp only
  rw [tsum_eq_sum (s := indices) (fun index hi => by simp [covers index hi]),
    ← Finset.mul_sum, Finset.sum_comm (s := Finset.range levels)]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  have split := shell_partition (h := h) (energy := energy) hs levels high (spectrum.μ index)
  unfold shellPhase at split
  simp_rw [split]
  rw [integral_finsetSum _ (fun level _ => shell_integrable hs h energy ε (spectrum.μ index) level),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun level hlevel =>
    (atlas.response_eq partition hs heps heps' hh hhi he level index
      (upper level (Finset.mem_range.mp hlevel))).symm

theorem punctured_of_localized (waves : LocalizedShellSymbols) : ShortTimePuncturedWaveDecay := by
  intro n Ω D spectrum domain partition basis ψ smooth
  obtain ⟨short, ε, hs, heps, hsmall, decay⟩ := rapid_of_localized waves domain partition basis
  obtain ⟨limit, bound, small, positive, estimate⟩ := decay ψ smooth (5 / 2)
  exact ⟨short, ε, limit, bound, hs, heps, hsmall, small, positive, estimate⟩

end Weyl.ShortTime
