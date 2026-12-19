module

public import TwoTermWeylLawLean.R10DynWaveLoc
public import TwoTermWeylLawLean.R10DynPacket

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace SchwartzMap FourierTransform

namespace Weyl.Dyn

open Dirichlet Boundary GaussDiv MeasureId

variable {d n : ℕ} {Ω D : Set (V d)} {S : Spectrum d}

/-! ## Section 0: Small Shared Helpers -/

theorem eventuallyEq_iteratedFDeriv_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  induction k generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ k ih =>
    ext m
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have hfd : iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g :=
      h.eventuallyEq_nhds.mono fun y hy => ih hy
    rw [hfd.fderiv_eq]

private theorem inner_axis_right {m : ℕ} (p : V m) (i : Fin m) :
    inner ℝ p (axis i) = p i := by
  rw [PiLp.inner_apply]; simp [axis, EuclideanSpace.single]

private theorem insertV_contDiff_line {m : ℕ} (i : Fin (m + 1)) (u : V m) :
    ContDiff ℝ ∞ (fun s : ℝ => insertV i u s) := by
  have h1 : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
    ext s j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [insertV_apply_self, axis, EuclideanSpace.single]
    · simp [insertV_apply_succAbove, axis, EuclideanSpace.single, Fin.succAbove_ne]
  rw [h1]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-! ## Section 1: 1D Oscillatory Integration by Parts, Energy Window & Dyadic Shells -/

/-- Exact 1-step integration by parts for `∫ t : ℝ, exp(I * (t * ω)) * φ t` when `φ` is smooth with compact support. -/
theorem ibp_1d_exp_one {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {freq : ℝ} (hω : freq ≠ 0) :
    (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) =
      (Complex.I / (freq : ℂ)) * ∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hφ0 : ∀ t : ℝ, M < |t| → φ t = 0 := fun t ht => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR hmem
    rw [mem_closedBall, Real.dist_eq, sub_zero] at h1
    have : R ≤ M := le_max_left R 1
    linarith
  have hdφ0 : ∀ t : ℝ, M < |t| → deriv φ t = 0 := fun t ht => by
    have hopen : IsOpen {r : ℝ | M < |r|} := isOpen_lt continuous_const continuous_abs
    have hev : φ =ᶠ[𝓝 t] fun _ => 0 := Filter.Eventually.mono (hopen.mem_nhds ht) hφ0
    rw [hev.deriv_eq, deriv_const]
  have hred : ∀ (ψ : ℝ → ℂ), (∀ t : ℝ, M < |t| → ψ t = 0) →
      (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * ψ t) =
        ∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * ψ t := fun ψ hψ0 => by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc (-M) M
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only; rw [hψ0 t hgt, mul_zero]
  have hφ_cd1 : ContDiff ℝ ∞ (deriv φ) := by
    have heq : deriv φ = fun x => fderiv ℝ φ x 1 := funext fun _ => rfl
    rw [heq]; exact (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  rw [hred φ hφ0, hred (deriv φ) hdφ0]
  have hprod_d : ∀ t : ℝ, HasDerivAt
      (fun r : ℝ => Complex.exp (Complex.I * ((r * freq : ℝ) : ℂ)) * φ r)
      (Complex.I * (freq : ℂ) * (Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) +
        Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) t := fun t => by
    have hd1 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((r * freq : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * (Complex.I * (freq : ℂ))) t := by
      have hl : HasDerivAt (fun r : ℝ => Complex.I * ((r * freq : ℝ) : ℂ)) (Complex.I * (freq : ℂ)) t := by
        simpa [Complex.ofReal_mul] using (((hasDerivAt_id t).mul_const freq).ofReal_comp).const_mul Complex.I
      exact hl.cexp
    have hd2 : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
    refine (hd1.mul hd2).congr_deriv ?_; ring
  have hc1 : Continuous (fun t : ℝ => Complex.I * (freq : ℂ) * (Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t)) := by
    have := hφ.continuous; fun_prop
  have hc2 : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) := by
    have := hφ_cd1.continuous; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(M + 1)) (b := M + 1)
    (fun t _ => hprod_d t) ((hc1.add hc2).intervalIntegrable _ _)
  have hb1 : φ (M + 1) = 0 := hφ0 (M + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hb2 : φ (-(M + 1)) = 0 := hφ0 (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hb1, hb2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  have hred2 : ∀ (ψ : ℝ → ℂ), (∀ t : ℝ, M < |t| → ψ t = 0) →
      (∫ t in (-(M + 1))..(M + 1), Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * ψ t) =
        ∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * ψ t := fun ψ hψ0 => by
    rw [← hred ψ hψ0, intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).symm
    by_cases ht : t ∈ Icc (-(M + 1)) (M + 1)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hψ0 t hgt, mul_zero]
  rw [hred2 φ hφ0, hred2 (deriv φ) hdφ0] at hftc
  have hωC : (freq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmul : (freq : ℂ) * (∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) =
      Complex.I * ∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t := by
    linear_combination (-Complex.I) * hftc +
      (freq : ℂ) * (∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) * hI2
  calc (∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t)
      = (freq : ℂ)⁻¹ * ((freq : ℂ) * (∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hωC, one_mul]
    _ = (freq : ℂ)⁻¹ * (Complex.I * ∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) := by
        rw [hmul]
    _ = (Complex.I / (freq : ℂ)) * ∫ t in (-M)..M, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t := by
        ring

/-- Iterated `m`-fold 1D integration by parts bound for oscillatory integrals `∫ exp(i t freq) φ(t) dt`. -/
theorem norm_ibp_1d_exp_le (m : ℕ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {freq : ℝ} (hω : freq ≠ 0) :
    ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t‖ ≤
      |freq|⁻¹ ^ m * ∫ t : ℝ, ‖iteratedDeriv m φ t‖ := by
  have heq : ∀ k : ℕ, ∀ (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * ψ t) =
        (Complex.I / (freq : ℂ)) ^ k *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * iteratedDeriv k ψ t := by
    intro k
    induction k with
    | zero => intro ψ _ _; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro ψ hψ hcsψ
      have hψ1 : ContDiff ℝ ∞ (deriv ψ) := by
        have h : deriv ψ = fun x => fderiv ℝ ψ x 1 := funext fun _ => rfl
        rw [h]; exact (hψ.fderiv_right (by simp)).clm_apply contDiff_const
      have hcs1 : HasCompactSupport (deriv ψ) := hcsψ.deriv
      rw [ibp_1d_exp_one hψ hcsψ hω, ih (deriv ψ) hψ1 hcs1, ← mul_assoc, ← pow_succ']
      congr 2; ext t; rw [iteratedDeriv_succ']
  rw [heq m φ hφ hcs, norm_mul, norm_pow, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [norm_mul, show Complex.I * ((t * freq : ℝ) : ℂ) = ((t * freq : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Smooth energy cutoff `energyWin ∈ C_c^∞((1/4, 3))` equal to `1` on `[1/3, 5/2]`. -/
def energyWin (s : ℝ) : ℝ :=
  Real.smoothTransition (12 * (s - 1 / 4)) * (1 - Real.smoothTransition (2 * (s - 5 / 2)))

theorem energyWin_contDiff : ContDiff ℝ ∞ energyWin := by
  unfold energyWin
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem energyWin_nonneg (s : ℝ) : 0 ≤ energyWin s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

theorem energyWin_le_one (s : ℝ) : energyWin s ≤ 1 :=
  (mul_le_of_le_one_left (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (Real.smoothTransition.le_one _)).trans
    (by linarith [Real.smoothTransition.nonneg (2 * (s - 5 / 2))])

theorem energyWin_eq_one {s : ℝ} (hs : s ∈ Icc (1 / 3 : ℝ) (5 / 2)) : energyWin s = 1 := by
  unfold energyWin
  rw [Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])]
  ring

theorem energyWin_eq_zero_of_le {s : ℝ} (hs : s ≤ 1 / 4) : energyWin s = 0 := by
  unfold energyWin
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem energyWin_eq_zero_of_ge {s : ℝ} (hs : 3 ≤ s) : energyWin s = 0 := by
  unfold energyWin
  rw [Real.smoothTransition.one_of_one_le (x := 2 * (s - 5 / 2)) (by linarith), sub_self, mul_zero]

/-- Dyadic time shell cutoff `shellCut T t := hsCutoff (t / (2 * T)) - hsCutoff (t / T)`,
smooth and supported in `T / 2 ≤ |t| ≤ 2 * T`! -/
def shellCut (T t : ℝ) : ℝ :=
  hsCutoff (t / (2 * T)) - hsCutoff (t / T)

theorem shellCut_contDiff (T : ℝ) : ContDiff ℝ ∞ (shellCut T) :=
  (hsCutoff_contDiff.comp (contDiff_id.div_const (2 * T))).sub
    (hsCutoff_contDiff.comp (contDiff_id.div_const T))

theorem shellCut_eq_zero_of_abs_le {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T / 2) :
    shellCut T t = 0 := by
  unfold shellCut
  have h1 : |t / (2 * T)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * T), div_le_iff₀ (by positivity)]; linarith
  have h2 : |t / T| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]; linarith
  rw [hsCutoff_eq_one_of_abs_le h1, hsCutoff_eq_one_of_abs_le h2, sub_self]

theorem shellCut_eq_zero_of_abs_ge {T t : ℝ} (hT : 0 < T) (ht : 2 * T ≤ |t|) :
    shellCut T t = 0 := by
  unfold shellCut
  have h1 : 1 ≤ |t / (2 * T)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * T), one_le_div (by positivity)]; exact ht
  have h2 : 1 ≤ |t / T| := by
    rw [abs_div, abs_of_pos hT, one_le_div hT]; linarith
  rw [hsCutoff_eq_zero_of_abs_ge h1, hsCutoff_eq_zero_of_abs_ge h2, sub_self]

/-- Exact telescoping dyadic partition of `1 - hsCutoff (t / T₁)` on `|t| ≤ s₀`! -/
theorem dyadic_shellCut_sum (T₁ : ℝ) (K : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range K, shellCut ((2 : ℝ) ^ k * T₁) t) =
      hsCutoff (t / ((2 : ℝ) ^ K * T₁)) - hsCutoff (t / T₁) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold shellCut
    rw [show 2 * ((2 : ℝ) ^ K * T₁) = (2 : ℝ) ^ (K + 1) * T₁ by rw [pow_succ]; ring]
    ring

/-! ## Section 2: Cartesian `p`-IBP Lemma (`cartesian_p_ibp_exp_sq`) -/

/-- Exact 1D integration by parts on `ℝ` for smooth compactly supported `f, g`:
`∫ t, f'(t) g(t) = -∫ t, f(t) g'(t)`! -/
private theorem ibp_1d_real_cc {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport f) :
    (∫ t : ℝ, deriv f t * g t) = -(∫ t : ℝ, f t * deriv g t) := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hf0 : ∀ t : ℝ, M < |t| → f t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have h1 := hR hm; rw [mem_closedBall, Real.dist_eq, sub_zero] at h1
      linarith [le_max_left R 1]
  have hdf0 : ∀ t : ℝ, M < |t| → deriv f t = 0 := fun t ht => by
    have hev : f =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds ht) hf0
    rw [hev.deriv_eq, deriv_const]
  have hred : ∀ (ψ : ℝ → ℂ), (∀ t : ℝ, M < |t| → ψ t = 0) →
      (∫ t : ℝ, ψ t) = ∫ t in (-(M + 1))..(M + 1), ψ t := fun ψ hψ0 => by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc (-(M + 1)) (M + 1)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hψ0 t hgt
  have hcd_df : ContDiff ℝ ∞ (deriv f) := by
    have heq : deriv f = fun x => fderiv ℝ f x 1 := funext fun _ => rfl
    rw [heq]; exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hcd_dg : ContDiff ℝ ∞ (deriv g) := by
    have heq : deriv g = fun x => fderiv ℝ g x 1 := funext fun _ => rfl
    rw [heq]; exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
  rw [hred (fun t => deriv f t * g t) (fun t ht => by rw [hdf0 t ht, zero_mul]),
    hred (fun t => f t * deriv g t) (fun t ht => by rw [hf0 t ht, zero_mul])]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(M + 1)) (b := M + 1)
    (fun t _ => ((hf.differentiable (by simp) t).hasDerivAt.mul (hg.differentiable (by simp) t).hasDerivAt))
    (((hcd_df.continuous.mul hg.continuous).add (hf.continuous.mul hcd_dg.continuous)).intervalIntegrable _ _)
  have hb1 : f (M + 1) = 0 := hf0 (M + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hb2 : f (-(M + 1)) = 0 := hf0 (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  dsimp only [Pi.mul_apply] at hftc
  rw [hb1, hb2, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_add (f := fun y => deriv f y * g y) (g := fun y => f y * deriv g y)
      ((hcd_df.continuous.mul hg.continuous).intervalIntegrable _ _)
      ((hf.continuous.mul hcd_dg.continuous).intervalIntegrable _ _)] at hftc
  linear_combination hftc

/-- Exact Cartesian divergence IBP step on `V (n + 1)` for `exp(-ζ ‖p‖²)` when `G` is smooth,
compactly supported, and vanishes near `0`! -/
def radialIBPOp (G : Func (n + 1)) (p : V (n + 1)) : ℂ :=
  ∑ i : Fin (n + 1), partialAt i (fun q => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) p

theorem radialIBPOp_contDiff {G : Func (n + 1)} (hG : ContDiff ℝ ∞ G)
    {r : ℝ} (hr : 0 < r) (hG0 : ∀ p, ‖p‖ < r → G p = 0) :
    ContDiff ℝ ∞ (radialIBPOp G) := by
  unfold radialIBPOp
  refine ContDiff.sum fun i _ => smooth_partial ?_ i
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖p‖ < r
  · have hev : (fun q : V (n + 1) => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp : p ∈ ball 0 r)] with q hq
      rw [hG0 q (by simpa [mem_ball, dist_eq_norm] using hq), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hp0 : ‖p‖ ^ 2 ≠ 0 := (pow_pos (lt_of_lt_of_le hr (not_lt.mp hp)) 2).ne'
    have hq_cd : ContDiffAt ℝ ∞ (fun q : V (n + 1) => q i / ‖q‖ ^ 2) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).div
        ((contDiff_id.norm_sq ℝ).contDiffAt) hp0
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hq_cd).mul hG.contDiffAt

theorem radialIBPOp_support {G : Func (n + 1)} {r : ℝ} (_hr : 0 < r)
    (hG0 : ∀ p, ‖p‖ < r → G p = 0) :
    (∀ p, ‖p‖ < r → radialIBPOp G p = 0) ∧
    (∀ p, p ∉ tsupport G → radialIBPOp G p = 0) := by
  constructor
  · intro p hp
    unfold radialIBPOp
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun q : V (n + 1) => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp : p ∈ ball 0 r)] with q hq
      rw [hG0 q (by simpa [mem_ball, dist_eq_norm] using hq), mul_zero]
    unfold partialAt; rw [hev.fderiv_eq]; simp
  · intro p hp
    unfold radialIBPOp
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun q : V (n + 1) => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
    unfold partialAt; rw [hev.fderiv_eq]; simp

/-- Exact 1-step Cartesian `p`-IBP identity:
`∫ G(p) exp(-ζ ‖p‖²) dp = (2 ζ)⁻¹ ∫ (radialIBPOp G)(p) exp(-ζ ‖p‖²) dp`! -/
theorem cartesian_p_ibp_step {G : Func (n + 1)} (hG : ContDiff ℝ ∞ G) (hcs : HasCompactSupport G)
    {r : ℝ} (hr : 0 < r) (hG0 : ∀ p, ‖p‖ < r → G p = 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (∫ p : V (n + 1), G p * Complex.exp (-ζ * ((‖p‖ ^ 2 : ℝ) : ℂ))) =
      (2 * ζ)⁻¹ * ∫ p : V (n + 1), radialIBPOp G p * Complex.exp (-ζ * ((‖p‖ ^ 2 : ℝ) : ℂ)) := by
  let e : Func (n + 1) := fun p => Complex.exp (-ζ * ((‖p‖ ^ 2 : ℝ) : ℂ))
  have he_cd : ContDiff ℝ ∞ e :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ))).cexp
  have he_part : ∀ (i : Fin (n + 1)) (p : V (n + 1)),
      partialAt i e p = (-2 * ζ * (p i : ℂ)) * e p := fun i p => by
    unfold partialAt e
    have hns : HasFDerivAt (fun q : V (n + 1) => ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p :=
      ((hasFDerivAt_id p).norm_sq).congr_fderiv (by ext u; simp [nsmul_eq_mul])
    have hC : HasFDerivAt (fun q : V (n + 1) => -ζ * ((‖q‖ ^ 2 : ℝ) : ℂ))
        ((-ζ) • (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ p))) p :=
      (Complex.ofRealCLM.hasFDerivAt.comp p hns).const_smul (-ζ)
    rw [hC.cexp.fderiv]
    change e p * (-ζ * ((2 * ⟪p, axis i⟫ : ℝ) : ℂ)) = _
    rw [inner_axis_right]; dsimp only [e]; push_cast; ring
  have hfi_cd : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (fun q : V (n + 1) => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) := fun i => by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : ‖p‖ < r
    · have hev : (fun q : V (n + 1) => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp : p ∈ ball 0 r)] with q hq
        rw [hG0 q (by simpa [mem_ball, dist_eq_norm] using hq), mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hp0 : ‖p‖ ^ 2 ≠ 0 := (pow_pos (lt_of_lt_of_le hr (not_lt.mp hp)) 2).ne'
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).div ((contDiff_id.norm_sq ℝ).contDiffAt) hp0)).mul
        hG.contDiffAt
  have hfi_cs : ∀ i : Fin (n + 1), HasCompactSupport (fun q : V (n + 1) => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) := fun i =>
    hcs.mul_left
  -- For each i, ∫ (partialAt i f_i) * e = -∫ f_i * (partialAt i e) via Fubini along axis i + ibp_1d_real_cc!
  have hibp_i : ∀ i : Fin (n + 1),
      (∫ p : V (n + 1), partialAt i (fun q => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) p * e p) =
        -(∫ p : V (n + 1), (((p i / ‖p‖ ^ 2 : ℝ) : ℂ) * G p) * partialAt i e p) := fun i => by
    let F : Func (n + 1) := fun q => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)
    have hF_cd := hfi_cd i
    have hF_cs := hfi_cs i
    have hi1 : Integrable (fun p : V (n + 1) => partialAt i F p * e p) volume :=
      ((smooth_partial hF_cd i).continuous.mul he_cd.continuous).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hF_cs fun p hp => by
          by_contra hnot
          have hev : F =ᶠ[𝓝 p] fun _ => 0 :=
            Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hnot) fun q hq =>
              image_eq_zero_of_notMem_tsupport hq
          exact hp (by unfold partialAt; rw [hev.fderiv_eq]; simp)).mul_right)
    have hi2 : Integrable (fun p : V (n + 1) => F p * partialAt i e p) volume :=
      (hF_cd.continuous.mul (smooth_partial he_cd i).continuous).integrable_of_hasCompactSupport hF_cs.mul_right
    rw [integral_split i _ hi1, integral_split i _ hi2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hslice_F : ContDiff ℝ ∞ (fun t : ℝ => F (insertV i u t)) :=
      hF_cd.comp (insertV_contDiff_line i u)
    have hslice_e : ContDiff ℝ ∞ (fun t : ℝ => e (insertV i u t)) :=
      he_cd.comp (insertV_contDiff_line i u)
    have hslice_cs : HasCompactSupport (fun t : ℝ => F (insertV i u t)) := by
      obtain ⟨R, hR⟩ := hF_cs.isBounded.subset_closedBall (0 : V (n + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
      have hmem := hR (subset_closure ht)
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hmem
      have h1 : |t| ≤ ‖insertV i u t‖ := by
        simpa [insertV_apply_self, Real.norm_eq_abs] using PiLp.norm_apply_le (insertV i u t) i
      exact abs_le.mp (h1.trans hmem)
    have hder_eq : ∀ (H : Func (n + 1)), ContDiff ℝ ∞ H → ∀ t : ℝ,
        deriv (fun s : ℝ => H (insertV i u s)) t = partialAt i H (insertV i u t) := fun H hH t => by
      have hins : HasDerivAt (fun s : ℝ => insertV i u s) (axis i) t := by
        have h1 : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
          ext s j
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
          · simp [insertV_apply_self, axis, EuclideanSpace.single]
          · simp [insertV_apply_succAbove, axis, EuclideanSpace.single, Fin.succAbove_ne]
        rw [h1]
        simpa using ((hasDerivAt_id t).smul_const (axis i)).const_add (insertV i u 0)
      exact ((hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hins).deriv
    simp_rw [← hder_eq F hF_cd, ← hder_eq e he_cd]
    exact ibp_1d_real_cc hslice_F hslice_e hslice_cs
  -- Sum over i : Fin (n + 1)!
  have hi_term : ∀ i : Fin (n + 1),
      Integrable (fun p : V (n + 1) => partialAt i (fun q => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) p * e p) volume := fun i =>
    ((smooth_partial (hfi_cd i) i).continuous.mul he_cd.continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (hfi_cs i) fun p hp => by
        by_contra hnot
        have hev : (fun q => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) =ᶠ[𝓝 p] fun _ => 0 :=
          Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hnot) fun q hq =>
            image_eq_zero_of_notMem_tsupport (f := fun z : V (n + 1) => (((z i / ‖z‖ ^ 2 : ℝ) : ℂ) * G z)) hq
        exact hp (by unfold partialAt; rw [hev.fderiv_eq]; simp)).mul_right)
  have hi_rhs : ∀ i : Fin (n + 1),
      Integrable (fun p : V (n + 1) => (((p i / ‖p‖ ^ 2 : ℝ) : ℂ) * G p) * partialAt i e p) volume := fun i =>
    ((hfi_cd i).continuous.mul (smooth_partial he_cd i).continuous).integrable_of_hasCompactSupport (hfi_cs i).mul_right
  have hsum_eq : (∫ p : V (n + 1), radialIBPOp G p * e p) =
      (2 * ζ) * ∫ p : V (n + 1), G p * e p := by
    have h1 : (∫ p : V (n + 1), radialIBPOp G p * e p) =
        ∑ i : Fin (n + 1), ∫ p : V (n + 1), partialAt i (fun q => (((q i / ‖q‖ ^ 2 : ℝ) : ℂ) * G q)) p * e p := by
      unfold radialIBPOp
      simp_rw [Finset.sum_mul]
      exact integral_finset_sum_fun _ fun i _ => hi_term i
    rw [h1]
    simp_rw [hibp_i]
    rw [Finset.sum_neg_distrib, ← integral_finset_sum_fun _ fun i _ => hi_rhs i, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : ‖p‖ < r
    · rw [hG0 p hp]; simp [Finset.sum_const_zero]
    · have hp0 : ‖p‖ ^ 2 ≠ 0 := (pow_pos (lt_of_lt_of_le hr (not_lt.mp hp)) 2).ne'
      simp_rw [he_part]
      have hsum_sq : (∑ i : Fin (n + 1), (((p i / ‖p‖ ^ 2 : ℝ) : ℂ) * G p) * (-2 * ζ * (p i : ℂ) * e p)) =
          -(2 * ζ) * (G p * e p) := by
        have hrew : ∀ i : Fin (n + 1),
            (((p i / ‖p‖ ^ 2 : ℝ) : ℂ) * G p) * (-2 * ζ * (p i : ℂ) * e p) =
              ((p i ^ 2 / ‖p‖ ^ 2 : ℝ) : ℂ) * (-(2 * ζ) * (G p * e p)) := fun i => by
          push_cast; ring
        simp_rw [hrew, ← Finset.sum_mul]
        have hnorm_sum : (∑ i : Fin (n + 1), ((p i ^ 2 / ‖p‖ ^ 2 : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, ← Finset.sum_div]
          have hsq : (∑ i : Fin (n + 1), p i ^ 2) = ‖p‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
          rw [hsq, div_self hp0, Complex.ofReal_one]
        rw [hnorm_sum, one_mul]
      rw [hsum_sq, neg_mul, neg_neg]
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hζ), one_mul]

/-- Exact closed-form Gaussian formula for `freeEvol t gaussSchwartz z`! -/
theorem freeEvol_gaussSchwartz_eq (t : ℝ) (z : V d) :
    freeEvol t gaussSchwartz z =
      ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
        (1 + 2 * Complex.I * (t : ℂ)) ^ (-(d : ℂ) / 2) *
        Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (2 * (1 + 2 * Complex.I * (t : ℂ)))) := by
  -- Use the exact Fourier representation of freeEvol t gaussSchwartz and Complex.integral_gaussian!
  have hfe : freeEvol t gaussSchwartz z =
      ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ z : ℝ) : ℂ)) *
        (freePhase t ξ * 𝓕 gaussSchwartz ξ) := by
    rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth t), smul_eq_mul,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2; push_cast; rw [real_inner_comm]; ring
  rw [hfe]
  -- Simplify integrand: (2π)^{d/2} * π^{-d/4} * exp(-(2π²(1 + 2 i t)) ‖ξ‖² + 2π i ⟨ξ, z⟩)!
  let w : ℂ := 1 + 2 * Complex.I * (t : ℂ)
  have hw_re : 0 < w.re := by dsimp only [w]; simp
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw_re; linarith
  let b : ℂ := ((2 * Real.pi ^ 2 : ℝ) : ℂ) * w
  have hb_re : 0 < b.re := by
    dsimp only [b, w]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (1 + 2 * Complex.I * (t : ℂ)).re = 1 by simp]; positivity
  have hint_eq : (fun ξ : V d => Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ z : ℝ) : ℂ)) *
        (freePhase t ξ * 𝓕 gaussSchwartz ξ)) =
      fun ξ => (((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
        ∏ j : Fin d, Complex.exp (-b * ((ξ j : ℂ) ^ 2) + (2 * Real.pi * Complex.I * (z j : ℂ)) * (ξ j : ℂ)) := by
    ext ξ
    rw [fourier_gaussSchwartz, freePhase, gauss]
    rw [← Complex.exp_sum]
    have hnorm_sq : ‖(2 * Real.pi) • ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hsum_sq : ‖ξ‖ ^ 2 = ∑ j : Fin d, (ξ j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have hin : inner ℝ ξ z = ∑ j : Fin d, ξ j * z j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [hnorm_sq, Complex.ofReal_mul ((2 * Real.pi) ^ ((d : ℝ) / 2)),
      Complex.ofReal_mul (Real.pi ^ (-(d : ℝ) / 4)), Complex.ofReal_exp]
    have hreord : Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ z : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)) *
            ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
              (((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
                Complex.exp (((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ))))) =
        (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ z : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)) *
            Complex.exp (((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ))) := by ring
    rw [hreord, ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_mul]
    congr 1
    congr 1
    rw [hsum_sq, hin]
    dsimp only [b, w]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hint_eq, integral_const_mul]
  -- Evaluate the product integral via integral_fintype_prod_eq_prod + integral_cexp_quadratic!
  have hvol_eq : (∫ ξ : V d, ∏ j : Fin d,
        Complex.exp (-b * ((ξ j : ℂ) ^ 2) + (2 * Real.pi * Complex.I * (z j : ℂ)) * (ξ j : ℂ))) =
      ∏ j : Fin d, ∫ r : ℝ, Complex.exp (-b * (r : ℂ) ^ 2 + (2 * Real.pi * Complex.I * (z j : ℂ)) * (r : ℂ)) := by
    let e : MeasurableEquiv (V d) (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
    rw [← hmp.symm.integral_comp']
    change (∫ f : Fin d → ℝ, ∏ j : Fin d,
      Complex.exp (-b * (f j : ℂ) ^ 2 + (2 * Real.pi * Complex.I * (z j : ℂ)) * (f j : ℂ))
      ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ))) = _
    exact integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun j (r : ℝ) => Complex.exp (-b * (r : ℂ) ^ 2 + (2 * Real.pi * Complex.I * (z j : ℂ)) * (r : ℂ)))
  rw [hvol_eq]
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hb_re; linarith
  have h1d' : ∀ j : Fin d, (∫ r : ℝ, Complex.exp (-b * (r : ℂ) ^ 2 + (2 * Real.pi * Complex.I * (z j : ℂ)) * (r : ℂ))) =
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) * Complex.exp (-((z j : ℂ) ^ 2) / (2 * w)) := fun j => by
    have h : (∫ r : ℝ, Complex.exp (-b * (r : ℂ) ^ 2 + (2 * Real.pi * Complex.I * (z j : ℂ)) * (r : ℂ))) =
        ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
          Complex.exp (-((2 * Real.pi * Complex.I * (z j : ℂ)) ^ 2 / (4 * (-b)))) := by
      simpa [add_zero, neg_neg, zero_sub] using
        integral_cexp_quadratic (show (-b).re < 0 by rw [Complex.neg_re]; linarith)
          (2 * Real.pi * Complex.I * (z j : ℂ)) 0
    refine h.trans ?_
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    congr 2
    dsimp only [b]; push_cast; field_simp [hpi0, hw0]
    linear_combination 4 * (z j : ℂ) ^ 2 * hI2
  simp_rw [h1d']
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
  have hsum_z : (∑ j : Fin d, -((z j : ℂ) ^ 2) / (2 * w)) = -((‖z‖ ^ 2 : ℝ) : ℂ) / (2 * w) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    congr 2; exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  rw [hsum_z]
  -- Simplify ((2π)^{d/2} * π^{-d/4}) * (π / (2π² w))^{1/2}^d = π^{-d/4} * w^{-d/2}!
  have hdiv : (Real.pi : ℂ) / b = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * w⁻¹ := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp only [b]; push_cast; field_simp [hpi0, hw0]
  have hpow_fac : (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) ^ d =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * w ^ (-(d : ℂ) / 2) := by
    rw [hdiv]
    have hsplit : ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * w⁻¹) ^ (1 / 2 : ℂ) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (w⁻¹) ^ (1 / 2 : ℂ) := by
      have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
      exact Complex.ofReal_mul_cpow hpos.le w⁻¹ (1 / 2 : ℂ)
    rw [hsplit, mul_pow]
    congr 1
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
        ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 2; ring
    · have h1 : (w⁻¹) ^ (1 / 2 : ℂ) = w ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.inv_cpow_eq_ite]
        have him : ¬ (w.arg = Real.pi) := by
          intro hpi
          have hcos := Complex.cos_arg hw0
          rw [hpi, Real.cos_pi] at hcos
          have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hre_neg : w.re = -‖w‖ := by
            have := (eq_div_iff hwn.ne').mp hcos
            linarith
          linarith
        simp only [him, ↓reduceIte, Complex.cpow_neg]
      rw [h1, ← Complex.cpow_nat_mul]
      congr 1; ring
  rw [hpow_fac]
  have h2pi_cancel : (((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    calc (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4) * (2 * Real.pi) ^ (-(d : ℝ) / 2)
        = ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) * Real.pi ^ (-(d : ℝ) / 4) := by ring
      _ = 1 * Real.pi ^ (-(d : ℝ) / 4) := by
          rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      _ = _ := one_mul _
  rw [← mul_assoc, ← mul_assoc, h2pi_cancel]

/-! ## Section 3: Shifted Radial `p`-IBP (`packet_free_weighted_p_ibp`) & Reflected Orthogonality -/

/-- Exact non-vanishing denominator `D_v(p) = -i ‖p‖² + ⟨v, p⟩` for shifted radial `p`-IBP. -/
def shiftDivisor (v p : V (n + 1)) : ℂ :=
  -Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + ((inner ℝ v p : ℝ) : ℂ)

theorem norm_shiftDivisor_ge (v p : V (n + 1)) : ‖p‖ ^ 2 ≤ ‖shiftDivisor v p‖ := by
  have him : (shiftDivisor v p).im = -(‖p‖ ^ 2) := by
    unfold shiftDivisor
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
      Complex.ofReal_im, mul_zero, Complex.neg_im, Complex.I_im, Complex.ofReal_re,
      zero_add, add_zero, neg_one_mul]
  have h1 := Complex.abs_im_le_norm (shiftDivisor v p)
  rw [him, abs_neg, abs_of_nonneg (sq_nonneg ‖p‖)] at h1
  exact h1

theorem shiftDivisor_ne_zero (v : V (n + 1)) {p : V (n + 1)} (hp : p ≠ 0) :
    shiftDivisor v p ≠ 0 := by
  have hpos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos (norm_shiftDivisor_ge v p))

theorem shiftDivisor_contDiff (v : V (n + 1)) : ContDiff ℝ ∞ (shiftDivisor v) := by
  unfold shiftDivisor
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ))).add
    (Complex.ofRealCLM.contDiff.comp (innerSL ℝ v).contDiff)

/-- Smooth uniform bound on `‖iteratedFDeriv ℝ k (shiftDivisor v) p‖` for `‖p‖ ≤ 4`. -/
private theorem norm_iteratedFDeriv_shiftDivisor_le (n k : ℕ) :
    ∃ C > 0, ∀ (v p : V (n + 1)), ‖p‖ ≤ 4 →
      ‖iteratedFDeriv ℝ k (shiftDivisor v) p‖ ≤ C * (1 + ‖v‖) := by
  have h1 : ∀ (v : V (n + 1)), fderiv ℝ (shiftDivisor v) =
      fun q => (-2 * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ q)) +
        Complex.ofRealCLM.comp (innerSL ℝ v) := fun v => by
    ext q w
    have hd1 : HasFDerivAt (fun x : V (n + 1) => -Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ))
        ((-2 * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ q))) q := by
      have hns : HasFDerivAt (fun x : V (n + 1) => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q :=
        ((hasFDerivAt_id q).norm_sq).congr_fderiv (by ext u; simp [nsmul_eq_mul])
      have hC := (Complex.ofRealCLM.hasFDerivAt.comp q hns).const_mul (-Complex.I)
      refine hC.congr_fderiv ?_
      ext u; simp; ring
    have hd2 : HasFDerivAt (fun x : V (n + 1) => ((inner ℝ v x : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ v)) q :=
      Complex.ofRealCLM.hasFDerivAt.comp q (innerSL ℝ v).hasFDerivAt
    have hd : HasFDerivAt (shiftDivisor v)
        ((-2 * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ q)) +
          Complex.ofRealCLM.comp (innerSL ℝ v)) q := hd1.add hd2
    rw [hd.fderiv]
  -- Note shiftDivisor v is quadratic in p, so iteratedFDeriv ℝ k vanishes for k ≥ 3!
  let hL_lin : V (n + 1) →L[ℝ] (V (n + 1) →L[ℝ] ℂ) :=
    (-2 * Complex.I) • ((Complex.ofRealCLM.compL ℝ (V (n + 1)) ℝ ℂ).comp (innerSL ℝ : V (n + 1) →L[ℝ] (V (n + 1) →L[ℝ] ℝ)))
  have hfderiv_eq : ∀ v, fderiv ℝ (shiftDivisor v) = fun q => hL_lin q + Complex.ofRealCLM.comp (innerSL ℝ v) := fun v => by
    rw [h1 v]; ext q w; rfl
  match k with
  | 0 =>
    refine ⟨20, by norm_num, fun v p hp => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    unfold shiftDivisor
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hin : |inner ℝ v p| ≤ ‖v‖ * ‖p‖ := abs_real_inner_le_norm v p
    nlinarith [norm_nonneg v, norm_nonneg p]
  | 1 =>
    refine ⟨‖hL_lin‖ * 4 + 2, by positivity, fun v p hp => ?_⟩
    rw [norm_iteratedFDeriv_one, hfderiv_eq v]
    refine (norm_add_le _ _).trans ?_
    have ha : ‖hL_lin p‖ ≤ ‖hL_lin‖ * 4 := (hL_lin.le_opNorm p).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    have hb : ‖Complex.ofRealCLM.comp (innerSL ℝ v)‖ ≤ ‖v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w => ?_
      change ‖((inner ℝ v w : ℝ) : ℂ)‖ ≤ ‖v‖ * ‖w‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm v w
    nlinarith [norm_nonneg v, norm_nonneg hL_lin]
  | 2 =>
    refine ⟨‖hL_lin‖ + 1, by positivity, fun v p _ => ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfderiv_eq v]
    have hd : HasFDerivAt (fun q => hL_lin q + Complex.ofRealCLM.comp (innerSL ℝ v)) hL_lin p := by
      simpa using hL_lin.hasFDerivAt.add_const (Complex.ofRealCLM.comp (innerSL ℝ v))
    rw [hd.fderiv]
    nlinarith [norm_nonneg v, norm_nonneg hL_lin]
  | k' + 3 =>
    refine ⟨1, zero_lt_one, fun v p _ => ?_⟩
    have hconst : fderiv ℝ (fderiv ℝ (shiftDivisor v)) = fun _ => hL_lin := by
      ext q w u; rw [hfderiv_eq v]
      have hd : HasFDerivAt (fun x => hL_lin x + Complex.ofRealCLM.comp (innerSL ℝ v)) hL_lin q := by
        simpa using hL_lin.hasFDerivAt.add_const (Complex.ofRealCLM.comp (innerSL ℝ v))
      rw [hd.fderiv]
    rw [show k' + 3 = (k' + 1) + 1 + 1 from by omega, ← norm_iteratedFDeriv_fderiv,
      ← norm_iteratedFDeriv_fderiv, hconst]
    rw [iteratedFDeriv_const_of_ne (by omega : k' + 1 ≠ 0), Pi.zero_apply, norm_zero]
    positivity

/-- Uniform bound on `‖iteratedFDeriv ℝ k (fun q => (shiftDivisor v q)⁻¹) p‖ ≤ C * (1 + ‖v‖)^k`
on the annulus `1/4 ≤ ‖p‖ ≤ 4`! -/
private theorem norm_iteratedFDeriv_inv_shiftDivisor_le (n k : ℕ) :
    ∃ C > 0, ∀ (v p : V (n + 1)), (1 / 4 : ℝ) ≤ ‖p‖ → ‖p‖ ≤ 4 →
      ‖iteratedFDeriv ℝ k (fun q => (shiftDivisor v q)⁻¹) p‖ ≤ C * (1 + ‖v‖) ^ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨16, by norm_num, fun v p hp1 _ => ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, norm_inv]
      have hge : (1 / 16 : ℝ) ≤ ‖shiftDivisor v p‖ := by
        have h1 : (1 / 16 : ℝ) ≤ ‖p‖ ^ 2 := by nlinarith
        exact h1.trans (norm_shiftDivisor_ge v p)
      exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hge |>.trans_eq (by norm_num)
    | m + 1 =>
      -- On the open set {q | 0 < ‖q‖}, fderiv (D_v⁻¹) q = -((D_v q)⁻¹ * (D_v q)⁻¹) • fderiv D_v q!
      choose C_inv hCinv_pos hCinv using fun j (hj : j < m + 1) => ih j hj
      choose C_D hCD_pos hCD using fun j : Fin (m + 1) => norm_iteratedFDeriv_shiftDivisor_le n (j.1 + 1)
      let M_inv : ℝ := ∑ j : Fin (m + 1), C_inv j.1 j.2 + 1
      let M_D : ℝ := ∑ j : Fin (m + 1), C_D j + 1
      have hMinv : ∀ j : Fin (m + 1), C_inv j.1 j.2 ≤ M_inv := fun j => by
        have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_inv l.1 l.2)
          (fun l _ => (hCinv_pos l.1 l.2).le) (Finset.mem_univ j)
        dsimp only [M_inv]; linarith
      have hMD : ∀ j : Fin (m + 1), C_D j ≤ M_D := fun j => by
        have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_D l)
          (fun l _ => (hCD_pos l).le) (Finset.mem_univ j)
        dsimp only [M_D]; linarith
      have hMinv_pos : 0 < M_inv := by
        dsimp only [M_inv]
        have : 0 ≤ ∑ j : Fin (m + 1), C_inv j.1 j.2 := Finset.sum_nonneg fun j _ => (hCinv_pos j.1 j.2).le
        linarith
      have hMD_pos : 0 < M_D := by
        dsimp only [M_D]
        have : 0 ≤ ∑ j : Fin (m + 1), C_D j := Finset.sum_nonneg fun j _ => (hCD_pos j).le
        linarith
      let C_tot : ℝ := (2 : ℝ) ^ (2 * m) * M_inv ^ 2 * M_D + 1
      refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun v p hp1 hp4 => ?_⟩
      have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
      have hopen : IsOpen {q : V (n + 1) | q ≠ 0} := isOpen_ne
      have hfev : fderiv ℝ (fun q => (shiftDivisor v q)⁻¹) =ᶠ[𝓝 p]
          fun q => (-((shiftDivisor v q)⁻¹ * (shiftDivisor v q)⁻¹)) • fderiv ℝ (shiftDivisor v) q := by
        filter_upwards [hopen.mem_nhds hp0] with q hq
        have hq0 : q ≠ 0 := hq
        have hDq0 := shiftDivisor_ne_zero v hq0
        have hd : HasFDerivAt (fun x => (shiftDivisor v x)⁻¹)
            (-((shiftDivisor v q)⁻¹ * (shiftDivisor v q)⁻¹) • fderiv ℝ (shiftDivisor v) q) q := by
          have h1 := (hasDerivAt_inv hDq0).comp_hasFDerivAt q
            ((shiftDivisor_contDiff v).differentiable (by simp) q).hasFDerivAt
          refine h1.congr_fderiv ?_
          ext w; simp [sq]
        exact hd.fderiv
      have hinv_on : ContDiffOn ℝ ∞ (fun q => (shiftDivisor v q)⁻¹) {q : V (n + 1) | q ≠ 0} :=
        (shiftDivisor_contDiff v).contDiffOn.inv fun q hq => shiftDivisor_ne_zero v hq
      have hsq_on : ContDiffOn ℝ ∞ (fun q => -((shiftDivisor v q)⁻¹ * (shiftDivisor v q)⁻¹)) {q : V (n + 1) | q ≠ 0} :=
        (hinv_on.mul hinv_on).neg
      have hD'_on : ContDiffOn ℝ ∞ (fderiv ℝ (shiftDivisor v)) {q : V (n + 1) | q ≠ 0} :=
        ((shiftDivisor_contDiff v).fderiv_right (by simp)).contDiffOn
      rw [← norm_iteratedFDeriv_fderiv, eventuallyEq_iteratedFDeriv_eq hfev m]
      have hleib := norm_iteratedFDerivWithin_smul_le (n := m) hsq_on hD'_on isOpen_ne.uniqueDiffOn hp0 (by simp)
      simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_ne hp0] at hleib
      refine hleib.trans ?_
      have hsq_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun q => -((shiftDivisor v q)⁻¹ * (shiftDivisor v q)⁻¹)) p‖ ≤
          (2 : ℝ) ^ i * M_inv ^ 2 * (1 + ‖v‖) ^ i := fun i hi => by
        change ‖iteratedFDeriv ℝ i (-(fun q => (shiftDivisor v q)⁻¹ * (shiftDivisor v q)⁻¹)) p‖ ≤ _
        rw [iteratedFDeriv_neg_apply, norm_neg]
        have hmul := norm_iteratedFDerivWithin_mul_le (n := i) hinv_on hinv_on isOpen_ne.uniqueDiffOn hp0 (by simp)
        simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_ne hp0] at hmul
        refine hmul.trans ?_
        calc (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun q => (shiftDivisor v q)⁻¹) p‖ *
              ‖iteratedFDeriv ℝ (i - j) (fun q => (shiftDivisor v q)⁻¹) p‖)
            ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
                (M_inv * (1 + ‖v‖) ^ j) * (M_inv * (1 + ‖v‖) ^ (i - j)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : j < m + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
              have hij_lt : i - j < m + 1 := by omega
              have h1 := (hCinv j hj_lt v p hp1 hp4).trans
                (mul_le_mul_of_nonneg_right (hMinv ⟨j, hj_lt⟩) (by positivity))
              have h2 := (hCinv (i - j) hij_lt v p hp1 hp4).trans
                (mul_le_mul_of_nonneg_right (hMinv ⟨i - j, hij_lt⟩) (by positivity))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by positivity)
          _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (M_inv ^ 2 * (1 + ‖v‖) ^ i) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hpow : (1 + ‖v‖) ^ j * (1 + ‖v‖) ^ (i - j) = (1 + ‖v‖) ^ i := by
                rw [← pow_add, Nat.add_sub_of_le hj_le]
              calc (i.choose j : ℝ) * (M_inv * (1 + ‖v‖) ^ j) * (M_inv * (1 + ‖v‖) ^ (i - j))
                  = (i.choose j : ℝ) * (M_inv ^ 2 * ((1 + ‖v‖) ^ j * (1 + ‖v‖) ^ (i - j))) := by ring
                _ = (i.choose j : ℝ) * (M_inv ^ 2 * (1 + ‖v‖) ^ i) := by rw [hpow]
          _ = (2 : ℝ) ^ i * M_inv ^ 2 * (1 + ‖v‖) ^ i := by
              rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
      have h1v : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
      calc (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun q => -((shiftDivisor v q)⁻¹ * (shiftDivisor v q)⁻¹)) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ (shiftDivisor v)) p‖)
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ((2 : ℝ) ^ m * M_inv ^ 2 * (1 + ‖v‖) ^ m) * (M_D * (1 + ‖v‖)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := (hsq_bd i hi_le).trans (by
              have hp2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi_le
              have hpv : (1 + ‖v‖) ^ i ≤ (1 + ‖v‖) ^ m := pow_le_pow_right₀ h1v hi_le
              have hM2 : 0 ≤ M_inv ^ 2 := sq_nonneg _
              exact mul_le_mul (mul_le_mul_of_nonneg_right hp2 hM2) hpv (by positivity) (by positivity))
            have h2 : ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ (shiftDivisor v)) p‖ ≤ M_D * (1 + ‖v‖) := by
              rw [norm_iteratedFDeriv_fderiv]
              have hlt : m - i < m + 1 := by omega
              exact (hCD ⟨m - i, hlt⟩ v p hp4).trans
                (mul_le_mul_of_nonneg_right (hMD ⟨m - i, hlt⟩) (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * M_inv ^ 2 * (1 + ‖v‖) ^ m * (M_D * (1 + ‖v‖))) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
        _ = ((2 : ℝ) ^ (2 * m) * M_inv ^ 2 * M_D) * (1 + ‖v‖) ^ (m + 1) := by
            rw [pow_succ, show 2 * m = m + m from by omega, pow_add]; ring
        _ ≤ C_tot * (1 + ‖v‖) ^ (m + 1) := by
            dsimp only [C_tot]; nlinarith [pow_nonneg (show 0 ≤ 1 + ‖v‖ by positivity) (m + 1)]

/-- Shifted radial IBP operator: `G ↦ -∑_i ∂_i ((p_i / (-i ‖p‖² + ⟨v, p⟩)) * G p)`! -/
def shiftRadialIBPOp (v : V (n + 1)) (G : Func (n + 1)) (p : V (n + 1)) : ℂ :=
  -(∑ i : Fin (n + 1), partialAt i (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) p)

theorem shiftRadialIBPOp_contDiff (v : V (n + 1)) {G : Func (n + 1)} (hG : ContDiff ℝ ∞ G)
    {r : ℝ} (hr : 0 < r) (hG0 : ∀ p, ‖p‖ < r → G p = 0) :
    ContDiff ℝ ∞ (shiftRadialIBPOp v G) := by
  unfold shiftRadialIBPOp
  refine (ContDiff.sum fun i _ => smooth_partial ?_ i).neg
  rw [contDiff_iff_contDiffAt]; intro p
  by_cases hp : ‖p‖ < r
  · have hev : (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp : p ∈ ball 0 r)] with q hq
      rw [hG0 q (by simpa [mem_ball, dist_eq_norm] using hq), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hp0 : p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (not_lt.mp hp))
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).mul
      ((shiftDivisor_contDiff v).contDiffAt.inv (shiftDivisor_ne_zero v hp0))).mul hG.contDiffAt

theorem shiftRadialIBPOp_support (v : V (n + 1)) {G : Func (n + 1)} {r : ℝ} (_hr : 0 < r)
    (hG0 : ∀ p, ‖p‖ < r → G p = 0) :
    (∀ p, ‖p‖ < r → shiftRadialIBPOp v G p = 0) ∧
    (∀ p, p ∉ tsupport G → shiftRadialIBPOp v G p = 0) := by
  constructor
  · intro p hp; unfold shiftRadialIBPOp; rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp : p ∈ ball 0 r)] with q hq
      rw [hG0 q (by simpa [mem_ball, dist_eq_norm] using hq), mul_zero]
    unfold partialAt; rw [hev.fderiv_eq]; simp
  · intro p hp; unfold shiftRadialIBPOp; rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
    unfold partialAt; rw [hev.fderiv_eq]; simp

/-- Exact 1-step shifted radial `p`-IBP identity:
`∫ G(p) exp(ζ (-i ‖p‖² + 2 ⟨v, p⟩)) dp = (2 ζ)⁻¹ ∫ (shiftRadialIBPOp v G)(p) exp(ζ (-i ‖p‖² + 2 ⟨v, p⟩)) dp`! -/
theorem shifted_radial_p_ibp_step (v : V (n + 1)) {G : Func (n + 1)} (hG : ContDiff ℝ ∞ G)
    (hcs : HasCompactSupport G) {r : ℝ} (hr : 0 < r) (hG0 : ∀ p, ‖p‖ < r → G p = 0)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    (∫ p : V (n + 1), G p * Complex.exp (ζ * (-Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v p : ℝ) : ℂ)))) =
      (2 * ζ)⁻¹ * ∫ p : V (n + 1), shiftRadialIBPOp v G p *
        Complex.exp (ζ * (-Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v p : ℝ) : ℂ))) := by
  let e : Func (n + 1) := fun p => Complex.exp (ζ * (-Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v p : ℝ) : ℂ)))
  have he_cd : ContDiff ℝ ∞ e :=
    (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ v).contDiff)))).cexp
  have he_part : ∀ (i : Fin (n + 1)) (p : V (n + 1)),
      partialAt i e p = (2 * ζ * (-Complex.I * (p i : ℂ) + (v i : ℂ))) * e p := fun i p => by
    unfold partialAt e
    have hns : HasFDerivAt (fun q : V (n + 1) => ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p :=
      ((hasFDerivAt_id p).norm_sq).congr_fderiv (by ext u; simp [nsmul_eq_mul])
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp p hns).const_mul (-Complex.I)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p (innerSL ℝ v).hasFDerivAt).const_mul 2)
    have htot : HasFDerivAt
        (fun q : V (n + 1) => Complex.exp (ζ * (-Complex.I * ((‖q‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v q : ℝ) : ℂ)))) _ p :=
      (h1.const_mul ζ).cexp
    rw [htot.fderiv]
    change e p * (ζ * (-Complex.I * ((2 * ⟪p, axis i⟫ : ℝ) : ℂ) + 2 * ((⟪v, axis i⟫ : ℝ) : ℂ))) = _
    rw [inner_axis_right p, inner_axis_right v]; dsimp only [e]; push_cast; ring
  have hfi_cd : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) := fun i => by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : ‖p‖ < r
    · have hev : (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp : p ∈ ball 0 r)] with q hq
        rw [hG0 q (by simpa [mem_ball, dist_eq_norm] using hq), mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hp0 : p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (not_lt.mp hp))
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).mul
        ((shiftDivisor_contDiff v).contDiffAt.inv (shiftDivisor_ne_zero v hp0))).mul hG.contDiffAt
  have hfi_cs : ∀ i : Fin (n + 1), HasCompactSupport (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) := fun _ =>
    hcs.mul_left
  have hibp_i : ∀ i : Fin (n + 1),
      (∫ p : V (n + 1), partialAt i (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) p * e p) =
        -(∫ p : V (n + 1), (((p i : ℂ) * (shiftDivisor v p)⁻¹) * G p) * partialAt i e p) := fun i => by
    let F : Func (n + 1) := fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q
    have hF_cd := hfi_cd i
    have hF_cs := hfi_cs i
    have hi1 : Integrable (fun p : V (n + 1) => partialAt i F p * e p) volume :=
      ((smooth_partial hF_cd i).continuous.mul he_cd.continuous).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hF_cs fun p hp => by
          by_contra hnot
          have hev : F =ᶠ[𝓝 p] fun _ => 0 :=
            Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hnot) fun q hq =>
              image_eq_zero_of_notMem_tsupport hq
          exact hp (by unfold partialAt; rw [hev.fderiv_eq]; simp)).mul_right)
    have hi2 : Integrable (fun p : V (n + 1) => F p * partialAt i e p) volume :=
      (hF_cd.continuous.mul (smooth_partial he_cd i).continuous).integrable_of_hasCompactSupport hF_cs.mul_right
    rw [integral_split i _ hi1, integral_split i _ hi2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hslice_F : ContDiff ℝ ∞ (fun t : ℝ => F (insertV i u t)) := hF_cd.comp (insertV_contDiff_line i u)
    have hslice_e : ContDiff ℝ ∞ (fun t : ℝ => e (insertV i u t)) := he_cd.comp (insertV_contDiff_line i u)
    have hslice_cs : HasCompactSupport (fun t : ℝ => F (insertV i u t)) := by
      obtain ⟨R, hR⟩ := hF_cs.isBounded.subset_closedBall (0 : V (n + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
      have hmem := hR (subset_closure ht); rw [mem_closedBall, dist_eq_norm, sub_zero] at hmem
      have h1 : |t| ≤ ‖insertV i u t‖ := by
        simpa [insertV_apply_self, Real.norm_eq_abs] using PiLp.norm_apply_le (insertV i u t) i
      exact abs_le.mp (h1.trans hmem)
    have hder_eq : ∀ (H : Func (n + 1)), ContDiff ℝ ∞ H → ∀ t : ℝ,
        deriv (fun s : ℝ => H (insertV i u s)) t = partialAt i H (insertV i u t) := fun H hH t => by
      have hins : HasDerivAt (fun s : ℝ => insertV i u s) (axis i) t := by
        have h1 : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
          ext s j
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
          · simp [insertV_apply_self, axis, EuclideanSpace.single]
          · simp [insertV_apply_succAbove, axis, EuclideanSpace.single, Fin.succAbove_ne]
        rw [h1]; simpa using ((hasDerivAt_id t).smul_const (axis i)).const_add (insertV i u 0)
      exact ((hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hins).deriv
    simp_rw [← hder_eq F hF_cd, ← hder_eq e he_cd]
    exact ibp_1d_real_cc hslice_F hslice_e hslice_cs
  have hi_term : ∀ i : Fin (n + 1),
      Integrable (fun p : V (n + 1) => partialAt i (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) p * e p) volume := fun i =>
    ((smooth_partial (hfi_cd i) i).continuous.mul he_cd.continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (hfi_cs i) fun p hp => by
        by_contra hnot
        have hev : (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) =ᶠ[𝓝 p] fun _ => 0 :=
          Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hnot) fun q hq =>
            image_eq_zero_of_notMem_tsupport (f := fun z : V (n + 1) => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) hq
        exact hp (by unfold partialAt; rw [hev.fderiv_eq]; simp)).mul_right)
  have hi_rhs : ∀ i : Fin (n + 1),
      Integrable (fun p : V (n + 1) => (((p i : ℂ) * (shiftDivisor v p)⁻¹) * G p) * partialAt i e p) volume := fun i =>
    ((hfi_cd i).continuous.mul (smooth_partial he_cd i).continuous).integrable_of_hasCompactSupport (hfi_cs i).mul_right
  have hsum_eq : (∫ p : V (n + 1), shiftRadialIBPOp v G p * e p) =
      (2 * ζ) * ∫ p : V (n + 1), G p * e p := by
    have h1 : (∫ p : V (n + 1), shiftRadialIBPOp v G p * e p) =
        -(∑ i : Fin (n + 1), ∫ p : V (n + 1), partialAt i (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) p * e p) := by
      unfold shiftRadialIBPOp
      simp_rw [neg_mul, Finset.sum_mul]
      rw [integral_neg, integral_finset_sum_fun _ fun i _ => hi_term i]
    rw [h1]
    simp_rw [hibp_i]
    rw [Finset.sum_neg_distrib, neg_neg, ← integral_finset_sum_fun _ fun i _ => hi_rhs i, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : ‖p‖ < r
    · rw [hG0 p hp]; simp [Finset.sum_const_zero]
    · have hp0 : p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (not_lt.mp hp))
      have hDv0 := shiftDivisor_ne_zero v hp0
      simp_rw [he_part]
      have hrew : ∀ i : Fin (n + 1),
          (((p i : ℂ) * (shiftDivisor v p)⁻¹) * G p) * (2 * ζ * (-Complex.I * (p i : ℂ) + (v i : ℂ)) * e p) =
            (-Complex.I * (p i : ℂ) ^ 2 + (v i : ℂ) * (p i : ℂ)) *
              ((shiftDivisor v p)⁻¹ * (2 * ζ * (G p * e p))) := fun i => by ring
      simp_rw [hrew, ← Finset.sum_mul]
      have hnum : (∑ i : Fin (n + 1), (-Complex.I * (p i : ℂ) ^ 2 + (v i : ℂ) * (p i : ℂ))) =
          shiftDivisor v p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        unfold shiftDivisor
        congr 1
        · congr 1; rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
        · rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      rw [hnum, ← mul_assoc, mul_inv_cancel₀ hDv0, one_mul]
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hζ), one_mul]

/-- Uniform bound on `m` iterations of `shiftRadialIBPOp v` applied to any fixed smooth annulus cutoff `χ`
supported in `{1/4 ≤ ‖p‖ ≤ 4}`: `‖(shiftRadialIBPOp v)^[m] χ p‖ ≤ C_m * (1 + ‖v‖)^m`! -/
theorem norm_iterated_shiftRadialIBPOp_le (m : ℕ) {χ : Func (n + 1)} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ p, ‖p‖ < 1 / 4 → χ p = 0) (hχ4 : ∀ p, 4 < ‖p‖ → χ p = 0) :
    ∃ C > 0, ∀ (v p : V (n + 1)), ‖(shiftRadialIBPOp v)^[m] χ p‖ ≤ C * (1 + ‖v‖) ^ m := by
  -- Prove stronger claim: ∀ k, ∃ C > 0, ∀ v p, ‖iteratedFDeriv ℝ k ((shiftRadialIBPOp v)^[m] χ) p‖ ≤ C * (1 + ‖v‖)^(m + k)!
  have hstrong : ∀ m : ℕ, ∀ k : ℕ, ∃ C > 0, ∀ (v p : V (n + 1)),
      ‖iteratedFDeriv ℝ k ((shiftRadialIBPOp v)^[m] χ) p‖ ≤ C * (1 + ‖v‖) ^ (m + k) := by
    intro m
    induction m with
    | zero =>
      intro k
      have hcs : HasCompactSupport (iteratedFDeriv ℝ k χ) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun p hp => by
          by_contra hnot
          have hgt : 4 < ‖p‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hnot
          have hev : χ =ᶠ[𝓝 p] fun _ => 0 :=
            Filter.Eventually.mono (isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt) hχ4
          exact hp (by rw [eventuallyEq_iteratedFDeriv_eq hev k, iteratedFDeriv_const_zero_apply])
      obtain ⟨M, hM⟩ := hcs.isCompact.exists_bound_of_continuousOn
        ((hχ.continuous_iteratedFDeriv (by simp)).continuousOn)
      refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun v p => ?_⟩
      simp only [Function.iterate_zero, id_eq, zero_add]
      have h1v : (1 : ℝ) ≤ (1 + ‖v‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg v])
      by_cases hmem : p ∈ tsupport (iteratedFDeriv ℝ k χ)
      · exact ((hM p hmem).trans (le_max_left M 1)).trans (le_mul_of_one_le_right (by positivity) h1v)
      · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; positivity
    | succ m ih =>
      intro k
      -- Notice (shiftRadialIBPOp v)^[m + 1] χ = shiftRadialIBPOp v ((shiftRadialIBPOp v)^[m] χ)!
      have hiter_supp : ∀ v, (∀ p, ‖p‖ < 1 / 4 → (shiftRadialIBPOp v)^[m] χ p = 0) ∧
          (∀ p, 4 < ‖p‖ → (shiftRadialIBPOp v)^[m] χ p = 0) ∧
          ContDiff ℝ ∞ ((shiftRadialIBPOp v)^[m] χ) := fun v => by
        clear ih
        induction m with
        | zero => exact ⟨hχ0, hχ4, hχ⟩
        | succ r ihr =>
          obtain ⟨h0, h4, hcd⟩ := ihr
          have hcs_r : ∀ p, 4 < ‖p‖ → p ∉ tsupport ((shiftRadialIBPOp v)^[r] χ) := fun p hp => by
            intro hm
            have hopen : IsOpen {q : V (n + 1) | 4 < ‖q‖} := isOpen_lt continuous_const continuous_norm
            have hdisj : {q : V (n + 1) | 4 < ‖q‖} ∩ Function.support ((shiftRadialIBPOp v)^[r] χ) = ∅ := by
              ext q; simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support, mem_empty_iff_false, iff_false, not_and, not_not]
              exact h4 q
            exact (mem_closure_iff.mp hm {q | 4 < ‖q‖} hopen hp).ne_empty (by rw [hdisj])
          rw [Function.iterate_succ_apply']
          exact ⟨(shiftRadialIBPOp_support v (by norm_num) h0).1,
            fun p hp => (shiftRadialIBPOp_support v (by norm_num) h0).2 p (hcs_r p hp),
            shiftRadialIBPOp_contDiff v hcd (by norm_num) h0⟩
      choose C_inv hCinv_pos hCinv using fun j : Fin (k + 2) => norm_iteratedFDeriv_inv_shiftDivisor_le n j.1
      choose C_prev hCprev_pos hCprev using fun j : Fin (k + 2) => ih j.1
      let M_inv : ℝ := ∑ j : Fin (k + 2), C_inv j + 1
      let M_prev : ℝ := ∑ j : Fin (k + 2), C_prev j + 1
      have hMinv_pos : 0 < M_inv := by
        dsimp only [M_inv]
        have : 0 ≤ ∑ j : Fin (k + 2), C_inv j := Finset.sum_nonneg fun j _ => (hCinv_pos j).le
        linarith
      have hMprev_pos : 0 < M_prev := by
        dsimp only [M_prev]
        have : 0 ≤ ∑ j : Fin (k + 2), C_prev j := Finset.sum_nonneg fun j _ => (hCprev_pos j).le
        linarith
      let C_tot : ℝ := ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (k + 1)) * 5 * M_inv * M_prev + 1
      refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun v p => ?_⟩
      rw [Function.iterate_succ_apply']
      obtain ⟨h0, h4, hcd⟩ := hiter_supp v
      by_cases hp1 : ‖p‖ < 1 / 4
      · have hev : shiftRadialIBPOp v ((shiftRadialIBPOp v)^[m] χ) =ᶠ[𝓝 p] fun _ => 0 :=
          Filter.Eventually.mono (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hp1 : p ∈ ball 0 (1/4)))
            fun q hq => (shiftRadialIBPOp_support v (by norm_num) h0).1 q (by simpa [mem_ball, dist_eq_norm] using hq)
        rw [eventuallyEq_iteratedFDeriv_eq hev k, iteratedFDeriv_const_zero_apply, norm_zero]; positivity
      by_cases hp4 : 4 < ‖p‖
      · have hev : shiftRadialIBPOp v ((shiftRadialIBPOp v)^[m] χ) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp4] with q hq
          have hnot : q ∉ tsupport ((shiftRadialIBPOp v)^[m] χ) := fun hm => by
            have hdisj : {z : V (n + 1) | 4 < ‖z‖} ∩ Function.support ((shiftRadialIBPOp v)^[m] χ) = ∅ := by
              ext z; simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support, mem_empty_iff_false, iff_false, not_and, not_not]
              exact h4 z
            exact (mem_closure_iff.mp hm _ (isOpen_lt continuous_const continuous_norm) hq).ne_empty hdisj
          exact (shiftRadialIBPOp_support v (by norm_num) h0).2 q hnot
        rw [eventuallyEq_iteratedFDeriv_eq hev k, iteratedFDeriv_const_zero_apply, norm_zero]; positivity
      push Not at hp1 hp4
      have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
      have h1v : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
      -- Bound each summand i via norm_iteratedFDeriv_partialAt ≤ norm_iteratedFDeriv (k+1) and Leibniz rule!
      let G := (shiftRadialIBPOp v)^[m] χ
      have hterm_cd : ∀ i : Fin (n + 1), ContDiffAt ℝ ∞ (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q) p := fun i =>
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).mul
          ((shiftDivisor_contDiff v).contDiffAt.inv (shiftDivisor_ne_zero v hp0))).mul hcd.contDiffAt
      have hpart_cd : ∀ i : Fin (n + 1), ContDiffAt ℝ ∞
          (partialAt i (fun q => ((q i : ℂ) * (shiftDivisor v q)⁻¹) * G q)) p := fun i => by
        unfold partialAt
        exact ((hterm_cd i).fderiv_right (by simp)).clm_apply contDiffAt_const
      have hneg_eq : shiftRadialIBPOp v G = -(fun q => ∑ i : Fin (n + 1),
          partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) q) := rfl
      change ‖iteratedFDeriv ℝ k (shiftRadialIBPOp v G) p‖ ≤ _
      rw [hneg_eq, iteratedFDeriv_neg_apply, norm_neg]
      have hsum_d : iteratedFDeriv ℝ k (fun q => ∑ i : Fin (n + 1),
            partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) q) p =
          ∑ i : Fin (n + 1), iteratedFDeriv ℝ k
            (partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z)) p := by
        have h : ∀ (s : Finset (Fin (n + 1))),
            iteratedFDeriv ℝ k (fun q => ∑ i ∈ s, partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) q) p =
            ∑ i ∈ s, iteratedFDeriv ℝ k (partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z)) p := by
          intro s; classical
          induction s using Finset.induction with
          | empty => simp [iteratedFDeriv_const_zero_apply]
          | @insert a s ha ihs =>
            simp_rw [Finset.sum_insert ha]
            have hcs : ContDiffAt ℝ k (fun q => ∑ i ∈ s, partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) q) p :=
              ContDiffAt.sum fun i _ => (hpart_cd i).of_le (by simp)
            change iteratedFDeriv ℝ k ((partialAt a (fun z => ((z a : ℂ) * (shiftDivisor v z)⁻¹) * G z)) +
              (fun q => ∑ i ∈ s, partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) q)) p = _
            rw [iteratedFDeriv_add_apply ((hpart_cd a).of_le (by simp)) hcs, ihs]
        exact h Finset.univ
      rw [hsum_d]
      refine (norm_sum_le _ _).trans ?_
      have hinv_on : ContDiffOn ℝ ∞ (fun q => (shiftDivisor v q)⁻¹) {q : V (n + 1) | q ≠ 0} :=
        (shiftDivisor_contDiff v).contDiffOn.inv fun q hq => shiftDivisor_ne_zero v hq
      have hsingle : ∀ i : Fin (n + 1),
          ‖iteratedFDeriv ℝ k (partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z)) p‖ ≤
            (2 : ℝ) ^ (2 * (k + 1)) * 5 * M_inv * M_prev * (1 + ‖v‖) ^ (m + 1 + k) := fun i => by
        -- ‖iteratedFDeriv k (partialAt i F) p‖ ≤ ‖iteratedFDeriv (k + 1) F p‖!
        have hle_k1 : ‖iteratedFDeriv ℝ k (partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z)) p‖ ≤
            ‖iteratedFDeriv ℝ (k + 1) (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) p‖ := by
          rw [← norm_iteratedFDeriv_fderiv]
          let ev : (V (n + 1) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (axis i)
          have hax1 : ‖axis i‖ = 1 := by simp [axis]
          have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
            simpa [ev, hax1] using L.le_opNorm (axis i)
          have heq : partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) =
              ev ∘ fderiv ℝ (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z) := rfl
          rw [heq]
          have hcomp := ev.norm_iteratedFDeriv_comp_left (n := k) ((hterm_cd i).fderiv_right (m := ∞) (by simp)) (by simp)
          exact hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) hev_norm)
        refine hle_k1.trans ?_
        have hlin_on : ContDiffOn ℝ ∞ (fun z : V (n + 1) => (z i : ℂ)) {q : V (n + 1) | q ≠ 0} :=
          (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffOn
        have hmul1 := norm_iteratedFDerivWithin_mul_le (n := k + 1)
          (hlin_on.mul hinv_on) hcd.contDiffOn isOpen_ne.uniqueDiffOn hp0 (by simp)
        simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_ne hp0] at hmul1
        refine hmul1.trans ?_
        have hlin_bd : ∀ l : ℕ, ‖iteratedFDeriv ℝ l (fun z : V (n + 1) => (z i : ℂ)) p‖ ≤ 5 := fun l => by
          let L_i : V (n + 1) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
          have hLi : ‖L_i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
            change ‖(w i : ℂ)‖ ≤ 1 * ‖w‖
            rw [Complex.norm_real, one_mul]; exact PiLp.norm_apply_le w i
          match l with
          | 0 =>
            rw [norm_iteratedFDeriv_zero, Complex.norm_real]
            exact (PiLp.norm_apply_le p i).trans (by linarith)
          | 1 =>
            rw [norm_iteratedFDeriv_one, show fderiv ℝ (fun z : V (n + 1) => (z i : ℂ)) p = L_i from L_i.hasFDerivAt.fderiv]
            exact hLi.trans (by norm_num)
          | l' + 2 =>
            have hconst : fderiv ℝ (fun z : V (n + 1) => (z i : ℂ)) = fun _ => L_i := funext fun q => L_i.hasFDerivAt.fderiv
            rw [show l' + 2 = (l' + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv, hconst,
              iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; norm_num
        have hfac1 : ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j (fun z => (z i : ℂ) * (shiftDivisor v z)⁻¹) p‖ ≤
            (2 : ℝ) ^ (k + 1) * 5 * M_inv * (1 + ‖v‖) ^ j := fun j hj => by
          have hmul2 := norm_iteratedFDerivWithin_mul_le (n := j)
            hlin_on hinv_on isOpen_ne.uniqueDiffOn hp0 (by simp)
          simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_ne hp0] at hmul2
          refine hmul2.trans ?_
          calc (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
                ‖iteratedFDeriv ℝ r (fun z : V (n + 1) => (z i : ℂ)) p‖ *
                ‖iteratedFDeriv ℝ (j - r) (fun z => (shiftDivisor v z)⁻¹) p‖)
              ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * 5 * (M_inv * (1 + ‖v‖) ^ j) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hjr : j - r < k + 2 := by omega
                have h2 : ‖iteratedFDeriv ℝ (j - r) (fun z => (shiftDivisor v z)⁻¹) p‖ ≤ M_inv * (1 + ‖v‖) ^ j := by
                  have hci := hCinv ⟨j - r, hjr⟩ v p hp1 hp4
                  have hMle : C_inv ⟨j - r, hjr⟩ ≤ M_inv := by
                    have hle := Finset.single_le_sum (f := fun l : Fin (k + 2) => C_inv l)
                      (fun l _ => (hCinv_pos l).le) (Finset.mem_univ ⟨j - r, hjr⟩)
                    dsimp only [M_inv]; linarith
                  exact hci.trans (mul_le_mul hMle (pow_le_pow_right₀ h1v (Nat.sub_le j r)) (by positivity)
                    (by dsimp only [M_inv]; positivity))
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hlin_bd r) (Nat.cast_nonneg _)) h2
                  (norm_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ j * (5 * (M_inv * (1 + ‖v‖) ^ j)) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
            _ ≤ (2 : ℝ) ^ (k + 1) * 5 * M_inv * (1 + ‖v‖) ^ j := by
                have hp2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hj
                have hnn : 0 ≤ 5 * M_inv * (1 + ‖v‖) ^ j := by dsimp only [M_inv]; positivity
                calc (2 : ℝ) ^ j * (5 * (M_inv * (1 + ‖v‖) ^ j))
                    = (2 : ℝ) ^ j * (5 * M_inv * (1 + ‖v‖) ^ j) := by ring
                  _ ≤ (2 : ℝ) ^ (k + 1) * (5 * M_inv * (1 + ‖v‖) ^ j) := mul_le_mul_of_nonneg_right hp2 hnn
                  _ = _ := by ring
        calc (∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun z => (z i : ℂ) * (shiftDivisor v z)⁻¹) p‖ *
              ‖iteratedFDeriv ℝ (k + 1 - j) G p‖)
            ≤ ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) *
                ((2 : ℝ) ^ (k + 1) * 5 * M_inv * (1 + ‖v‖) ^ j) *
                (M_prev * (1 + ‖v‖) ^ (m + (k + 1 - j))) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hkj : k + 1 - j < k + 2 := by omega
              have h1 := hfac1 j hj_le
              have h2 : ‖iteratedFDeriv ℝ (k + 1 - j) G p‖ ≤ M_prev * (1 + ‖v‖) ^ (m + (k + 1 - j)) := by
                have hcp := hCprev ⟨k + 1 - j, hkj⟩ v p
                have hMle : C_prev ⟨k + 1 - j, hkj⟩ ≤ M_prev := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (k + 2) => C_prev l)
                    (fun l _ => (hCprev_pos l).le) (Finset.mem_univ ⟨k + 1 - j, hkj⟩)
                  dsimp only [M_prev]; linarith
                exact hcp.trans (mul_le_mul_of_nonneg_right hMle (by positivity))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by dsimp only [M_inv]; positivity)
          _ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * 5 * M_inv * M_prev * (1 + ‖v‖) ^ (m + 1 + k)) := by
              have hrew : ∀ j ∈ Finset.range (k + 2),
                  ((k + 1).choose j : ℝ) * ((2 : ℝ) ^ (k + 1) * 5 * M_inv * (1 + ‖v‖) ^ j) *
                    (M_prev * (1 + ‖v‖) ^ (m + (k + 1 - j))) =
                  ((k + 1).choose j : ℝ) * ((2 : ℝ) ^ (k + 1) * 5 * M_inv * M_prev * (1 + ‖v‖) ^ (m + 1 + k)) := fun j hj => by
                have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hpow : (1 + ‖v‖) ^ j * (1 + ‖v‖) ^ (m + (k + 1 - j)) = (1 + ‖v‖) ^ (m + 1 + k) := by
                  rw [← pow_add]; congr 1; omega
                calc _ = ((k + 1).choose j : ℝ) * ((2 : ℝ) ^ (k + 1) * 5 * M_inv * M_prev *
                      ((1 + ‖v‖) ^ j * (1 + ‖v‖) ^ (m + (k + 1 - j)))) := by ring
                  _ = _ := by rw [hpow]
              rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat]
          _ = (2 : ℝ) ^ (2 * (k + 1)) * 5 * M_inv * M_prev * (1 + ‖v‖) ^ (m + 1 + k) := by
              rw [show 2 * (k + 1) = (k + 1) + (k + 1) from by omega, pow_add]; ring
      calc (∑ i : Fin (n + 1), ‖iteratedFDeriv ℝ k (partialAt i (fun z => ((z i : ℂ) * (shiftDivisor v z)⁻¹) * G z)) p‖)
          ≤ ∑ _i : Fin (n + 1), ((2 : ℝ) ^ (2 * (k + 1)) * 5 * M_inv * M_prev * (1 + ‖v‖) ^ (m + 1 + k)) :=
            Finset.sum_le_sum fun i _ => hsingle i
        _ = (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (k + 1)) * 5 * M_inv * M_prev) * (1 + ‖v‖) ^ (m + 1 + k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ C_tot * (1 + ‖v‖) ^ (m + 1 + k) := by
            dsimp only [C_tot]; nlinarith [pow_nonneg (show 0 ≤ 1 + ‖v‖ by positivity) (m + 1 + k)]
  obtain ⟨C, hC_pos, hbd⟩ := hstrong m 0
  refine ⟨C, hC_pos, fun v p => ?_⟩
  simpa [norm_iteratedFDeriv_zero, add_zero] using hbd v p

/-- **Flagship Free Coherent-State Medium-Time `p`-IBP Bound**:
for ANY smooth `ψ : Func (n + 1)` bounded on `V (n + 1)` (e.g. `HasCompactSupport ψ`), smooth `χ` supported in
`{1/4 ≤ ‖p‖ ≤ 4}`, and ANY `m : ℕ`:
`‖∫_p χ(p) (∫_y conj(packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y dy) dp‖ ≤ C * (h / |t|)^m`
uniformly for ALL `0 < h ≤ 1`, ALL `x : V (n + 1)`, and ALL `0 < |t| ≤ 1`! -/
theorem packet_free_weighted_p_ibp (m : ℕ) {ψ χ : Func (n + 1)}
    (hψ_cont : Continuous ψ) {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hψ_bd : ∀ y, ‖ψ y‖ ≤ M_ψ)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ p, ‖p‖ < 1 / 4 → χ p = 0) (hχ4 : ∀ p, 4 < ‖p‖ → χ p = 0) :
    ∃ C > 0, ∀ {h t : ℝ}, 0 < h → h ≤ 1 → 0 < |t| → |t| ≤ 1 → ∀ x : V (n + 1),
      ‖∫ p : V (n + 1), χ p *
          (∫ y : V (n + 1), conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y)‖ ≤
        C * (h / |t|) ^ m := by
  obtain ⟨C_ibp, hCibp_pos, hibp_bd⟩ := norm_iterated_shiftRadialIBPOp_le m hχ hχ0 hχ4
  let V_ball : ℝ := (volume : Measure (V (n + 1))).real (closedBall (0 : V (n + 1)) 4)
  have hV_nn : 0 ≤ V_ball := measureReal_nonneg
  -- Gaussian moment bound: ∫_w (1 + ‖w‖)^m exp(-‖w‖² / 2) dw < ∞!
  have hmom_int : Integrable (fun w : V (n + 1) => (1 + ‖w‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) volume := by
    let C_poly : ℝ := (2 : ℝ) ^ m * (1 + 2 * (Nat.factorial m : ℝ) * (4 : ℝ) ^ m)
    have hpoly : ∀ w : V (n + 1), (1 + ‖w‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) ≤
        C_poly * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := fun w => by
      have h1 : (1 + ‖w‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖w‖ ^ m) := by
        rcases le_or_gt ‖w‖ 1 with hle | hgt
        · calc (1 + ‖w‖) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
            _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ m * (1 + ‖w‖ ^ m) := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg w) m]) (by positivity)
        · calc (1 + ‖w‖) ^ m ≤ (2 * ‖w‖) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
            _ = (2 : ℝ) ^ m * ‖w‖ ^ m := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ m * (1 + ‖w‖ ^ m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : ‖w‖ ^ m * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) ≤ 2 * (Nat.factorial m : ℝ) * (4 : ℝ) ^ m := by
        have hsq : ‖w‖ ^ m ≤ 1 + (‖w‖ ^ 2) ^ m := by
          rcases le_or_gt ‖w‖ 1 with hle | hgt
          · linarith [pow_le_one₀ (norm_nonneg w) hle (n := m), pow_nonneg (sq_nonneg ‖w‖) m]
          · have hge : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
            linarith [pow_le_pow_left₀ (norm_nonneg w) hge m]
        have hexp : ((1 / 4 : ℝ) * ‖w‖ ^ 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * ‖w‖ ^ 2) :=
          (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
            (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
        have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hpow_le : (‖w‖ ^ 2) ^ m * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) ≤ (Nat.factorial m : ℝ) * (4 : ℝ) ^ m := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have h3 := (div_le_iff₀ hfac_pos).mp hexp
          rw [mul_pow, one_div, inv_pow] at h3
          have h4 : (‖w‖ ^ 2) ^ m = (4 : ℝ) ^ m * (((4 : ℝ) ^ m)⁻¹ * (‖w‖ ^ 2) ^ m) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          calc (‖w‖ ^ 2) ^ m = (4 : ℝ) ^ m * (((4 : ℝ) ^ m)⁻¹ * (‖w‖ ^ 2) ^ m) := h4
            _ ≤ (4 : ℝ) ^ m * ((Nat.factorial m : ℝ) * Real.exp ((1 / 4 : ℝ) * ‖w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (h3.trans_eq (by rw [one_div]; ring)) (by positivity)
            _ = (Nat.factorial m : ℝ) * (4 : ℝ) ^ m * Real.exp ((1 / 4 : ℝ) * ‖w‖ ^ 2) := by ring
        have he1 : Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])
        have hfac1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) * (4 : ℝ) ^ m := by
          have : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
        calc ‖w‖ ^ m * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2)
            ≤ (1 + (‖w‖ ^ 2) ^ m) * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) + (‖w‖ ^ 2) ^ m * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by ring
          _ ≤ (Nat.factorial m : ℝ) * (4 : ℝ) ^ m + (Nat.factorial m : ℝ) * (4 : ℝ) ^ m := by linarith
          _ = 2 * (Nat.factorial m : ℝ) * (4 : ℝ) ^ m := by ring
      have hexp_split : Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) =
          Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he1 : Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])
      rw [hexp_split]
      calc (1 + ‖w‖) ^ m * (Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2))
          ≤ ((2 : ℝ) ^ m * (1 + ‖w‖ ^ m)) * (Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ m * (Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) + ‖w‖ ^ m * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2)) *
              Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ m * (1 + 2 * (Nat.factorial m : ℝ) * (4 : ℝ) ^ m) * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.exp_pos _).le
        _ = C_poly * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := rfl
    have hdom : Integrable (fun w : V (n + 1) => C_poly * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2)) volume := by
      simpa using (integrable_exp_neg_norm_sq_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one).const_mul C_poly
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpoly w
  let I_mom : ℝ := ∫ w : V (n + 1), (1 + ‖w‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)
  have hImom_nn : 0 ≤ I_mom := integral_nonneg fun _ => by positivity
  let C_tot : ℝ := Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * M_ψ * (3 / 2 : ℝ) ^ m * C_ibp * V_ball * I_mom + 1
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun {h t} hh hh1 ht_pos ht_le1 x => ?_⟩
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ1 : δ ≤ 1 := by rw [show δ = Real.sqrt h from rfl, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh1
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  let w_t : ℂ := 1 + 2 * Complex.I * (t : ℂ)
  have hwt_re : w_t.re = 1 := by dsimp only [w_t]; simp
  have hwt_im : w_t.im = 2 * t := by dsimp only [w_t]; simp
  have hwt_norm_ge : 1 ≤ ‖w_t‖ := by rw [← hwt_re]; exact Complex.re_le_norm w_t
  have hwt_norm_le : ‖w_t‖ ≤ 3 := by
    dsimp only [w_t]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hwt0 : w_t ≠ 0 := norm_pos_iff.mp (by linarith)
  let ζ : ℂ := ((t / h : ℝ) : ℂ) / w_t
  have hζ0 : ζ ≠ 0 := by
    have ht0 : t ≠ 0 := abs_pos.mp ht_pos
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero ht0 hh.ne')) hwt0
  have hζ_norm_ge : |t| / (3 * h) ≤ ‖ζ‖ := by
    dsimp only [ζ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    calc |t| * ‖w_t‖ ≤ |t| * 3 := mul_le_mul_of_nonneg_left hwt_norm_le (abs_nonneg t)
      _ = |t| / h * (3 * h) := by field_simp [hh.ne']
  -- Step 1: Exact pointwise expression for conj(packet h x p y) * freeWave h x p 0 gaussSchwartz t y!
  let Φ_exp : V (n + 1) → V (n + 1) → ℂ := fun v p =>
    Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ)) - ((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ) * w_t)) *
      Complex.exp (ζ * (-Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v p : ℝ) : ℂ)))
  have hker_eq : ∀ (p y : V (n + 1)),
      conj (packet h x p y) * freeWave h x p 0 gaussSchwartz t y =
        (((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
          w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)) * Φ_exp (y - x) p := fun p y => by
    unfold packet freeWave gauss
    rw [freeEvol_gaussSchwartz_eq]
    simp only [sub_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [Complex.conj_I]
    have hpow_d : ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
        ((δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hδ, ← Real.rpow_intCast]; congr 2; push_cast; ring
    have hpow_pi : ((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) * ((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) =
        ((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]; congr 2; ring
    have hnorm_sc1 : ‖δ⁻¹ • (y - x)‖ ^ 2 = ‖y - x‖ ^ 2 / h := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_pow, inv_pow, hδ2, div_eq_inv_mul]
    have hnorm_sc2 : ‖δ⁻¹ • (y - x - (2 * t) • p)‖ ^ 2 =
        (‖y - x‖ ^ 2 - 4 * t * inner ℝ (y - x) p + 4 * t ^ 2 * ‖p‖ ^ 2) / h := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_pow, inv_pow, hδ2, div_eq_inv_mul]
      congr 1
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
    rw [hnorm_sc1, hnorm_sc2]
    -- Combine all 4 exponentials into Φ_exp (y - x) p!
    have hexp_tot :
        Complex.exp (-Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ)) *
          Complex.exp (-((‖y - x‖ ^ 2 / h / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((inner ℝ p (y - x) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) *
          Complex.exp (-((((‖y - x‖ ^ 2 - 4 * t * inner ℝ (y - x) p + 4 * t ^ 2 * ‖p‖ ^ 2) / h : ℝ) : ℂ)) / (2 * w_t)) =
        Φ_exp (y - x) p := by
      dsimp only [Φ_exp, ζ]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hwt_def : w_t = 1 + 2 * Complex.I * (t : ℂ) := rfl
      push_cast
      field_simp [hhC, hwt0]
      rw [hwt_def]
      linear_combination -4 * ((t : ℂ) ^ 2 * ((‖p‖ : ℂ) ^ 2)) * hI2
    rw [Complex.ofReal_mul (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4)), Complex.ofReal_exp,
      show ((-(‖y - x‖ ^ 2 / h) / 2 : ℝ) : ℂ) = -((‖y - x‖ ^ 2 / h / 2 : ℝ) : ℂ) by rw [neg_div, Complex.ofReal_neg]]
    change ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ)) *
            (((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-((‖y - x‖ ^ 2 / h / 2 : ℝ) : ℂ))) *
            (((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((inner ℝ p (y - x) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) *
              (((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) * w_t ^ (-((n + 1 : ℕ) : ℂ) / 2) *
                Complex.exp (-((((‖y - x‖ ^ 2 - 4 * t * inner ℝ (y - x) p + 4 * t ^ 2 * ‖p‖ ^ 2) / h : ℝ) : ℂ)) / (2 * w_t)))) = _
    calc ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ)) *
            (((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (-((‖y - x‖ ^ 2 / h / 2 : ℝ) : ℂ))) *
            (((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((inner ℝ p (y - x) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) *
              (((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) * w_t ^ (-((n + 1 : ℕ) : ℂ) / 2) *
                Complex.exp (-((((‖y - x‖ ^ 2 - 4 * t * inner ℝ (y - x) p + 4 * t ^ 2 * ‖p‖ ^ 2) / h : ℝ) : ℂ)) / (2 * w_t))))
        = (((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ) * ((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) : ℝ) : ℂ)) *
            (((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) *
            w_t ^ (-((n + 1 : ℕ) : ℂ) / 2) *
            (Complex.exp (-Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ)) *
              Complex.exp (-((‖y - x‖ ^ 2 / h / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((inner ℝ p (y - x) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) *
              Complex.exp (-((((‖y - x‖ ^ 2 - 4 * t * inner ℝ (y - x) p + 4 * t ^ 2 * ‖p‖ ^ 2) / h : ℝ) : ℂ)) / (2 * w_t))) := by
          ring
      _ = _ := by rw [hpow_pi, hpow_d, hexp_tot, ← Complex.ofReal_mul]
  -- Step 2: Pointwise modulus bound ‖Φ_exp v p‖ ≤ exp(-‖v‖² / (2 h))!
  have hPhi_norm : ∀ v p : V (n + 1), ‖Φ_exp v p‖ ≤ Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / h) := fun v p => by
    -- Directly recover Φ_exp v p as exp(-‖v‖²/(2h) - ‖v - 2 t p‖²/(2 h w_t) - i t ‖p‖² / h)!
    have hrew : Φ_exp v p =
        Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ))) *
        Complex.exp (-((‖v - (2 * t) • p‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ) * w_t)) *
        Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) := by
      dsimp only [Φ_exp, ζ]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hsq : ‖v - (2 * t) • p‖ ^ 2 = ‖v‖ ^ 2 - 4 * t * inner ℝ v p + 4 * t ^ 2 * ‖p‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
      rw [hsq]
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hwt_def : w_t = 1 + 2 * Complex.I * (t : ℂ) := rfl
      push_cast; field_simp [hhC, hwt0]; rw [hwt_def]
      linear_combination 4 * ((t : ℂ) ^ 2 * ((‖p‖ : ℂ) ^ 2)) * hI2
    rw [hrew, norm_mul, norm_mul,
      show -Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ) = ((-(t * ‖p‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ))).re = -(1 / 2 : ℝ) * ‖v‖ ^ 2 / h := by
      rw [show -((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ)) = ((-(1 / 2 : ℝ) * ‖v‖ ^ 2 / h : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hre2 : (-((‖v - (2 * t) • p‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ) * w_t)).re ≤ 0 := by
      rw [neg_div, Complex.neg_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        zero_div, add_zero, neg_nonpos]
      have hre_den : 0 ≤ (2 * (h : ℂ) * w_t).re := by
        rw [show (2 : ℂ) * (h : ℂ) * w_t = ((2 * h : ℝ) : ℂ) * w_t by push_cast; ring,
          Complex.re_ofReal_mul, hwt_re]; positivity
      exact div_nonneg (mul_nonneg (sq_nonneg _) hre_den) (Complex.normSq_nonneg _)
    rw [hre1]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hre2)
  -- Step 3: Swap p and y integrals via Fubini, then apply m steps of shifted_radial_p_ibp_step to the p-integral!
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun p hp => by
      by_contra hnot; exact hp (hχ4 p (by simpa [mem_closedBall, dist_eq_norm, not_le] using hnot))
  obtain ⟨M_χ, hMχ⟩ := hχ_cs.isCompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hprod_int : Integrable (fun q : V (n + 1) × V (n + 1) =>
      χ q.1 * (conj (packet h x q.1 q.2) * ψ q.2 * freeWave h x q.1 0 gaussSchwartz t q.2)) (volume.prod volume) := by
    let B_pref : ℝ := Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) * ‖w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)‖
    have hdom : Integrable (fun q : V (n + 1) × V (n + 1) =>
        (closedBall (0 : V (n + 1)) 4).indicator (fun _ => max M_χ 0) q.1 *
          (B_pref * M_ψ * Real.exp (-(1 / 2 : ℝ) * ‖q.2 - x‖ ^ 2 / h))) (volume.prod volume) :=
      ((integrableOn_const (C := max M_χ 0) (hs := (measure_closedBall_lt_top (x := (0 : V (n + 1))) (r := 4)).ne)).integrable_indicator
          isClosed_closedBall.measurableSet).mul_prod
        (((integrable_exp_neg_norm_sq_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hδ).congr
          (Eventually.of_forall fun z => by rw [hδ2])).comp_sub_right x |>.const_mul (B_pref * M_ψ))
    have hcont : Continuous (fun q : V (n + 1) × V (n + 1) =>
        χ q.1 * (conj (packet h x q.1 q.2) * ψ q.2 * freeWave h x q.1 0 gaussSchwartz t q.2)) := by
      have hrew : (fun q : V (n + 1) × V (n + 1) =>
            χ q.1 * (conj (packet h x q.1 q.2) * ψ q.2 * freeWave h x q.1 0 gaussSchwartz t q.2)) =
          fun q => χ q.1 * ψ q.2 *
            ((((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
              w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)) * Φ_exp (q.2 - x) q.1) := by
        ext ⟨p, y⟩; rw [show conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y =
          ψ y * (conj (packet h x p y) * freeWave h x p 0 gaussSchwartz t y) by ring, hker_eq p y]; ring
      rw [hrew]
      have hPhi_c : Continuous (fun q : V (n + 1) × V (n + 1) => Φ_exp (q.2 - x) q.1) := by
        unfold Φ_exp
        have hin_c : Continuous (fun q : V (n + 1) × V (n + 1) => inner ℝ (q.2 - x) q.1) :=
          (continuous_snd.sub continuous_const).inner continuous_fst
        have h1 : Continuous (fun q : V (n + 1) × V (n + 1) =>
            Complex.exp (-((‖q.2 - x‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ)) - ((‖q.2 - x‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ) * w_t))) := by
          fun_prop
        have h2 : Continuous (fun q : V (n + 1) × V (n + 1) =>
            Complex.exp (ζ * (-Complex.I * ((‖q.1‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ (q.2 - x) q.1 : ℝ) : ℂ)))) :=
          (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.norm.pow 2))).add
            (continuous_const.mul (Complex.continuous_ofReal.comp hin_c)))).cexp
        exact h1.mul h2
      exact ((hχ.continuous.comp continuous_fst).mul (hψ_cont.comp continuous_snd)).mul (continuous_const.mul hPhi_c)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨p, y⟩ => ?_)
    rw [show conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y =
      ψ y * (conj (packet h x p y) * freeWave h x p 0 gaussSchwartz t y) by ring, hker_eq p y]
    by_cases hp : p ∈ closedBall (0 : V (n + 1)) 4
    · rw [indicator_of_mem hp, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hχ_le : ‖χ p‖ ≤ max M_χ 0 := by
        by_cases hts : p ∈ tsupport χ
        · exact (hMχ p hts).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hts, norm_zero]; exact le_max_right _ _
      have h1 : ‖ψ y‖ * (B_pref * ‖Φ_exp (y - x) p‖) ≤ B_pref * M_ψ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / h) := by
        calc ‖ψ y‖ * (B_pref * ‖Φ_exp (y - x) p‖)
            = B_pref * ‖ψ y‖ * ‖Φ_exp (y - x) p‖ := by ring
          _ ≤ B_pref * M_ψ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / h) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hψ_bd y) (by dsimp only [B_pref]; positivity))
                (hPhi_norm (y - x) p) (norm_nonneg _) (by dsimp only [B_pref]; positivity)
      exact mul_le_mul hχ_le h1 (by positivity) (le_max_right _ _)
    · rw [indicator_of_notMem hp, zero_mul, hχ4 p (by simpa [mem_closedBall, dist_eq_norm, not_le] using hp),
        zero_mul, norm_zero]
  have hfub : (∫ p : V (n + 1), χ p *
        (∫ y : V (n + 1), conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y)) =
      ∫ y : V (n + 1), ψ y *
        ((((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
          w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)) *
          ∫ p : V (n + 1), χ p * Φ_exp (y - x) p) := by
    have h1 : (fun p : V (n + 1) => χ p *
          (∫ y : V (n + 1), conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y)) =
        fun p => ∫ y : V (n + 1), χ p * (conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y) := by
      ext p; rw [← integral_const_mul]
    rw [h1, integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [show conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y =
      ψ y * (conj (packet h x p y) * freeWave h x p 0 gaussSchwartz t y) by ring, hker_eq p y]; ring
  rw [hfub]
  -- Step 4: Bound each inner p-integral by m iterations of shifted_radial_p_ibp_step!
  have hinner_bd : ∀ v : V (n + 1),
      ‖∫ p : V (n + 1), χ p * Φ_exp v p‖ ≤
        ((3 / 2 : ℝ) ^ m * C_ibp * V_ball) * ((1 + ‖v‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / h)) * (h / |t|) ^ m := fun v => by
    let c_v : ℂ := Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ)) - ((‖v‖ ^ 2 : ℝ) : ℂ) / (2 * (h : ℂ) * w_t))
    have hiter : ∀ k : ℕ, (∫ p : V (n + 1), χ p * Φ_exp v p) =
        (2 * ζ)⁻¹ ^ k * ∫ p : V (n + 1), (shiftRadialIBPOp v)^[k] χ p * Φ_exp v p := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ih, pow_succ, mul_assoc]
        congr 1
        have hstep_cd : ContDiff ℝ ∞ ((shiftRadialIBPOp v)^[k] χ) ∧
            (∀ p, ‖p‖ < 1 / 4 → (shiftRadialIBPOp v)^[k] χ p = 0) ∧
            (∀ p, 4 < ‖p‖ → (shiftRadialIBPOp v)^[k] χ p = 0) := by
          clear ih
          induction k with
          | zero => exact ⟨hχ, hχ0, hχ4⟩
          | succ r ihr =>
            obtain ⟨hcd, h0, h4⟩ := ihr
            rw [Function.iterate_succ_apply']
            exact ⟨shiftRadialIBPOp_contDiff v hcd (by norm_num) h0,
              (shiftRadialIBPOp_support v (by norm_num) h0).1,
              fun p hp => (shiftRadialIBPOp_support v (by norm_num) h0).2 p fun hm => by
                have hdisj : {z : V (n + 1) | 4 < ‖z‖} ∩ Function.support ((shiftRadialIBPOp v)^[r] χ) = ∅ := by
                  ext z; simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support, mem_empty_iff_false, iff_false, not_and, not_not]
                  exact h4 z
                exact (mem_closure_iff.mp hm _ (isOpen_lt continuous_const continuous_norm) hp).ne_empty hdisj⟩
        have hcs_k : HasCompactSupport ((shiftRadialIBPOp v)^[k] χ) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun p hp => by
            by_contra hnot; exact hp (hstep_cd.2.2 p (by simpa [mem_closedBall, dist_eq_norm, not_le] using hnot))
        have hpull1 : (∫ p : V (n + 1), (shiftRadialIBPOp v)^[k] χ p * Φ_exp v p) =
            c_v * ∫ p : V (n + 1), (shiftRadialIBPOp v)^[k] χ p *
              Complex.exp (ζ * (-Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v p : ℝ) : ℂ))) := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          dsimp only [Φ_exp, c_v]; ring
        have hpull2 : (∫ p : V (n + 1), (shiftRadialIBPOp v)^[k + 1] χ p * Φ_exp v p) =
            c_v * ∫ p : V (n + 1), (shiftRadialIBPOp v)^[k + 1] χ p *
              Complex.exp (ζ * (-Complex.I * ((‖p‖ ^ 2 : ℝ) : ℂ) + 2 * ((inner ℝ v p : ℝ) : ℂ))) := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          dsimp only [Φ_exp, c_v]; ring
        rw [hpull1, hpull2, Function.iterate_succ_apply',
          shifted_radial_p_ibp_step v hstep_cd.1 hcs_k (by norm_num) hstep_cd.2.1 hζ0]; ring
    rw [hiter m, norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_ofNat]
    have hinv_le : (2 * ‖ζ‖)⁻¹ ^ m ≤ (3 / 2 : ℝ) ^ m * (h / |t|) ^ m := by
      have h1 : (2 * ‖ζ‖)⁻¹ ≤ (3 / 2 : ℝ) * (h / |t|) := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        calc ((3 / 2 : ℝ) * (h / |t|))⁻¹ = 2 * (|t| / (3 * h)) := by field_simp [hh.ne', ht_pos.ne']
          _ ≤ 2 * ‖ζ‖ := mul_le_mul_of_nonneg_left hζ_norm_ge zero_le_two
      exact (pow_le_pow_left₀ (by positivity) h1 m).trans_eq (mul_pow _ _ _)
    have hsupp_m : ∀ p, 4 < ‖p‖ → (shiftRadialIBPOp v)^[m] χ p = 0 := by
      have hrec : ∀ k : ℕ, (∀ p, ‖p‖ < 1 / 4 → (shiftRadialIBPOp v)^[k] χ p = 0) ∧
          (∀ p, 4 < ‖p‖ → (shiftRadialIBPOp v)^[k] χ p = 0) := by
        intro k; induction k with
        | zero => exact ⟨hχ0, hχ4⟩
        | succ r ihr =>
          rw [Function.iterate_succ_apply']
          exact ⟨(shiftRadialIBPOp_support v (by norm_num) ihr.1).1,
            fun p hp => (shiftRadialIBPOp_support v (by norm_num) ihr.1).2 p fun hm => by
              have hdisj : {z : V (n + 1) | 4 < ‖z‖} ∩ Function.support ((shiftRadialIBPOp v)^[r] χ) = ∅ := by
                ext z; simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support, mem_empty_iff_false, iff_false, not_and, not_not]
                exact ihr.2 z
              exact (mem_closure_iff.mp hm _ (isOpen_lt continuous_const continuous_norm) hp).ne_empty hdisj⟩
      exact (hrec m).2
    have hint_m : ‖∫ p : V (n + 1), (shiftRadialIBPOp v)^[m] χ p * Φ_exp v p‖ ≤
        V_ball * (C_ibp * (1 + ‖v‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / h)) := by
      let B_m : ℝ := C_ibp * (1 + ‖v‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / h)
      have hdom_m : Integrable ((closedBall (0 : V (n + 1)) 4).indicator fun _ => B_m) volume :=
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator isClosed_closedBall.measurableSet
      have hcd_m : ContDiff ℝ ∞ ((shiftRadialIBPOp v)^[m] χ) := by
        have hrec : ∀ k : ℕ, ContDiff ℝ ∞ ((shiftRadialIBPOp v)^[k] χ) ∧
            (∀ p, ‖p‖ < 1 / 4 → (shiftRadialIBPOp v)^[k] χ p = 0) := by
          intro k; induction k with
          | zero => exact ⟨hχ, hχ0⟩
          | succ r ihr =>
            rw [Function.iterate_succ_apply']
            exact ⟨shiftRadialIBPOp_contDiff v ihr.1 (by norm_num) ihr.2,
              (shiftRadialIBPOp_support v (by norm_num) ihr.2).1⟩
        exact (hrec m).1
      have hPhi_c_p : Continuous (fun p : V (n + 1) => Φ_exp v p) := by
        unfold Φ_exp
        exact continuous_const.mul ((continuous_const.mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.norm.pow 2))).add
            (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous)))).cexp)
      have hi_m : Integrable (fun p : V (n + 1) => (shiftRadialIBPOp v)^[m] χ p * Φ_exp v p) volume :=
        hdom_m.mono' (hcd_m.continuous.mul hPhi_c_p).aestronglyMeasurable (Eventually.of_forall fun p => by
          by_cases hp : p ∈ closedBall (0 : V (n + 1)) 4
          · rw [indicator_of_mem hp, norm_mul]
            exact mul_le_mul (hibp_bd v p) (hPhi_norm v p) (norm_nonneg _) (by positivity)
          · rw [indicator_of_notMem hp, hsupp_m p (by simpa [mem_closedBall, dist_eq_norm, not_le] using hp),
              zero_mul, norm_zero])
      calc ‖∫ p : V (n + 1), (shiftRadialIBPOp v)^[m] χ p * Φ_exp v p‖
          ≤ ∫ p : V (n + 1), ‖(shiftRadialIBPOp v)^[m] χ p * Φ_exp v p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p : V (n + 1), (closedBall (0 : V (n + 1)) 4).indicator (fun _ => B_m) p :=
            integral_mono hi_m.norm hdom_m fun p => by
              by_cases hp : p ∈ closedBall (0 : V (n + 1)) 4
              · rw [indicator_of_mem hp, norm_mul]
                exact mul_le_mul (hibp_bd v p) (hPhi_norm v p) (norm_nonneg _) (by positivity)
              · rw [indicator_of_notMem hp, hsupp_m p (by simpa [mem_closedBall, dist_eq_norm, not_le] using hp),
                  zero_mul, norm_zero]
        _ = V_ball * B_m := by
            rw [integral_indicator_const _ isClosed_closedBall.measurableSet, smul_eq_mul]
    calc (2 * ‖ζ‖)⁻¹ ^ m * ‖∫ p : V (n + 1), (shiftRadialIBPOp v)^[m] χ p * Φ_exp v p‖
        ≤ ((3 / 2 : ℝ) ^ m * (h / |t|) ^ m) *
            (V_ball * (C_ibp * (1 + ‖v‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / h))) :=
          mul_le_mul hinv_le hint_m (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- Step 5: Integrate over y = x + δ • w (using (1 + ‖δ • w‖)^m ≤ (1 + ‖w‖)^m since δ ≤ 1)!
  have hwt_pow_le' : ‖w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)‖ ≤ 1 := by
    rw [Complex.cpow_def_of_ne_zero hwt0, Complex.norm_exp]
    have hre : (Complex.log w_t * (-((n + 1 : ℕ) : ℂ) / 2)).re =
        Real.log ‖w_t‖ * (-((n + 1 : ℕ) : ℝ) / 2) := by
      rw [Complex.mul_re, Complex.log_re,
        show (-((n + 1 : ℕ) : ℂ) / 2).re = -((n + 1 : ℕ) : ℝ) / 2 by simp,
        show (-((n + 1 : ℕ) : ℂ) / 2).im = 0 by simp, mul_zero, sub_zero]
    rw [hre, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hwt_norm_ge)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
  have hdom_y : Integrable (fun y : V (n + 1) =>
      (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) * M_ψ *
        ((3 / 2 : ℝ) ^ m * C_ibp * V_ball) * (h / |t|) ^ m) *
        ((1 + ‖δ⁻¹ • (y - x)‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖δ⁻¹ • (y - x)‖ ^ 2))) volume := by
    have h1 := (hmom_int.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right x
    exact h1.const_mul _
  have houter_int : Integrable (fun y : V (n + 1) => ψ y *
      ((((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
        w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)) *
        ∫ p : V (n + 1), χ p * Φ_exp (y - x) p)) volume := by
    have h1 := hprod_int.integral_prod_right
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [show conj (packet h x p y) * ψ y * freeWave h x p 0 gaussSchwartz t y =
      ψ y * (conj (packet h x p y) * freeWave h x p 0 gaussSchwartz t y) by ring, hker_eq p y]; ring
  calc ‖∫ y : V (n + 1), ψ y *
          ((((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
            w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)) *
            ∫ p : V (n + 1), χ p * Φ_exp (y - x) p)‖
      ≤ ∫ y : V (n + 1), ‖ψ y *
          ((((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
            w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)) *
            ∫ p : V (n + 1), χ p * Φ_exp (y - x) p)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : V (n + 1),
          (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) * M_ψ *
            ((3 / 2 : ℝ) ^ m * C_ibp * V_ball) * (h / |t|) ^ m) *
            ((1 + ‖δ⁻¹ • (y - x)‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖δ⁻¹ • (y - x)‖ ^ 2)) := by
        refine integral_mono houter_int.norm hdom_y fun y => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hnorm_sc : ‖y - x‖ ≤ ‖δ⁻¹ • (y - x)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ hδ |>.mpr hδ1)
        have hpow_sc : (1 + ‖y - x‖) ^ m ≤ (1 + ‖δ⁻¹ • (y - x)‖) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
        have hsq_sc : -(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / h = -(1 / 2 : ℝ) * ‖δ⁻¹ • (y - x)‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_pow, inv_pow, hδ2]; ring
        have h1 := mul_le_mul_of_nonneg_left hwt_pow_le' (by positivity : 0 ≤ Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ))
        rw [mul_one] at h1
        have h2 : ‖∫ p : V (n + 1), χ p * Φ_exp (y - x) p‖ ≤
            ((3 / 2 : ℝ) ^ m * C_ibp * V_ball) *
              ((1 + ‖δ⁻¹ • (y - x)‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖δ⁻¹ • (y - x)‖ ^ 2)) * (h / |t|) ^ m :=
          (hinner_bd (y - x)).trans (by
            rw [hsq_sc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_sc (Real.exp_pos _).le) (by positivity)) (by positivity))
        calc ‖ψ y‖ * (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) *
              ‖w_t ^ (-((n + 1 : ℕ) : ℂ) / 2)‖ * ‖∫ p : V (n + 1), χ p * Φ_exp (y - x) p‖)
            ≤ M_ψ * ((Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ)) *
              (((3 / 2 : ℝ) ^ m * C_ibp * V_ball) *
                ((1 + ‖δ⁻¹ • (y - x)‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖δ⁻¹ • (y - x)‖ ^ 2)) * (h / |t|) ^ m)) :=
              mul_le_mul (hψ_bd y) (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) hMψ
          _ = _ := by ring
    _ = (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * M_ψ * (3 / 2 : ℝ) ^ m * C_ibp * V_ball * I_mom) * (h / |t|) ^ m := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun z : V (n + 1) => (1 + ‖δ⁻¹ • z‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖δ⁻¹ • z‖ ^ 2)) x]
        have hsc := Measure.integral_comp_smul (μ := (volume : Measure (V (n + 1))))
          (fun w : V (n + 1) => (1 + ‖w‖) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) δ⁻¹
        rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hδ (n + 1)), smul_eq_mul] at hsc
        rw [hsc]
        have hδ_cancel : δ ^ (-(n + 1 : ℕ) : ℤ) * δ ^ (n + 1) = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hδ (n + 1)).ne']
        dsimp only [I_mom]
        calc Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-(n + 1 : ℕ) : ℤ) * M_ψ *
              ((3 / 2 : ℝ) ^ m * C_ibp * V_ball) * (h / |t|) ^ m * (δ ^ (n + 1) * I_mom)
            = (Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) * M_ψ * (3 / 2 : ℝ) ^ m * C_ibp * V_ball * I_mom) *
                (δ ^ (-(n + 1 : ℕ) : ℤ) * δ ^ (n + 1)) * (h / |t|) ^ m := by ring
          _ = _ := by rw [hδ_cancel, mul_one]
    _ ≤ C_tot * (h / |t|) ^ m := by
        dsimp only [C_tot]; nlinarith [pow_nonneg (show 0 ≤ h / |t| by positivity) m]

end Weyl.Dyn


