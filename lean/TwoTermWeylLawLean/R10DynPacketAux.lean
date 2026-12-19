module

public import TwoTermWeylLawLean.R10DynReflect
public import TwoTermWeylLawLean.R10DynFree
public import TwoTermWeylLawLean.RayBudget

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate SchwartzMap FourierTransform

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

private theorem clm_add_apply {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
    (f g : E →L[𝕜] F) (x : E) : (f + g) x = f x + g x := rfl

private theorem clm_smul_apply {R 𝕜 E F : Type*} [Semiring R] [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [Module R F] [SMulCommClass 𝕜 R F]
    [TopologicalSpace F] [ContinuousConstSMul R F]
    (c : R) (f : E →L[𝕜] F) (x : E) : (c • f) x = c • f x := rfl

private theorem clm_sum_apply {ι 𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
    (s : Finset ι) (f : ι → E →L[𝕜] F) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

private theorem norm_iteratedFDeriv_two_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

private theorem eventuallyEq_iteratedFDeriv_eq {E F : Type*}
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

theorem coordDeriv_comm (i j : Fin d) (F : 𝓢(V d, ℂ)) :
    coordDeriv i (coordDeriv j F) = coordDeriv j (coordDeriv i F) := by
  ext x
  have hd : ∀ a : Fin d, HasFDerivAt (fun y => fderiv ℝ F y (axis a))
      ((ContinuousLinearMap.apply ℝ ℂ (axis a)).comp (fderiv ℝ (fderiv ℝ F) x)) x := fun a =>
    (ContinuousLinearMap.apply ℝ ℂ (axis a)).hasFDerivAt.comp x
      (((F.smooth ⊤).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have heq : ∀ a b : Fin d, coordDeriv a (coordDeriv b F) x = fderiv ℝ (fderiv ℝ F) x (axis a) (axis b) := fun a b => by
    rw [coordDeriv_apply]
    have hfn : (fun y => coordDeriv b F y) = fun y => fderiv ℝ F y (axis b) :=
      funext fun y => coordDeriv_apply b F y
    rw [show (⇑(coordDeriv b F)) = fun y => fderiv ℝ F y (axis b) from hfn, (hd b).fderiv]
    rfl
  rw [heq i j, heq j i]
  exact ((F.smooth ⊤).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq (axis i) (axis j)

/-! ## Section 1: Conjugate symmetry of `corr0`, 1D smooth step cutoffs, `compLIE`, and `C^2` chain rule -/

/-- Conjugate symmetry of free Gaussian autocorrelation: `corr0 h p (-t) = conj (corr0 h p t)`. -/
theorem corr0_neg (h : ℝ) (p : V d) (t : ℝ) :
    corr0 h p (-t) = conj (corr0 h p t) := by
  unfold corr0
  have hint : Integrable (fun ζ : V d =>
      (gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) volume := by
    refine (integrable_gauss_sq d).mono' ?_ (Eventually.of_forall fun ζ => ?_)
    · have hc : Continuous (fun ζ : V d =>
          (gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.comp gauss_contDiff.continuous).pow 2).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))
      exact hc.aestronglyMeasurable
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le,
        show -Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
          ((-(t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  change (∫ ζ : V d, (gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((-t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ))) =
    Complex.conjCLE.toContinuousLinearMap (∫ ζ : V d, (gauss ζ ^ 2 : ℂ) *
      Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)))
  rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  change (gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((-t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)) =
    conj ((gauss ζ ^ 2 : ℂ) * Complex.exp (-Complex.I * ((t * ‖p + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)))
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Smooth unit bump centered at `1` with inner radius `1/4` and outer radius `1`. -/
def unitStepBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

/-- Smooth 1D monotone-type step: `0` on `(-∞, 0]`, `1` on `[1, ∞)`, values in `[0, 1]`. -/
def unitStep (s : ℝ) : ℝ :=
  if s ≤ 1 then unitStepBump s else 1

theorem unitStep_nonneg (s : ℝ) : 0 ≤ unitStep s := by
  unfold unitStep; split_ifs; exact unitStepBump.nonneg; exact zero_le_one

theorem unitStep_le_one (s : ℝ) : unitStep s ≤ 1 := by
  unfold unitStep; split_ifs; exact unitStepBump.le_one; exact le_rfl

theorem unitStep_eq_zero {s : ℝ} (hs : s ≤ 0) : unitStep s = 0 := by
  have h1 : s ≤ 1 := by linarith
  simp only [unitStep, h1, ↓reduceIte]
  apply unitStepBump.zero_of_le_dist
  rw [Real.dist_eq]
  have : 1 ≤ 1 - s := by linarith
  exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)

theorem unitStep_eq_one {s : ℝ} (hs : 1 ≤ s) : unitStep s = 1 := by
  unfold unitStep
  split_ifs with h
  · have hEq : s = 1 := le_antisymm h hs
    rw [hEq]
    exact unitStepBump.one_of_mem_closedBall (mem_closedBall_self (by dsimp [unitStepBump]; norm_num))
  · rfl

theorem unitStep_contDiff : ContDiff ℝ ∞ unitStep := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 5 / 4
  · have hev : unitStep =ᶠ[𝓝 s] fun x => unitStepBump x := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with x hx
      unfold unitStep
      split_ifs with hx1
      · rfl
      · symm
        apply unitStepBump.one_of_mem_closedBall
        rw [mem_closedBall, Real.dist_eq, abs_le]
        rw [mem_Iio] at hx
        dsimp only [unitStepBump]
        constructor <;> linarith
    exact unitStepBump.contDiff.contDiffAt.congr_of_eventuallyEq hev
  · have hgt : 3 / 4 < s := by linarith
    have hev : unitStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
      unfold unitStep
      split_ifs with hx1
      · apply unitStepBump.one_of_mem_closedBall
        rw [mem_closedBall, Real.dist_eq, abs_le]
        rw [mem_Ioi] at hx
        dsimp only [unitStepBump]
        constructor <;> linarith
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem exists_unitStep_deriv_bound :
    ∃ C_st : ℝ, 1 ≤ C_st ∧
      ∀ s : ℝ, |deriv unitStep s| ≤ C_st ∧ |deriv (deriv unitStep) s| ≤ C_st := by
  have hc1 : Continuous (deriv unitStep) := unitStep_contDiff.continuous_deriv (by simp)
  have hcd1 : ContDiff ℝ ∞ (deriv unitStep) := (contDiff_infty_iff_deriv.mp unitStep_contDiff).2
  have hc2 : Continuous (deriv (deriv unitStep)) := hcd1.continuous_deriv (by simp)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc2.continuousOn
  let C_st : ℝ := max 1 (max M1 M2)
  refine ⟨C_st, le_max_left _ _, fun s => ?_⟩
  by_cases hs0 : s < 0
  · have hev : unitStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hs0) fun x hx => unitStep_eq_zero hx.le
    have hd1 : deriv unitStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hs0) fun x hx => by
        have hx0 : unitStep =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.Eventually.mono (isOpen_Iio.mem_nhds hx) fun y hy => unitStep_eq_zero hy.le
        rw [hx0.deriv_eq, deriv_const]
    have h1 : deriv unitStep s = 0 := by rw [hev.deriv_eq, deriv_const]
    have h2 : deriv (deriv unitStep) s = 0 := by rw [hd1.deriv_eq, deriv_const]
    rw [h1, h2, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · by_cases hs1 : 1 < s
    · have hev : unitStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs1) fun x hx => unitStep_eq_one hx.le
      have hd1 : deriv unitStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs1) fun x hx => by
          have hx1 : unitStep =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun y hy => unitStep_eq_one hy.le
          rw [hx1.deriv_eq, deriv_const]
      have h1 : deriv unitStep s = 0 := by rw [hev.deriv_eq, deriv_const]
      have h2 : deriv (deriv unitStep) s = 0 := by rw [hd1.deriv_eq, deriv_const]
      rw [h1, h2, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · have hmem : s ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hs0, not_lt.mp hs1⟩
      have b1 := hM1 s hmem; rw [Real.norm_eq_abs] at b1
      have b2 := hM2 s hmem; rw [Real.norm_eq_abs] at b2
      exact ⟨b1.trans ((le_max_left M1 M2).trans (le_max_right 1 _)),
        b2.trans ((le_max_right M1 M2).trans (le_max_right 1 _))⟩

/-- Affine-rescaled smooth step: `0` for `t ≤ a`, `1` for `b ≤ t`. -/
def stepUp (a b t : ℝ) : ℝ := unitStep ((t - a) / (b - a))

theorem stepUp_contDiff (a b : ℝ) : ContDiff ℝ ∞ (stepUp a b) :=
  unitStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

theorem stepUp_nonneg (a b t : ℝ) : 0 ≤ stepUp a b t := unitStep_nonneg _

theorem stepUp_le_one (a b t : ℝ) : stepUp a b t ≤ 1 := unitStep_le_one _

theorem stepUp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : stepUp a b t = 0 :=
  unitStep_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

theorem stepUp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : stepUp a b t = 1 :=
  unitStep_eq_one ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

theorem stepUp_deriv_eq (a b : ℝ) (t : ℝ) :
    deriv (stepUp a b) t = deriv unitStep ((t - a) / (b - a)) / (b - a) := by
  have hd : HasDerivAt (stepUp a b) (deriv unitStep ((t - a) / (b - a)) * (1 / (b - a))) t := by
    have h1 : HasDerivAt (fun x : ℝ => (x - a) / (b - a)) (1 / (b - a)) t :=
      ((hasDerivAt_id t).sub_const a).div_const (b - a)
    have h2 : HasDerivAt unitStep (deriv unitStep ((t - a) / (b - a))) ((t - a) / (b - a)) :=
      (unitStep_contDiff.differentiable (by simp) _).hasDerivAt
    exact h2.comp t h1
  rw [hd.deriv]; ring

theorem stepUp_deriv2_eq {a b : ℝ} (hab : a < b) (t : ℝ) :
    deriv (deriv (stepUp a b)) t = deriv (deriv unitStep) ((t - a) / (b - a)) / (b - a) ^ 2 := by
  have hfun : deriv (stepUp a b) = fun x => deriv unitStep ((x - a) / (b - a)) / (b - a) :=
    funext (stepUp_deriv_eq a b)
  rw [hfun]
  have hd : HasDerivAt (fun x => deriv unitStep ((x - a) / (b - a)) / (b - a))
      ((deriv (deriv unitStep) ((t - a) / (b - a)) * (1 / (b - a))) / (b - a)) t := by
    have h1 : HasDerivAt (fun x : ℝ => (x - a) / (b - a)) (1 / (b - a)) t :=
      ((hasDerivAt_id t).sub_const a).div_const (b - a)
    have hcd1 : ContDiff ℝ ∞ (deriv unitStep) := (contDiff_infty_iff_deriv.mp unitStep_contDiff).2
    have h2 : HasDerivAt (deriv unitStep) (deriv (deriv unitStep) ((t - a) / (b - a))) ((t - a) / (b - a)) :=
      (hcd1.differentiable (by simp) _).hasDerivAt
    exact (h2.comp t h1).div_const (b - a)
  rw [hd.deriv]
  field_simp [(sub_pos.mpr hab).ne']

/-- Pullback of a Schwartz function by a linear isometry equiv: `compLIE Q F Z = F (Q.symm Z)`. -/
def compLIE (Q : V d ≃ₗᵢ[ℝ] V d) : 𝓢(V d, ℂ) →L[ℂ] 𝓢(V d, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Q.symm.toContinuousLinearEquiv

@[simp]
theorem compLIE_apply (Q : V d ≃ₗᵢ[ℝ] V d) (F : 𝓢(V d, ℂ)) (Z : V d) :
    compLIE Q F Z = F (Q.symm Z) := rfl

@[simp]
theorem compLIE_symm_compLIE (Q : V d ≃ₗᵢ[ℝ] V d) (F : 𝓢(V d, ℂ)) :
    compLIE Q.symm (compLIE Q F) = F := by
  ext Z; simp

@[simp]
theorem compLIE_compLIE_symm (Q : V d ≃ₗᵢ[ℝ] V d) (F : 𝓢(V d, ℂ)) :
    compLIE Q (compLIE Q.symm F) = F := by
  ext Z; simp

/-- Fourier transform commutes with orthogonal pushforward `compLIE Q`. -/
theorem fourier_compLIE (Q : V d ≃ₗᵢ[ℝ] V d) (F : 𝓢(V d, ℂ)) (ξ : V d) :
    𝓕 (compLIE Q F) ξ = 𝓕 F (Q.symm ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have hmp : MeasurePreserving Q.symm volume volume := Q.symm.measurePreserving
  rw [← hmp.integral_comp Q.symm.toHomeomorph.measurableEmbedding (fun x : V d =>
    Real.fourierChar (-(inner ℝ x (Q.symm ξ))) • F x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [compLIE_apply, ← Q.symm.inner_map_map x ξ]

/-- Free Schrödinger evolution `freeEvol τ` commutes with orthogonal pushforward `compLIE Q`. -/
theorem freeEvol_compLIE (Q : V d ≃ₗᵢ[ℝ] V d) (τ : ℝ) (F : 𝓢(V d, ℂ)) :
    freeEvol τ (compLIE Q F) = compLIE Q (freeEvol τ F) := by
  ext Z
  rw [compLIE_apply, freeEvol_apply, freeEvol_apply, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq]
  have hmp : MeasurePreserving Q.symm volume volume := Q.symm.measurePreserving
  rw [← hmp.integral_comp Q.symm.toHomeomorph.measurableEmbedding (fun ξ : V d =>
    Real.fourierChar (inner ℝ ξ (Q.symm Z)) •
      (SchwartzMap.smulLeftCLM ℂ (freePhase τ) (𝓕 F)) ξ)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only [Function.comp_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ),
    SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ),
    fourier_compLIE, ← Q.symm.inner_map_map ξ Z]
  congr 2
  unfold freePhase
  rw [Q.symm.norm_map]

/-- Every linear isometry equiv on `V d` has `|det Q| = 1`. -/
theorem abs_det_linearIsometryEquiv (Q : V d ≃ₗᵢ[ℝ] V d) :
    |LinearMap.det (Q.toLinearEquiv : V d →ₗ[ℝ] V d)| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b (Q.toLinearEquiv : V d →ₗ[ℝ] V d)
  have hdet_eq : LinearMap.det (Q.toLinearEquiv : V d →ₗ[ℝ] V d) = M.det := by
    rw [LinearMap.det_toMatrix b]
  have horth : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∀ k l : Fin d, M l k = inner ℝ (Q (axis k)) (axis l) := fun k l => by
      have h1 : M l k = (b.repr (Q (b k))) l := by
        simp [M, LinearMap.toMatrix_apply]
      have hbk : b k = axis k := by
        ext r; simp [b, axis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [h1, hbk]
      simp [b, axis, EuclideanSpace.inner_single_right]
    have hsum : ∑ l : Fin d, M.transpose i l * M l j = inner ℝ (Q (axis i)) (Q (axis j)) := by
      have h1 : inner ℝ (Q (axis i)) (Q (axis j)) = ∑ l : Fin d, (Q (axis i)) l * (Q (axis j)) l := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.transpose_apply, hcol i l, hcol j l]
      simp [axis, EuclideanSpace.inner_single_right]
    rw [hsum, Q.inner_map_map]
    simp only [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.transpose.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [horth]
      _ = 1 := Matrix.det_one
  rw [hdet_eq]
  have habs2 : |M.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using habs2)

/-- Orthogonal pullback preserves `schwartzL2 k` with factor `(1 + d)^k`. -/
theorem schwartzL2_compLIE_le (Q : V d ≃ₗᵢ[ℝ] V d) (k : ℕ) (F : 𝓢(V d, ℂ)) :
    schwartzL2 k (compLIE Q F) ≤ (1 + (d : ℝ)) ^ k * schwartzL2 k F := by
  have h := schwartzL2_compCLE Q.symm.toContinuousLinearEquiv k F
  have hdet : Real.sqrt |(LinearMap.det (Q.symm.toContinuousLinearEquiv.toLinearEquiv : V d →ₗ[ℝ] V d))⁻¹| = 1 := by
    have hle : (Q.symm.toContinuousLinearEquiv.toLinearEquiv : V d →ₗ[ℝ] V d) = (Q.symm.toLinearEquiv : V d →ₗ[ℝ] V d) := rfl
    rw [hle, abs_inv, abs_det_linearIsometryEquiv Q.symm, inv_one, Real.sqrt_one]
  have hR : max ‖(Q.symm.toContinuousLinearEquiv : V d →L[ℝ] V d)‖
      ‖(Q.symm.toContinuousLinearEquiv.symm : V d →L[ℝ] V d)‖ ≤ 1 := by
    refine max_le ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact (Q.symm.norm_map x).le
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact (Q.norm_map x).le
  refine h.trans ?_
  rw [hdet, one_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (schwartzL2_nonneg k F)
  nlinarith

theorem gradedNorm_compLIE_le (Q : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (K m₀ A_K : ℕ)
    (F : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) :
    gradedNorm K m₀ A_K (fun j => compLIE Q (F j)) ≤
      (1 + (n + 1 : ℝ)) ^ (m₀ + K * A_K) * gradedNorm K m₀ A_K F := by
  unfold gradedNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (schwartzL2_compLIE_le Q _ (F j)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (schwartzL2_nonneg _ _)
  have h1 : (1 : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hpow := pow_le_pow_right₀ h1 (Nat.add_le_add_left (Nat.mul_le_mul_right A_K (Nat.sub_le K j.1)) m₀)
  simpa only [Nat.cast_add, Nat.cast_one] using hpow

/-- General `r ≤ 2` chain rule bound for `f ∘ g` with `ContDiff ℝ 2 f` and `ContDiff ℝ 2 g`. -/
theorem norm_iteratedFDeriv_comp_C2_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℂ} {g : E → F} {x : E} {M D1 D2 : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hM : 0 ≤ M) (hD1 : 0 ≤ D1) (_hD2 : 0 ≤ D2)
    (hf_b : ∀ r ≤ 2, ‖iteratedFDeriv ℝ r f (g x)‖ ≤ M)
    (hg1 : ‖fderiv ℝ g x‖ ≤ D1) (hg2 : ‖iteratedFDeriv ℝ 2 g x‖ ≤ D2) :
    ∀ r ≤ 2, ‖iteratedFDeriv ℝ r (fun u => f (g u)) x‖ ≤ max 1 (max D1 (D2 + D1 ^ 2)) * M := by
  intro r hr
  have hf0 : ‖f (g x)‖ ≤ M := by simpa [norm_iteratedFDeriv_zero] using hf_b 0 (by omega)
  have hf1 : ‖fderiv ℝ f (g x)‖ ≤ M := by simpa [norm_iteratedFDeriv_one] using hf_b 1 (by omega)
  have hf2 : ‖fderiv ℝ (fderiv ℝ f) (g x)‖ ≤ M := by
    have h := hf_b 2 le_rfl
    rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  have hg2' : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ D2 := by
    rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hg2
  interval_cases r
  · rw [norm_iteratedFDeriv_zero]
    calc ‖f (g x)‖ ≤ 1 * M := by rw [one_mul]; exact hf0
      _ ≤ max 1 (max D1 (D2 + D1 ^ 2)) * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · rw [norm_iteratedFDeriv_one]
    have hd : HasFDerivAt (fun u => f (g u)) ((fderiv ℝ f (g x)).comp (fderiv ℝ g x)) x :=
      (hf.differentiable (by norm_num) (g x)).hasFDerivAt.comp x (hg.differentiable (by norm_num) x).hasFDerivAt
    rw [hd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ g x‖ ≤ M * D1 := mul_le_mul hf1 hg1 (norm_nonneg _) hM
      _ = D1 * M := mul_comm _ _
      _ ≤ max 1 (max D1 (D2 + D1 ^ 2)) * M :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hM
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    have hfd_eq : fderiv ℝ (fun u => f (g u)) = fun u => (fderiv ℝ f (g u)).comp (fderiv ℝ g u) :=
      funext fun u => ((hf.differentiable (by norm_num) (g u)).hasFDerivAt.comp u
        (hg.differentiable (by norm_num) u).hasFDerivAt).fderiv
    rw [hfd_eq]
    have h1d : HasFDerivAt (fun u => fderiv ℝ f (g u))
        ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (g x)).hasFDerivAt.comp x
        (hg.differentiable (by norm_num) x).hasFDerivAt
    have h2d : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    rw [(h1d.clm_comp h2d).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₁ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ => ?_
    have happ : ((ContinuousLinearMap.compL ℝ E F ℂ (fderiv ℝ f (g x))).comp (fderiv ℝ (fderiv ℝ g) x) +
        ((ContinuousLinearMap.compL ℝ E F ℂ).flip (fderiv ℝ g x)).comp
          ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x))) z₁ z₂ =
        fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x z₁ z₂) +
          fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x z₁) (fderiv ℝ g x z₂) := rfl
    rw [happ]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x z₁) (fderiv ℝ g x z₂)‖ ≤
        D1 ^ 2 * M * ‖z₁‖ * ‖z₂‖ := by
      have hdz1 := ((fderiv ℝ g x).le_opNorm z₁).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg z₁))
      have hdz2 := ((fderiv ℝ g x).le_opNorm z₂).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg z₂))
      have hstep1 := ((fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x z₁)).le_opNorm (fderiv ℝ g x z₂)).trans
        (mul_le_mul (((fderiv ℝ (fderiv ℝ f) (g x)).le_opNorm _).trans
          (mul_le_mul hf2 hdz1 (norm_nonneg _) hM)) hdz2 (norm_nonneg _) (by positivity))
      exact hstep1.trans_eq (by ring)
    have ht2 : ‖fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x z₁ z₂)‖ ≤ D2 * M * ‖z₁‖ * ‖z₂‖ := by
      have h2 := ((fderiv ℝ (fderiv ℝ g) x z₁).le_opNorm z₂).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ g) x).le_opNorm z₁).trans
          (mul_le_mul_of_nonneg_right hg2' (norm_nonneg z₁))) (norm_nonneg z₂))
      exact (((fderiv ℝ f (g x)).le_opNorm _).trans (mul_le_mul hf1 h2 (norm_nonneg _) hM)).trans_eq (by ring)
    have hsum : D2 * M * ‖z₁‖ * ‖z₂‖ + D1 ^ 2 * M * ‖z₁‖ * ‖z₂‖ = (D2 + D1 ^ 2) * (M * ‖z₁‖ * ‖z₂‖) := by ring
    refine (add_le_add ht2 ht1).trans ?_
    rw [hsum]
    have hcoeff : D2 + D1 ^ 2 ≤ max 1 (max D1 (D2 + D1 ^ 2)) := (le_max_right _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring)

/-! ## Section 2: Exact boundary trace identity for `freeWave` in a `BoundaryChart` -/

/-- Tangential phase + wall normalization prefactor in a `BoundaryChart` — identical for `p` and `reflectLast n p`! -/
def wallChartPrefactor (h : ℝ) (φ : V n → ℝ) (p : V (n + 1)) (w : Wall) (t₀ : ℝ)
    (u : V n) (t : ℝ) : ℂ :=
  let δ : ℝ := Real.sqrt h
  let base : ℂ := ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((inner ℝ (projV (Fin.last n) p) u - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))
  match w with
  | .dirichlet => base
  | .neumann =>
    base * (-Complex.I / (h : ℂ)) * (((Real.sqrt (1 + ‖gradient φ u‖ ^ 2))⁻¹ : ℝ) : ℂ)

theorem wallChartPrefactor_reflectLast (h : ℝ) (φ : V n → ℝ) (p : V (n + 1)) (w : Wall)
    (t₀ : ℝ) (u : V n) (t : ℝ) :
    wallChartPrefactor h φ (reflectLast n p) w t₀ u t = wallChartPrefactor h φ p w t₀ u t := by
  have hproj : projV (Fin.last n) (reflectLast n p) = projV (Fin.last n) p := by
    ext j; simp [projV, reflectLast]
  have hnorm : ‖reflectLast n p‖ = ‖p‖ := (reflectLast n).norm_map p
  unfold wallChartPrefactor
  rw [hproj, hnorm]

/-- Exact time derivative of `wallChartPrefactor`: multiplication by the `u`-independent constant `-i ‖p‖² / h`! -/
theorem hasDerivAt_wallChartPrefactor (h : ℝ) (φ : V n → ℝ) (p : V (n + 1)) (w : Wall)
    (t₀ : ℝ) (u : V n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wallChartPrefactor h φ p w t₀ u s)
      ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * wallChartPrefactor h φ p w t₀ u t) t := by
  have hlin : HasDerivAt (fun s : ℝ => (inner ℝ (projV (Fin.last n) p) u - ‖p‖ ^ 2 * (s - t₀)) / h)
      (-(‖p‖ ^ 2 / h)) t := by
    have h1 := (((hasDerivAt_id t).sub_const t₀).const_mul (‖p‖ ^ 2)).const_sub
      (inner ℝ (projV (Fin.last n) p) u) |>.div_const h
    exact h1.congr_deriv (by ring)
  have hexp : HasDerivAt
      (fun s => Complex.exp (Complex.I * (((inner ℝ (projV (Fin.last n) p) u - ‖p‖ ^ 2 * (s - t₀)) / h : ℝ) : ℂ)))
      ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((inner ℝ (projV (Fin.last n) p) u - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))) t := by
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin).const_mul Complex.I |>.cexp
    refine h2.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Function.comp_apply]; push_cast; ring
  have hbase := hexp.const_mul ((Real.sqrt h ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  cases w with
  | dirichlet =>
    refine hbase.congr_deriv ?_
    unfold wallChartPrefactor; ring
  | neumann =>
    have h3 := (hbase.mul_const (-Complex.I / (h : ℂ))).mul_const
      (((Real.sqrt (1 + ‖gradient φ u‖ ^ 2))⁻¹ : ℝ) : ℂ)
    refine h3.congr_deriv ?_
    unfold wallChartPrefactor; ring

/-- Exact identity matching `wallTraceVal` of `freeWave` in a `BoundaryChart` to `wallChartPrefactor * evalExpr`! -/
theorem wallTraceVal_freeWave_chart {Ω : Set (V (n + 1))} {y : V (n + 1)}
    (ch : BoundaryChart Ω y) {h : ℝ} (hh : 0 < h) (p : V (n + 1)) (t₀ : ℝ)
    (F : 𝓢(V (n + 1), ℂ)) (w : Wall) (t : ℝ) {u : V n} (hu : u ∈ ball (0 : V n) ch.r) :
    let δ : ℝ := Real.sqrt h
    let p_loc : V (n + 1) := ch.Q p
    let F_loc : 𝓢(V (n + 1), ℂ) := compLIE ch.Q F
    wallTraceVal Ω w (freeWave h y p t₀ F t) (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) =
      wallChartPrefactor h ch.φ p_loc w t₀ u t *
        evalExpr ch.φ p_loc (initExpr w p_loc) F_loc δ (δ⁻¹ • u) ((t - t₀) / δ) := by
  intro δ p_loc F_loc
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  let v : V n := δ⁻¹ • u
  let wt : ℝ := (t - t₀) / δ
  let z : V (n + 1) := y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))
  have hδv : δ • v = u := by simp [v, smul_smul, mul_inv_cancel₀ hδ_ne]
  have hδwt : δ * wt = t - t₀ := mul_div_cancel₀ _ hδ_ne
  have hφ_sc : ch.φ u = δ ^ 2 * phiScaled ch.φ δ v := by
    rw [← hδv]
    exact (u_sq_mul_phiScaled ch.hφ_smooth ch.hφ_zero ch.hφ_deriv δ v).symm
  have hZ_eq : δ⁻¹ • (z - y - (2 * (t - t₀)) • p) = ch.Q.symm (Zpu ch.φ p_loc δ v wt) := by
    have h1 : z - y = ch.Q.symm (insertV (Fin.last n) u (ch.φ u)) := by simp [z]
    rw [h1, show p = ch.Q.symm p_loc from (ch.Q.symm_apply_apply p).symm,
      ← map_smul, ← map_sub, ← map_smul]
    congr 1
    ext k
    simp only [Zpu, PiLp.smul_apply, PiLp.sub_apply]
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
    · simp only [insertV_apply_self, hφ_sc, wt, smul_eq_mul]
      field_simp [hδ_ne]
    · simp only [insertV_apply_succAbove, v, wt, PiLp.smul_apply, smul_eq_mul]
      field_simp [hδ_ne]
  have hphase_eq : (inner ℝ p (z - y) - ‖p‖ ^ 2 * (t - t₀)) / h =
      (inner ℝ (projV (Fin.last n) p_loc) u - ‖p_loc‖ ^ 2 * (t - t₀)) / h +
        p_loc (Fin.last n) * phiScaled ch.φ δ v := by
    have hin : inner ℝ p (z - y) = inner ℝ (projV (Fin.last n) p_loc) u + p_loc (Fin.last n) * ch.φ u := by
      have h1 : inner ℝ p (z - y) = inner ℝ p_loc (insertV (Fin.last n) u (ch.φ u)) := by
        rw [← ch.Q.inner_map_map p (z - y)]
        simp [z, p_loc]
      rw [h1, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_castSucc, projV, insertV_apply_self]
      have hins : ∀ x : Fin n, (insertV (Fin.last n) u (ch.φ u)) x.castSucc = u x := fun x => by
        rw [← Fin.succAbove_last, insertV_apply_succAbove]
      simp_rw [hins, Fin.succAbove_last]
      ring
    have hnp : ‖p‖ = ‖p_loc‖ := (ch.Q.norm_map p).symm
    rw [hin, hnp, hφ_sc, ← hδ2]
    field_simp [hδ_ne]
    ring
  have hH_eq : freeEvol (t - t₀) F (ch.Q.symm (Zpu ch.φ p_loc δ v wt)) =
      freeEvol (δ * wt) F_loc (Zpu ch.φ p_loc δ v wt) := by
    rw [hδwt]
    have h := congrFun (congrArg DFunLike.coe (freeEvol_compLIE ch.Q (t - t₀) F)) (Zpu ch.φ p_loc δ v wt)
    exact h.symm
  cases w with
  | dirichlet =>
    change freeWave h y p t₀ F t z = _
    unfold freeWave wallChartPrefactor evalExpr initExpr
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalCoeff, evalDiffOp_id, one_mul]
    rw [show Real.sqrt h = δ from rfl, hZ_eq, hH_eq, hphase_eq]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  | neumann =>
    change fderiv ℝ (freeWave h y p t₀ F t) z (normal Ω z) = _
    let H : 𝓢(V (n + 1), ℂ) := freeEvol (t - t₀) F
    let H_loc : 𝓢(V (n + 1), ℂ) := freeEvol (δ * wt) F_loc
    have hH_loc_eq : H_loc = compLIE ch.Q H := by
      simp only [H_loc, H, F_loc, hδwt, freeEvol_compLIE]
    let Φ : V (n + 1) → ℂ := fun x =>
      Complex.exp (Complex.I * (((inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))
    let c₀ : ℂ := ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
    let Zf : V (n + 1) → V (n + 1) := fun x => δ⁻¹ • (x - y - (2 * (t - t₀)) • p)
    have hfw_eq : freeWave h y p t₀ F t = fun x => (c₀ * Φ x) * H (Zf x) := rfl
    have hΦ_d : HasFDerivAt Φ
        (((Complex.I / (h : ℂ)) * Φ z) • (Complex.ofRealCLM.comp (innerSL ℝ p))) z := by
      have hl : HasFDerivAt (fun x => (inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀)) / h)
          ((h⁻¹ : ℝ) • innerSL ℝ p) z := by
        have hfn : (fun x => (inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀)) / h) =
            fun x => h⁻¹ * (inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀)) := funext fun x => by ring
        rw [hfn]
        have h1 := (((innerSL ℝ p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).sub_const
          (‖p‖ ^ 2 * (t - t₀))).const_mul h⁻¹
        refine h1.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro ξ; simp
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z hl).const_mul Complex.I |>.cexp
      refine h2.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ξ
      change Φ z * (Complex.I * (((h⁻¹ * inner ℝ p ξ : ℝ) : ℂ))) =
        ((Complex.I / (h : ℂ)) * Φ z) * ((inner ℝ p ξ : ℝ) : ℂ)
      push_cast; ring
    have hZf_d : HasFDerivAt Zf (δ⁻¹ • ContinuousLinearMap.id ℝ (V (n + 1))) z := by
      have h1 := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y |>.sub_const ((2 * (t - t₀)) • p)).const_smul δ⁻¹
      exact h1
    have hH_d : HasFDerivAt (fun x => H (Zf x))
        ((fderiv ℝ H (Zf z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V (n + 1)))) z :=
      ((H.smooth ⊤).differentiable (by simp) (Zf z)).hasFDerivAt.comp z hZf_d
    have hprod_d : HasFDerivAt (freeWave h y p t₀ F t)
        ((c₀ * Φ z) • ((fderiv ℝ H (Zf z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V (n + 1)))) +
          H (Zf z) • (c₀ • (((Complex.I / (h : ℂ)) * Φ z) • (Complex.ofRealCLM.comp (innerSL ℝ p))))) z := by
      rw [hfw_eq]
      exact (hΦ_d.const_mul c₀).mul hH_d
    rw [hprod_d.fderiv]
    let ν : V (n + 1) := insertV (Fin.last n) (-gradient ch.φ u) 1
    let invSq : ℝ := (Real.sqrt (1 + ‖gradient ch.φ u‖ ^ 2))⁻¹
    have hQnorm : ch.Q (normal Ω z) = (-invSq) • ν := by
      have h1 := ch.hnormal u hu
      rw [map_neg] at h1
      have h2 := congrArg Neg.neg h1
      simpa [z, ν, invSq, neg_smul] using h2
    have hnorm_eq : normal Ω z = (-invSq) • ch.Q.symm ν := by
      rw [← ch.Q.symm_apply_apply (normal Ω z), hQnorm, map_smul]
    have hgrad_sc : ∀ j : Fin n, gradient ch.φ u j = δ * gradPhiScaledDeriv ch.φ 0 δ v j := fun j => by
      rw [← hδv]
      exact (u_mul_gradPhiScaled ch.hφ_smooth ch.hφ_deriv δ v j).symm
    have hin_p : inner ℝ p (normal Ω z) =
        (-invSq) * (p_loc (Fin.last n) - ∑ j : Fin n, p_loc j.castSucc * (δ * gradPhiScaledDeriv ch.φ 0 δ v j)) := by
      rw [← ch.Q.inner_map_map p (normal Ω z), hQnorm, real_inner_smul_right]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_castSucc, ν, insertV_apply_self, p_loc]
      have hins : ∀ x : Fin n, (insertV (Fin.last n) (-gradient ch.φ u) 1) x.castSucc = -(gradient ch.φ u x) := fun x => by
        rw [← Fin.succAbove_last, insertV_apply_succAbove]; rfl
      simp_rw [hins, hgrad_sc]
      have hneg : ∑ x : Fin n, -(δ * gradPhiScaledDeriv ch.φ 0 δ v x) * (ch.Q p) x.castSucc =
          -(∑ x : Fin n, (ch.Q p) x.castSucc * (δ * gradPhiScaledDeriv ch.φ 0 δ v x)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hneg]; ring
    have hfH_eval : fderiv ℝ H (Zf z) (normal Ω z) =
        ((-invSq : ℝ) : ℂ) * (freeEvol (δ * wt) (coordDeriv (Fin.last n) F_loc) (Zpu ch.φ p_loc δ v wt) -
          ∑ j : Fin n, ((δ * gradPhiScaledDeriv ch.φ 0 δ v j : ℝ) : ℂ) *
            freeEvol (δ * wt) (coordDeriv j.castSucc F_loc) (Zpu ch.φ p_loc δ v wt)) := by
      have hZloc : Zf z = ch.Q.symm (Zpu ch.φ p_loc δ v wt) := hZ_eq
      rw [hZloc, hnorm_eq, map_smul, Complex.real_smul]
      congr 1
      have hcomp_d : fderiv ℝ H (ch.Q.symm (Zpu ch.φ p_loc δ v wt)) (ch.Q.symm ν) =
          fderiv ℝ H_loc (Zpu ch.φ p_loc δ v wt) ν := by
        have hfun : (⇑H_loc : V (n + 1) → ℂ) = fun X => H (ch.Q.symm X) := by
          ext X; rw [hH_loc_eq, compLIE_apply]
        have hd : HasFDerivAt (⇑H_loc)
            ((fderiv ℝ H (ch.Q.symm (Zpu ch.φ p_loc δ v wt))).comp ch.Q.symm.toContinuousLinearMap)
            (Zpu ch.φ p_loc δ v wt) := by
          rw [hfun]
          exact ((H.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp _
            ch.Q.symm.toContinuousLinearMap.hasFDerivAt
        exact (congrArg (fun L => L ν) hd.fderiv).symm
      rw [hcomp_d]
      have hν_exp : ν = axis (Fin.last n) - ∑ j : Fin n, (gradient ch.φ u j) • axis j.castSucc := by
        ext k
        rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
        · simp [ν, axis, insertV_apply_self, EuclideanSpace.single]
        · simp only [ν, insertV_apply_succAbove, PiLp.neg_apply, PiLp.sub_apply,
            axis, EuclideanSpace.single, PiLp.single_apply, Fin.succAbove_ne, ↓reduceIte, zero_sub]
          congr 1
          have hsum_ev : ∀ s : Finset (Fin n),
              (∑ i ∈ s, (gradient ch.φ u i) • axis i.castSucc) ((Fin.last n).succAbove j) =
              ∑ i ∈ s, ((gradient ch.φ u i) • axis i.castSucc) ((Fin.last n).succAbove j) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => simp
          change (gradient ch.φ u) j =
            (∑ i : Fin n, (gradient ch.φ u i) • axis i.castSucc) ((Fin.last n).succAbove j)
          rw [hsum_ev Finset.univ, Finset.sum_eq_single j]
          · simp [axis, EuclideanSpace.single, PiLp.smul_apply, Fin.succAbove_last]
          · intro i _ hij; simp [axis, EuclideanSpace.single, PiLp.smul_apply, Fin.succAbove_last, Fin.castSucc_inj, hij]
          · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hν_exp, map_sub, map_sum]
      have hcd_a : ∀ a : Fin (n + 1),
          fderiv ℝ H_loc (Zpu ch.φ p_loc δ v wt) (axis a) =
            freeEvol (δ * wt) (coordDeriv a F_loc) (Zpu ch.φ p_loc δ v wt) := fun a => by
        rw [← coordDeriv_freeEvol (δ * wt) a F_loc]
        exact (coordDeriv_apply a H_loc _).symm
      rw [hcd_a (Fin.last n)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Complex.real_smul, hcd_a j.castSucc, hgrad_sc j]
    -- Now compare LHS and RHS algebraically!
    have hL : ((c₀ * Φ z) • ((fderiv ℝ H (Zf z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V (n + 1)))) +
          H (Zf z) • (c₀ • (((Complex.I / (h : ℂ)) * Φ z) • (Complex.ofRealCLM.comp (innerSL ℝ p))))) (normal Ω z) =
        c₀ * Φ z * ((δ⁻¹ : ℂ) * fderiv ℝ H (Zf z) (normal Ω z) +
          (Complex.I / (h : ℂ)) * ((inner ℝ p (normal Ω z) : ℝ) : ℂ) * H (Zf z)) := by
      change (c₀ * Φ z) * fderiv ℝ H (Zf z) (δ⁻¹ • normal Ω z) +
        H (Zf z) * (c₀ * (((Complex.I / (h : ℂ)) * Φ z) * ((inner ℝ p (normal Ω z) : ℝ) : ℂ))) = _
      rw [map_smul, Complex.real_smul]
      push_cast
      ring
    rw [hL, hfH_eval, hin_p, show H (Zf z) = freeEvol (δ * wt) F_loc (Zpu ch.φ p_loc δ v wt) by
      dsimp only [H, Zf]; rw [hZ_eq]; exact hH_eq]
    have hΦz : Φ z =
        Complex.exp (Complex.I * (((inner ℝ (projV (Fin.last n) p_loc) u - ‖p_loc‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((p_loc (Fin.last n) * phiScaled ch.φ δ v : ℝ) : ℂ)) := by
      dsimp only [Φ]; rw [hphase_eq]; push_cast; rw [mul_add, Complex.exp_add]
    rw [hΦz]
    unfold wallChartPrefactor evalExpr initExpr
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_map, Function.comp_def, evalCoeff, evalDiffOp_id,
      evalDiffOp_deriv]
    have hfin_sum : ∀ f : Fin n → ℂ, ((List.finRange n).map f).sum = ∑ j : Fin n, f j := fun f => by
      rw [← Fin.sum_univ_def]
    rw [hfin_sum, hfin_sum]
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_ne
    have hhC : (h : ℂ) = (δ : ℂ) ^ 2 := by exact_mod_cast hδ2.symm
    have hsum1 : ∑ j : Fin n, (-(p_loc j.castSucc : ℂ) * ((δ : ℂ) * (gradPhiScaledDeriv ch.φ 0 δ v j : ℂ))) *
        freeEvol (δ * wt) F_loc (Zpu ch.φ p_loc δ v wt) =
        (-(∑ j : Fin n, (p_loc j.castSucc : ℂ) * ((δ : ℂ) * (gradPhiScaledDeriv ch.φ 0 δ v j : ℂ)))) *
          freeEvol (δ * wt) F_loc (Zpu ch.φ p_loc δ v wt) := by
      rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine congrArg (· * _) (Finset.sum_congr rfl fun j _ => by ring)
    have hsum2 : ∑ j : Fin n, (Complex.I * ((δ : ℂ) * ((δ : ℂ) * (gradPhiScaledDeriv ch.φ 0 δ v j : ℂ)))) *
        freeEvol (δ * wt) (coordDeriv j.castSucc F_loc) (Zpu ch.φ p_loc δ v wt) =
        Complex.I * (δ : ℂ) * ∑ j : Fin n, ((δ : ℂ) * (gradPhiScaledDeriv ch.φ 0 δ v j : ℂ)) *
          freeEvol (δ * wt) (coordDeriv j.castSucc F_loc) (Zpu ch.φ p_loc δ v wt) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum1, hsum2, show Real.sqrt h = δ from rfl,
      show (Real.sqrt (1 + ‖gradient ch.φ u‖ ^ 2))⁻¹ = invSq from rfl,
      show δ⁻¹ • u = v from rfl, show (t - t₀) / δ = wt from rfl, ← hδwt, hhC]
    dsimp only [c₀]
    push_cast
    field_simp [hδC]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Factored helper: smoothness and uniform `C^2` bound on `(1 + ‖∇φ‖²)^(-1/2)`. -/
private theorem exists_invSqGrad_C2_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) :
    ∃ C_n : ℝ, 1 ≤ C_n ∧
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
        ContDiff ℝ 2 (fun u : V n => (((Real.sqrt (1 + ‖gradient φ u‖ ^ 2))⁻¹ : ℝ) : ℂ)) ∧
        ∀ r ≤ 2, ∀ u : V n,
          ‖iteratedFDeriv ℝ r (fun x : V n => (((Real.sqrt (1 + ‖gradient φ x‖ ^ 2))⁻¹ : ℝ) : ℂ)) u‖ ≤ C_n := by
  let G1 : ℝ := 1 + B 1 + B 2 + B 3
  let C_n : ℝ := max 1 (6 * G1 ^ 4)
  refine ⟨C_n, le_max_left _ _, fun {φ} hφ hB => ?_⟩
  let s : V n → ℝ := fun x => 1 + ‖gradient φ x‖ ^ 2
  let g : V n → ℝ := fun x => (s x) ^ (-(1 / 2 : ℝ))
  have hg_eq : (fun x : V n => (((Real.sqrt (1 + ‖gradient φ x‖ ^ 2))⁻¹ : ℝ) : ℂ)) =
      fun x => Complex.ofRealCLM (g x) := by
    ext x
    simp only [Complex.ofRealCLM_apply, g, s, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖gradient φ x‖ ^ 2)]
  have hgrad_cd : ContDiff ℝ ∞ (gradient φ) := by
    have heq : gradient φ = fun x => (InnerProductSpace.toDual ℝ (V n)).symm (fderiv ℝ φ x) := by
      ext x; simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (by simp))
  have hs_pos : ∀ x, 1 ≤ s x := fun x => by dsimp only [s]; linarith [sq_nonneg ‖gradient φ x‖]
  have hs_cd : ContDiff ℝ ∞ s := by
    have hs_eq : s = fun x => 1 + inner ℝ (gradient φ x) (gradient φ x) :=
      funext fun x => by simp [s]
    rw [hs_eq]
    exact contDiff_const.add (hgrad_cd.inner ℝ hgrad_cd)
  have hg_cd : ContDiff ℝ ∞ g :=
    hs_cd.rpow_const_of_ne (fun x => (lt_of_lt_of_le zero_lt_one (hs_pos x)).ne')
  rw [hg_eq]
  refine ⟨(Complex.ofRealCLM.contDiff.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
    (hg_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))), fun r hr u => ?_⟩
  have hnorm_ofR : ‖iteratedFDeriv ℝ r (fun x => Complex.ofRealCLM (g x)) u‖ ≤
      ‖iteratedFDeriv ℝ r g u‖ := by
    have h1 := Complex.ofRealCLM.iteratedFDeriv_comp_left (f := g)
      ((hg_cd.of_le (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) (x := u) (i := r) le_rfl
    have hcomp : (fun x => Complex.ofRealCLM (g x)) = Complex.ofRealCLM ∘ g := rfl
    rw [hcomp, h1]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    change ‖((iteratedFDeriv ℝ r g u m : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (iteratedFDeriv ℝ r g u).le_opNorm m
  refine hnorm_ofR.trans ?_
  have hgrad_b : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (gradient φ) x‖ ≤ B (k + 1) := fun k hk x => by
    have heq : gradient φ = (InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearMap ∘ fderiv ℝ φ := by
      ext y; simp [gradient]
    rw [heq, (InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearMap.iteratedFDeriv_comp_left
      (((hφ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) le_rfl]
    have hle : ‖(InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fderiv ℝ φ) x)‖ ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ φ) x‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
      change ‖(InnerProductSpace.toDual ℝ (V n)).symm (iteratedFDeriv ℝ k (fderiv ℝ φ) x m)‖ ≤ _
      rw [(InnerProductSpace.toDual ℝ (V n)).symm.norm_map]
      exact (iteratedFDeriv ℝ k (fderiv ℝ φ) x).le_opNorm m
    refine hle.trans ?_
    have h2 : ‖iteratedFDeriv ℝ k (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ (k + 1) φ x‖ := by
      rw [norm_iteratedFDeriv_fderiv]
    rw [h2]; exact hB (k + 1) x
  have hg0_b : ‖gradient φ u‖ ≤ B 1 := by simpa [norm_iteratedFDeriv_zero] using hgrad_b 0 (by omega) u
  have hg1_b : ‖fderiv ℝ (gradient φ) u‖ ≤ B 2 := by simpa [norm_iteratedFDeriv_one] using hgrad_b 1 (by omega) u
  have hg2_b : ‖fderiv ℝ (fderiv ℝ (gradient φ)) u‖ ≤ B 3 := by
    have h := hgrad_b 2 le_rfl u
    rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  have hs1_eq : ∀ x, fderiv ℝ s x = (2 : ℝ) • ((innerSL ℝ (gradient φ x)).comp (fderiv ℝ (gradient φ) x)) := fun x => by
    have h1 : HasFDerivAt s ((innerSL ℝ (gradient φ x)).comp (fderiv ℝ (gradient φ) x) +
        (innerSL ℝ (gradient φ x)).comp (fderiv ℝ (gradient φ) x)) x := by
      have hin : s = fun y => 1 + inner ℝ (gradient φ y) (gradient φ y) := by
        ext y; simp [s]
      rw [hin]
      have hd := ((hgrad_cd.differentiable (by simp) x).hasFDerivAt).inner ℝ
        ((hgrad_cd.differentiable (by simp) x).hasFDerivAt)
      refine (hd.const_add 1).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      change inner ℝ (gradient φ x) (fderiv ℝ (gradient φ) x v) +
          inner ℝ (fderiv ℝ (gradient φ) x v) (gradient φ x) =
        inner ℝ (gradient φ x) (fderiv ℝ (gradient φ) x v) +
          inner ℝ (gradient φ x) (fderiv ℝ (gradient φ) x v)
      rw [real_inner_comm (fderiv ℝ (gradient φ) x v)]
    rw [h1.fderiv, two_smul]
  have hs1_b : ‖fderiv ℝ s u‖ ≤ 2 * B 1 * B 2 := by
    rw [hs1_eq u]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)).trans ?_
    have hin_n : ‖innerSL ℝ (gradient φ u)‖ ≤ B 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (hB_nn 1) fun v => ?_
      change ‖inner ℝ (gradient φ u) v‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg0_b (norm_nonneg v))
    have hmul := mul_le_mul hin_n hg1_b (norm_nonneg _) (hB_nn 1)
    linarith
  have hs2_b : ‖fderiv ℝ (fderiv ℝ s) u‖ ≤ 2 * (B 2 ^ 2 + B 1 * B 3) := by
    rw [funext hs1_eq]
    have h1 : HasFDerivAt (fun x => innerSL ℝ (gradient φ x))
        ((innerSL ℝ (E := V n)).comp (fderiv ℝ (gradient φ) u)) u :=
      (innerSL ℝ (E := V n)).hasFDerivAt.comp u (hgrad_cd.differentiable (by simp) u).hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ (gradient φ)) (fderiv ℝ (fderiv ℝ (gradient φ)) u) u :=
      ((hgrad_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) u).hasFDerivAt
    change ‖fderiv ℝ ((2 : ℝ) • fun x => (innerSL ℝ (gradient φ x)).comp (fderiv ℝ (gradient φ) x)) u‖ ≤ _
    rw [((h1.clm_comp h2).const_smul (2 : ℝ)).fderiv]
    have hBs : 0 ≤ 2 * (B 2 ^ 2 + B 1 * B 3) :=
      mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (mul_nonneg (hB_nn 1) (hB_nn 3)))
    refine ContinuousLinearMap.opNorm_le_bound _ hBs fun z₁ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBs (norm_nonneg z₁)) fun z₂ => ?_
    change ‖(2 : ℝ) * (inner ℝ (gradient φ u) (fderiv ℝ (fderiv ℝ (gradient φ)) u z₁ z₂) +
        inner ℝ (fderiv ℝ (gradient φ) u z₁) (fderiv ℝ (gradient φ) u z₂))‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
    have ha : ‖inner ℝ (fderiv ℝ (gradient φ) u z₁) (fderiv ℝ (gradient φ) u z₂)‖ ≤ B 2 ^ 2 * ‖z₁‖ * ‖z₂‖ := by
      rw [Real.norm_eq_abs]
      have hd1 := ((fderiv ℝ (gradient φ) u).le_opNorm z₁).trans (mul_le_mul_of_nonneg_right hg1_b (norm_nonneg z₁))
      have hd2 := ((fderiv ℝ (gradient φ) u).le_opNorm z₂).trans (mul_le_mul_of_nonneg_right hg1_b (norm_nonneg z₂))
      exact ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hd1 hd2 (norm_nonneg _) (mul_nonneg (hB_nn 2) (norm_nonneg z₁)))).trans_eq (by ring)
    have hb : ‖inner ℝ (gradient φ u) (fderiv ℝ (fderiv ℝ (gradient φ)) u z₁ z₂)‖ ≤ B 1 * B 3 * ‖z₁‖ * ‖z₂‖ := by
      rw [Real.norm_eq_abs]
      have hd2 := ((fderiv ℝ (fderiv ℝ (gradient φ)) u z₁).le_opNorm z₂).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ (gradient φ)) u).le_opNorm z₁).trans
          (mul_le_mul_of_nonneg_right hg2_b (norm_nonneg z₁))) (norm_nonneg z₂))
      exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul hg0_b hd2 (norm_nonneg _) (hB_nn 1))).trans_eq (by ring)
    linarith only [ha, hb]
  have hpow_le1 : ∀ p : ℝ, p ≤ 0 → (s u) ^ p ≤ 1 := fun p hp =>
    Real.rpow_le_one_of_one_le_of_nonpos (hs_pos u) hp
  have hG1_ge : 1 ≤ G1 := by dsimp only [G1]; linarith [hB_nn 1, hB_nn 2, hB_nn 3]
  have hB1_le : B 1 ≤ G1 := by dsimp only [G1]; linarith [hB_nn 2, hB_nn 3]
  have hB2_le : B 2 ≤ G1 := by dsimp only [G1]; linarith [hB_nn 1, hB_nn 3]
  have hB3_le : B 3 ≤ G1 := by dsimp only [G1]; linarith [hB_nn 1, hB_nn 2]
  have hfd_g : ∀ x, fderiv ℝ g x = ((-(1 / 2 : ℝ)) * (s x) ^ (-(3 / 2 : ℝ))) • fderiv ℝ s x := fun x => by
    have hpos : s x ≠ 0 := (lt_of_lt_of_le zero_lt_one (hs_pos x)).ne'
    have hd1 : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) ((-(1 / 2 : ℝ)) * (s x) ^ (-(1 / 2 : ℝ) - 1)) (s x) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos)
    have h2 := hd1.comp_hasFDerivAt x (hs_cd.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ ((fun y : ℝ => y ^ (-(1 / 2 : ℝ))) ∘ s) x = _
    rw [h2.fderiv]
    norm_num
  interval_cases r
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs_pos u]) _)]
    exact (hpow_le1 (-(1 / 2 : ℝ)) (by norm_num)).trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one, hfd_g u]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hs_pos u]) _)]
    have hp1 : (s u) ^ (-(3 / 2 : ℝ)) ≤ 1 := hpow_le1 _ (by norm_num)
    have hs1' : ‖fderiv ℝ s u‖ ≤ 2 * G1 ^ 2 := hs1_b.trans (by nlinarith [hB_nn 1, hB_nn 2])
    have hG4 : G1 ^ 2 ≤ G1 ^ 4 := pow_le_pow_right₀ hG1_ge (by norm_num)
    have hC_ge : 6 * G1 ^ 4 ≤ C_n := le_max_right _ _
    have h12 : (1 / 2 : ℝ) * (s u) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by linarith only [hp1]
    exact (mul_le_mul h12 hs1' (norm_nonneg _) (by norm_num)).trans (by linarith only [hG4, hC_ge, sq_nonneg (G1 ^ 2)])
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, funext hfd_g]
    have hpos : s u ≠ 0 := (lt_of_lt_of_le zero_lt_one (hs_pos u)).ne'
    have hc_d : HasFDerivAt (fun x => (-(1 / 2 : ℝ)) * (s x) ^ (-(3 / 2 : ℝ)))
        (((3 / 4 : ℝ) * (s u) ^ (-(5 / 2 : ℝ))) • fderiv ℝ s u) u := by
      have hd1 : HasDerivAt (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) ((-(3 / 2 : ℝ)) * (s u) ^ (-(3 / 2 : ℝ) - 1)) (s u) :=
        Real.hasDerivAt_rpow_const (Or.inl hpos)
      have h2 := (hd1.comp_hasFDerivAt u (hs_cd.differentiable (by simp) u).hasFDerivAt).const_mul (-(1 / 2 : ℝ))
      refine h2.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      change -(1 / 2 : ℝ) * ((-(3 / 2 : ℝ) * s u ^ (-(3 / 2 : ℝ) - 1)) * fderiv ℝ s u v) =
        ((3 / 4 : ℝ) * s u ^ (-(5 / 2 : ℝ))) * fderiv ℝ s u v
      rw [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num]; ring
    have hsd2 : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) u) u :=
      ((hs_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) u).hasFDerivAt
    change ‖fderiv ℝ ((fun x => (-(1 / 2 : ℝ)) * (s x) ^ (-(3 / 2 : ℝ))) • fderiv ℝ s) u‖ ≤ C_n
    rw [(hc_d.smul hsd2).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₁ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ => ?_
    change ‖((-(1 / 2 : ℝ)) * (s u) ^ (-(3 / 2 : ℝ))) * fderiv ℝ (fderiv ℝ s) u z₁ z₂ +
      (((3 / 4 : ℝ) * (s u) ^ (-(5 / 2 : ℝ))) * fderiv ℝ s u z₁) * fderiv ℝ s u z₂‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have hp3 : (s u) ^ (-(3 / 2 : ℝ)) ≤ 1 := hpow_le1 _ (by norm_num)
    have hp5 : (s u) ^ (-(5 / 2 : ℝ)) ≤ 1 := hpow_le1 _ (by norm_num)
    have hp3_nn : 0 ≤ (s u) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs_pos u]) _
    have hp5_nn : 0 ≤ (s u) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs_pos u]) _
    have ht1 : ‖((-(1 / 2 : ℝ)) * (s u) ^ (-(3 / 2 : ℝ))) * fderiv ℝ (fderiv ℝ s) u z₁ z₂‖ ≤
        2 * G1 ^ 2 * ‖z₁‖ * ‖z₂‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hp3_nn]
      have h2 := ((fderiv ℝ (fderiv ℝ s) u z₁).le_opNorm z₂).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ s) u).le_opNorm z₁).trans
          (mul_le_mul_of_nonneg_right hs2_b (norm_nonneg z₁))) (norm_nonneg z₂))
      have hsb : 2 * (B 2 ^ 2 + B 1 * B 3) ≤ 4 * G1 ^ 2 := by nlinarith [hB_nn 1, hB_nn 2, hB_nn 3]
      have h2' : ‖fderiv ℝ (fderiv ℝ s) u z₁ z₂‖ ≤ 4 * G1 ^ 2 * ‖z₁‖ * ‖z₂‖ :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsb (norm_nonneg z₁)) (norm_nonneg z₂))
      have h12 : (1 / 2 : ℝ) * (s u) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by linarith only [hp3]
      exact (mul_le_mul h12 h2' (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have ht2 : ‖(((3 / 4 : ℝ) * (s u) ^ (-(5 / 2 : ℝ))) * fderiv ℝ s u z₁) * fderiv ℝ s u z₂‖ ≤
        3 * G1 ^ 4 * ‖z₁‖ * ‖z₂‖ := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
        abs_of_nonneg hp5_nn]
      have hs1' : ‖fderiv ℝ s u‖ ≤ 2 * G1 ^ 2 := hs1_b.trans (by nlinarith [hB_nn 1, hB_nn 2])
      have hd1 := ((fderiv ℝ s u).le_opNorm z₁).trans (mul_le_mul_of_nonneg_right hs1' (norm_nonneg z₁))
      have hd2 := ((fderiv ℝ s u).le_opNorm z₂).trans (mul_le_mul_of_nonneg_right hs1' (norm_nonneg z₂))
      have hmul := mul_le_mul hd1 hd2 (norm_nonneg _) (by positivity)
      have hprod : ((3 / 4 : ℝ) * (s u) ^ (-(5 / 2 : ℝ))) * (‖fderiv ℝ s u z₁‖ * ‖fderiv ℝ s u z₂‖) ≤
          (3 / 4 : ℝ) * (4 * G1 ^ 4 * ‖z₁‖ * ‖z₂‖) :=
        mul_le_mul (by linarith only [hp5]) (hmul.trans_eq (by ring)) (by positivity) (by norm_num)
      linarith only [hprod]
    have hG4 : G1 ^ 2 ≤ G1 ^ 4 := pow_le_pow_right₀ hG1_ge (by norm_num)
    have hC_ge : 6 * G1 ^ 4 ≤ C_n := le_max_right _ _
    have hz_nn : 0 ≤ ‖z₁‖ * ‖z₂‖ := mul_nonneg (norm_nonneg z₁) (norm_nonneg z₂)
    have hcoeff : 2 * G1 ^ 2 + 3 * G1 ^ 4 ≤ C_n := by linarith only [hG4, hC_ge, sq_nonneg (G1 ^ 2)]
    have hsum := add_le_add ht1 ht2
    have hmul := mul_le_mul_of_nonneg_right hcoeff hz_nn
    have hdist : (2 * G1 ^ 2 + 3 * G1 ^ 4) * (‖z₁‖ * ‖z₂‖) =
        2 * G1 ^ 2 * ‖z₁‖ * ‖z₂‖ + 3 * G1 ^ 4 * ‖z₁‖ * ‖z₂‖ := by ring
    have hmul' : C_n * (‖z₁‖ * ‖z₂‖) = C_n * ‖z₁‖ * ‖z₂‖ := by ring
    exact hsum.trans (by rw [← hdist, ← hmul']; exact hmul)

/-- Uniform `C^2_u` bound on `wallChartPrefactor h φ p w t₀ u t` for `‖p‖ ≤ 2`, `0 < h ≤ 1`, and `‖D^m φ‖ ≤ B m`. -/
theorem exists_wallChartPrefactor_C2u_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) :
    ∃ C_pref : ℝ, 1 ≤ C_pref ∧
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      ∀ {p : V (n + 1)} {h : ℝ}, ‖p‖ ≤ 2 → 0 < h → h ≤ 1 →
      ∀ (w : Wall) (t₀ t : ℝ),
        ContDiff ℝ 2 (fun u : V n => wallChartPrefactor h φ p w t₀ u t) ∧
        ∀ r ≤ 2, ∀ u : V n,
          ‖iteratedFDeriv ℝ r (fun x : V n => wallChartPrefactor h φ p w t₀ x t) u‖ ≤
            C_pref * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) := by
  obtain ⟨C_n, hCn, hinvSq⟩ := exists_invSqGrad_C2_bound (n := n) B hB_nn
  refine ⟨16 * C_n, by linarith, fun {φ} hφ hB {p h} hp hh hh1 w t₀ t => ?_⟩
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  -- Bound C^2 of exp(i (⟨p', u⟩ - ‖p‖²(t - t₀)) / h)
  let q : V n := projV (Fin.last n) p
  have hq_le : ‖q‖ ≤ 2 := (norm_projLastCLM_le n p).trans hp
  let E : V n → ℂ := fun u =>
    Complex.exp (Complex.I * (((inner ℝ q u - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))
  have hE_cd : ContDiff ℝ ∞ E :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((((innerSL ℝ q).contDiff).sub contDiff_const).div_const h))).cexp
  let Lq : V n →L[ℝ] ℂ := (Complex.I / (h : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ q))
  have hE_d1 : ∀ u, fderiv ℝ E u = E u • Lq := fun u => by
    have hl : HasFDerivAt (fun x => (inner ℝ q x - ‖p‖ ^ 2 * (t - t₀)) / h)
        ((h⁻¹ : ℝ) • innerSL ℝ q) u := by
      have hfn : (fun x => (inner ℝ q x - ‖p‖ ^ 2 * (t - t₀)) / h) =
          fun x => h⁻¹ * (inner ℝ q x - ‖p‖ ^ 2 * (t - t₀)) := funext fun x => by ring
      rw [hfn]
      have h1 := (((innerSL ℝ q).hasFDerivAt (x := u)).sub_const (‖p‖ ^ 2 * (t - t₀))).const_mul h⁻¹
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp
    have h2 : HasFDerivAt E (E u • Lq) u := by
      have hbase := (Complex.ofRealCLM.hasFDerivAt.comp u hl).const_mul Complex.I |>.cexp
      refine hbase.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      change E u * (Complex.I * (((h⁻¹ * inner ℝ q v : ℝ) : ℂ))) =
        E u * ((Complex.I / (h : ℂ)) * ((inner ℝ q v : ℝ) : ℂ))
      push_cast; ring
    exact h2.fderiv
  have hE_norm : ∀ u, ‖E u‖ = 1 := fun u => by
    dsimp only [E]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hLq_norm : ‖Lq‖ ≤ 2 / h := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    change ‖(Complex.I / (h : ℂ)) * ((inner ℝ q v : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Real.norm_eq_abs]
    have h1 := (abs_real_inner_le_norm q v).trans (mul_le_mul_of_nonneg_right hq_le (norm_nonneg v))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
    simpa [div_eq_inv_mul, mul_assoc] using h2
  have hE_b : ∀ r ≤ 2, ∀ u, ‖iteratedFDeriv ℝ r E u‖ ≤ 4 / h ^ 2 := fun r hr u => by
    interval_cases r
    · rw [norm_iteratedFDeriv_zero, hE_norm u, le_div_iff₀ (sq_pos_of_pos hh)]
      nlinarith
    · rw [norm_iteratedFDeriv_one, hE_d1 u]
      have hsm : ‖E u • Lq‖ ≤ ‖E u‖ * ‖Lq‖ := ContinuousLinearMap.opNorm_smul_le _ _
      refine hsm.trans ?_
      rw [hE_norm u, one_mul]
      refine hLq_norm.trans ?_
      rw [div_le_div_iff₀ hh (sq_pos_of_pos hh)]; nlinarith
    · rw [norm_iteratedFDeriv_two_aux E u, funext hE_d1]
      have hd : HasFDerivAt (fun x => E x • Lq) ((E u • Lq).smulRight Lq) u :=
        ((hE_cd.differentiable (by simp) u).hasFDerivAt.congr_fderiv (hE_d1 u)).smul_const Lq
      rw [hd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₁ => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ => ?_
      change ‖E u * Lq z₁ * Lq z₂‖ ≤ _
      rw [norm_mul, norm_mul, hE_norm u, one_mul]
      have h1 := (Lq.le_opNorm z₁).trans (mul_le_mul_of_nonneg_right hLq_norm (norm_nonneg z₁))
      have h2 := (Lq.le_opNorm z₂).trans (mul_le_mul_of_nonneg_right hLq_norm (norm_nonneg z₂))
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hδ_pow : ∀ k ≤ 6, δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - (k : ℝ)) ≤ δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) := fun k hk => by
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    have : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    linarith
  have hinv_h : h⁻¹ = δ ^ (-(2 : ℝ)) := by
    rw [← hδ2, Real.rpow_neg hδ.le, Real.rpow_two]
  have hinv_h2 : (h ^ 2)⁻¹ = δ ^ (-(4 : ℝ)) := by
    rw [← hδ2, ← pow_mul, Real.rpow_neg hδ.le]; norm_cast
  cases w with
  | dirichlet =>
    have hfun : (fun u : V n => wallChartPrefactor h φ p .dirichlet t₀ u t) =
        ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • E := rfl
    refine ⟨hfun ▸ contDiff_const.smul (hE_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))), fun r hr u => ?_⟩
    rw [hfun, iteratedFDeriv_const_smul_apply ((hE_cd.of_le (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
    refine (mul_le_mul_of_nonneg_left (hE_b r hr u) (Real.rpow_nonneg hδ.le _)).trans ?_
    have heq : δ ^ (-((n + 1 : ℕ) : ℝ) / 2) * (4 / h ^ 2) = 4 * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 4) := by
      rw [show 4 / h ^ 2 = 4 * (h ^ 2)⁻¹ from div_eq_mul_inv _ _, hinv_h2,
        ← mul_assoc, mul_comm _ 4, mul_assoc, ← Real.rpow_add hδ]
      rfl
    rw [heq]
    have h1 := hδ_pow 4 (by norm_num)
    have hnn : 0 ≤ δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) := Real.rpow_nonneg hδ.le _
    nlinarith
  | neumann =>
    obtain ⟨hN_cd, hN_b⟩ := hinvSq hφ hB
    let N : V n → ℂ := fun u => (((Real.sqrt (1 + ‖gradient φ u‖ ^ 2))⁻¹ : ℝ) : ℂ)
    let cN : ℂ := ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I / (h : ℂ))
    have hfun : (fun u : V n => wallChartPrefactor h φ p .neumann t₀ u t) = cN • (fun u => E u * N u) := by
      ext u; simp only [wallChartPrefactor, cN, E, N, Pi.smul_apply, smul_eq_mul, δ, q]; ring
    have hprod_cd : ContDiff ℝ 2 (fun u => E u * N u) := (hE_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mul hN_cd
    refine ⟨hfun ▸ contDiff_const.smul hprod_cd, fun r hr u => ?_⟩
    rw [hfun, iteratedFDeriv_const_smul_apply ((hprod_cd.of_le (by exact_mod_cast hr)).contDiffAt), norm_smul]
    have hcN_n : ‖cN‖ = δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 2) := by
      dsimp only [cN]
      rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _), Real.norm_of_nonneg hh.le, one_div,
        hinv_h, ← Real.rpow_add hδ]
      rfl
    rw [hcN_n]
    have hmul_b : ‖iteratedFDeriv ℝ r (fun x => E x * N x) u‖ ≤ 16 * C_n / h ^ 2 := by
      refine (norm_iteratedFDeriv_mul_le (hE_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hN_cd u (by exact_mod_cast hr)).trans ?_
      have hterm : ∀ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i E u‖ * ‖iteratedFDeriv ℝ (r - i) N u‖ ≤
            (r.choose i : ℝ) * (4 / h ^ 2) * C_n := fun i hi => by
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hE_b i (hir.trans hr) u) (Nat.cast_nonneg _))
          (hN_b (r - i) (by omega) u) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      have h2r : (2 : ℝ) ^ r ≤ 4 := by
        calc (2 : ℝ) ^ r ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hr
          _ = 4 := by norm_num
      have h4C : 0 ≤ (4 / h ^ 2) * C_n := by positivity
      calc (2 : ℝ) ^ r * (4 / h ^ 2) * C_n = (2 : ℝ) ^ r * ((4 / h ^ 2) * C_n) := by ring
        _ ≤ 4 * ((4 / h ^ 2) * C_n) := mul_le_mul_of_nonneg_right h2r h4C
        _ = 16 * C_n / h ^ 2 := by ring
    refine (mul_le_mul_of_nonneg_left hmul_b (Real.rpow_nonneg hδ.le _)).trans ?_
    have heq : δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 2) * (16 * C_n / h ^ 2) =
        16 * C_n * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) := by
      rw [show 16 * C_n / h ^ 2 = 16 * C_n * (h ^ 2)⁻¹ from div_eq_mul_inv _ _, hinv_h2]
      calc δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 2) * (16 * C_n * δ ^ (-(4 : ℝ)))
          = 16 * C_n * (δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 2) * δ ^ (-(4 : ℝ))) := by ring
        _ = 16 * C_n * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) := by
            rw [← Real.rpow_add hδ]; congr 2; ring
    exact le_of_eq heq

/-! ## Section 3: Exact `∂_t` of `wallTraceVal (freeWave)` and separated spatial decay -/

/-- Exact spatial coordinate-wise derivative of `freeWave` as a 2-term linear combination of `freeWave`s! -/
theorem partialAt_freeWave {h : ℝ} (_hh : 0 < h) (y p : V (n + 1)) (t₀ : ℝ)
    (F : 𝓢(V (n + 1), ℂ)) (t : ℝ) (i : Fin (n + 1)) (x : V (n + 1)) :
    partialAt i (freeWave h y p t₀ F t) x =
      (Complex.I * ((p i / h : ℝ) : ℂ)) * freeWave h y p t₀ F t x +
        (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv i F) t x := by
  let δ : ℝ := Real.sqrt h
  let H : 𝓢(V (n + 1), ℂ) := freeEvol (t - t₀) F
  let c₀ : ℂ := ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  let Φ : V (n + 1) → ℂ := fun z =>
    Complex.exp (Complex.I * (((inner ℝ p (z - y) - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))
  let Zf : V (n + 1) → V (n + 1) := fun z => δ⁻¹ • (z - y - (2 * (t - t₀)) • p)
  have hΦ_d : HasFDerivAt Φ
      (((Complex.I / (h : ℂ)) * Φ x) • (Complex.ofRealCLM.comp (innerSL ℝ p))) x := by
    have hl : HasFDerivAt (fun z => (inner ℝ p (z - y) - ‖p‖ ^ 2 * (t - t₀)) / h)
        ((h⁻¹ : ℝ) • innerSL ℝ p) x := by
      have hfn : (fun z => (inner ℝ p (z - y) - ‖p‖ ^ 2 * (t - t₀)) / h) =
          fun z => h⁻¹ * (inner ℝ p (z - y) - ‖p‖ ^ 2 * (t - t₀)) := funext fun z => by ring
      rw [hfn]
      have h1 := (((innerSL ℝ p).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).sub_const
        (‖p‖ ^ 2 * (t - t₀))).const_mul h⁻¹
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x hl).const_mul Complex.I |>.cexp
    refine h2.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    change Φ x * (Complex.I * (((h⁻¹ * inner ℝ p v : ℝ) : ℂ))) =
      ((Complex.I / (h : ℂ)) * Φ x) * ((inner ℝ p v : ℝ) : ℂ)
    push_cast; ring
  have hH_d : HasFDerivAt (fun z => H (Zf z))
      ((fderiv ℝ H (Zf x)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V (n + 1)))) x :=
    ((H.smooth ⊤).differentiable (by simp) (Zf x)).hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const y |>.sub_const ((2 * (t - t₀)) • p)).const_smul δ⁻¹)
  have hprod : HasFDerivAt (freeWave h y p t₀ F t)
      ((c₀ * Φ x) • ((fderiv ℝ H (Zf x)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V (n + 1)))) +
        H (Zf x) • (c₀ • (((Complex.I / (h : ℂ)) * Φ x) • (Complex.ofRealCLM.comp (innerSL ℝ p))))) x :=
    (hΦ_d.const_mul c₀).mul hH_d
  unfold partialAt
  rw [hprod.fderiv]
  change (c₀ * Φ x) * fderiv ℝ H (Zf x) (δ⁻¹ • axis i) +
    H (Zf x) * (c₀ * (((Complex.I / (h : ℂ)) * Φ x) * ((inner ℝ p (axis i) : ℝ) : ℂ))) = _
  rw [map_smul, Complex.real_smul]
  have hin : inner ℝ p (axis i) = p i := by simp [axis, EuclideanSpace.inner_single_right]
  have hcd : fderiv ℝ H (Zf x) (axis i) = freeEvol (t - t₀) (coordDeriv i F) (Zf x) := by
    rw [← coordDeriv_freeEvol (t - t₀) i F]; exact (coordDeriv_apply i H (Zf x)).symm
  rw [hin, hcd]
  have hfw1 : freeWave h y p t₀ F t x = c₀ * Φ x * H (Zf x) := rfl
  have hfw2 : freeWave h y p t₀ (coordDeriv i F) t x = c₀ * Φ x * freeEvol (t - t₀) (coordDeriv i F) (Zf x) := rfl
  rw [hfw1, hfw2]
  dsimp only [δ]
  push_cast
  ring

/-- Exact `i h Δ (freeWave)` as a linear combination of `freeWave`s with profiles `F`, `∂_i F`, `∂_i² F`! -/
theorem mul_lap_freeWave {h : ℝ} (hh : 0 < h) (y p : V (n + 1)) (t₀ : ℝ)
    (F : 𝓢(V (n + 1), ℂ)) (t : ℝ) (x : V (n + 1)) :
    Complex.I * (h : ℂ) * lap (freeWave h y p t₀ F t) x =
      (-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h y p t₀ F t x +
        (-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ∑ i : Fin (n + 1), (p i : ℂ) * freeWave h y p t₀ (coordDeriv i F) t x +
        Complex.I * ∑ i : Fin (n + 1), freeWave h y p t₀ (coordDeriv i (coordDeriv i F)) t x := by
  have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hδ2 : (Real.sqrt h : ℂ) ^ 2 = (h : ℂ) := by exact_mod_cast Real.sq_sqrt hh.le
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hδC : (Real.sqrt h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hlap_eq : lap (freeWave h y p t₀ F t) x =
      ∑ i : Fin (n + 1), partialAt i (partialAt i (freeWave h y p t₀ F t)) x := by
    unfold lap
    refine Finset.sum_congr rfl fun i _ => ?_
    exact coordJet_two_eq (freeWave_contDiff_space h y p t₀ F t) x i
  have hterm : ∀ i : Fin (n + 1), partialAt i (partialAt i (freeWave h y p t₀ F t)) x =
      (-((p i ^ 2 / h ^ 2 : ℝ) : ℂ)) * freeWave h y p t₀ F t x +
        (2 * Complex.I * ((p i / (h * Real.sqrt h) : ℝ) : ℂ)) * freeWave h y p t₀ (coordDeriv i F) t x +
        ((h⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv i (coordDeriv i F)) t x := fun i => by
    have hfun : partialAt i (freeWave h y p t₀ F t) =
        fun z => (Complex.I * ((p i / h : ℝ) : ℂ)) * freeWave h y p t₀ F t z +
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv i F) t z :=
      funext (partialAt_freeWave hh y p t₀ F t i)
    rw [hfun]
    have hd1 := ((freeWave_contDiff_space h y p t₀ F t).differentiable (by simp) x).hasFDerivAt.const_mul
      (Complex.I * ((p i / h : ℝ) : ℂ))
    have hd2 := ((freeWave_contDiff_space h y p t₀ (coordDeriv i F) t).differentiable (by simp) x).hasFDerivAt.const_mul
      (((Real.sqrt h)⁻¹ : ℝ) : ℂ)
    have hsum_d : HasFDerivAt (fun z => (Complex.I * ((p i / h : ℝ) : ℂ)) * freeWave h y p t₀ F t z +
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv i F) t z)
        ((Complex.I * ((p i / h : ℝ) : ℂ)) • fderiv ℝ (freeWave h y p t₀ F t) x +
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) • fderiv ℝ (freeWave h y p t₀ (coordDeriv i F) t) x) x :=
      hd1.add hd2
    unfold partialAt
    rw [hsum_d.fderiv]
    simp only [clm_add_apply, clm_smul_apply, smul_eq_mul]
    change (Complex.I * ((p i / h : ℝ) : ℂ)) * partialAt i (freeWave h y p t₀ F t) x +
      (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * partialAt i (freeWave h y p t₀ (coordDeriv i F) t) x = _
    rw [partialAt_freeWave hh y p t₀ F t i x, partialAt_freeWave hh y p t₀ (coordDeriv i F) t i x]
    push_cast
    rw [← hδ2]
    field_simp [hδC]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hlap_eq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hnorm_sq : (∑ i : Fin (n + 1), -((p i ^ 2 / h ^ 2 : ℝ) : ℂ)) = -((‖p‖ ^ 2 / h ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hnorm_sq]
  have hmid : (∑ i : Fin (n + 1), 2 * Complex.I * ((p i / (h * Real.sqrt h) : ℝ) : ℂ) *
        freeWave h y p t₀ (coordDeriv i F) t x) =
      (2 * Complex.I / ((h : ℂ) * (Real.sqrt h : ℂ))) *
        ∑ i : Fin (n + 1), (p i : ℂ) * freeWave h y p t₀ (coordDeriv i F) t x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hmid]
  push_cast
  field_simp [hhC, hδC]
  ring_nf; rw [Complex.I_sq]; ring

/-- `∂_t` commutes with `wallTraceVal Ω w` on EVERY `freeWave` at EVERY `y ∈ V (n + 1)`! -/
theorem hasDerivAt_wallTraceVal_freeWave (Ω : Set (V (n + 1))) (w : Wall) {h : ℝ} (hh : 0 < h)
    (y₀ p : V (n + 1)) (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (t : ℝ) (y : V (n + 1)) :
    HasDerivAt (fun s : ℝ => wallTraceVal Ω w (freeWave h y₀ p t₀ F s) y)
      (wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x) y) t := by
  cases w with
  | dirichlet =>
    exact hasDerivAt_freeWave hh y₀ p t₀ F t y
  | neumann =>
    change HasDerivAt (fun s => fderiv ℝ (freeWave h y₀ p t₀ F s) y (normal Ω y))
      (fderiv ℝ (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x) y (normal Ω y)) t
    have hnv : normal Ω y = ∑ i : Fin (n + 1), (normal Ω y i) • axis i := by
      ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
    have hlhs : (fun s => fderiv ℝ (freeWave h y₀ p t₀ F s) y (normal Ω y)) =
        fun s => ∑ i : Fin (n + 1), ((normal Ω y i : ℝ) : ℂ) * partialAt i (freeWave h y₀ p t₀ F s) y := by
      ext s
      conv_lhs => rw [hnv, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]; rfl
    have hrhs_fun : (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x) =
        fun x => (-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h y₀ p t₀ F t x +
          (-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ∑ i : Fin (n + 1), (p i : ℂ) * freeWave h y₀ p t₀ (coordDeriv i F) t x +
          Complex.I * ∑ i : Fin (n + 1), freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t x :=
      funext (mul_lap_freeWave hh y₀ p t₀ F t)
    have hd_part : ∀ i : Fin (n + 1), HasDerivAt (fun s => partialAt i (freeWave h y₀ p t₀ F s) y)
        (partialAt i (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x) y) t := fun i => by
      have hfun : (fun s => partialAt i (freeWave h y₀ p t₀ F s) y) =
          fun s => (Complex.I * ((p i / h : ℝ) : ℂ)) * freeWave h y₀ p t₀ F s y +
            (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y₀ p t₀ (coordDeriv i F) s y :=
        funext fun s => partialAt_freeWave hh y₀ p t₀ F s i y
      rw [hfun]
      have hd1 := (hasDerivAt_freeWave hh y₀ p t₀ F t y).const_mul (Complex.I * ((p i / h : ℝ) : ℂ))
      have hd2 := (hasDerivAt_freeWave hh y₀ p t₀ (coordDeriv i F) t y).const_mul (((Real.sqrt h)⁻¹ : ℝ) : ℂ)
      refine (hd1.add hd2).congr_deriv ?_
      rw [hrhs_fun, mul_lap_freeWave hh y₀ p t₀ F t y, mul_lap_freeWave hh y₀ p t₀ (coordDeriv i F) t y]
      have hd_rhs : HasFDerivAt
          (fun x => (-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h y₀ p t₀ F t x +
            (-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ∑ j : Fin (n + 1), (p j : ℂ) * freeWave h y₀ p t₀ (coordDeriv j F) t x +
            Complex.I * ∑ j : Fin (n + 1), freeWave h y₀ p t₀ (coordDeriv j (coordDeriv j F)) t x)
          ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) • fderiv ℝ (freeWave h y₀ p t₀ F t) y +
            (-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) • ∑ j : Fin (n + 1), (p j : ℂ) • fderiv ℝ (freeWave h y₀ p t₀ (coordDeriv j F) t) y +
            Complex.I • ∑ j : Fin (n + 1), fderiv ℝ (freeWave h y₀ p t₀ (coordDeriv j (coordDeriv j F)) t) y) y := by
        have ha := ((freeWave_contDiff_space h y₀ p t₀ F t).differentiable (by simp) y).hasFDerivAt.const_mul
          (-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ))
        have hb := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((freeWave_contDiff_space h y₀ p t₀ (coordDeriv j F) t).differentiable (by simp) y).hasFDerivAt.const_mul (p j : ℂ)).const_mul
          (-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ))
        have hc := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((freeWave_contDiff_space h y₀ p t₀ (coordDeriv j (coordDeriv j F)) t).differentiable (by simp) y).hasFDerivAt).const_mul
          Complex.I
        exact (ha.add hb).add hc
      unfold partialAt
      rw [hd_rhs.fderiv]
      simp only [clm_add_apply, clm_smul_apply, clm_sum_apply, smul_eq_mul]
      change _ = (-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * partialAt i (freeWave h y₀ p t₀ F t) y +
          (-2 * (((Real.sqrt h)⁻¹ : ℝ) : ℂ)) * ∑ j : Fin (n + 1), (p j : ℂ) * partialAt i (freeWave h y₀ p t₀ (coordDeriv j F) t) y +
          Complex.I * ∑ j : Fin (n + 1), partialAt i (freeWave h y₀ p t₀ (coordDeriv j (coordDeriv j F)) t) y
      simp_rw [partialAt_freeWave hh y₀ p t₀ _ t i y]
      have hcomm1 : ∀ j : Fin (n + 1), coordDeriv i (coordDeriv j F) = coordDeriv j (coordDeriv i F) := fun j =>
        coordDeriv_comm i j F
      have hcomm2 : ∀ j : Fin (n + 1), coordDeriv i (coordDeriv j (coordDeriv j F)) =
          coordDeriv j (coordDeriv j (coordDeriv i F)) := fun j => by
        rw [coordDeriv_comm i j (coordDeriv j F), coordDeriv_comm i j F]
      simp_rw [hcomm1, hcomm2, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hre1 : ∑ j : Fin (n + 1), (p j : ℂ) * (Complex.I * ((p i / h : ℝ) : ℂ) * freeWave h y₀ p t₀ (coordDeriv j F) t y) =
          (Complex.I * ((p i / h : ℝ) : ℂ)) * ∑ j : Fin (n + 1), (p j : ℂ) * freeWave h y₀ p t₀ (coordDeriv j F) t y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hre2 : ∑ j : Fin (n + 1), (p j : ℂ) * ((((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y₀ p t₀ (coordDeriv j (coordDeriv i F)) t y) =
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * ∑ j : Fin (n + 1), (p j : ℂ) * freeWave h y₀ p t₀ (coordDeriv j (coordDeriv i F)) t y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hre1, hre2]; ring
    rw [hlhs]
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd_part i).const_mul ((normal Ω y i : ℝ) : ℂ)
    refine hsum_d.congr_deriv ?_
    conv_rhs => rw [hnv, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]; rfl

/-- Pointwise norm bound on a `freeWave` at distance `≥ D` from its classical center `y + 2(t - t₀) p`. -/
theorem freeWave_norm_le_of_dist (m : ℕ) {h : ℝ} (hh : 0 < h) (y p : V d) (t₀ : ℝ)
    (F : 𝓢(V d, ℂ)) (t : ℝ) {x : V d} {D : ℝ} (hD : 0 < D)
    (hdist : D ≤ ‖x - (y + (2 * (t - t₀)) • p)‖) :
    ‖freeWave h y p t₀ F t x‖ ≤
      (1 + (d : ℝ)) ^ m * Real.pi ^ ((d : ℝ) / 2) *
        (Real.sqrt h) ^ (-(d : ℝ) / 2) * (Real.sqrt h / D) ^ m *
        (1 + 2 * |t - t₀|) ^ (m + d) * schwartzL2 (m + d) F := by
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  let Z : V d := δ⁻¹ • (x - y - (2 * (t - t₀)) • p)
  have hZ_norm : D / δ ≤ ‖Z‖ := by
    have h1 : x - y - (2 * (t - t₀)) • p = x - (y + (2 * (t - t₀)) • p) := by abel
    rw [show ‖Z‖ = δ⁻¹ * ‖x - (y + (2 * (t - t₀)) • p)‖ by
      dsimp only [Z]; rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)],
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hδ.le)
  have hZ_ge : D / δ ≤ 1 + ‖Z‖ := by linarith
  have hw := weighted_sup_le_schwartzL2 m (freeEvol (t - t₀) F) Z
  have hpow_pos : 0 < (D / δ) ^ m := pow_pos (div_pos hD hδ) m
  have hF_le : ‖freeEvol (t - t₀) F Z‖ ≤
      (1 + (d : ℝ)) ^ m * Real.pi ^ ((d : ℝ) / 2) * (δ / D) ^ m * schwartzL2 (m + d) (freeEvol (t - t₀) F) := by
    have h1 : (D / δ) ^ m * ‖freeEvol (t - t₀) F Z‖ ≤ (1 + ‖Z‖) ^ m * ‖freeEvol (t - t₀) F Z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos hD hδ).le hZ_ge m) (norm_nonneg _)
    have h2 := (le_div_iff₀' hpow_pos).mpr (h1.trans hw)
    refine h2.trans_eq ?_
    rw [div_eq_mul_inv, ← inv_pow, inv_div]; ring
  have hfw_n : ‖freeWave h y p t₀ F t x‖ = δ ^ (-(d : ℝ) / 2) * ‖freeEvol (t - t₀) F Z‖ := by
    unfold freeWave
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hfw_n]
  refine (mul_le_mul_of_nonneg_left (hF_le.trans (mul_le_mul_of_nonneg_left
    (schwartzL2_freeEvol (m + d) (t - t₀) F) (by positivity))) (Real.rpow_nonneg hδ.le _)).trans_eq ?_
  ring

/-- `C^2` bound on `freeWave` at distance `≥ D` from its classical center (using `partialAt_freeWave`!). -/
theorem freeWave_iteratedFDeriv_le_of_dist (m : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (y : V (n + 1)) {p : V (n + 1)} (hp : ‖p‖ ≤ 2) (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (t : ℝ)
    {x : V (n + 1)} {D : ℝ} (hD : 0 < D) (hdist : D ≤ ‖x - (y + (2 * (t - t₀)) • p)‖) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x‖ ≤
      (4 * (1 + ((n + 1 : ℕ) : ℝ))) ^ (m + 3) * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
        (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (Real.sqrt h / D) ^ m *
        (1 + 2 * |t - t₀|) ^ (m + (n + 1) + 3) * schwartzL2 (m + (n + 1) + 3) F := by
  let d' : ℕ := n + 1
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  have h1t : 1 ≤ 1 + 2 * |t - t₀| := by linarith [abs_nonneg (t - t₀)]
  have hpart_ind : ∀ (k : ℕ) (H : 𝓢(V (n + 1), ℂ)),
      ∀ (I : Fin k → Fin (n + 1)),
        ‖iteratedFDeriv ℝ k (freeWave h y p t₀ H t) x (fun r => axis (I r))‖ ≤
          (3 ^ k) * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
            δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) * (δ / D) ^ m *
            (1 + 2 * |t - t₀|) ^ (m + d' + k) * schwartzL2 (m + d' + k) H := by
    intro k
    induction k with
    | zero =>
      intro H I
      rw [iteratedFDeriv_zero_apply]
      simp only [pow_zero, Nat.cast_zero, mul_zero, sub_zero, add_zero, one_mul]
      exact freeWave_norm_le_of_dist m hh y p t₀ H t hD hdist
    | succ k ih =>
      intro H I
      have hstep_eq : iteratedFDeriv ℝ (k + 1) (freeWave h y p t₀ H t) x (fun r => axis (I r)) =
          iteratedFDeriv ℝ k (partialAt (I (Fin.last k)) (freeWave h y p t₀ H t)) x (fun r => axis (I r.castSucc)) := by
        rw [iteratedFDeriv_succ_apply_right]
        have hcomp : partialAt (I (Fin.last k)) (freeWave h y p t₀ H t) =
            (ContinuousLinearMap.apply ℝ ℂ (axis (I (Fin.last k)))) ∘ fderiv ℝ (freeWave h y p t₀ H t) := rfl
        rw [hcomp, (ContinuousLinearMap.apply ℝ ℂ (axis (I (Fin.last k)))).iteratedFDeriv_comp_left
          (((freeWave_contDiff_space h y p t₀ H t).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).of_le
            (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω)) |>.contDiffAt) le_rfl]
        rfl
      rw [hstep_eq]
      have hfun : partialAt (I (Fin.last k)) (freeWave h y p t₀ H t) =
          (Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)) • freeWave h y p t₀ H t +
            (((Real.sqrt h)⁻¹ : ℝ) : ℂ) • freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t := by
        ext z; exact partialAt_freeWave hh y p t₀ H t (I (Fin.last k)) z
      rw [hfun]
      have hcd1 : ContDiff ℝ k (freeWave h y p t₀ H t) :=
        (freeWave_contDiff_space h y p t₀ H t).of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hcd2 : ContDiff ℝ k (freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) :=
        (freeWave_contDiff_space h y p t₀ (coordDeriv (I (Fin.last k)) H) t).of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hadd : iteratedFDeriv ℝ k ((Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)) • freeWave h y p t₀ H t +
            (((Real.sqrt h)⁻¹ : ℝ) : ℂ) • freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) x =
          iteratedFDeriv ℝ k ((Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)) • freeWave h y p t₀ H t) x +
          iteratedFDeriv ℝ k ((((Real.sqrt h)⁻¹ : ℝ) : ℂ) • freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) x :=
        congrFun (iteratedFDeriv_add
          (hcd1.const_smul (Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)))
          (hcd2.const_smul (((Real.sqrt h)⁻¹ : ℝ) : ℂ))) x
      rw [hadd, add_apply,
        iteratedFDeriv_const_smul_apply hcd1.contDiffAt,
        iteratedFDeriv_const_smul_apply hcd2.contDiffAt,
        smul_apply, smul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have hc1 : ‖Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)‖ ≤ 2 * δ ^ (-(2 : ℝ)) := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hh, ← hδ2, div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg hδ.le]
        have hpi : |p (I (Fin.last k))| ≤ 2 :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (I (Fin.last k)) : |p (I (Fin.last k))| ≤ ‖p‖).trans hp
        exact mul_le_mul_of_nonneg_right hpi (Real.rpow_nonneg hδ.le _)
      have hc2 : ‖(((Real.sqrt h)⁻¹ : ℝ) : ℂ)‖ ≤ δ ^ (-(2 : ℝ)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
      have hb1 := ih H (fun r => I r.castSucc)
      have hb2 := ih (coordDeriv (I (Fin.last k)) H) (fun r => I r.castSucc)
      have hsem1 : schwartzL2 (m + d' + k) H ≤ schwartzL2 (m + d' + (k + 1)) H :=
        schwartzL2_mono (by omega) H
      have hsem2 : schwartzL2 (m + d' + k) (coordDeriv (I (Fin.last k)) H) ≤ schwartzL2 (m + d' + (k + 1)) H :=
        (schwartzL2_coordDeriv_le (m + d' + k) (I (Fin.last k)) H).trans_eq (by rw [show m + d' + k + 1 = m + d' + (k + 1) by omega])
      have ht_mono : (1 + 2 * |t - t₀|) ^ (m + d' + k) ≤ (1 + 2 * |t - t₀|) ^ (m + d' + (k + 1)) :=
        pow_le_pow_right₀ h1t (by omega)
      have hpow_comb : δ ^ (-(2 : ℝ)) * δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) =
          δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hδ]; congr 1; push_cast; ring
      have hA : ‖Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)‖ *
          ‖iteratedFDeriv ℝ k (freeWave h y p t₀ H t) x (fun r => axis (I r.castSucc))‖ ≤
          2 * (3 ^ k) * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
            δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) * (δ / D) ^ m *
            (1 + 2 * |t - t₀|) ^ (m + d' + (k + 1)) * schwartzL2 (m + d' + (k + 1)) H := by
        refine (mul_le_mul hc1 hb1 (norm_nonneg _) (by positivity)).trans ?_
        have hstep : 2 * δ ^ (-(2 : ℝ)) *
            (3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
              δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) * (δ / D) ^ m *
              (1 + 2 * |t - t₀|) ^ (m + d' + k) * schwartzL2 (m + d' + k) H) =
            2 * 3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
              δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) * (δ / D) ^ m *
              ((1 + 2 * |t - t₀|) ^ (m + d' + k) * schwartzL2 (m + d' + k) H) := by
          rw [← hpow_comb]; ring
        rw [hstep, mul_assoc (_ * (δ / D) ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ht_mono hsem1 (schwartzL2_nonneg _ _) (by positivity)) (by positivity)
      have hB : ‖(((Real.sqrt h)⁻¹ : ℝ) : ℂ)‖ *
          ‖iteratedFDeriv ℝ k (freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) x (fun r => axis (I r.castSucc))‖ ≤
          1 * (3 ^ k) * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
            δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) * (δ / D) ^ m *
            (1 + 2 * |t - t₀|) ^ (m + d' + (k + 1)) * schwartzL2 (m + d' + (k + 1)) H := by
        refine (mul_le_mul hc2 hb2 (norm_nonneg _) (by positivity)).trans ?_
        have hstep : δ ^ (-(2 : ℝ)) *
            (3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
              δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) * (δ / D) ^ m *
              (1 + 2 * |t - t₀|) ^ (m + d' + k) * schwartzL2 (m + d' + k) (coordDeriv (I (Fin.last k)) H)) =
            1 * 3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
              δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) * (δ / D) ^ m *
              ((1 + 2 * |t - t₀|) ^ (m + d' + k) * schwartzL2 (m + d' + k) (coordDeriv (I (Fin.last k)) H)) := by
          rw [← hpow_comb]; ring
        rw [hstep, mul_assoc (_ * (δ / D) ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ht_mono hsem2 (schwartzL2_nonneg _ _) (by positivity)) (by positivity)
      refine (add_le_add hA hB).trans_eq ?_
      rw [pow_succ']; ring
  intro k hk
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) fun v => ?_
  have hexp : iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x v =
      ∑ I : Fin k → Fin (n + 1), (∏ r : Fin k, v r (I r)) *
        iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x (fun r => axis (I r)) := by
    have hv_eq : ∀ r : Fin k, v r = ∑ j : Fin (n + 1), v r j • axis j := fun r => by
      ext l; simp [axis, EuclideanSpace.single, Pi.single_apply]
    have hml := (iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x).map_sum_finset
      (fun r j => v r j • axis j) (fun _ => Finset.univ)
    have hfun : (fun r => ∑ j : Fin (n + 1), v r j • axis j) = v := funext fun r => (hv_eq r).symm
    conv_lhs => rw [← hfun, hml]
    rw [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [(iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x).map_smul_univ, Complex.real_smul]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ I : Fin k → Fin (n + 1),
      ‖(∏ r : Fin k, v r (I r)) * iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x (fun r => axis (I r))‖ ≤
        (3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
          δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + d' + 3) * schwartzL2 (m + d' + 3) F) * ∏ r : Fin k, ‖v r‖ := fun I => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    have hv_le : (∏ r : Fin k, |v r (I r)|) ≤ ∏ r : Fin k, ‖v r‖ := by
      gcongr with r _
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (I r)
    have hbase := hpart_ind k F I
    have hδ_le : δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) ≤ δ ^ (-(d' : ℝ) / 2 - 6) := by
      apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      linarith
    have ht_le : (1 + 2 * |t - t₀|) ^ (m + d' + k) ≤ (1 + 2 * |t - t₀|) ^ (m + d' + 3) :=
      pow_le_pow_right₀ h1t (by omega)
    have hs_le : schwartzL2 (m + d' + k) F ≤ schwartzL2 (m + d' + 3) F := schwartzL2_mono (by omega) F
    have hcomb : ‖iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x (fun r => axis (I r))‖ ≤
        3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
          δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + d' + 3) * schwartzL2 (m + d' + 3) F := by
      refine hbase.trans ?_
      have h1 : δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) * (δ / D) ^ m ≤ δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m :=
        mul_le_mul_of_nonneg_right hδ_le (by positivity)
      have h2 := mul_le_mul h1 (mul_le_mul ht_le hs_le (schwartzL2_nonneg _ _) (by positivity))
        (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2))
      linarith
    rw [mul_comm]
    exact mul_le_mul hcomb hv_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (by positivity) (schwartzL2_nonneg _ _))
  refine (Finset.sum_le_sum fun I _ => hterm I).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have hdk : (d' : ℝ) ^ k * (3 ^ k * (1 + (d' : ℝ)) ^ m) ≤ (4 * (1 + (d' : ℝ))) ^ (m + 3) := by
    have h3d : (d' : ℝ) ^ k * 3 ^ k ≤ (4 * (1 + (d' : ℝ))) ^ 3 := by
      calc (d' : ℝ) ^ k * 3 ^ k = (3 * (d' : ℝ)) ^ k := by rw [mul_pow, mul_comm]
        _ ≤ (4 * (1 + (d' : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (4 * (1 + (d' : ℝ))) ^ 3 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d']) hk
    have hm : (1 + (d' : ℝ)) ^ m ≤ (4 * (1 + (d' : ℝ))) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d']) m
    calc (d' : ℝ) ^ k * (3 ^ k * (1 + (d' : ℝ)) ^ m) = ((d' : ℝ) ^ k * 3 ^ k) * (1 + (d' : ℝ)) ^ m := by ring
      _ ≤ (4 * (1 + (d' : ℝ))) ^ 3 * (4 * (1 + (d' : ℝ))) ^ m := mul_le_mul h3d hm (by positivity) (by positivity)
      _ = (4 * (1 + (d' : ℝ))) ^ (m + 3) := by rw [← pow_add, add_comm 3 m]
  have hrest : 0 ≤ Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m *
      (1 + 2 * |t - t₀|) ^ (m + d' + 3) * schwartzL2 (m + d' + 3) F * ∏ r : Fin k, ‖v r‖ :=
    mul_nonneg (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc (d' : ℝ) ^ k *
        (3 ^ k * (1 + (d' : ℝ)) ^ m * Real.pi ^ ((d' : ℝ) / 2) *
          δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + d' + 3) * schwartzL2 (m + d' + 3) F * ∏ r : Fin k, ‖v r‖)
      = ((d' : ℝ) ^ k * (3 ^ k * (1 + (d' : ℝ)) ^ m)) *
        (Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + d' + 3) * schwartzL2 (m + d' + 3) F * ∏ r : Fin k, ‖v r‖) := by ring
    _ ≤ (4 * (1 + (d' : ℝ))) ^ (m + 3) *
        (Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + d' + 3) * schwartzL2 (m + d' + 3) F * ∏ r : Fin k, ‖v r‖) :=
        mul_le_mul_of_nonneg_right hdk hrest
    _ = _ := by ring

/-- Factored helper: smooth collar-cutoff normal field `nv` matching `normal Ω` near `frontier Ω`. -/
private theorem exists_smooth_collar_normal {Ω : Set (V (n + 1))} {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x) :
    ∃ nv : V (n + 1) → V (n + 1), ContDiff ℝ ∞ nv ∧
      ∀ y ∈ frontier Ω, ∀ᶠ x in 𝓝 y, nv x = normal Ω x := by
  let η : V (n + 1) → ℝ := fun x => collarBump r_c hr_c (sd Ω x)
  let nv : V (n + 1) → V (n + 1) := fun x => if |sd Ω x| < r_c then η x • normal Ω x else 0
  have hopen : IsOpen {x : V (n + 1) | |sd Ω x| < r_c} :=
    isOpen_lt (Collar.sd_cont Ω).abs continuous_const
  refine ⟨nv, ?_, fun y hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |sd Ω x| < r_c
    · have hev : nv =ᶠ[𝓝 x] fun z => η z • normal Ω z :=
        Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => by simp [nv, hz]
      have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := hcol x hx.le
      have hη_cd : ContDiffAt ℝ ∞ η x := (collarBump r_c hr_c).contDiff.contDiffAt.comp x hsd_cd
      have hn_cd : ContDiffAt ℝ ∞ (normal Ω) x := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
          (hsd_cd.fderiv_right (by simp))).neg
      exact (hη_cd.smul hn_cd).congr_of_eventuallyEq hev
    · have hgt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
      have hev : nv =ᶠ[𝓝 x] fun _ => (0 : V (n + 1)) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const (Collar.sd_cont Ω).abs).mem_nhds hgt) fun z hz => by
          unfold nv
          split_ifs with hlt
          · have hη0 : η z = 0 := (collarBump r_c hr_c).zero_of_le_dist
              (by rw [Real.dist_eq, sub_zero]; exact hz.le)
            simp [hη0]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hopen4 : IsOpen {x : V (n + 1) | |sd Ω x| < r_c / 4} :=
      isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    filter_upwards [hopen4.mem_nhds (by change |sd Ω y| < r_c / 4; rw [sd_boundary hy, abs_zero]; linarith)] with x hx
    have hlt : |sd Ω x| < r_c := lt_trans hx (by linarith)
    have hη1 : η x = 1 := (collarBump r_c hr_c).one_of_mem_closedBall
      (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hx.le)
    simp [nv, hlt, hη1]

/-- Factored helper: `C^2` bound on `u ↦ partialAt i v (z_map u)` from `‖D^k v y‖ ≤ M` (`k ≤ 3`). -/
private theorem norm_iteratedFDeriv_partialAt_comp_C2_le {v : Func (n + 1)} (hv : ContDiff ℝ ∞ v)
    {z_map : V n → V (n + 1)} (hz_cd : ContDiff ℝ ∞ z_map) {y : V (n + 1)} (hz0 : z_map 0 = y)
    {M B2 : ℝ} (hM : 0 ≤ M) (hB2 : 0 ≤ B2)
    (hvb : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k v y‖ ≤ M)
    (hz1 : ‖fderiv ℝ z_map 0‖ ≤ 1) (hz2 : ‖iteratedFDeriv ℝ 2 z_map 0‖ ≤ B2)
    (i : Fin (n + 1)) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun u => partialAt i v (z_map u)) 0‖ ≤ max 1 (max 1 (B2 + 1 ^ 2)) * M := by
  let fb : V (n + 1) → ℂ := partialAt i v
  have hfb_cd : ContDiff ℝ ∞ fb := smooth_partial hv i
  have hfb_b : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j fb (z_map 0)‖ ≤ M := fun j hj => by
    rw [hz0]
    have hcomp : fb = (ContinuousLinearMap.apply ℝ ℂ (axis i)) ∘ fderiv ℝ v := rfl
    rw [hcomp, (ContinuousLinearMap.apply ℝ ℂ (axis i)).iteratedFDeriv_comp_left
      (((hv.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) le_rfl]
    have hL_le : ‖(ContinuousLinearMap.apply ℝ ℂ (axis i)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fderiv ℝ v) y)‖ ≤ ‖iteratedFDeriv ℝ (j + 1) v y‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w => ?_
      change ‖iteratedFDeriv ℝ j (fderiv ℝ v) y w (axis i)‖ ≤ _
      have hax : ‖axis i‖ = 1 := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
      exact ((iteratedFDeriv ℝ j (fderiv ℝ v) y w).le_opNorm (axis i)).trans
        (by rw [hax, mul_one]; exact (iteratedFDeriv ℝ j (fderiv ℝ v) y).le_opNorm w)
    exact hL_le.trans (hvb (j + 1) (by omega))
  exact norm_iteratedFDeriv_comp_C2_le (hfb_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hz_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hM zero_le_one hB2 hfb_b hz1 hz2 k hk

/-- Factored helper: `C^2` bound on `u ↦ (nv (z_map u) i : ℂ)` from `nv =ᶠ normal Ω` near `y`. -/
private theorem norm_iteratedFDeriv_normalCoord_comp_C2_le {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {nv : V (n + 1) → V (n + 1)} (hnv_cd : ContDiff ℝ ∞ nv)
    {z_map : V n → V (n + 1)} (hz_cd : ContDiff ℝ ∞ z_map) {y : V (n + 1)} (hy : y ∈ frontier Ω) (hz0 : z_map 0 = y)
    (hnv_eq : ∀ᶠ x in 𝓝 y, nv x = normal Ω x)
    {N_b B2 : ℝ} (hNb_1 : 1 ≤ N_b) (hB2 : 0 ≤ B2)
    (hN1 : ‖fderiv ℝ (normal Ω) y‖ ≤ N_b) (hN2 : ‖iteratedFDeriv ℝ 2 (normal Ω) y‖ ≤ N_b)
    (hz1 : ‖fderiv ℝ z_map 0‖ ≤ 1) (hz2 : ‖iteratedFDeriv ℝ 2 z_map 0‖ ≤ B2)
    (i : Fin (n + 1)) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun u => ((nv (z_map u) i : ℝ) : ℂ)) 0‖ ≤ max 1 (max 1 (B2 + 1 ^ 2)) * N_b := by
  let proj_i : V (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj i
  let fa : V (n + 1) → ℂ := fun x => ((nv x i : ℝ) : ℂ)
  have hfa_cd : ContDiff ℝ ∞ fa := Complex.ofRealCLM.contDiff.comp (proj_i.contDiff.comp hnv_cd)
  have hfa_b : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j fa (z_map 0)‖ ≤ N_b := fun j hj => by
    rw [hz0]
    have hcomp : fa = (Complex.ofRealCLM.comp proj_i) ∘ nv := rfl
    rw [hcomp, (Complex.ofRealCLM.comp proj_i).iteratedFDeriv_comp_left
      ((hnv_cd.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) le_rfl]
    have hL_le : ‖(Complex.ofRealCLM.comp proj_i).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j nv y)‖ ≤ ‖iteratedFDeriv ℝ j nv y‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
      change ‖((iteratedFDeriv ℝ j nv y v i : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le _ i).trans ((iteratedFDeriv ℝ j nv y).le_opNorm v)
    refine hL_le.trans ?_
    rw [eventuallyEq_iteratedFDeriv_eq hnv_eq j]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, normal_norm hΩ hy]; exact hNb_1
    · rw [norm_iteratedFDeriv_one]; exact hN1
    · exact hN2
  exact norm_iteratedFDeriv_comp_C2_le (hfa_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hz_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (by linarith) zero_le_one hB2 hfa_b hz1 hz2 k hk

/-- `C^2_u` boundary-chart bound on `wallTraceVal Ω w (freeWave ...)` at `u = 0` when `y` is distance `≥ D`
from the classical packet center `y₀ + 2(t - t₀) p`! -/
theorem exists_wallTraceVal_freeWave_chart_C2u_of_dist {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) (m : ℕ) :
    ∃ C_sep : ℝ, 1 ≤ C_sep ∧
      ∀ {y : V (n + 1)} (_hy : y ∈ frontier Ω) (ch : BoundaryChart Ω y),
        (∀ k u, ‖iteratedFDeriv ℝ k ch.φ u‖ ≤ B k) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ (y₀ : V (n + 1)) {p : V (n + 1)}, ‖p‖ ≤ 2 →
      ∀ (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (w : Wall) (t : ℝ) {D : ℝ}, 0 < D →
        D ≤ ‖y - (y₀ + (2 * (t - t₀)) • p)‖ →
        ∀ r ≤ 2,
          ‖iteratedFDeriv ℝ r (fun u : V n =>
            wallTraceVal Ω w (freeWave h y₀ p t₀ F t)
              (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) 0‖ ≤
            C_sep * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (Real.sqrt h / D) ^ m *
              (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 4) F := by
  -- Compact uniform C^2 bound on normal Ω over frontier Ω
  obtain ⟨r_c, B_sd, hr_c, _, hcol⟩ := exists_smooth_collar hΩ
  obtain ⟨nv, hnv_cd, hnv_eq_all⟩ := exists_smooth_collar_normal hr_c (fun x hx => (hcol x hx).1)
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hnorm_cd_at : ∀ y ∈ frontier Ω, ContDiffAt ℝ ∞ (normal Ω) y := fun y hy => by
    have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
      ((hΩ.2.2.2.2 y hy).fderiv_right (by simp))).neg
  have hn1_cont : ContinuousOn (fun y => ‖fderiv ℝ (normal Ω) y‖) (frontier Ω) := fun y hy =>
    (((hnorm_cd_at y hy).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  have hn2_cont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ 2 (normal Ω) y‖) (frontier Ω) := fun y hy =>
    (((hnorm_cd_at y hy).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨N1_raw, hN1_raw⟩ := hfr_comp.exists_bound_of_continuousOn hn1_cont
  obtain ⟨N2_raw, hN2_raw⟩ := hfr_comp.exists_bound_of_continuousOn hn2_cont
  let N_b : ℝ := max 1 (max N1_raw N2_raw)
  have hN1 : ∀ y ∈ frontier Ω, ‖fderiv ℝ (normal Ω) y‖ ≤ N_b := fun y hy => by
    have h := hN1_raw y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hN2 : ∀ y ∈ frontier Ω, ‖iteratedFDeriv ℝ 2 (normal Ω) y‖ ≤ N_b := fun y hy => by
    have h := hN2_raw y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  let D_ch : ℝ := max 1 (B 2 + 1)
  let C_base : ℝ := (4 * (1 + ((n + 1 : ℕ) : ℝ))) ^ (m + 3) * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2)
  let C_sep : ℝ := max 1 (16 * (n + 1 : ℝ) * D_ch ^ 2 * N_b * C_base)
  refine ⟨C_sep, le_max_left _ _, fun {y} hy ch hchB {h} hh hh1 y₀ {p} hp t₀ F w t {D} hD hdist r hr => ?_⟩
  let z_map : V n → V (n + 1) := fun u => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))
  have hz0 : z_map 0 = y := by
    have h0 : insertV (Fin.last n) (0 : V n) (ch.φ 0) = 0 := by
      ext k; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self, ch.hφ_zero]
      · simp only [insertV_apply_succAbove]; rfl
    simp [z_map, h0]
  have hz_cd : ContDiff ℝ ∞ z_map :=
    contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
      ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch.hφ_smooth)))
  have hz1 : ‖fderiv ℝ z_map 0‖ ≤ 1 := by
    have hd : HasFDerivAt z_map
        (ch.Q.symm.toContinuousLinearMap.comp ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0))) 0 := by
      have hφd : HasFDerivAt ch.φ (0 : V n →L[ℝ] ℝ) 0 := by
        rw [← ch.hφ_deriv]; exact (ch.hφ_smooth.differentiable (by simp) 0).hasFDerivAt
      exact (ch.Q.symm.toContinuousLinearMap.hasFDerivAt.comp 0
        ((insertLastCLM n).hasFDerivAt.comp 0 ((hasFDerivAt_id 0).prodMk hφd))).const_add y
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖ch.Q.symm (insertV (Fin.last n) v 0)‖ ≤ 1 * ‖v‖
    rw [ch.Q.symm.norm_map, one_mul]
    have hsq := insertLast_norm_sq v 0
    simp only [sq, mul_zero, add_zero] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa [sq] using hsq.le)
  have hz2 : ‖iteratedFDeriv ℝ 2 z_map 0‖ ≤ B 2 := by
    rw [norm_iteratedFDeriv_two_aux]
    let L0 : V n →L[ℝ] V (n + 1) := ch.Q.symm.toContinuousLinearMap.comp
      ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0))
    let L1 : ℝ →L[ℝ] V (n + 1) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (ch.Q.symm (axis (Fin.last n)))
    have hz_sp : z_map = fun u => y + L0 u + L1 (ch.φ u) := by
      ext u k
      have h1 : insertV (Fin.last n) u (ch.φ u) = insertV (Fin.last n) u 0 + (ch.φ u) • axis (Fin.last n) := by
        ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
        · simp [axis, insertV_apply_self, EuclideanSpace.single]
        · simp only [insertV_apply_succAbove, PiLp.add_apply, PiLp.smul_apply,
            axis, EuclideanSpace.single, PiLp.single_apply, Fin.succAbove_ne, ↓reduceIte, smul_zero, add_zero]
      change (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) k = _
      rw [h1, map_add, map_smul]; simp [L0, L1, insertLastCLM, add_assoc]
    have hfd : fderiv ℝ z_map = fun u => L0 + L1.comp (fderiv ℝ ch.φ u) := funext fun u => by
      rw [hz_sp]
      have h1 : HasFDerivAt (fun x => y + L0 x) L0 u := L0.hasFDerivAt.const_add y
      have h2 : HasFDerivAt (fun x => L1 (ch.φ x)) (L1.comp (fderiv ℝ ch.φ u)) u :=
        L1.hasFDerivAt.comp u (ch.hφ_smooth.differentiable (by simp) u).hasFDerivAt
      exact (h1.add h2).fderiv
    rw [hfd]
    have hd2 : HasFDerivAt (fun u => L0 + L1.comp (fderiv ℝ ch.φ u))
        ((ContinuousLinearMap.compL ℝ (V n) ℝ (V (n + 1)) L1).comp (fderiv ℝ (fderiv ℝ ch.φ) 0)) 0 :=
      ((ContinuousLinearMap.compL ℝ (V n) ℝ (V (n + 1)) L1).hasFDerivAt.comp 0
        ((ch.hφ_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt).const_add L0
    rw [hd2.fderiv]
    have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
      change ‖s • ch.Q.symm (axis (Fin.last n))‖ ≤ 1 * ‖s‖
      rw [norm_smul, ch.Q.symm.norm_map, axis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (hB_nn 2) fun v => ?_
    change ‖L1.comp (fderiv ℝ (fderiv ℝ ch.φ) 0 v)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    have hfb := hchB 2 0
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hfb
    exact ((fderiv ℝ (fderiv ℝ ch.φ) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hfb (norm_nonneg v))
  let M : ℝ := C_base * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (Real.sqrt h / D) ^ m *
    (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 4) F
  let M_core : ℝ := (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (Real.sqrt h / D) ^ m *
    (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 4) F
  have hM_eq : M = C_base * M_core := by dsimp only [M, M_core]; ring
  have hMcore_nn : 0 ≤ M_core := mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
  have hM_nn : 0 ≤ M := by rw [hM_eq]; exact mul_nonneg (by positivity) hMcore_nn
  have hfw_b : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (freeWave h y₀ p t₀ F t) y‖ ≤ M := fun k hk => by
    have h := freeWave_iteratedFDeriv_le_of_dist m hh hh1 y₀ hp t₀ F t hD hdist k hk
    simpa [M, C_base, show m + (n + 1) + 3 = m + n + 4 by omega] using h
  have hDch_ge : max 1 (max 1 (B 2 + 1 ^ 2)) ≤ D_ch := by
    dsimp only [D_ch]; simp only [one_pow]; exact max_le (le_max_left _ _) (max_le (le_max_left _ _) (le_max_right _ _))
  have hDch_1 : 1 ≤ D_ch := le_max_left _ _
  have hNb_1 : 1 ≤ N_b := le_max_left _ _
  have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  cases w with
  | dirichlet =>
    have hbd := norm_iteratedFDeriv_comp_C2_le
      ((freeWave_contDiff_space h y₀ p t₀ F t).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      (hz_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hM_nn zero_le_one (hB_nn 2)
      (fun k hk => by rw [hz0]; exact hfw_b k (by omega)) hz1 hz2 r hr
    refine hbd.trans ?_
    rw [hM_eq, ← mul_assoc,
      show C_sep * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (Real.sqrt h / D) ^ m *
        (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 4) F = C_sep * M_core by dsimp only [M_core]; ring]
    refine mul_le_mul_of_nonneg_right ?_ hMcore_nn
    have h1 : max 1 (max 1 (B 2 + 1 ^ 2)) ≤ 16 * (n + 1 : ℝ) * D_ch ^ 2 * N_b := by
      have hd2 : D_ch ≤ D_ch ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hDch_1]) hDch_1
      have hnd : D_ch ^ 2 ≤ (n + 1 : ℝ) * D_ch ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1n
      have hndN : (n + 1 : ℝ) * D_ch ^ 2 ≤ (n + 1 : ℝ) * D_ch ^ 2 * N_b :=
        le_mul_of_one_le_right (mul_nonneg (by linarith only [h1n]) (sq_nonneg _)) hNb_1
      linarith only [hDch_ge, hd2, hnd, hndN, sq_nonneg D_ch]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_max_right _ _)
  | neumann =>
    have hnv_eq : ∀ᶠ x in 𝓝 y, nv x = normal Ω x := hnv_eq_all y hy
    let proj_i : Fin (n + 1) → (V (n + 1) →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
    let g_i : Fin (n + 1) → V n → ℂ := fun i u =>
      ((nv (z_map u) i : ℝ) : ℂ) * partialAt i (freeWave h y₀ p t₀ F t) (z_map u)
    have htr_ev : (fun u : V n => wallTraceVal Ω .neumann (freeWave h y₀ p t₀ F t) (z_map u)) =ᶠ[𝓝 0]
        fun u => ∑ i : Fin (n + 1), g_i i u := by
      have hz_nhds : ∀ᶠ u in 𝓝 (0 : V n), nv (z_map u) = normal Ω (z_map u) :=
        hz_cd.continuous.continuousAt.eventually (by rwa [hz0])
      filter_upwards [hz_nhds] with u hu
      change fderiv ℝ (freeWave h y₀ p t₀ F t) (z_map u) (normal Ω (z_map u)) = _
      have hexp : normal Ω (z_map u) = ∑ i : Fin (n + 1), (normal Ω (z_map u) i) • axis i := by
        ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Complex.real_smul, ← hu]; rfl
    rw [eventuallyEq_iteratedFDeriv_eq htr_ev r]
    have hgi_cd : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (g_i i) := fun i =>
      (Complex.ofRealCLM.contDiff.comp ((proj_i i).contDiff.comp (hnv_cd.comp hz_cd))).mul
        ((smooth_partial (freeWave_contDiff_space h y₀ p t₀ F t) i).comp hz_cd)
    have hsum_it := congrFun (iteratedFDeriv_sum (u := Finset.univ) fun i _ =>
      (hgi_cd i).of_le (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))) 0
    rw [hsum_it, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm_b : ∀ i : Fin (n + 1), ‖iteratedFDeriv ℝ r (g_i i) 0‖ ≤ 16 * D_ch ^ 2 * N_b * M := fun i => by
      let a_i : V n → ℂ := fun u => ((nv (z_map u) i : ℝ) : ℂ)
      let b_i : V n → ℂ := fun u => partialAt i (freeWave h y₀ p t₀ F t) (z_map u)
      have ha_cd : ContDiff ℝ ∞ a_i :=
        Complex.ofRealCLM.contDiff.comp ((proj_i i).contDiff.comp (hnv_cd.comp hz_cd))
      have hb_cd : ContDiff ℝ ∞ b_i :=
        (smooth_partial (freeWave_contDiff_space h y₀ p t₀ F t) i).comp hz_cd
      have ha_b : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k a_i 0‖ ≤ D_ch * N_b := fun k hk =>
        (norm_iteratedFDeriv_normalCoord_comp_C2_le hΩ hnv_cd hz_cd hy hz0 hnv_eq hNb_1 (hB_nn 2)
          (hN1 y hy) (hN2 y hy) hz1 hz2 i k hk).trans
          (mul_le_mul_of_nonneg_right hDch_ge (by linarith only [hNb_1]))
      have hb_b : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k b_i 0‖ ≤ D_ch * M := fun k hk =>
        (norm_iteratedFDeriv_partialAt_comp_C2_le (freeWave_contDiff_space h y₀ p t₀ F t)
          hz_cd hz0 hM_nn (hB_nn 2) hfw_b hz1 hz2 i k hk).trans
          (mul_le_mul_of_nonneg_right hDch_ge hM_nn)
      refine (norm_iteratedFDeriv_mul_le (ha_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        (hb_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) 0 (by exact_mod_cast hr)).trans ?_
      have ht : ∀ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * ‖iteratedFDeriv ℝ j a_i 0‖ * ‖iteratedFDeriv ℝ (r - j) b_i 0‖ ≤
            (r.choose j : ℝ) * (D_ch * N_b) * (D_ch * M) := fun j hj => by
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ha_b j (hjr.trans hr)) (Nat.cast_nonneg _))
          (hb_b (r - j) (by omega)) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum ht).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      have h2r : (2 : ℝ) ^ r ≤ 4 := by
        calc (2 : ℝ) ^ r ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hr
          _ = 4 := by norm_num
      have hnn : 0 ≤ D_ch ^ 2 * N_b * M := mul_nonneg (by positivity) hM_nn
      calc (2 : ℝ) ^ r * (D_ch * N_b) * (D_ch * M) = (2 : ℝ) ^ r * (D_ch ^ 2 * N_b * M) := by ring
        _ ≤ 4 * (D_ch ^ 2 * N_b * M) := mul_le_mul_of_nonneg_right h2r hnn
        _ ≤ 16 * D_ch ^ 2 * N_b * M := by linarith only [hnn]
    refine (Finset.sum_le_sum fun i _ => hterm_b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM_eq]
    have hle : ((n + 1 : ℕ) : ℝ) * (16 * D_ch ^ 2 * N_b * (C_base * M_core)) =
        (16 * (n + 1 : ℝ) * D_ch ^ 2 * N_b * C_base) * M_core := by push_cast; ring
    rw [hle]
    exact (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (16 * (n + 1 : ℝ) * D_ch ^ 2 * N_b * C_base)) hMcore_nn).trans_eq
      (by dsimp only [C_sep, M_core]; ring)

/-! ## Section 4: Billiard ray separation & complement `L²` decay -/

/-- Two-sided smooth collar bounds: uniform `‖fderiv (normal Ω) x‖ ≤ C_col` on `{|sd Ω x| ≤ r_c}`. -/
theorem exists_two_sided_collar_bounds {Ω : Set (V d)} (hΩ : Domain Ω) :
    ∃ (r_c C_col : ℝ), 0 < r_c ∧ 1 ≤ C_col ∧
      ∀ x : V d, |sd Ω x| ≤ r_c →
        ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω ∧
        ContDiffAt ℝ ∞ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C_col := by
  obtain ⟨r₁, B_sd, hr₁, _, hcol₁⟩ := exists_smooth_collar hΩ
  let r_c : ℝ := r₁ / 2
  have hr_c : 0 < r_c := half_pos hr₁
  let K : Set (V d) := {x : V d | |sd Ω x| ≤ r_c}
  have hK_comp : IsCompact K := by
    obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
    have hK_cl : IsClosed K := isClosed_le (Collar.sd_cont Ω).abs continuous_const
    refine (isCompact_closedBall (0 : V d) (r_c + R)).of_isClosed_subset hK_cl fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ x
    have hy' : y ∈ closedBall (0 : V d) R :=
      closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
    rw [mem_closedBall] at hy' ⊢
    exact (dist_triangle x y 0).trans (add_le_add (by rw [dist_eq_norm]; exact hxy.trans hx) hy')
  have hnorm_cd : ∀ x ∈ K, ContDiffAt ℝ ∞ (normal Ω) x := fun x hx => by
    have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      ((hcol₁ x (hx.trans (by dsimp only [r_c]; linarith))).1.fderiv_right (by simp))).neg
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ (normal Ω) x‖) K := fun x hx =>
    (((hnorm_cd x hx).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
  refine ⟨r_c, max 1 M, hr_c, le_max_left _ _, fun x hx => ?_⟩
  have h1 := hcol₁ x (hx.trans (by dsimp only [r_c]; linarith))
  have hb := hM x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact ⟨h1.1, h1.2.2.1, hnorm_cd x hx, hb.trans (le_max_right _ _)⟩

/-- 1D MVT ray separation: leaving `y_hit ∈ frontier Ω` outward (`⟪normal Ω y_hit, v⟫ = α > 0`, `‖v‖ = 1`),
for `0 ≤ τ ≤ r_c` with `C_col * τ ≤ α / 2`, we have `sd Ω (y_hit + τ • v) ≤ -(α / 2) * τ`, hence
`∀ x ∈ closure Ω, (α / 2) * τ ≤ ‖x - (y_hit + τ • v)‖`! -/
theorem ray_exterior_dist_ge {Ω : Set (V d)} (hΩ : Domain Ω) {r_c C_col : ℝ}
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω ∧
      ContDiffAt ℝ ∞ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C_col)
    {y_hit v : V d} (hy : y_hit ∈ frontier Ω) (hv : ‖v‖ = 1)
    {α τ : ℝ} (hα : 0 < α) (hval : inner ℝ (normal Ω y_hit) v = α)
    (hτ0 : 0 ≤ τ) (hτr : τ ≤ r_c) (hsmall : C_col * τ ≤ α / 2) :
    sd Ω (y_hit + τ • v) ≤ -(α / 2) * τ ∧
    ∀ x ∈ closure Ω, (α / 2) * τ ≤ ‖x - (y_hit + τ • v)‖ := by
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · refine ⟨by rw [zero_smul, add_zero, sd_boundary hy, mul_zero], fun x _ => by rw [mul_zero]; exact norm_nonneg _⟩
  let γ : ℝ → V d := fun s => y_hit + s • v
  have hγ_sd : ∀ s ∈ Icc 0 τ, |sd Ω (γ s)| ≤ r_c := fun s hs => by
    have hdist : dist (γ s) y_hit = s := by
      rw [dist_eq_norm]; simp [γ, norm_smul, hv, Real.norm_of_nonneg hs.1]
    have hy_compl : y_hit ∈ Ωᶜ := fun hmem => hy.2 (hΩ.2.2.1.interior_eq.symm ▸ hmem)
    have h1 : infDist (γ s) Ωᶜ ≤ s := (Metric.infDist_le_dist_of_mem hy_compl).trans_eq hdist
    have h2 : infDist (γ s) Ω ≤ s := by
      rw [← Metric.infDist_closure]
      exact (Metric.infDist_le_dist_of_mem (frontier_subset_closure hy)).trans_eq hdist
    have habs : |sd Ω (γ s)| ≤ s := by
      unfold sd; rw [abs_le]
      constructor <;> linarith only [h1, h2, Metric.infDist_nonneg (x := γ s) (s := Ωᶜ), Metric.infDist_nonneg (x := γ s) (s := Ω)]
    exact habs.trans (hs.2.trans hτr)
  have hnorm_diff : ∀ s ∈ Icc 0 τ, ‖normal Ω (γ s) - normal Ω y_hit‖ ≤ C_col * s := fun s hs => by
    have hdiff : ∀ r ∈ Icc 0 s, HasDerivAt (fun t => normal Ω (γ t)) (fderiv ℝ (normal Ω) (γ r) v) r := fun r hr => by
      have h1 := ((hcol (γ r) (hγ_sd r ⟨hr.1, hr.2.trans hs.2⟩)).2.2.1.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt γ v r := by
        simpa [γ, one_smul] using ((hasDerivAt_id r).smul_const v).const_add y_hit
      exact h1.comp_hasDerivAt r h2
    have hbd : ∀ r ∈ Icc 0 s, ‖fderiv ℝ (normal Ω) (γ r) v‖ ≤ C_col := fun r hr => by
      have h1 := (hcol (γ r) (hγ_sd r ⟨hr.1, hr.2.trans hs.2⟩)).2.2.2
      exact ((fderiv ℝ (normal Ω) (γ r)).le_opNorm v).trans (by rw [hv, mul_one]; exact h1)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => normal Ω (γ t))
      (f' := fun r => fderiv ℝ (normal Ω) (γ r) v) (s := Icc 0 s) (C := C_col)
      (fun r hr => (hdiff r hr).hasDerivWithinAt)
      hbd (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    simpa [γ, Real.norm_of_nonneg hs.1] using hmvt
  have hsd_d : ∀ s ∈ Icc 0 τ, HasDerivAt (fun t => sd Ω (γ t)) (-inner ℝ (normal Ω (γ s)) v) s := fun s hs => by
    have h1 := ((hcol (γ s) (hγ_sd s hs)).1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt γ v s := by simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const v).const_add y_hit
    refine (h1.comp_hasDerivAt s h2).congr_deriv ?_
    linarith only [Variation.normal_eval Ω (γ s) v]
  have hC0 : 0 ≤ C_col := by
    have := (hcol y_hit (by rw [sd_boundary hy, abs_zero]; linarith only [hτ_pos, hτr])).2.2.2
    exact (norm_nonneg _).trans this
  have hderiv_le : ∀ s ∈ Icc 0 τ, -inner ℝ (normal Ω (γ s)) v ≤ -(α / 2) := fun s hs => by
    have h1 : |inner ℝ (normal Ω (γ s) - normal Ω y_hit) v| ≤ C_col * τ := by
      calc |inner ℝ (normal Ω (γ s) - normal Ω y_hit) v|
          ≤ ‖normal Ω (γ s) - normal Ω y_hit‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (C_col * s) * 1 := by rw [hv]; exact mul_le_mul_of_nonneg_right (hnorm_diff s hs) zero_le_one
        _ ≤ C_col * τ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hs.2 hC0
    rw [inner_sub_left, hval] at h1
    linarith only [(abs_le.mp h1).1, hsmall]
  -- Apply 1D MVT to f(t) = sd Ω (γ t) + (α / 2) * t
  let f : ℝ → ℝ := fun t => sd Ω (γ t) + (α / 2) * t
  have hf_d : ∀ s ∈ Icc 0 τ, HasDerivAt f (-inner ℝ (normal Ω (γ s)) v + α / 2) s := fun s hs => by
    have hlin : HasDerivAt (fun t : ℝ => (α / 2) * t) (α / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (α / 2)
    exact (hsd_d s hs).add hlin
  have hmvt := (convex_Icc (0 : ℝ) τ).image_sub_le_mul_sub_of_deriv_le (f := f) (C := 0)
    (fun s hs => (hf_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hf_d s (interior_subset hs)).deriv]; linarith only [hderiv_le s (interior_subset hs)])
    0 ⟨le_rfl, hτ_pos.le⟩ τ ⟨hτ_pos.le, le_rfl⟩ hτ_pos.le
  have hsd_neg : sd Ω (y_hit + τ • v) ≤ -(α / 2) * τ := by
    dsimp only [f, γ] at hmvt
    rw [zero_smul, add_zero, sd_boundary hy] at hmvt
    linarith only [hmvt]
  refine ⟨hsd_neg, fun x hx => ?_⟩
  have hneg : sd Ω (y_hit + τ • v) < 0 :=
    lt_of_le_of_lt hsd_neg (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos (half_pos hα) hτ_pos))
  have hnotΩ : y_hit + τ • v ∈ Ωᶜ := fun hmem => by
    have h0 : 0 ≤ sd Ω (y_hit + τ • v) := by
      unfold sd; rw [infDist_zero_of_mem_closure (subset_closure hmem), sub_zero]; exact infDist_nonneg
    linarith only [hneg, h0]
  have hsd_eq : sd Ω (y_hit + τ • v) = -infDist (y_hit + τ • v) (closure Ω) := by
    unfold sd; rw [infDist_zero_of_mem hnotΩ, zero_sub, Metric.infDist_closure]
  have hdist_le : infDist (y_hit + τ • v) (closure Ω) ≤ ‖x - (y_hit + τ • v)‖ := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hx
  linarith only [hsd_neg, hsd_eq, hdist_le]

/-- Factored helper: smooth chart transition `u_k` between two `BoundaryChart`s within `r₀ / 2`,
with `‖D u_k 0‖ ≤ 1` and `‖D² u_k 0‖ ≤ B 2`. -/
private theorem chartTransition_C2_bounds {Ω : Set (V (n + 1))} {r₀ : ℝ} {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m)
    {y_k : V (n + 1)} (ch_k : BoundaryChart Ω y_k) (hckr : ch_k.r = r₀)
    {y : V (n + 1)} (ch_y : BoundaryChart Ω y) (hcyB : ∀ m u, ‖iteratedFDeriv ℝ m ch_y.φ u‖ ≤ B m)
    (hyk : ‖y - y_k‖ < r₀ / 2) :
    let z_y : V n → V (n + 1) := fun u => y + ch_y.Q.symm (insertV (Fin.last n) u (ch_y.φ u))
    let u_k : V n → V n := fun u => projLastCLM n (ch_k.Q (z_y u - y_k))
    ContDiff ℝ ∞ u_k ∧
    (∀ᶠ u in 𝓝 (0 : V n), u_k u ∈ ball (0 : V n) ch_k.r ∧
      z_y u = y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) (ch_k.φ (u_k u)))) ∧
    ‖fderiv ℝ u_k 0‖ ≤ 1 ∧ ‖iteratedFDeriv ℝ 2 u_k 0‖ ≤ B 2 := by
  intro z_y u_k
  have hr₀ : 0 < r₀ := hckr ▸ ch_k.hr_pos
  have hz_y_0 : z_y 0 = y := by
    have h0 : insertV (Fin.last n) (0 : V n) (ch_y.φ 0) = 0 := by
      ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self, ch_y.hφ_zero]
      · simp only [insertV_apply_succAbove]; rfl
    simp [z_y, h0]
  have hz_y_cd : ContDiff ℝ ∞ z_y :=
    contDiff_const.add (ch_y.Q.symm.toContinuousLinearMap.contDiff.comp
      ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch_y.hφ_smooth)))
  have huk_cd : ContDiff ℝ ∞ u_k :=
    (projLastCLM n).contDiff.comp (ch_k.Q.toContinuousLinearMap.contDiff.comp (hz_y_cd.sub contDiff_const))
  have hchart_ev : ∀ᶠ u in 𝓝 (0 : V n),
      u_k u ∈ ball (0 : V n) ch_k.r ∧
      z_y u = y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) (ch_k.φ (u_k u))) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : V n), ‖z_y u - y_k‖ < r₀ := by
      have hc : Continuous (fun u => ‖z_y u - y_k‖) := (hz_y_cd.continuous.sub continuous_const).norm
      exact (isOpen_Iio.preimage hc).mem_nhds (by change ‖z_y 0 - y_k‖ < r₀; rw [hz_y_0]; linarith)
    have h2 : ∀ᶠ u in 𝓝 (0 : V n), u ∈ ball (0 : V n) ch_y.r :=
      isOpen_ball.mem_nhds (mem_ball_self ch_y.hr_pos)
    have h3 : ∀ᶠ u in 𝓝 (0 : V n), ch_y.φ u ∈ Ioo (-ch_y.r) ch_y.r :=
      (isOpen_Ioo.preimage ch_y.hφ_smooth.continuous).mem_nhds
        (by change ch_y.φ 0 ∈ Ioo (-ch_y.r) ch_y.r; rw [mem_Ioo, ch_y.hφ_zero]; exact ⟨neg_lt_zero.mpr ch_y.hr_pos, ch_y.hr_pos⟩)
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    have hz_fr : z_y u ∈ frontier Ω := (ch_y.hmem_fr u hu2 (ch_y.φ u) hu3).mpr rfl
    have hQnorm : ‖ch_k.Q (z_y u - y_k)‖ < ch_k.r := by rw [ch_k.Q.norm_map, hckr]; exact hu1
    have huk_ball : u_k u ∈ ball (0 : V n) ch_k.r := by
      rw [mem_ball_zero_iff]
      exact (norm_projLastCLM_le n (ch_k.Q (z_y u - y_k))).trans_lt hQnorm
    have hlast_Ioo : (ch_k.Q (z_y u - y_k)) (Fin.last n) ∈ Ioo (-ch_k.r) ch_k.r := by
      have hle_n : |(ch_k.Q (z_y u - y_k)) (Fin.last n)| ≤ ‖ch_k.Q (z_y u - y_k)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ch_k.Q (z_y u - y_k)) (Fin.last n)
      exact abs_lt.mp (hle_n.trans_lt hQnorm)
    have hdecomp : z_y u = y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) ((ch_k.Q (z_y u - y_k)) (Fin.last n))) := by
      have hins : insertV (Fin.last n) (u_k u) ((ch_k.Q (z_y u - y_k)) (Fin.last n)) = ch_k.Q (z_y u - y_k) := by
        ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self]
        · rw [insertV_apply_succAbove]; rfl
      rw [hins, ch_k.Q.symm_apply_apply]; abel
    have hlast_eq : (ch_k.Q (z_y u - y_k)) (Fin.last n) = ch_k.φ (u_k u) :=
      (ch_k.hmem_fr (u_k u) huk_ball _ hlast_Ioo).mp (hdecomp ▸ hz_fr)
    exact ⟨huk_ball, hlast_eq ▸ hdecomp⟩
  have huk1 : ‖fderiv ℝ u_k 0‖ ≤ 1 := by
    have hd_zy : HasFDerivAt z_y
        (ch_y.Q.symm.toContinuousLinearMap.comp ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0))) 0 := by
      have hφd : HasFDerivAt ch_y.φ (0 : V n →L[ℝ] ℝ) 0 := by
        rw [← ch_y.hφ_deriv]; exact (ch_y.hφ_smooth.differentiable (by simp) 0).hasFDerivAt
      exact (ch_y.Q.symm.toContinuousLinearMap.hasFDerivAt.comp 0
        ((insertLastCLM n).hasFDerivAt.comp 0 ((hasFDerivAt_id 0).prodMk hφd))).const_add y
    have hd_uk : HasFDerivAt u_k
        ((projLastCLM n).comp (ch_k.Q.toContinuousLinearMap.comp
          (ch_y.Q.symm.toContinuousLinearMap.comp ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0))))) 0 :=
      (projLastCLM n).hasFDerivAt.comp 0
        (ch_k.Q.toContinuousLinearMap.hasFDerivAt.comp 0 (hd_zy.sub_const y_k))
    rw [hd_uk.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖projLastCLM n (ch_k.Q (ch_y.Q.symm (insertV (Fin.last n) v 0)))‖ ≤ 1 * ‖v‖
    refine (norm_projLastCLM_le n _).trans ?_
    rw [ch_k.Q.norm_map, ch_y.Q.symm.norm_map, one_mul]
    have hsq := insertLast_norm_sq v 0
    simp only [sq, mul_zero, add_zero] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa [sq] using hsq.le)
  have huk2 : ‖iteratedFDeriv ℝ 2 u_k 0‖ ≤ B 2 := by
    rw [norm_iteratedFDeriv_two_aux]
    let A : V (n + 1) →L[ℝ] V n := (projLastCLM n).comp ch_k.Q.toContinuousLinearMap
    let L0 : V n →L[ℝ] V n := A.comp (ch_y.Q.symm.toContinuousLinearMap.comp
      ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0)))
    let L1 : ℝ →L[ℝ] V n := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (A (ch_y.Q.symm (axis (Fin.last n))))
    have huk_sp : u_k = fun u => A (y - y_k) + L0 u + L1 (ch_y.φ u) := by
      ext u j
      have h1 : insertV (Fin.last n) u (ch_y.φ u) = insertV (Fin.last n) u 0 + (ch_y.φ u) • axis (Fin.last n) := by
        ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨i, rfl⟩
        · simp [axis, insertV_apply_self, EuclideanSpace.single]
        · simp only [insertV_apply_succAbove, PiLp.add_apply, PiLp.smul_apply,
            axis, EuclideanSpace.single, PiLp.single_apply, Fin.succAbove_ne, ↓reduceIte, smul_zero, add_zero]
      have h2 : z_y u - y_k = (y - y_k) + ch_y.Q.symm (insertV (Fin.last n) u 0) +
          (ch_y.φ u) • ch_y.Q.symm (axis (Fin.last n)) := by
        dsimp only [z_y]; rw [h1, map_add, map_smul]; abel
      change (A (z_y u - y_k)) j = _
      rw [h2, map_add, map_add, map_smul]; rfl
    have hfd : fderiv ℝ u_k = fun u => L0 + L1.comp (fderiv ℝ ch_y.φ u) := funext fun u => by
      rw [huk_sp]
      have h1 : HasFDerivAt (fun x => A (y - y_k) + L0 x) L0 u := L0.hasFDerivAt.const_add (A (y - y_k))
      have h2 : HasFDerivAt (fun x => L1 (ch_y.φ x)) (L1.comp (fderiv ℝ ch_y.φ u)) u :=
        L1.hasFDerivAt.comp u (ch_y.hφ_smooth.differentiable (by simp) u).hasFDerivAt
      exact (h1.add h2).fderiv
    rw [hfd]
    have hd2 : HasFDerivAt (fun u => L0 + L1.comp (fderiv ℝ ch_y.φ u))
        ((ContinuousLinearMap.compL ℝ (V n) ℝ (V n) L1).comp (fderiv ℝ (fderiv ℝ ch_y.φ) 0)) 0 :=
      ((ContinuousLinearMap.compL ℝ (V n) ℝ (V n) L1).hasFDerivAt.comp 0
        ((ch_y.hφ_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt).const_add L0
    rw [hd2.fderiv]
    have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
      change ‖s • A (ch_y.Q.symm (axis (Fin.last n)))‖ ≤ 1 * ‖s‖
      rw [norm_smul, one_mul]
      have hA_le : ‖A (ch_y.Q.symm (axis (Fin.last n)))‖ ≤ 1 :=
        (norm_projLastCLM_le n _).trans (by
          change ‖ch_k.Q (ch_y.Q.symm (axis (Fin.last n)))‖ ≤ 1
          rw [ch_k.Q.norm_map, ch_y.Q.symm.norm_map, axis, EuclideanSpace.single, PiLp.norm_single, norm_one])
      exact (mul_le_mul_of_nonneg_left hA_le (norm_nonneg s)).trans_eq (mul_one _)
    refine ContinuousLinearMap.opNorm_le_bound _ (hB_nn 2) fun v => ?_
    change ‖L1.comp (fderiv ℝ (fderiv ℝ ch_y.φ) 0 v)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    have hfb := hcyB 2 0
    rw [norm_iteratedFDeriv_two_aux] at hfb
    exact ((fderiv ℝ (fderiv ℝ ch_y.φ) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hfb (norm_nonneg v))
  exact ⟨huk_cd, hchart_ev, huk1, huk2⟩

/-- Reflection-core `C^2_u` boundary trace bound on BOTH `v_pair` and `vt_pair = i h Δ v_pair`
at ANY boundary point `y ∈ frontier Ω` with `‖y - y_k‖ < r₀ / 2`! -/
theorem exists_wallTraceVal_freeWave_pair_C1t_C2u_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m)
    (w : Wall) (K : ℕ) :
    ∃ (C_pair : ℝ) (P_pair m_pair : ℕ), 1 ≤ C_pair ∧
      ∀ {Ω : Set (V (n + 1))} {r₀ : ℝ} (_hr₀ : 0 < r₀)
        {y_k : V (n + 1)} (ch_k : BoundaryChart Ω y_k),
        ch_k.r = r₀ → (∀ m u, ‖iteratedFDeriv ℝ m ch_k.φ u‖ ≤ B m) →
      ∀ {y : V (n + 1)} (ch_y : BoundaryChart Ω y),
        ch_y.r = r₀ → (∀ m u, ‖iteratedFDeriv ℝ m ch_y.φ u‖ ≤ B m) →
        ‖y - y_k‖ < r₀ / 2 →
      ∀ {p_in : V (n + 1)} {α h b_star t_k t : ℝ},
        ‖p_in‖ ≤ 2 → 0 < α → α ≤ 1 → α / 2 ≤ |(ch_k.Q p_in) (Fin.last n)| →
        0 < h → h ≤ 1 → 0 ≤ b_star → b_star ≤ 1 → 100 * B 2 * b_star ≤ α / 4 →
        |t - t_k| ≤ b_star →
      ∀ (F_in : Fin (K + 1) → 𝓢(V (n + 1), ℂ)),
        let δ : ℝ := Real.sqrt h
        let p_loc : V (n + 1) := ch_k.Q p_in
        let p_out : V (n + 1) := ch_k.Q.symm (reflectLast n p_loc)
        let F_loc : Fin (K + 1) → 𝓢(V (n + 1), ℂ) := fun j => compLIE ch_k.Q (F_in j)
        let F_out : Fin (K + 1) → 𝓢(V (n + 1), ℂ) := fun j =>
          compLIE ch_k.Q.symm (reflectProfiles ch_k.φ p_loc w K F_loc j)
        let v_pair : Func (n + 1) := fun x =>
          ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
            (freeWave h y_k p_in t_k (F_in j) t x + freeWave h y_k p_out t_k (F_out j) t x)
        let vt_pair : Func (n + 1) := fun x =>
          ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
            (Complex.I * (h : ℂ) * lap (freeWave h y_k p_in t_k (F_in j) t) x +
              Complex.I * (h : ℂ) * lap (freeWave h y_k p_out t_k (F_out j) t) x)
        ∀ r ≤ 2,
          ‖iteratedFDeriv ℝ r (fun u : V n =>
            wallTraceVal Ω w v_pair (y + ch_y.Q.symm (insertV (Fin.last n) u (ch_y.φ u)))) 0‖ ≤
            C_pair * (1 / α) ^ P_pair * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) * δ ^ (K + 1) *
              gradedNorm K m_pair (stepLoss (n := n) w K) F_loc ∧
          ‖iteratedFDeriv ℝ r (fun u : V n =>
            wallTraceVal Ω w vt_pair (y + ch_y.Q.symm (insertV (Fin.last n) u (ch_y.φ u)))) 0‖ ≤
            C_pair * (1 / α) ^ P_pair * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) * δ ^ (K + 1) *
              gradedNorm K m_pair (stepLoss (n := n) w K) F_loc := by
  obtain ⟨C_pref, hCpref, hpref⟩ := exists_wallChartPrefactor_C2u_bound (n := n) B hB_nn
  obtain ⟨C_rem, P_rem, m_rem, hCrem, hrem⟩ := exists_localMismatch_C1t_C2v_bound (n := n) B hB_nn w K
  let D_tr : ℝ := max 1 (B 2 + 1)
  let C_pair : ℝ := max 1 (40 * D_tr * C_pref * C_rem)
  refine ⟨C_pair, P_rem, m_rem, le_max_left _ _,
    fun {Ω r₀} _hr₀ {y_k} ch_k hckr hckB {y} ch_y _hcyr hcyB hyk
      {p_in α h b_star t_k t} hp_le hα_pos hα_le hp_last hh hh1 hb0 hb1 hbs htk F_in => ?_⟩
  intro δ p_loc p_out F_loc F_out v_pair vt_pair
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  have hploc_le : ‖p_loc‖ ≤ 2 := by rw [ch_k.Q.norm_map]; exact hp_le
  have hδwt : δ * |(t - t_k) / δ| ≤ b_star := by
    rw [abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne']; exact htk
  let z_y : V n → V (n + 1) := fun u => y + ch_y.Q.symm (insertV (Fin.last n) u (ch_y.φ u))
  let u_k : V n → V n := fun u => projLastCLM n (ch_k.Q (z_y u - y_k))
  obtain ⟨huk_cd, hchart_ev, huk1, huk2⟩ := chartTransition_C2_bounds hB_nn ch_k hckr ch_y hcyB hyk
  -- Define exact chart-k functions P(x) = wallChartPrefactor ... x t, M0(x), M1(x), G0, G1
  let P : V n → ℂ := fun x => wallChartPrefactor h ch_k.φ p_loc w t_k x t
  let M0 : V n → ℂ := fun x => localMismatch ch_k.φ p_loc w K F_loc δ (δ⁻¹ • x) ((t - t_k) / δ)
  let M1 : V n → ℂ := fun x =>
    deriv (fun s : ℝ => localMismatch ch_k.φ p_loc w K F_loc δ (δ⁻¹ • x) s) ((t - t_k) / δ)
  let G0 : V n → ℂ := fun x => P x * M0 x
  let G1 : V n → ℂ := fun x =>
    (-Complex.I * ((‖p_loc‖ ^ 2 / h : ℝ) : ℂ)) * (P x * M0 x) + ((δ⁻¹ : ℝ) : ℂ) * (P x * M1 x)
  have hwall_lin_pair : ∀ (s : ℝ) (z : V (n + 1)),
      wallTraceVal Ω w (fun x => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
        (freeWave h y_k p_in t_k (F_in j) s x + freeWave h y_k p_out t_k (F_out j) s x)) z =
      ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
        (wallTraceVal Ω w (freeWave h y_k p_in t_k (F_in j) s) z +
          wallTraceVal Ω w (freeWave h y_k p_out t_k (F_out j) s) z) := fun s z => by
    cases w with
    | dirichlet => rfl
    | neumann =>
      change fderiv ℝ _ z (normal Ω z) = _
      have hd : HasFDerivAt (fun x => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
            (freeWave h y_k p_in t_k (F_in j) s x + freeWave h y_k p_out t_k (F_out j) s x))
          (∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 •
            (fderiv ℝ (freeWave h y_k p_in t_k (F_in j) s) z +
              fderiv ℝ (freeWave h y_k p_out t_k (F_out j) s) z)) z :=
        HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (((freeWave_contDiff_space h y_k p_in t_k (F_in j) s).differentiable (by simp) z).hasFDerivAt.add
            ((freeWave_contDiff_space h y_k p_out t_k (F_out j) s).differentiable (by simp) z).hasFDerivAt).const_mul _
      rw [hd.fderiv, clm_sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (δ : ℂ) ^ j.1 * (fderiv ℝ (freeWave h y_k p_in t_k (F_in j) s) z (normal Ω z) +
        fderiv ℝ (freeWave h y_k p_out t_k (F_out j) s) z (normal Ω z)) = _
      rfl
  have hwall_lin_vt : ∀ (z : V (n + 1)),
      wallTraceVal Ω w vt_pair z =
      ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
        (wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) * lap (freeWave h y_k p_in t_k (F_in j) t) x) z +
          wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) * lap (freeWave h y_k p_out t_k (F_out j) t) x) z) := fun z => by
    cases w with
    | dirichlet => rfl
    | neumann =>
      change fderiv ℝ vt_pair z (normal Ω z) = _
      have hd : HasFDerivAt vt_pair
          (∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 •
            (fderiv ℝ (fun x => Complex.I * (h : ℂ) * lap (freeWave h y_k p_in t_k (F_in j) t) x) z +
              fderiv ℝ (fun x => Complex.I * (h : ℂ) * lap (freeWave h y_k p_out t_k (F_out j) t) x) z)) z :=
        HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (((contDiff_const.mul (smooth_lap (freeWave_contDiff_space h y_k p_in t_k (F_in j) t))).differentiable (by simp) z).hasFDerivAt.add
            ((contDiff_const.mul (smooth_lap (freeWave_contDiff_space h y_k p_out t_k (F_out j) t))).differentiable (by simp) z).hasFDerivAt).const_mul _
      rw [hd.fderiv, clm_sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (δ : ℂ) ^ j.1 * (fderiv ℝ _ z (normal Ω z) + fderiv ℝ _ z (normal Ω z)) = _
      rfl
  have hpair_at_s : ∀ (s : ℝ) {x : V n} (hx : x ∈ ball (0 : V n) ch_k.r),
      wallTraceVal Ω w (fun q => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
        (freeWave h y_k p_in t_k (F_in j) s q + freeWave h y_k p_out t_k (F_out j) s q))
        (y_k + ch_k.Q.symm (insertV (Fin.last n) x (ch_k.φ x))) =
      wallChartPrefactor h ch_k.φ p_loc w t_k x s *
        localMismatch ch_k.φ p_loc w K F_loc δ (δ⁻¹ • x) ((s - t_k) / δ) := fun s {x} hx => by
    rw [hwall_lin_pair s]
    unfold localMismatch
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := wallTraceVal_freeWave_chart ch_k hh p_in t_k (F_in j) w s hx
    have h2 := wallTraceVal_freeWave_chart ch_k hh p_out t_k (F_out j) w s hx
    dsimp only at h1 h2
    have hp_out_loc : ch_k.Q p_out = reflectLast n p_loc := ch_k.Q.apply_symm_apply _
    have hF_out_loc : compLIE ch_k.Q (F_out j) = reflectProfiles ch_k.φ p_loc w K F_loc j := by
      dsimp only [F_out]; exact compLIE_compLIE_symm ch_k.Q _
    rw [hp_out_loc, hF_out_loc, wallChartPrefactor_reflectLast] at h2
    rw [h1, h2]
    ring
  obtain ⟨hP_cd, hP_b⟩ := hpref ch_k.hφ_smooth hckB hploc_le hh hh1 w t_k t
  obtain ⟨hM0_cd_v, hM0_dt_v, hM1_cd_v, hM_b_v⟩ :=
    hrem ch_k.hφ_smooth hckB hploc_le hα_pos hα_le hp_last hδ.le hδ1 hb0 hb1 hbs hδwt F_loc
  have hev0 : (fun u : V n => wallTraceVal Ω w v_pair (z_y u)) =ᶠ[𝓝 0] fun u => G0 (u_k u) := by
    filter_upwards [hchart_ev] with u ⟨hball, hzeq⟩
    conv_lhs => dsimp only [z_y]; rw [hzeq]
    exact hpair_at_s t hball
  have hev1 : (fun u : V n => wallTraceVal Ω w vt_pair (z_y u)) =ᶠ[𝓝 0] fun u => G1 (u_k u) := by
    filter_upwards [hchart_ev] with u ⟨hball, hzeq⟩
    conv_lhs => dsimp only [z_y]; rw [hzeq]
    have hdt_lhs : HasDerivAt (fun s => wallTraceVal Ω w (fun q => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
        (freeWave h y_k p_in t_k (F_in j) s q + freeWave h y_k p_out t_k (F_out j) s q))
        (y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) (ch_k.φ (u_k u)))))
        (wallTraceVal Ω w vt_pair (y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) (ch_k.φ (u_k u))))) t := by
      have hfn : (fun s => wallTraceVal Ω w (fun q => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
          (freeWave h y_k p_in t_k (F_in j) s q + freeWave h y_k p_out t_k (F_out j) s q))
          (y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) (ch_k.φ (u_k u))))) =
          fun s => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
            (wallTraceVal Ω w (freeWave h y_k p_in t_k (F_in j) s) _ +
              wallTraceVal Ω w (freeWave h y_k p_out t_k (F_out j) s) _) :=
        funext fun s => hwall_lin_pair s _
      rw [hfn, hwall_lin_vt]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        ((hasDerivAt_wallTraceVal_freeWave Ω w hh y_k p_in t_k (F_in j) t _).add
          (hasDerivAt_wallTraceVal_freeWave Ω w hh y_k p_out t_k (F_out j) t _)).const_mul _
    have hdt_rhs : HasDerivAt (fun s => wallChartPrefactor h ch_k.φ p_loc w t_k (u_k u) s *
        localMismatch ch_k.φ p_loc w K F_loc δ (δ⁻¹ • u_k u) ((s - t_k) / δ)) (G1 (u_k u)) t := by
      have hdP := hasDerivAt_wallChartPrefactor h ch_k.φ p_loc w t_k (u_k u) t
      have hd_arg : HasDerivAt (fun s : ℝ => (s - t_k) / δ) δ⁻¹ t :=
        (((hasDerivAt_id t).sub_const t_k).div_const δ).congr_deriv (by ring)
      have hdM := HasDerivAt.scomp t (hM0_dt_v (δ⁻¹ • u_k u)) hd_arg
      refine (hdP.mul hdM).congr_deriv ?_
      simp only [G1, P, M0, M1, Complex.real_smul, Function.comp_def]
      ring
    have heq_fn : (fun s => wallTraceVal Ω w (fun q => ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
        (freeWave h y_k p_in t_k (F_in j) s q + freeWave h y_k p_out t_k (F_out j) s q))
        (y_k + ch_k.Q.symm (insertV (Fin.last n) (u_k u) (ch_k.φ (u_k u))))) =
        fun s => wallChartPrefactor h ch_k.φ p_loc w t_k (u_k u) s *
          localMismatch ch_k.φ p_loc w K F_loc δ (δ⁻¹ • u_k u) ((s - t_k) / δ) :=
      funext fun s => hpair_at_s s hball
    rw [heq_fn] at hdt_lhs
    exact hdt_lhs.unique hdt_rhs
  let B_rem : ℝ := C_rem * (1 / α) ^ P_rem * δ ^ (K + 1) * gradedNorm K m_rem (stepLoss (n := n) w K) F_loc
  have hBrem_nn : 0 ≤ B_rem := mul_nonneg (by positivity) (gradedNorm_nonneg _ _ _ _)
  have hscale_C2 : ∀ (f : V n → ℂ), ContDiff ℝ 2 f → (∀ r ≤ 2, ∀ v, ‖iteratedFDeriv ℝ r f v‖ ≤ B_rem) →
      ContDiff ℝ 2 (fun x : V n => f (δ⁻¹ • x)) ∧
      ∀ r ≤ 2, ∀ x : V n, ‖iteratedFDeriv ℝ r (fun z : V n => f (δ⁻¹ • z)) x‖ ≤ δ ^ (-(2 : ℝ)) * B_rem := by
    intro f hf hfb
    let L : V n →L[ℝ] V n := δ⁻¹ • ContinuousLinearMap.id ℝ (V n)
    have hcd : ContDiff ℝ 2 (fun x : V n => f (δ⁻¹ • x)) := hf.comp L.contDiff
    have hL_norm : ‖L‖ ≤ δ⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun v => by
      change ‖δ⁻¹ • v‖ ≤ δ⁻¹ * ‖v‖; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    refine ⟨hcd, fun r hr x => ?_⟩
    have h1 := L.iteratedFDeriv_comp_right (f := f) (hf.of_le (by exact_mod_cast hr : (r : ℕ∞ω) ≤ 2)) (x := x) (i := r) le_rfl
    have hcomp : (fun z : V n => f (δ⁻¹ • z)) = f ∘ L := rfl
    rw [hcomp, h1]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    change ‖iteratedFDeriv ℝ r f (L x) (fun j => L (v j))‖ ≤ _
    refine ((iteratedFDeriv ℝ r f (L x)).le_opNorm _).trans ?_
    have hprod : (∏ j : Fin r, ‖L (v j)‖) ≤ (δ⁻¹) ^ r * ∏ j : Fin r, ‖v j‖ := by
      have hle_p : (∏ j : Fin r, ‖L (v j)‖) ≤ ∏ j : Fin r, (δ⁻¹ * ‖v j‖) := by
        gcongr with j _
        exact (L.le_opNorm (v j)).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
      simpa [Finset.prod_mul_distrib] using hle_p
    have hinv_ge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
    have hinv_le : (δ⁻¹) ^ r ≤ δ ^ (-(2 : ℝ)) := by
      calc (δ⁻¹) ^ r ≤ (δ⁻¹) ^ 2 := pow_le_pow_right₀ hinv_ge1 hr
        _ = δ ^ (-(2 : ℝ)) := by rw [inv_pow, Real.rpow_neg hδ.le, Real.rpow_two]
    have hstep := mul_le_mul (hfb r hr (L x)) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hBrem_nn
    calc _ ≤ B_rem * ((δ⁻¹) ^ r * ∏ j : Fin r, ‖v j‖) := hstep
      _ = (δ⁻¹) ^ r * (B_rem * ∏ j : Fin r, ‖v j‖) := by ring
      _ ≤ δ ^ (-(2 : ℝ)) * (B_rem * ∏ j : Fin r, ‖v j‖) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hBrem_nn (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = δ ^ (-(2 : ℝ)) * B_rem * ∏ j : Fin r, ‖v j‖ := by ring
  obtain ⟨hM0_cd, hM0_b⟩ := hscale_C2 _ hM0_cd_v (fun r hr v => (hM_b_v r hr v).1)
  obtain ⟨hM1_cd, hM1_b⟩ := hscale_C2 _ hM1_cd_v (fun r hr v => (hM_b_v r hr v).2)
  let M_prod : ℝ := 4 * C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * B_rem
  have hMprod_nn : 0 ≤ M_prod := mul_nonneg (by positivity) hBrem_nn
  have hmul_b : ∀ (M : V n → ℂ), ContDiff ℝ 2 M →
      (∀ r ≤ 2, ∀ x, ‖iteratedFDeriv ℝ r M x‖ ≤ δ ^ (-(2 : ℝ)) * B_rem) →
      ContDiff ℝ 2 (fun x => P x * M x) ∧ ∀ r ≤ 2, ∀ x, ‖iteratedFDeriv ℝ r (fun z => P z * M z) x‖ ≤ M_prod := by
    intro M hM_cd hMb
    refine ⟨hP_cd.mul hM_cd, fun r hr x => ?_⟩
    refine (norm_iteratedFDeriv_mul_le hP_cd hM_cd x (by exact_mod_cast hr)).trans ?_
    have ht : ∀ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i P x‖ * ‖iteratedFDeriv ℝ (r - i) M x‖ ≤
          (r.choose i : ℝ) * (C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6)) * (δ ^ (-(2 : ℝ)) * B_rem) := fun i hi => by
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hP_b i (hir.trans hr) x) (Nat.cast_nonneg _))
        (hMb (r - i) (by omega) x) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum ht).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    have h2r : (2 : ℝ) ^ r ≤ 4 := (pow_le_pow_right₀ (by norm_num) hr).trans_eq (by norm_num)
    have hpow : δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * δ ^ (-(2 : ℝ)) = δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    calc (2 : ℝ) ^ r * (C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6)) * (δ ^ (-(2 : ℝ)) * B_rem)
        = (2 : ℝ) ^ r * (C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * B_rem) := by rw [← hpow]; ring
      _ ≤ 4 * (C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * B_rem) :=
          mul_le_mul_of_nonneg_right h2r (mul_nonneg (by positivity) hBrem_nn)
      _ = M_prod := by dsimp only [M_prod]; ring
  obtain ⟨hG0_cd, hG0_b⟩ := hmul_b M0 hM0_cd hM0_b
  obtain ⟨hPM1_cd, hPM1_b⟩ := hmul_b M1 hM1_cd hM1_b
  let M_G : ℝ := 20 * C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) * B_rem
  have hMG_nn : 0 ≤ M_G := mul_nonneg (by positivity) hBrem_nn
  have hG0_le_MG : ∀ r ≤ 2, ∀ x, ‖iteratedFDeriv ℝ r G0 x‖ ≤ M_G := fun r hr x => by
    refine (hG0_b r hr x).trans ?_
    have h1 : δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) ≤ δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have h2 : 4 * C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) ≤ 20 * C_pref * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) := by
      nlinarith [Real.rpow_nonneg hδ.le (-((n + 1 : ℕ) : ℝ) / 2 - 10)]
    exact mul_le_mul_of_nonneg_right h2 hBrem_nn
  have hG1_cd : ContDiff ℝ 2 G1 := (contDiff_const.mul hG0_cd).add (contDiff_const.mul hPM1_cd)
  have hG1_le_MG : ∀ r ≤ 2, ∀ x, ‖iteratedFDeriv ℝ r G1 x‖ ≤ M_G := fun r hr x => by
    let c1 : ℂ := -Complex.I * ((‖p_loc‖ ^ 2 / h : ℝ) : ℂ)
    let c2 : ℂ := ((δ⁻¹ : ℝ) : ℂ)
    have hG1_eq : G1 = (c1 • G0) + (c2 • fun z => P z * M1 z) := rfl
    have hadd_eq : iteratedFDeriv ℝ r G1 x =
        iteratedFDeriv ℝ r (c1 • G0) x +
        iteratedFDeriv ℝ r (c2 • fun z => P z * M1 z) x := by
      rw [hG1_eq]
      exact congrFun (iteratedFDeriv_add
        ((hG0_cd.of_le (by exact_mod_cast hr)).const_smul c1)
        ((hPM1_cd.of_le (by exact_mod_cast hr)).const_smul c2)) x
    rw [hadd_eq,
      iteratedFDeriv_const_smul_apply ((hG0_cd.of_le (by exact_mod_cast hr)).contDiffAt),
      iteratedFDeriv_const_smul_apply ((hPM1_cd.of_le (by exact_mod_cast hr)).contDiffAt)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hc1 : ‖c1‖ ≤ 4 * δ ^ (-(2 : ℝ)) := by
      dsimp only [c1]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hh.le), div_eq_mul_inv,
        ← hδ2, show (δ ^ 2)⁻¹ = δ ^ (-(2 : ℝ)) by rw [Real.rpow_neg hδ.le, Real.rpow_two]]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hploc_le, norm_nonneg p_loc]) (Real.rpow_nonneg hδ.le _)
    have hc2 : ‖c2‖ ≤ δ ^ (-(2 : ℝ)) := by
      dsimp only [c2]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
    have hpow : δ ^ (-(2 : ℝ)) * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) = δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    have ha := mul_le_mul hc1 (hG0_b r hr x) (norm_nonneg _) (by positivity)
    have hb := mul_le_mul hc2 (hPM1_b r hr x) (norm_nonneg _) (by positivity)
    have hcomb : 4 * δ ^ (-(2 : ℝ)) * M_prod + δ ^ (-(2 : ℝ)) * M_prod = M_G := by
      dsimp only [M_prod, M_G]; rw [← hpow]; ring
    linarith
  have hDtr_ge : max 1 (max 1 (B 2 + 1 ^ 2)) ≤ D_tr := by
    dsimp only [D_tr]; simp only [one_pow]
    exact max_le (le_max_left _ _) (max_le (le_max_left _ _) (le_max_right _ _))
  have hfinal_le : max 1 (max 1 (B 2 + 1 ^ 2)) * M_G ≤
      C_pair * (1 / α) ^ P_rem * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) * δ ^ (K + 1) *
        gradedNorm K m_rem (stepLoss (n := n) w K) F_loc := by
    refine (mul_le_mul_of_nonneg_right hDtr_ge hMG_nn).trans ?_
    have heq : D_tr * M_G = (20 * D_tr * C_pref * C_rem) *
        ((1 / α) ^ P_rem * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 10) * δ ^ (K + 1) *
          gradedNorm K m_rem (stepLoss (n := n) w K) F_loc) := by
      dsimp only [M_G, B_rem]; ring
    rw [heq]
    have hDtr_pos : 0 ≤ D_tr := le_trans zero_le_one (le_max_left _ _)
    have hC_le : 20 * D_tr * C_pref * C_rem ≤ C_pair :=
      (by have : 0 ≤ D_tr * C_pref * C_rem := mul_nonneg (mul_nonneg hDtr_pos (by linarith)) (by linarith); linarith :
        20 * D_tr * C_pref * C_rem ≤ 40 * D_tr * C_pref * C_rem).trans (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_right hC_le (mul_nonneg (by positivity) (gradedNorm_nonneg _ _ _ _))).trans_eq ?_
    ring
  intro r hr
  constructor
  · rw [eventuallyEq_iteratedFDeriv_eq hev0 r]
    exact (norm_iteratedFDeriv_comp_C2_le hG0_cd (huk_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hMG_nn zero_le_one (hB_nn 2)
      (fun j hj => hG0_le_MG j hj (u_k 0)) huk1 huk2 r hr).trans hfinal_le
  · rw [eventuallyEq_iteratedFDeriv_eq hev1 r]
    exact (norm_iteratedFDeriv_comp_C2_le hG1_cd (huk_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hMG_nn zero_le_one (hB_nn 2)
      (fun j hj => hG1_le_MG j hj (u_k 0)) huk1 huk2 r hr).trans hfinal_le

/-- Interior billiard flight separation: if `Impact.flow Ω s z ∉ Collar.thin Ω (L⁻¹ ^ 2) L⁻¹` and `s`
stays distance `≥ b_* = 4 c_0 L⁻¹` away from BOTH endpoints `o.t k` and `o.t (k + 1)`, then
`sd Ω (o.atFlight k s) > c_0 L⁻²`, hence EVERY boundary point `y ∈ frontier Ω` is at distance `≥ c_0 L⁻²`! -/
theorem flight_interior_dist_ge {Ω : Set (V d)} (hΩ : Domain Ω) {r_c C_col : ℝ}
    (_hr_c : 0 < r_c) (hCcol : 1 ≤ C_col)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω ∧
      ContDiffAt ℝ ∞ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C_col)
    {z : State d} {o : Orbit d} (hreg : Regular Ω z o)
    {L : ℕ} (hL : 1 ≤ L) {c_0 : ℝ} (hc0_pos : 0 < c_0)
    (hc0_le1 : c_0 ≤ 1) (hc0_r : 4 * c_0 ≤ r_c) (hc0_C : 16 * C_col * c_0 ≤ 1)
    (k : ℤ) {s : ℝ}
    (hs_left : o.t k + 4 * c_0 * (L : ℝ)⁻¹ ≤ s)
    (hs_right : s ≤ o.t (k + 1) - 4 * c_0 * (L : ℝ)⁻¹)
    (hnot_thin : Impact.flow Ω s z ∉ Collar.thin Ω ((L : ℝ)⁻¹ ^ 2) (L : ℝ)⁻¹) :
    c_0 * (L : ℝ)⁻¹ ^ 2 ≤ sd Ω (o.atFlight k s) ∧
    ∀ y ∈ frontier Ω, c_0 * (L : ℝ)⁻¹ ^ 2 ≤ ‖y - o.atFlight k s‖ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLinv_pos : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  have hLinv_le1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
  have hs_mem : s ∈ Ioo (o.t k) (o.t (k + 1)) := ⟨by linarith [mul_pos (by positivity : 0 < 4 * c_0) hLinv_pos],
    by linarith [mul_pos (by positivity : 0 < 4 * c_0) hLinv_pos]⟩
  have hflow_pos : (Impact.flow Ω s z).1 = o.atFlight k s :=
    Collar.flight_position hΩ.2.2.1 hreg ⟨hs_mem.1.le, hs_mem.2.le⟩
  have hflow_vel : (Impact.flow Ω s z).2.val = o.u k := by
    have hf := Impact.flow_at hΩ.2.2.1 hreg (T := s) (i := k) ⟨hs_mem.1.le, hs_mem.2⟩
    simpa [Impact.embedState] using congrArg Prod.snd hf
  have hsd_gt : c_0 * (L : ℝ)⁻¹ ^ 2 < sd Ω (o.atFlight k s) := by
    by_contra hle
    push Not at hle
    have hsd_L2 : sd Ω (Impact.flow Ω s z).1 ≤ (L : ℝ)⁻¹ ^ 2 := by
      rw [hflow_pos]
      exact hle.trans (mul_le_of_le_one_left (sq_nonneg _) hc0_le1)
    have hinc_gt : (L : ℝ)⁻¹ < |inner ℝ (normal Ω (o.atFlight k s)) (o.u k)| := by
      by_contra hinc
      push Not at hinc
      apply hnot_thin
      refine ⟨hsd_L2, ?_⟩
      unfold Collar.incidence
      rwa [hflow_pos, hflow_vel]
    -- Along ray γ(τ) = o.atFlight k s + τ • v where v = ± o.u k is chosen so ⟨normal, v⟩ > L⁻¹,
    -- sd Ω (γ τ) drops below 0 at τ = 2 * c_0 * L⁻¹, contradicting γ τ ∈ Ω!
    let sign : ℝ := if 0 ≤ inner ℝ (normal Ω (o.atFlight k s)) (o.u k) then 1 else -1
    let v : V d := sign • o.u k
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v, sign]; split_ifs <;> simp [hreg.speed]
    have hval : (L : ℝ)⁻¹ < inner ℝ (normal Ω (o.atFlight k s)) v := by
      dsimp only [v, sign]
      split_ifs with h0
      · simpa [abs_of_nonneg h0] using hinc_gt
      · have hneg := not_le.mp h0
        simpa [inner_smul_right, abs_of_neg hneg] using hinc_gt
    let τ : ℝ := 2 * c_0 * (L : ℝ)⁻¹
    have hτ_pos : 0 < τ := by positivity
    let γ : ℝ → V d := fun r => o.atFlight k s + r • v
    have hγ_eq : ∀ r : ℝ, γ r = o.atFlight k (s + sign * r) := fun r => by
      dsimp only [γ, v, Orbit.atFlight]; rw [smul_smul]; module
    have hγ_in_Ω : ∀ r ∈ Icc 0 τ, γ r ∈ Ω := fun r hr => by
      rw [hγ_eq r]
      apply hreg.openFlight k
      have hsr : |sign * r| ≤ τ := by
        have hs1 : |sign| = 1 := by dsimp only [sign]; split_ifs <;> norm_num
        rw [abs_mul, hs1, one_mul, abs_of_nonneg hr.1]; exact hr.2
      have hsr' := abs_le.mp hsr
      constructor <;> linarith
    have hγ_sd_le : ∀ r ∈ Icc 0 τ, |sd Ω (γ r)| ≤ r_c := fun r hr => by
      have hlip := (Metric.lipschitz_infDist_pt Ωᶜ).dist_le_mul (γ r) (o.atFlight k s)
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at hlip
      have hdist : ‖γ r - o.atFlight k s‖ = r := by simp [γ, norm_smul, hv_norm, Real.norm_of_nonneg hr.1]
      rw [hdist] at hlip
      have hsd_gr : sd Ω (γ r) = infDist (γ r) Ωᶜ := by
        unfold sd; rw [infDist_zero_of_mem_closure (subset_closure (hγ_in_Ω r hr)), sub_zero]
      have hsd_0 : sd Ω (o.atFlight k s) = infDist (o.atFlight k s) Ωᶜ := by
        unfold sd; rw [infDist_zero_of_mem_closure (subset_closure (hreg.openFlight k s hs_mem)), sub_zero]
      have hsd_gr_nn : 0 ≤ sd Ω (γ r) := hsd_gr ▸ Metric.infDist_nonneg
      have hsd0_le : sd Ω (o.atFlight k s) ≤ c_0 * (L : ℝ)⁻¹ :=
        hle.trans (by nlinarith [sq_nonneg (L : ℝ)⁻¹])
      have h2c0 : τ ≤ 2 * c_0 := by dsimp only [τ]; nlinarith
      have h3c0 : c_0 * (L : ℝ)⁻¹ + τ ≤ r_c := by nlinarith
      rw [abs_of_nonneg hsd_gr_nn, hsd_gr]
      rw [hsd_0] at hsd0_le
      linarith [(abs_le.mp hlip).2, hr.2]
    have hnorm_diff : ∀ r ∈ Icc 0 τ, ‖normal Ω (γ r) - normal Ω (o.atFlight k s)‖ ≤ C_col * r := fun r hr => by
      have hdiff : ∀ q ∈ Icc 0 r, HasDerivAt (fun t => normal Ω (γ t)) (fderiv ℝ (normal Ω) (γ q) v) q := fun q hq => by
        have h1 := ((hcol (γ q) (hγ_sd_le q ⟨hq.1, hq.2.trans hr.2⟩)).2.2.1.differentiableAt (by simp)).hasFDerivAt
        have h2 : HasDerivAt γ v q := by
          simpa [γ, one_smul] using ((hasDerivAt_id q).smul_const v).const_add (o.atFlight k s)
        exact h1.comp_hasDerivAt q h2
      have hbd : ∀ q ∈ Icc 0 r, ‖fderiv ℝ (normal Ω) (γ q) v‖ ≤ C_col := fun q hq => by
        have h1 := (hcol (γ q) (hγ_sd_le q ⟨hq.1, hq.2.trans hr.2⟩)).2.2.2
        exact ((fderiv ℝ (normal Ω) (γ q)).le_opNorm v).trans (by rw [hv_norm, mul_one]; exact h1)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => normal Ω (γ t))
        (f' := fun q => fderiv ℝ (normal Ω) (γ q) v) (s := Icc 0 r) (C := C_col)
        (fun q hq => (hdiff q hq).hasDerivWithinAt) hbd (convex_Icc 0 r) ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩
      simpa [γ, Real.norm_of_nonneg hr.1] using hmvt
    have hsd_d : ∀ r ∈ Icc 0 τ, HasDerivAt (fun t => sd Ω (γ t)) (-inner ℝ (normal Ω (γ r)) v) r := fun r hr => by
      have h1 := ((hcol (γ r) (hγ_sd_le r hr)).1.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt γ v r := by
        simpa [γ, one_smul] using ((hasDerivAt_id r).smul_const v).const_add (o.atFlight k s)
      exact (h1.comp_hasDerivAt r h2).congr_deriv (by linarith [Variation.normal_eval Ω (γ r) v])
    have hderiv_le : ∀ r ∈ Icc 0 τ, -inner ℝ (normal Ω (γ r)) v ≤ -(3 / 4 : ℝ) * (L : ℝ)⁻¹ := fun r hr => by
      have h1 : |inner ℝ (normal Ω (γ r) - normal Ω (o.atFlight k s)) v| ≤ (1 / 4 : ℝ) * (L : ℝ)⁻¹ := by
        calc |inner ℝ (normal Ω (γ r) - normal Ω (o.atFlight k s)) v|
            ≤ ‖normal Ω (γ r) - normal Ω (o.atFlight k s)‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (C_col * r) * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right (hnorm_diff r hr) zero_le_one
          _ ≤ C_col * τ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hr.2 (by linarith)
          _ = (2 * C_col * c_0) * (L : ℝ)⁻¹ := by dsimp only [τ]; ring
          _ ≤ (1 / 4 : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hLinv_pos.le
      rw [inner_sub_left] at h1
      linarith [(abs_le.mp h1).1]
    let f : ℝ → ℝ := fun t => sd Ω (γ t) + (3 / 4 : ℝ) * (L : ℝ)⁻¹ * t
    have hf_d : ∀ r ∈ Icc 0 τ, HasDerivAt f (-inner ℝ (normal Ω (γ r)) v + (3 / 4 : ℝ) * (L : ℝ)⁻¹) r := fun r hr => by
      have hlin : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * (L : ℝ)⁻¹ * t) ((3 / 4 : ℝ) * (L : ℝ)⁻¹) r := by
        simpa using (hasDerivAt_id r).const_mul ((3 / 4 : ℝ) * (L : ℝ)⁻¹)
      exact (hsd_d r hr).add hlin
    have hmvt := (convex_Icc (0 : ℝ) τ).image_sub_le_mul_sub_of_deriv_le (f := f) (C := 0)
      (fun r hr => (hf_d r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hf_d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hf_d r (interior_subset hr)).deriv]; linarith [hderiv_le r (interior_subset hr)])
      0 ⟨le_rfl, hτ_pos.le⟩ τ ⟨hτ_pos.le, le_rfl⟩ hτ_pos.le
    have hsd_neg : sd Ω (γ τ) < 0 := by
      dsimp only [f, γ] at hmvt
      rw [zero_smul, add_zero] at hmvt
      have hdrop : (3 / 4 : ℝ) * (L : ℝ)⁻¹ * τ = (3 / 2 : ℝ) * (c_0 * (L : ℝ)⁻¹ ^ 2) := by
        dsimp only [τ]; ring
      nlinarith [mul_pos hc0_pos (sq_pos_of_pos hLinv_pos)]
    have hsd_nn : 0 ≤ sd Ω (γ τ) := by
      unfold sd
      rw [infDist_zero_of_mem_closure (subset_closure (hγ_in_Ω τ ⟨hτ_pos.le, le_rfl⟩)), sub_zero]
      exact infDist_nonneg
    linarith
  refine ⟨hsd_gt.le, fun y hy => ?_⟩
  have hsd_eq : sd Ω (o.atFlight k s) = infDist (o.atFlight k s) Ωᶜ := by
    unfold sd; rw [infDist_zero_of_mem_closure (subset_closure (hreg.openFlight k s hs_mem)), sub_zero]
  have hdist : infDist (o.atFlight k s) Ωᶜ ≤ ‖y - o.atFlight k s‖ := by
    rw [← dist_eq_norm, dist_comm]
    have hy_compl : y ∈ Ωᶜ := fun hmem => hy.2 (hΩ.2.2.1.interior_eq.symm ▸ hmem)
    exact Metric.infDist_le_dist_of_mem hy_compl
  linarith

/-- Complement `L²` tail decay for a Gaussian coherent state `packet h x₀ p` centered at `x₀ ∈ Ω`
with `sd Ω x₀ ≥ R > 0`: `∫_{Ωᶜ} ‖packet h x₀ p x‖² ≤ ((1 + d)^m * schwartzL2 m gaussSchwartz)^2 * (√h / R)^(2m)`! -/
theorem packet_complement_L2_decay {Ω : Set (V d)} (hΩ : Domain Ω) {x₀ p : V d} {R h : ℝ}
    (hR : 0 < R) (hsd : R ≤ sd Ω x₀) (hh : 0 < h) (m : ℕ) :
    IntegrableOn (fun x : V d => ‖packet h x₀ p x‖ ^ 2) Ωᶜ volume ∧
    (∫ x in Ωᶜ, ‖packet h x₀ p x‖ ^ 2) ≤
      ((1 + (d : ℝ)) ^ m * schwartzL2 m (gaussSchwartz (d := d))) ^ 2 * (Real.sqrt h / R) ^ (2 * m) := by
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hnorm_sq : ∀ x : V d, ‖packet h x₀ p x‖ ^ 2 = δ ^ (-(d : ℝ)) * gauss (δ⁻¹ • (x - x₀)) ^ 2 := fun x => by
    unfold packet
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _), Real.norm_of_nonneg (gauss_pos _).le, mul_pow,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le]
    congr 1; ring_nf
  have hint_all : Integrable (fun x : V d => ‖packet h x₀ p x‖ ^ 2) volume := by
    simp_rw [hnorm_sq]
    have h1 := (integrable_gauss_sq d).comp_smul (inv_ne_zero hδ.ne')
    have h2 := h1.comp_sub_right x₀
    exact h2.const_mul (δ ^ (-(d : ℝ)))
  refine ⟨hint_all.integrableOn, ?_⟩
  have hdist_compl : ∀ x ∈ Ωᶜ, R / δ ≤ ‖δ⁻¹ • (x - x₀)‖ := fun x hx => by
    have hsd_le : sd Ω x₀ ≤ infDist x₀ Ωᶜ := by
      unfold sd; linarith [Metric.infDist_nonneg (x := x₀) (s := Ω)]
    have hRx : R ≤ ‖x - x₀‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hsd.trans (hsd_le.trans (Metric.infDist_le_dist_of_mem hx))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hRx (inv_nonneg.mpr hδ.le)
  obtain ⟨hw_int, hw_le⟩ := weighted_L2_le_schwartzL2 m (gaussSchwartz (d := d))
  have hw_sq : ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖gaussSchwartz (d := d) Z‖) ^ 2 ≤
      ((1 + (d : ℝ)) ^ m * schwartzL2 m (gaussSchwartz (d := d))) ^ 2 := by
    have hnn : 0 ≤ ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖gaussSchwartz Z‖) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hw_le
    rwa [Real.mul_self_sqrt hnn, ← sq] at hsq
  have hpt : ∀ x ∈ Ωᶜ, ‖packet h x₀ p x‖ ^ 2 ≤
      (δ / R) ^ (2 * m) * (δ ^ (-(d : ℝ)) * ((1 + ‖δ⁻¹ • (x - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x - x₀))‖) ^ 2) := fun x hx => by
    rw [hnorm_sq x]
    have hge : R / δ ≤ 1 + ‖δ⁻¹ • (x - x₀)‖ := by linarith [hdist_compl x hx]
    have hpow : (R / δ) ^ (2 * m) ≤ (1 + ‖δ⁻¹ • (x - x₀)‖) ^ (2 * m) :=
      pow_le_pow_left₀ (div_pos hR hδ).le hge (2 * m)
    have hinv_eq : (δ / R) ^ (2 * m) * (R / δ) ^ (2 * m) = 1 := by
      rw [← mul_pow]; field_simp [hR.ne', hδ.ne']; simp
    have hgn : ‖gaussSchwartz (δ⁻¹ • (x - x₀))‖ = gauss (δ⁻¹ • (x - x₀)) := by
      simp [gaussSchwartz_apply, Real.norm_of_nonneg (gauss_pos _).le]
    rw [hgn, mul_pow, ← pow_mul, mul_comm m 2]
    have h1 := mul_le_mul_of_nonneg_right hpow (sq_nonneg (gauss (δ⁻¹ • (x - x₀))))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ.le (-(d : ℝ))))
      (pow_nonneg (div_pos hδ hR).le (2 * m))
    refine le_trans (le_of_eq ?_) h2
    calc δ ^ (-(d : ℝ)) * gauss (δ⁻¹ • (x - x₀)) ^ 2
        = 1 * (δ ^ (-(d : ℝ)) * gauss (δ⁻¹ • (x - x₀)) ^ 2) := (one_mul _).symm
      _ = ((δ / R) ^ (2 * m) * (R / δ) ^ (2 * m)) * (δ ^ (-(d : ℝ)) * gauss (δ⁻¹ • (x - x₀)) ^ 2) := by rw [hinv_eq]
      _ = (δ / R) ^ (2 * m) * (δ ^ (-(d : ℝ)) * ((R / δ) ^ (2 * m) * gauss (δ⁻¹ • (x - x₀)) ^ 2)) := by ring
  have hint_rhs : Integrable (fun x : V d =>
      (δ / R) ^ (2 * m) * (δ ^ (-(d : ℝ)) * ((1 + ‖δ⁻¹ • (x - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x - x₀))‖) ^ 2)) volume :=
    ((hw_int.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right x₀).const_mul _ |>.const_mul _
  have hle_all : (∫ x in Ωᶜ, ‖packet h x₀ p x‖ ^ 2) ≤
      ∫ x : V d, (δ / R) ^ (2 * m) *
        (δ ^ (-(d : ℝ)) * ((1 + ‖δ⁻¹ • (x - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x - x₀))‖) ^ 2) := by
    have h1 : (∫ x in Ωᶜ, ‖packet h x₀ p x‖ ^ 2) ≤
        ∫ x in Ωᶜ, (δ / R) ^ (2 * m) *
          (δ ^ (-(d : ℝ)) * ((1 + ‖δ⁻¹ • (x - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x - x₀))‖) ^ 2) :=
      setIntegral_mono_on hint_all.integrableOn hint_rhs.integrableOn hΩ.2.2.1.measurableSet.compl hpt
    exact h1.trans (setIntegral_le_integral hint_rhs (Eventually.of_forall fun _ => by positivity))
  -- Change variable x = x₀ + δ • Z on the whole-space integral!
  have hcov : (∫ x : V d, δ ^ (-(d : ℝ)) * ((1 + ‖δ⁻¹ • (x - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x - x₀))‖) ^ 2) =
      ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖gaussSchwartz Z‖) ^ 2 := by
    rw [integral_const_mul]
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun u : V d => ((1 + ‖δ⁻¹ • (u - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (u - x₀))‖) ^ 2) x₀
    rw [← hshift]
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
      (fun u : V d => ((1 + ‖δ⁻¹ • (x₀ + u - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x₀ + u - x₀))‖) ^ 2) δ
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hδ d)] at hscale
    have hinv : (∫ u : V d, ((1 + ‖δ⁻¹ • (x₀ + u - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x₀ + u - x₀))‖) ^ 2) =
        δ ^ d * ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖gaussSchwartz Z‖) ^ 2 := by
      have h1 : (∫ Z : V d, ((1 + ‖δ⁻¹ • (x₀ + δ • Z - x₀)‖) ^ m * ‖gaussSchwartz (δ⁻¹ • (x₀ + δ • Z - x₀))‖) ^ 2) =
          ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖gaussSchwartz Z‖) ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
        dsimp only
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      rw [← h1, hscale, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hδ d).ne', one_mul]
    rw [hinv, ← mul_assoc, Real.rpow_neg hδ.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hδ d).ne', one_mul]
  rw [integral_const_mul, hcov, mul_comm] at hle_all
  exact hle_all.trans (mul_le_mul_of_nonneg_right hw_sq (by positivity))

end Weyl.Dyn
