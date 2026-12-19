module

public import TwoTermWeylLawLean.R10DynUnitary

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate BigOperators

namespace Weyl.Dyn

open Dirichlet Boundary

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-- Standard `L²`-normalized Euclidean Gaussian `π^{-d/4} exp(-‖Z‖² / 2)`. -/
def gauss (Z : V d) : ℝ :=
  Real.pi ^ (-(d : ℝ) / 4) * Real.exp (-‖Z‖ ^ 2 / 2)

theorem gauss_pos (Z : V d) : 0 < gauss Z := by
  unfold gauss
  positivity

theorem gauss_contDiff : ContDiff ℝ ∞ (gauss (d := d)) := by
  unfold gauss
  have hsq : ContDiff ℝ ∞ (fun Z : V d => ‖Z‖ ^ 2) := by
    have : (fun Z : V d => ‖Z‖ ^ 2) = fun Z => inner ℝ Z Z :=
      funext fun Z => (real_inner_self_eq_norm_sq Z).symm
    rw [this]
    exact contDiff_id.inner ℝ contDiff_id
  exact contDiff_const.mul (hsq.neg.div_const 2).exp

theorem gauss_sq_eq (Z : V d) :
    gauss Z ^ 2 = Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖Z‖ ^ 2) := by
  unfold gauss
  rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.exp_natCast_mul]
  congr 1 <;> ring_nf

theorem integrable_gauss_sq (d : ℕ) : Integrable (fun Z : V d => gauss Z ^ 2) := by
  simp_rw [gauss_sq_eq]
  refine Integrable.const_mul ?_ _
  let e : MeasurableEquiv (V d) (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(x i) ^ 2)) :=
    Integrable.fintype_prod (f := fun (_ : Fin d) (r : ℝ) => Real.exp (-r ^ 2))
      (fun _ => by simpa using integrable_exp_neg_mul_sq zero_lt_one)
  have heq : (fun Z : V d => Real.exp (-‖Z‖ ^ 2)) =
      (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(x i) ^ 2)) ∘ e := by
    ext Z
    simp only [Function.comp_apply, e, MeasurableEquiv.coe_toLp_symm]
    rw [EuclideanSpace.norm_sq_eq, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact hmp.integrable_comp_of_integrable hprod

theorem integral_gauss_sq (d : ℕ) : (∫ Z : V d, gauss Z ^ 2) = 1 := by
  let e : MeasurableEquiv (V d) (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  simp_rw [gauss_sq_eq, integral_const_mul]
  have hexp : (∫ Z : V d, Real.exp (-‖Z‖ ^ 2)) = Real.pi ^ ((d : ℝ) / 2) := by
    have hcomp : (∫ Z : V d, Real.exp (-‖Z‖ ^ 2)) =
        ∫ Z : V d, (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(x i) ^ 2)) (e Z) := by
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      simp only [e, MeasurableEquiv.coe_toLp_symm]
      rw [EuclideanSpace.norm_sq_eq, ← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hcomp, hmp.integral_comp' (g := fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(x i) ^ 2)),
      MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin d) (r : ℝ) => Real.exp (-r ^ 2))]
    have h1d : (∫ r : ℝ, Real.exp (-r ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  rw [hexp, ← Real.rpow_add Real.pi_pos]
  ring_nf
  simp

theorem integrable_gauss_shift {δ : ℝ} (hδ : 0 < δ) (y : V d) :
    Integrable (fun x : V d => gauss (δ⁻¹ • (y - x)) ^ 2) := by
  have h2 : Integrable (fun z : V d => gauss (δ⁻¹ • z) ^ 2) :=
    (integrable_gauss_sq d).comp_smul (inv_ne_zero hδ.ne')
  simpa using h2.comp_sub_left y

theorem integral_gauss_shift {δ : ℝ} (hδ : 0 < δ) (y : V d) :
    (∫ x : V d, gauss (δ⁻¹ • (y - x)) ^ 2) = δ ^ d := by
  have hsub : (∫ x : V d, gauss (δ⁻¹ • (y - x)) ^ 2) = ∫ z : V d, gauss (δ⁻¹ • z) ^ 2 := by
    simpa using integral_sub_left_eq_self (fun z : V d => gauss (δ⁻¹ • z) ^ 2) volume y
  rw [hsub]
  have hsmul := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
    (fun z : V d => gauss z ^ 2) δ⁻¹
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hδ d),
    smul_eq_mul, integral_gauss_sq, mul_one] at hsmul
  exact hsmul

/-- Semiclassical Gaussian coherent state `g_{h,x,p}(y) = h^{-d/4} e^{i ⟨p, y - x⟩ / h} g((y - x) / √h)`. -/
def packet (h : ℝ) (x p : V d) : Func d := fun y =>
  ((Real.sqrt h ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ)) *
    (gauss ((Real.sqrt h)⁻¹ • (y - x)) : ℂ)

theorem packet_contDiff (h : ℝ) (x p : V d) : ContDiff ℝ ∞ (packet h x p) := by
  unfold packet
  have hlin : ContDiff ℝ ∞ (fun y : V d => (Real.sqrt h)⁻¹ • (y - x)) :=
    (contDiff_id.sub contDiff_const).const_smul (Real.sqrt h)⁻¹
  have hphase : ContDiff ℝ ∞ (fun y : V d => inner ℝ p (y - x) / h) :=
    (((innerSL ℝ p).contDiff).comp (contDiff_id.sub contDiff_const)).div_const h
  exact (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hphase)).cexp)).mul
    (Complex.ofRealCLM.contDiff.comp (gauss_contDiff.comp hlin))

theorem packet_memLp (hΩ : Domain Ω) (h : ℝ) (x p : V d) :
    MemLp (packet h x p) 2 (dx Ω) :=
  bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (packet_contDiff h x p).continuous

/-- Coherent state restricted to `Ω`, viewed as an element of `Space Ω`. -/
def packetLp (hΩ : Domain Ω) (h : ℝ) (x p : V d) : Space Ω :=
  (packet_memLp hΩ h x p).toLp (packet h x p)

theorem packetLp_ae (hΩ : Domain Ω) (h : ℝ) (x p : V d) :
    (packetLp hΩ h x p : Func d) =ᵐ[dx Ω] packet h x p :=
  (packet_memLp hΩ h x p).coeFn_toLp

theorem inner_packetLp (hΩ : Domain Ω) (h : ℝ) (x p : V d) (u : Space Ω) :
    ⟪packetLp hΩ h x p, u⟫ = pair Ω u (packet h x p) := by
  rw [inner_pair]
  exact pair_congr EventuallyEq.rfl (packetLp_ae hΩ h x p)

/-- Localized product `u · g((· - x)/√h)` belongs to `L²(Ω)`. -/
private theorem localized_memLp (hΩ : Domain Ω) {h : ℝ} (x : V d) (u : Space Ω) :
    MemLp (fun y => u y * (gauss ((Real.sqrt h)⁻¹ • (y - x)) : ℂ)) 2 (dx Ω) := by
  have hc : Continuous (fun y : V d => gauss ((Real.sqrt h)⁻¹ • (y - x))) :=
    gauss_contDiff.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  refine ((Lp.memLp u).const_mul ((max C 0 : ℝ) : ℂ)).mono
    ((Lp.stronglyMeasurable u).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (le_max_right C 0), mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC y (subset_closure hy)).trans (le_max_left C 0)) (norm_nonneg _)

/-- Exact pointwise Plancherel relation between `⟪packetLp hΩ h x (2πh • ξ), u⟫` and `transform Ω`. -/
private theorem norm_packetLp_scale (hΩ : Domain Ω) {h : ℝ} (hh : 0 < h) (x : V d) (u : Space Ω)
    (ξ : V d) :
    ‖⟪packetLp hΩ h x ((2 * Real.pi * h) • ξ), u⟫‖ ^ 2 =
      (Real.sqrt h) ^ (-(d : ℝ)) *
        ‖transform Ω ((localized_memLp hΩ (h := h) x u).toLp _) ξ‖ ^ 2 := by
  let δ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  let hw_mem := localized_memLp hΩ (h := h) x u
  let wLp : Space Ω := hw_mem.toLp _
  rw [inner_packetLp, transform_eq hΩ.2.2.1]
  have hpair : pair Ω u (packet h x ((2 * Real.pi * h) • ξ)) =
      ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ)) *
        ∫ y, wLp y * phase ξ y ∂dx Ω := by
    unfold pair packet
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw_mem.coeFn_toLp] with y hy
    rw [hy]
    have hconj : conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((inner ℝ ((2 * Real.pi * h) • ξ) (y - x) / h : ℝ) : ℂ)) *
        (gauss (δ⁻¹ • (y - x)) : ℂ)) =
        ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((inner ℝ ((2 * Real.pi * h) • ξ) (y - x) / h : ℝ) : ℂ)) *
          (gauss (δ⁻¹ • (y - x)) : ℂ) := by
      simp [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [hconj]
    have hexp : Complex.exp (-Complex.I * ((inner ℝ ((2 * Real.pi * h) • ξ) (y - x) / h : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ)) * phase ξ y := by
      unfold phase
      rw [Real.fourierChar_apply, ← Complex.exp_add]
      congr 1
      rw [real_inner_smul_left, inner_sub_right]
      have hhne : h ≠ 0 := hh.ne'
      have hcalc : 2 * Real.pi * h * (inner ℝ ξ y - inner ℝ ξ x) / h =
          2 * Real.pi * inner ℝ ξ y - 2 * Real.pi * inner ℝ ξ x := by
        field_simp [hhne]
      rw [hcalc, real_inner_comm x ξ, real_inner_comm y ξ]
      push_cast
      ring
    rw [hexp]
    ring
  rw [hpair, norm_mul, norm_mul,
    show Complex.I * ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) =
      ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _), mul_pow,
    ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le]
  congr 2
  ring

/-- At fixed center `x`, integrating `‖⟨g_{h,x,p}, u⟩‖²` over momentum `p` gives the localized mass
via Plancherel (`Dirichlet.transform_sq`). -/
theorem resolution_momentum (hΩ : Domain Ω) {h : ℝ} (hh : 0 < h) (x : V d) (u : Space Ω) :
    (∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) =
      (2 * Real.pi * h) ^ d * (Real.sqrt h) ^ (-(d : ℝ)) *
        ∫ y, ‖u y‖ ^ 2 * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2 ∂dx Ω := by
  let hw_mem := localized_memLp hΩ (h := h) x u
  let wLp : Space Ω := hw_mem.toLp _
  have hcpos : 0 < 2 * Real.pi * h := by positivity
  have hchg : (∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) =
      (2 * Real.pi * h) ^ d * ∫ ξ : V d, ‖⟪packetLp hΩ h x ((2 * Real.pi * h) • ξ), u⟫‖ ^ 2 := by
    have hsmul := (Measure.integral_comp_smul (μ := (volume : Measure (V d)))
      (fun p : V d => ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) (2 * Real.pi * h)).symm
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hcpos d)),
      inv_smul_eq_iff₀ (pow_ne_zero d hcpos.ne')] at hsmul
    simpa [smul_eq_mul] using hsmul
  rw [hchg]
  simp_rw [norm_packetLp_scale hΩ hh x u, integral_const_mul]
  rw [(transform_sq hΩ.2.2.1 hΩ.2.2.2.1 wLp).2, ← L2_sq, ← mul_assoc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hw_mem.coeFn_toLp] with y hy
  rw [hy]
  simp [Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le, mul_pow]

/-- Momentum-integrability of `‖⟪packetLp hΩ h x p, u⟫‖²`. -/
private theorem integrable_norm_packetLp_sq (hΩ : Domain Ω) {h : ℝ} (hh : 0 < h) (x : V d) (u : Space Ω) :
    Integrable (fun p : V d => ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := by
  have hcpos : 0 < 2 * Real.pi * h := by positivity
  let hw_mem := localized_memLp hΩ (h := h) x u
  have hts := (transform_sq hΩ.2.2.1 hΩ.2.2.2.1 (hw_mem.toLp _)).1.const_mul ((Real.sqrt h) ^ (-(d : ℝ)))
  have hcomp := hts.comp_smul (inv_ne_zero hcpos.ne')
  refine hcomp.congr (Eventually.of_forall fun p => ?_)
  dsimp only
  have heq : p = (2 * Real.pi * h) • ((2 * Real.pi * h)⁻¹ • p) := by
    rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  conv_rhs => rw [heq]
  exact (norm_packetLp_scale hΩ hh x u ((2 * Real.pi * h)⁻¹ • p)).symm

/-- Tonelli swap for the Gaussian convolution mass `∫ x, ∫ y, ‖u y‖² g((y - x)/δ)² dy dx`. -/
private theorem gauss_mass_integrable_and_integral (hΩ : Domain Ω) {δ : ℝ} (hδ : 0 < δ) (u : Space Ω) :
    Integrable (fun x : V d => ∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω) ∧
    (∫ x : V d, ∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω) = δ ^ d * ‖u‖ ^ 2 := by
  have : SigmaFinite (dx Ω) := by have := finite_dx hΩ.2.2.2.1; infer_instance
  have hf_meas : Measurable fun q : V d × V d => ‖u q.2‖ ^ 2 * gauss (δ⁻¹ • (q.2 - q.1)) ^ 2 := by
    have hu_m : Measurable (u : Func d) := (Lp.stronglyMeasurable u).measurable
    have hg_m : Measurable fun q : V d × V d => gauss (δ⁻¹ • (q.2 - q.1)) ^ 2 :=
      ((gauss_contDiff.continuous.comp (by fun_prop)).pow 2).measurable
    exact ((hu_m.comp measurable_snd).norm.pow_const 2).mul hg_m
  have hlint : ∫⁻ x : V d, ∫⁻ y : V d,
        ENNReal.ofReal (‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2) ∂dx Ω ∂volume =
      ENNReal.ofReal (δ ^ d * ‖u‖ ^ 2) := by
    rw [lintegral_lintegral_swap hf_meas.ennreal_ofReal.aemeasurable]
    have hinner_l : ∀ y : V d,
        (∫⁻ x : V d, ENNReal.ofReal (‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2) ∂volume) =
        ENNReal.ofReal (‖u y‖ ^ 2 * δ ^ d) := fun y => by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_gauss_shift hδ y).const_mul _)
        (Eventually.of_forall fun _ => by positivity), integral_const_mul, integral_gauss_shift hδ y]
    simp_rw [hinner_l]
    have hu2 : Integrable (fun y : V d => ‖u y‖ ^ 2 * δ ^ d) (dx Ω) :=
      ((Lp.memLp u).norm.integrable_sq).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hu2 (Eventually.of_forall fun _ => by positivity),
      integral_mul_const, L2_sq, mul_comm]
  have hnonneg : ∀ x : V d, 0 ≤ ∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω :=
    fun _ => integral_nonneg fun _ => by positivity
  have houter_l : (∫⁻ x : V d, ENNReal.ofReal
      (∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω)) =
      ENNReal.ofReal (δ ^ d * ‖u‖ ^ 2) := by
    rw [← hlint]
    refine lintegral_congr fun x => ?_
    have hy_int : Integrable (fun y : V d => ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2) (dx Ω) := by
      have hc : Continuous (fun y : V d => gauss (δ⁻¹ • (y - x)) ^ 2) :=
        (gauss_contDiff.continuous.comp (by fun_prop)).pow 2
      obtain ⟨C, hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
      refine ((Lp.memLp u).norm.integrable_sq.mul_const C).mono'
        (((Lp.memLp u).norm.aestronglyMeasurable.pow 2).mul hc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC y (subset_closure hy))) (sq_nonneg _)
    exact ofReal_integral_eq_lintegral_ofReal hy_int (Eventually.of_forall fun _ => by positivity)
  have houter_int : Integrable (fun x : V d => ∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω) := by
    refine ⟨(hf_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ x : V d, ‖∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω‖ₑ =
        ENNReal.ofReal (∫ y : V d, ‖u y‖ ^ 2 * gauss (δ⁻¹ • (y - x)) ^ 2 ∂dx Ω) := fun x =>
      Real.eNorm_eq_ofReal (hnonneg x)
    simp_rw [hrew, houter_l]
    exact ENNReal.ofReal_lt_top
  refine ⟨houter_int, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal houter_int (Eventually.of_forall hnonneg)
  rw [houter_l] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) (by positivity)).mp hof

/-- Exact coherent-state resolution of the identity (`eq:positive` of the paper):
`(2πh)^{-d} ∫_x ∫_p ‖⟨g_{h,x,p}^Ω, u⟩‖² dp dx = ‖u‖²`. -/
theorem resolution_identity (hΩ : Domain Ω) {h : ℝ} (hh : 0 < h) (u : Space Ω) :
    (2 * Real.pi * h) ^ (-(d : ℝ)) *
      (∫ x : V d, ∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) = ‖u‖ ^ 2 := by
  let δ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hcpos : 0 < 2 * Real.pi * h := by positivity
  simp_rw [resolution_momentum hΩ hh _ u, integral_const_mul]
  have hcancel : (2 * Real.pi * h) ^ (-(d : ℝ)) * ((2 * Real.pi * h) ^ d * δ ^ (-(d : ℝ))) =
      δ ^ (-(d : ℝ)) := by
    rw [← mul_assoc, ← Real.rpow_natCast (2 * Real.pi * h), ← Real.rpow_add hcpos, neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [← mul_assoc, hcancel, (gauss_mass_integrable_and_integral hΩ hδ u).2,
    ← Real.rpow_natCast δ d, ← mul_assoc, ← Real.rpow_add hδ, neg_add_cancel,
    Real.rpow_zero, one_mul]

/-- Coherent-state radial-integrated spectral weight at phase point `z = (x, v)` and mode `j`. -/
def packetWeight (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (θ : ℝ → ℝ) (z : State d) (j : ℕ) : ℝ :=
  ∫ ρ in Ioi (0 : ℝ), θ ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2

/-- Remainder weight `1 - (2πh)^{-d} ∫_G packetWeight dL` in the positive decomposition (`eq:positive`). -/
def restWeight (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (θ : ℝ → ℝ) (G : Set (State d)) (j : ℕ) : ℝ :=
  1 - (2 * Real.pi * h) ^ (-(d : ℝ)) * ∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω

private theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi hf).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- Polar-coordinate bound for `packetWeight` at fixed spatial center `x`. -/
private theorem polar_packetWeight_le (hΩ : Domain Ω) {h : ℝ} (hS : BasisFor Ω D σ S)
    {θ : ℝ → ℝ} (hθ0 : ∀ ρ, 0 ≤ θ ρ) (hθ1 : ∀ ρ, θ ρ ≤ 1) (j : ℕ) (x : V d) :
    (∫⁻ v : Dir d, ENNReal.ofReal (packetWeight Ω h S θ (x, v) j) ∂directions d) ≤
      ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, modeVec hS j⟫‖ ^ 2) := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (V d) := inferInstance
  let u : Space Ω := modeVec hS j
  have hpair_eq : ∀ p : V d,
      ‖pair Ω (S.φ j).f (packet h x p)‖ ^ 2 = ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2 := fun p => by
    rw [inner_packetLp, pair_congr (modeVec_ae hS j) EventuallyEq.rfl]
  have hmp := (volume : Measure (V d)).measurePreserving_homeomorphUnitSphereProd
  have hmeas_p : Measurable (fun p : V d => ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2)) := by
    have hcont_pair : Continuous (fun p : V d => pair Ω u (packet h x p)) := by
      refine continuous_of_dominated (bound := fun y => ‖u y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) *
          gauss ((Real.sqrt h)⁻¹ • (y - x)))) ?_ ?_ ?_ ?_
      · intro p
        exact ((Lp.stronglyMeasurable u).mul
          (Complex.continuous_conj.comp (packet_contDiff h x p).continuous).stronglyMeasurable).aestronglyMeasurable
      · intro p
        refine Eventually.of_forall fun y => ?_
        unfold packet
        rw [norm_mul, map_mul, map_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
          Complex.norm_conj,
          show Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ) = ((inner ℝ p (y - x) / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg h) _),
          Real.norm_of_nonneg (gauss_pos _).le]
      · have hc : Continuous (fun y : V d => Real.sqrt h ^ (-(d : ℝ) / 2) *
            gauss ((Real.sqrt h)⁻¹ • (y - x))) :=
          continuous_const.mul (gauss_contDiff.continuous.comp (by fun_prop))
        obtain ⟨C, hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
        have := finite_dx hΩ.2.2.2.1
        refine (((Lp.memLp u).integrable (by norm_num)).norm.mul_const C).mono'
          ((Lp.memLp u).norm.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg h) _) (gauss_pos _).le))]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC y (subset_closure hy))) (norm_nonneg _)
      · refine Eventually.of_forall fun y => ?_
        unfold packet
        have hin : Continuous (fun p : V d => inner ℝ p (y - x) / h) :=
          (continuous_id.inner continuous_const).div_const h
        exact continuous_const.mul (Complex.continuous_conj.comp
          ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hin)).cexp)).mul
            continuous_const))
    have hc : Continuous (fun p : V d => ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := by
      have heq : (fun p : V d => ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) =
          fun p => ‖pair Ω u (packet h x p)‖ ^ 2 := funext fun p => by rw [inner_packetLp]
      rw [heq]
      exact hcont_pair.norm.pow 2
    exact hc.measurable.ennreal_ofReal
  have heq_pol : (∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2)) =
      ∫⁻ v : Dir d, ∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1) * ‖⟪packetLp hΩ h x (ρ • v.val), u⟫‖ ^ 2) ∂volume ∂directions d := by
    have h0 : (∫⁻ p : ({(0 : V d)}ᶜ : Set (V d)),
          ENNReal.ofReal (‖⟪packetLp hΩ h x p.val, u⟫‖ ^ 2) ∂(volume.comap Subtype.val)) =
        ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := by
      have hrc : (volume : Measure (V d)).restrict ({(0 : V d)}ᶜ : Set (V d)) = volume :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simp))
      rw [lintegral_subtype_comap (f := fun p : V d => ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2))
        (measurableSet_singleton _).compl, hrc]
    rw [← h0]
    have h1 := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (f := fun q : Dir d × Ioi (0 : ℝ) => ENNReal.ofReal (‖⟪packetLp hΩ h x (q.2.1 • q.1.1), u⟫‖ ^ 2))
    have hpt : (∫⁻ p : ({(0 : V d)}ᶜ : Set (V d)),
          ENNReal.ofReal (‖⟪packetLp hΩ h x p.val, u⟫‖ ^ 2) ∂(volume.comap Subtype.val)) =
        ∫⁻ p : ({(0 : V d)}ᶜ : Set (V d)),
          ENNReal.ofReal (‖⟪packetLp hΩ h x ((homeomorphUnitSphereProd (V d) p).2.1 •
            (homeomorphUnitSphereProd (V d) p).1.1), u⟫‖ ^ 2) ∂(volume.comap Subtype.val) := by
      refine lintegral_congr fun p => ?_
      simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.2)]
    rw [hpt, h1, lintegral_prod]
    · refine lintegral_congr fun v => ?_
      have hvol_ioi : Measure.volumeIoiPow (Module.finrank ℝ (V d) - 1) =
          (volume.comap Subtype.val).withDensity fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1)) := by
        simp [Measure.volumeIoiPow]
      rw [hvol_ioi]
      dsimp only
      have hmf : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) :=
        ENNReal.continuous_ofReal.measurable.comp (continuous_subtypeVal.pow (d - 1)).measurable
      have hmg : Measurable (fun y : Ioi (0 : ℝ) =>
          ENNReal.ofReal (‖⟪packetLp hΩ h x (y.1 • v.val), u⟫‖ ^ 2)) :=
        hmeas_p.comp (continuous_subtypeVal.smul continuous_const).measurable
      rw [lintegral_withDensity_eq_lintegral_mul _ hmf hmg]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap
        (f := fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) * ENNReal.ofReal (‖⟪packetLp hΩ h x (ρ • v.val), u⟫‖ ^ 2))
        measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
    · exact (hmeas_p.comp ((continuous_subtypeVal.comp continuous_snd).smul
        (continuous_subtypeVal.comp continuous_fst) |>.measurable)).aemeasurable
  rw [heq_pol]
  refine lintegral_mono fun v => ?_
  calc
    ENNReal.ofReal (packetWeight Ω h S θ (x, v) j)
        ≤ ∫⁻ ρ in Ioi (0 : ℝ),
            ENNReal.ofReal (θ ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h x (ρ • v.val))‖ ^ 2) := by
          unfold packetWeight
          exact ofReal_integral_le_lintegral
            ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ =>
              mul_nonneg (mul_nonneg (hθ0 ρ) (pow_nonneg (le_of_lt hρ) _)) (sq_nonneg _))
    _ ≤ ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (d - 1) * ‖⟪packetLp hΩ h x (ρ • v.val), u⟫‖ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioi fun ρ hρ => ?_
        rw [hpair_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : θ ρ * ρ ^ (d - 1) ≤ 1 * ρ ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (hθ1 ρ) (pow_nonneg (le_of_lt hρ) _)
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- Exact positivity `0 ≤ restWeight ≤ 1` for every mode `j`, radial cutoff `0 ≤ θ ≤ 1`,
and measurable set `G ⊆ Ω ×ˢ univ` (NO regularity required on `G`). -/
theorem restWeight_bounds (hΩ : Domain Ω) {h : ℝ} (hh : 0 < h) (hS : BasisFor Ω D σ S)
    {θ : ℝ → ℝ} (hθ_meas : Measurable θ) (hθ0 : ∀ ρ, 0 ≤ θ ρ) (hθ1 : ∀ ρ, θ ρ ≤ 1)
    {G : Set (State d)} (hG : MeasurableSet G) (j : ℕ) :
    0 ≤ restWeight Ω h S θ G j ∧ restWeight Ω h S θ G j ≤ 1 := by
  let u : Space Ω := modeVec hS j
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    have ho := modeVec_orthonormal hS
    rw [ho.1 j, one_pow]
  have hpw_nonneg : ∀ z : State d, 0 ≤ packetWeight Ω h S θ z j := fun z =>
    setIntegral_nonneg measurableSet_Ioi fun ρ hρ =>
      mul_nonneg (mul_nonneg (hθ0 ρ) (pow_nonneg (le_of_lt hρ) _)) (sq_nonneg _)
  have hcpos : 0 < 2 * Real.pi * h := by positivity
  have hres_l : (∫⁻ x : V d, ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi * h) ^ d) := by
    have hres := resolution_identity hΩ hh u
    rw [hu_norm] at hres
    have hfull : (∫ x : V d, ∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) = (2 * Real.pi * h) ^ d := by
      have h1 : (2 * Real.pi * h) ^ (d : ℝ) *
          ((2 * Real.pi * h) ^ (-(d : ℝ)) * ∫ x : V d, ∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) =
          (2 * Real.pi * h) ^ (d : ℝ) * 1 := congrArg _ hres
      rw [← mul_assoc, ← Real.rpow_add hcpos, add_neg_cancel, Real.rpow_zero, one_mul, mul_one,
        Real.rpow_natCast] at h1
      exact h1
    have houter_int : Integrable (fun x : V d => ∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := by
      simp_rw [resolution_momentum hΩ hh _ u]
      exact (gauss_mass_integrable_and_integral hΩ (Real.sqrt_pos.mpr hh) u).1.const_mul _
    rw [← hfull, ofReal_integral_eq_lintegral_ofReal houter_int
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_norm_packetLp_sq hΩ hh x u)
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hpolar_le : ∀ x : V d,
      (∫⁻ v : Dir d, ENNReal.ofReal (packetWeight Ω h S θ (x, v) j) ∂directions d) ≤
        ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) :=
    polar_packetWeight_le hΩ hS hθ0 hθ1 j
  have hG_le : ENNReal.ofReal (∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω) ≤
      ENNReal.ofReal ((2 * Real.pi * h) ^ d) := by
    have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
    have hliou_le : liouville Ω ≤ (volume : Measure (V d)).prod (directions d) := by
      unfold liouville dx
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    calc
      ENNReal.ofReal (∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω)
          ≤ ∫⁻ z in G, ENNReal.ofReal (packetWeight Ω h S θ z j) ∂liouville Ω :=
            ofReal_integral_le_lintegral (Eventually.of_forall hpw_nonneg)
      _ ≤ ∫⁻ z, ENNReal.ofReal (packetWeight Ω h S θ z j) ∂((volume : Measure (V d)).prod (directions d)) :=
            (setLIntegral_le_lintegral G _).trans (lintegral_mono' hliou_le le_rfl)
      _ = ∫⁻ x : V d, ∫⁻ v : Dir d, ENNReal.ofReal (packetWeight Ω h S θ (x, v) j) ∂directions d := by
            refine lintegral_prod _ ?_
            have hcont : Continuous (fun q : State d × ℝ =>
                ‖pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))‖ ^ 2) := by
              have hc_mem : Continuous (fun q : State d × ℝ =>
                  pair Ω u (packet h q.1.1 (q.2 • q.1.2.val))) := by
                refine continuous_of_dominated
                  (bound := fun y => ‖u y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4)))
                  ?_ ?_ ?_ ?_
                · intro q
                  exact ((Lp.stronglyMeasurable u).mul
                    (Complex.continuous_conj.comp
                      (packet_contDiff h q.1.1 (q.2 • q.1.2.val)).continuous).stronglyMeasurable).aestronglyMeasurable
                · intro q
                  refine Eventually.of_forall fun y => ?_
                  unfold packet gauss
                  rw [norm_mul, map_mul, map_mul, norm_mul, norm_mul, Complex.norm_conj,
                    Complex.norm_conj, Complex.norm_conj,
                    show Complex.I * ((inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h : ℝ) : ℂ) =
                      ((inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h : ℝ) : ℂ) * Complex.I by ring,
                    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg h) _),
                    Real.norm_of_nonneg (by positivity)]
                  have hexp : Real.exp (-‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖ ^ 2 / 2) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖])
                  have h1 : Real.pi ^ (-(d : ℝ) / 4) * Real.exp (-‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖ ^ 2 / 2) ≤
                      Real.pi ^ (-(d : ℝ) / 4) := by
                    simpa using mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg Real.pi_pos.le _)
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Real.sqrt_nonneg h) _)) (norm_nonneg _)
                · have := finite_dx hΩ.2.2.2.1
                  exact ((Lp.memLp u).integrable (by norm_num)).norm.mul_const _
                · refine Eventually.of_forall fun y => ?_
                  unfold packet gauss
                  have hdir : Continuous (fun q : State d × ℝ => q.2 • q.1.2.val) := by
                    fun_prop
                  have hin : Continuous (fun q : State d × ℝ => inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h) :=
                    (hdir.inner (by fun_prop)).div_const h
                  have hg : Continuous (fun q : State d × ℝ =>
                      Real.pi ^ (-(d : ℝ) / 4) * Real.exp (-‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖ ^ 2 / 2)) := by
                    fun_prop
                  exact continuous_const.mul
                    (Complex.continuous_conj.comp
                      ((continuous_const.mul ((continuous_const.mul
                        (Complex.continuous_ofReal.comp hin)).cexp)).mul
                        (Complex.continuous_ofReal.comp hg)))
              have hc_pair : Continuous (fun q : State d × ℝ =>
                  pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))) := by
                have heq : (fun q : State d × ℝ => pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))) =
                    fun q => pair Ω u (packet h q.1.1 (q.2 • q.1.2.val)) :=
                  funext fun q => (pair_congr (modeVec_ae hS j) EventuallyEq.rfl).symm
                rw [heq]; exact hc_mem
              exact hc_pair.norm.pow 2
            have hm_int : Measurable fun z : State d => packetWeight Ω h S θ z j := by
              unfold packetWeight
              refine StronglyMeasurable.measurable ?_
              refine StronglyMeasurable.integral_prod_right ?_
              have hm : Measurable fun q : State d × ℝ =>
                  θ q.2 * q.2 ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))‖ ^ 2 :=
                ((hθ_meas.comp measurable_snd).mul (measurable_snd.pow_const _)).mul hcont.measurable
              exact hm.stronglyMeasurable
            exact hm_int.ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ x : V d, ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) :=
            lintegral_mono hpolar_le
      _ = ENNReal.ofReal ((2 * Real.pi * h) ^ d) := hres_l
  have hint_nonneg : 0 ≤ ∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω :=
    setIntegral_nonneg hG fun z _ => hpw_nonneg z
  have hint_le : (∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω) ≤ (2 * Real.pi * h) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hG_le
  unfold restWeight
  constructor
  · have hmul : (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω) ≤ 1 := by
      calc
        (2 * Real.pi * h) ^ (-(d : ℝ)) * (∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω)
            ≤ (2 * Real.pi * h) ^ (-(d : ℝ)) * (2 * Real.pi * h) ^ d :=
              mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hcpos.le _)
        _ = 1 := by
              rw [← Real.rpow_natCast (2 * Real.pi * h), ← Real.rpow_add hcpos, neg_add_cancel,
                Real.rpow_zero]
    linarith
  · have hmul : 0 ≤ (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, packetWeight Ω h S θ z j ∂liouville Ω) :=
      mul_nonneg (Real.rpow_nonneg hcpos.le _) hint_nonneg
    linarith

end Weyl.Dyn
