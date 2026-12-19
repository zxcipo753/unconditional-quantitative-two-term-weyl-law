module

public import TwoTermWeylLawLean.TraceGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate BigOperators

namespace Weyl.Dyn

open Dirichlet Boundary

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-- Orthonormal eigenmodes as elements of `Space Ω = Lp ℂ 2 (dx Ω)`. -/
def modeVec (hS : BasisFor Ω D σ S) (j : ℕ) : Space Ω :=
  (hS.1 j).1.1.1.toLp (S.φ j).f

theorem modeVec_ae (hS : BasisFor Ω D σ S) (j : ℕ) :
    (modeVec hS j : Func d) =ᵐ[dx Ω] (S.φ j).f :=
  (hS.1 j).1.1.1.coeFn_toLp

theorem modeVec_orthonormal (hS : BasisFor Ω D σ S) : Orthonormal ℂ (modeVec hS) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_pair, pair_congr (modeVec_ae hS j) (modeVec_ae hS i), hS.2.1 j i]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem modeVec_span_orth_bot (hS : BasisFor Ω D σ S) :
    (Submodule.span ℂ (range (modeVec hS)))ᗮ = ⊥ := by
  refine bot_unique fun y hy => (Submodule.mem_bot _).mpr ?_
  apply Lp.ext
  refine EventuallyEq.trans (hS.2.2.1 y (Lp.memLp y) ?_) (Lp.coeFn_zero _ _ _).symm
  intro j
  have hh : ⟪modeVec hS j, y⟫ = 0 :=
    (Submodule.span ℂ (range (modeVec hS))).inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self j)) hy
  rw [inner_pair] at hh
  exact (pair_congr EventuallyEq.rfl (modeVec_ae hS j).symm).trans hh

/-- Complete orthonormal eigenbasis of `Space Ω` associated with `BasisFor Ω D σ S`. -/
def hilbertBasis (hS : BasisFor Ω D σ S) : HilbertBasis ℕ ℂ (Space Ω) :=
  HilbertBasis.mkOfOrthogonalEqBot (modeVec_orthonormal hS) (modeVec_span_orth_bot hS)

theorem hilbertBasis_apply (hS : BasisFor Ω D σ S) (j : ℕ) :
    hilbertBasis hS j = modeVec hS j := by
  simp [hilbertBasis]

/-- Spectral expansion coefficient `⟨φ_j, u⟩_{L²} = pair Ω u φ_j`. -/
def coeff (hS : BasisFor Ω D σ S) (u : Space Ω) (j : ℕ) : ℂ :=
  (hilbertBasis hS).repr u j

theorem coeff_eq_inner (hS : BasisFor Ω D σ S) (u : Space Ω) (j : ℕ) :
    coeff hS u j = ⟪modeVec hS j, u⟫ := by
  rw [coeff, hilbertBasis, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem coeff_eq_pair (hS : BasisFor Ω D σ S) (u : Space Ω) (j : ℕ) :
    coeff hS u j = pair Ω u (S.φ j).f := by
  rw [coeff_eq_inner, inner_pair]
  exact pair_congr EventuallyEq.rfl (modeVec_ae hS j)

theorem hasSum_coeff_sq (hS : BasisFor Ω D σ S) (u : Space Ω) :
    HasSum (fun j => ‖coeff hS u j‖ ^ 2) (‖u‖ ^ 2) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.hasSum_norm h2 ((hilbertBasis hS).repr u)
  rw [(hilbertBasis hS).repr.norm_map u] at h
  simpa [coeff, Real.rpow_two] using h

theorem summable_coeff_sq (hS : BasisFor Ω D σ S) (u : Space Ω) :
    Summable (fun j => ‖coeff hS u j‖ ^ 2) :=
  (hasSum_coeff_sq hS u).summable

theorem tsum_coeff_sq (hS : BasisFor Ω D σ S) (u : Space Ω) :
    (∑' j, ‖coeff hS u j‖ ^ 2) = ‖u‖ ^ 2 :=
  (hasSum_coeff_sq hS u).tsum_eq

theorem coeff_eq_zero_iff (hS : BasisFor Ω D σ S) (u : Space Ω) :
    (∀ j, coeff hS u j = 0) ↔ u = 0 := by
  constructor
  · intro h
    have h0 : ‖u‖ ^ 2 = 0 := by rw [← tsum_coeff_sq hS u]; simp [h]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl j; simp [coeff]

/-- Phase multiplier `exp(-i t h μ_j)` of the semiclassical Schrödinger group `U(t) = e^{-it h A}`. -/
def phaseMul (h : ℝ) (S : Spectrum d) (t : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (-Complex.I * ((t * h * S.μ j : ℝ) : ℂ))

theorem norm_phaseMul (h : ℝ) (S : Spectrum d) (t : ℝ) (j : ℕ) :
    ‖phaseMul h S t j‖ = 1 := by
  unfold phaseMul
  rw [show -Complex.I * ((t * h * S.μ j : ℝ) : ℂ) = ((-(t * h * S.μ j) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phaseMul_zero (h : ℝ) (S : Spectrum d) (j : ℕ) :
    phaseMul h S 0 j = 1 := by
  simp [phaseMul]

theorem phaseMul_add (h : ℝ) (S : Spectrum d) (t₁ t₂ : ℝ) (j : ℕ) :
    phaseMul h S (t₁ + t₂) j = phaseMul h S t₁ j * phaseMul h S t₂ j := by
  unfold phaseMul
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phaseMul_neg (h : ℝ) (S : Spectrum d) (t : ℝ) (j : ℕ) :
    phaseMul h S (-t) j = conj (phaseMul h S t j) := by
  unfold phaseMul
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- Diagonal unitary phase action on `lp (fun _ : ℕ => ℂ) 2`. -/
def lpPhase (h : ℝ) (S : Spectrum d) (t : ℝ) (x : lp (fun _ : ℕ => ℂ) 2) :
    lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun j => phaseMul h S t j * x j, by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hx := (memℓp_gen_iff h2).mp x.2
    refine (memℓp_gen_iff h2).mpr ?_
    convert hx using 1
    ext j
    simp [norm_phaseMul]⟩

theorem lpPhase_norm (h : ℝ) (S : Spectrum d) (t : ℝ) (x : lp (fun _ : ℕ => ℂ) 2) :
    ‖lpPhase h S t x‖ = ‖x‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  refine tsum_congr fun j => ?_
  simp [lpPhase, norm_phaseMul]

/-- The exact semiclassical Schrödinger unitary propagator `U(t) = exp(-i t h A)` on `Space Ω`. -/
def unitary (h : ℝ) (hS : BasisFor Ω D σ S) (t : ℝ) (u : Space Ω) : Space Ω :=
  (hilbertBasis hS).repr.symm (lpPhase h S t ((hilbertBasis hS).repr u))

theorem coeff_unitary (h : ℝ) (hS : BasisFor Ω D σ S) (t : ℝ) (u : Space Ω) (j : ℕ) :
    coeff hS (unitary h hS t u) j = phaseMul h S t j * coeff hS u j := by
  simp [coeff, unitary, lpPhase]

theorem norm_unitary (h : ℝ) (hS : BasisFor Ω D σ S) (t : ℝ) (u : Space Ω) :
    ‖unitary h hS t u‖ = ‖u‖ := by
  simp [unitary, lpPhase_norm]

theorem unitary_zero (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) :
    unitary h hS 0 u = u := by
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (unitary h hS 0 u) j = coeff hS u j
  rw [coeff_unitary, phaseMul_zero, one_mul]

/-- Spectral autocorrelation `⟨U(t) u, u⟩_{pair} = ⟪u, U(t) u⟫`. -/
def corr (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) (t : ℝ) : ℂ :=
  ⟪u, unitary h hS t u⟫

theorem hasSum_corr (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) (t : ℝ) :
    HasSum (fun j => phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ)) (corr h hS u t) := by
  unfold corr
  have hrepr := (hilbertBasis hS).repr.inner_map_map u (unitary h hS t u)
  rw [← hrepr]
  have hsum := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℕ => ℂ)
    ((hilbertBasis hS).repr u) ((hilbertBasis hS).repr (unitary h hS t u))
  convert hsum using 1
  ext j
  rw [RCLike.inner_apply]
  change phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ) =
    coeff hS (unitary h hS t u) j * conj (coeff hS u j)
  rw [coeff_unitary, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem corr_eq_tsum (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) (t : ℝ) :
    corr h hS u t = ∑' j, phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ) :=
  (hasSum_corr h hS u t).tsum_eq.symm

theorem norm_corr_le (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) (t : ℝ) :
    ‖corr h hS u t‖ ≤ ‖u‖ ^ 2 := by
  unfold corr
  calc
    ‖⟪u, unitary h hS t u⟫‖ ≤ ‖u‖ * ‖unitary h hS t u‖ := norm_inner_le_norm _ _
    _ = ‖u‖ ^ 2 := by rw [norm_unitary, sq]

theorem corr_neg (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) (t : ℝ) :
    corr h hS u (-t) = conj (corr h hS u t) := by
  rw [corr_eq_tsum, corr_eq_tsum, Complex.conj_tsum]
  refine tsum_congr fun j => ?_
  rw [map_mul, phaseMul_neg, Complex.conj_ofReal]

theorem continuous_corr (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω) :
    Continuous (corr h hS u) := by
  have heq : corr h hS u = fun t => ∑' j, phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ) :=
    funext (corr_eq_tsum h hS u)
  rw [heq]
  refine continuous_tsum (f := fun j t => phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ))
    (u := fun j => ‖coeff hS u j‖ ^ 2) ?_ (summable_coeff_sq hS u) ?_
  · intro j; unfold phaseMul; fun_prop
  · intro j t
    rw [norm_mul, norm_phaseMul, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

/-- Fourier inversion for the spectral measure of `u`. -/
theorem spectral_fourier_inversion (h : ℝ) (hS : BasisFor Ω D σ S) (u : Space Ω)
    {χ : ℝ → ℂ} (hχ : Integrable χ) (E : ℝ) :
    (∑' j, ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        Complex.exp (Complex.I * ((t * (E / h - h * S.μ j) : ℝ) : ℂ)) * χ t) *
        ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * χ t * corr h hS u t := by
  have hnorm_exp : ∀ (r : ℝ), ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
  have hint_j : ∀ j : ℕ, Integrable (fun t : ℝ =>
      Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * χ t *
        (phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ))) := by
    intro j
    refine (hχ.norm.mul_const (‖coeff hS u j‖ ^ 2)).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ))).aestronglyMeasurable.mul
        hχ.aestronglyMeasurable).mul
        ((by unfold phaseMul; fun_prop : Continuous fun t : ℝ =>
          phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable)
    · refine Eventually.of_forall fun t => ?_
      rw [norm_mul, norm_mul, norm_mul, hnorm_exp, norm_phaseMul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), one_mul, one_mul]
  have hsumm : Summable fun j => ∫ t : ℝ,
      ‖Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * χ t *
        (phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ))‖ := by
    have heq : (fun j => ∫ t : ℝ,
        ‖Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * χ t *
          (phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ))‖) =
        fun j => (∫ t : ℝ, ‖χ t‖) * ‖coeff hS u j‖ ^ 2 := by
      ext j
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, hnorm_exp, norm_phaseMul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), one_mul, one_mul]
    rw [heq]
    exact (summable_coeff_sq hS u).mul_left _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hint_j hsumm
  have htsum_pt : ∀ t : ℝ,
      (∑' j, Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * χ t *
        (phaseMul h S t j * ((‖coeff hS u j‖ ^ 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * χ t * corr h hS u t := by
    intro t
    rw [tsum_mul_left, corr_eq_tsum]
  simp_rw [htsum_pt] at hswap
  rw [← hswap, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hexp : Complex.exp (Complex.I * ((t * (E / h - h * S.μ j) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * (E / h) : ℝ) : ℂ)) * phaseMul h S t j := by
    unfold phaseMul
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only
  rw [hexp]
  ring

theorem coordJet_two_eq {f : Func d} (hf : ContDiff ℝ ∞ f) (x : V d) (i : Fin d) :
    coordJet f x 2 (fun _ => i) = partialAt i (partialAt i f) x := by
  unfold coordJet partialAt
  rw [iteratedFDeriv_succ_apply_left]
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V d) ℂ →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V d) ℂ (fun _ => axis i)
  have heq : (fun y => fderiv ℝ f y (axis i)) = ev ∘ iteratedFDeriv ℝ 1 f := by
    ext y
    simp [ev, iteratedFDeriv_one_apply]
  have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.differentiable_iteratedFDeriv (m := 1) (by simp) x
  have hfderiv : fderiv ℝ (ev ∘ iteratedFDeriv ℝ 1 f) x =
      ev.comp (fderiv ℝ (iteratedFDeriv ℝ 1 f) x) :=
    (ev.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv
  rw [heq, hfderiv]
  rfl

theorem lap_eq_sum_partialAt {f : Func d} (hf : ContDiff ℝ ∞ f) (x : V d) :
    lap f x = ∑ i : Fin d, partialAt i (partialAt i f) x :=
  Finset.sum_congr rfl fun i _ => coordJet_two_eq hf x i

/-- Homogeneous boundary condition for a smooth trial function on a pure wall. -/
def WallBC (Ω : Set (V d)) (w : Wall) (f : Func d) : Prop :=
  match w with
  | .dirichlet => ∀ y ∈ frontier Ω, f y = 0
  | .neumann => ∀ y ∈ frontier Ω, fderiv ℝ f y (normal Ω y) = 0

/-- Trace function attached to a smooth trial function on a pure wall. -/
def wallTrace (w : Wall) (f : Func d) : Func d :=
  match w with
  | .dirichlet => 0
  | .neumann => f

/-- Exact Green identity `pair Ω (-lap f) φ_j = μ_j * pair Ω f φ_j` whenever `f` is smooth,
satisfies the wall BC, and its trace field belongs to `H1 Ω`. -/
theorem green_mode_of_H1 (hΩ : Domain Ω) {w : Wall} (hS : BasisFor Ω (w.D Ω) 0 S)
    {f : Func d} (hf : ContDiff ℝ ∞ f) (hbc : WallBC Ω w f)
    (hH1 : H1 Ω ⟨f, fun i => partialAt i f, wallTrace w f⟩)
    (j : ℕ) :
    pair Ω (fun x => -lap f x) (S.φ j).f = (S.μ j : ℂ) * pair Ω f (S.φ j).f := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  let v : Field d := ⟨f, fun i => partialAt i f, wallTrace w f⟩
  have hv : Essential Ω (w.D Ω) v := by
    refine ⟨hH1, ?_⟩
    cases w
    · exact Eventually.of_forall fun _ => rfl
    · simp [Wall.D]
  have hmode := (hS.1 j).2.2 v hv
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero] at hmode
  let K := Complex.conjCLE.toContinuousLinearMap
  have hterm : ∀ i : Fin d,
      pair Ω ((S.φ j).g i) (partialAt i f) + pair Ω (S.φ j).f (partialAt i (partialAt i f)) =
        ∫ y, (S.φ j).tr y * (conj (partialAt i f y) * weight Ω i y) ∂area Ω := by
    intro i
    have hpi : ContDiff ℝ ∞ (partialAt i f) := smooth_partial hf i
    have hK : ContDiff ℝ ∞ (K ∘ partialAt i f) := K.contDiff.comp hpi
    have hh := ((hS.1 j).1.1.2.2 i).2 _ hK
    have he : ∀ x, fderiv ℝ (K ∘ partialAt i f) x (axis i) = conj (partialAt i (partialAt i f) x) := by
      intro x
      rw [(K.comp_hasFDerivAt (hpi.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    simp_rw [he] at hh
    have hK_app : ∀ x, (K ∘ partialAt i f) x = conj (partialAt i f x) := fun _ => rfl
    simp_rw [hK_app] at hh
    have hi1 : Integrable (fun x => (S.φ j).g i x * conj (partialAt i f x)) (dx Ω) :=
      ((hS.1 j).1.1.2.2 i).1.integrable_mul (bounded_memLp ho hb hpi.continuous).star
    have hi2 : Integrable (fun x => (S.φ j).f x * conj (partialAt i (partialAt i f) x)) (dx Ω) :=
      (hS.1 j).1.1.1.integrable_mul (bounded_memLp ho hb (smooth_partial hpi i).continuous).star
    rw [integral_add hi1 hi2] at hh
    exact hh.trans (integral_congr_ae (Eventually.of_forall fun y => by simp [weight, mul_assoc]))
  have hbd_int : ∀ i : Fin d,
      Integrable (fun y => (S.φ j).tr y * (conj (partialAt i f y) * weight Ω i y)) (area Ω) :=
    fun i => (hS.1 j).1.1.2.1.integrable_mul
      (test_mem hΩ i (Complex.continuous_conj.comp (smooth_partial hf i).continuous))
  have hbulk_int : ∀ i : Fin d,
      Integrable (fun x => (S.φ j).f x * conj (partialAt i (partialAt i f) x)) (dx Ω) :=
    fun i => (hS.1 j).1.1.1.integrable_mul
      (bounded_memLp ho hb (smooth_partial (smooth_partial hf i) i).continuous).star
  have hsum_eq : (∑ i : Fin d, pair Ω ((S.φ j).g i) (partialAt i f)) +
      pair Ω (S.φ j).f (lap f) =
      ∫ y, (S.φ j).tr y * (∑ i : Fin d, conj (partialAt i f y) * weight Ω i y) ∂area Ω := by
    have hlap : pair Ω (S.φ j).f (lap f) = ∑ i : Fin d, pair Ω (S.φ j).f (partialAt i (partialAt i f)) := by
      unfold pair
      rw [← integral_finsetSum _ (fun i _ => hbulk_int i)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [lap_eq_sum_partialAt hf x, map_sum, Finset.mul_sum]
    rw [hlap, ← Finset.sum_add_distrib]
    simp_rw [hterm]
    rw [← integral_finsetSum _ (fun i _ => hbd_int i)]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [Finset.mul_sum])
  have hbd_zero : (∫ y, (S.φ j).tr y * (∑ i : Fin d, conj (partialAt i f y) * weight Ω i y) ∂area Ω) = 0 := by
    apply integral_eq_zero_of_ae
    cases w
    · have ht := (hS.1 j).1.2
      have hr' : (area Ω).restrict (frontier Ω) = area Ω := by
        unfold area
        rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
      rw [Wall.D, hr'] at ht
      filter_upwards [ht] with y hy
      simp [hy]
    · filter_upwards [wall_ae Ω] with y hy
      have hnorm : (∑ i : Fin d, conj (partialAt i f y) * weight Ω i y) =
          conj (fderiv ℝ f y (normal Ω y)) := by
        have hdecomp : normal Ω y = ∑ i : Fin d, (normal Ω y i) • axis i := by
          ext k
          simp [axis, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        conv_rhs => rw [hdecomp, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_comm]
        rfl
      simp [hnorm, hbc y hy]
  rw [hbd_zero] at hsum_eq
  have hconj : pair Ω (fun x => -lap f x) (S.φ j).f =
      conj (-(pair Ω (S.φ j).f (lap f))) := by
    rw [← pair_swap Ω (S.φ j).f (fun x => -lap f x)]
    congr 1
    unfold pair
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => by simp)
  rw [hconj]
  have hlin : -(pair Ω (S.φ j).f (lap f)) = (S.μ j : ℂ) * pair Ω (S.φ j).f f := by
    rw [← hmode]
    exact (eq_neg_of_add_eq_zero_left hsum_eq).symm
  rw [hlin, map_mul, Complex.conj_ofReal, pair_swap]

theorem green_mode_dirichlet (hΩ : Domain Ω) (hS : BasisFor Ω (Wall.dirichlet.D Ω) 0 S)
    {f : Func d} (hf : ContDiff ℝ ∞ f) (hbc : WallBC Ω .dirichlet f) (j : ℕ) :
    pair Ω (fun x => -lap f x) (S.φ j).f = (S.μ j : ℂ) * pair Ω f (S.φ j).f :=
  green_mode_of_H1 hΩ hS hf hbc
    (smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ) hf hbc).1 j

/-- Exact eigenbasis Duhamel inequality: if `u : ℝ → Func d` has time derivative `ut` and satisfies
the Green identity against every eigenmode `φ_j`, then
`‖u(T) - U(T) u(0)‖_{L²(Ω)} ≤ (T / h) * M` where `M` bounds `‖i h ∂_t u + h² Δ u‖_{L²(Ω)}` on `[0, T]`. -/
theorem duhamel_L2 (hS : BasisFor Ω D σ S)
    {h T M : ℝ} (hh : 0 < h) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (u ut : ℝ → Func d)
    (hu_mem : ∀ s ∈ Icc 0 T, MemLp (u s) 2 (dx Ω))
    (hut_mem : ∀ s ∈ Icc 0 T, MemLp (ut s) 2 (dx Ω))
    (hlap_mem : ∀ s ∈ Icc 0 T, MemLp (lap (u s)) 2 (dx Ω))
    (hderiv : ∀ j : ℕ, ∀ s ∈ Icc 0 T,
      HasDerivAt (fun t => pair Ω (u t) (S.φ j).f) (pair Ω (ut s) (S.φ j).f) s)
    (hgreen : ∀ j : ℕ, ∀ s ∈ Icc 0 T,
      pair Ω (fun x => -lap (u s) x) (S.φ j).f = (S.μ j : ℂ) * pair Ω (u s) (S.φ j).f)
    (hres_cont : ∀ j : ℕ, ContinuousOn (fun s =>
      pair Ω (fun x => Complex.I * (h : ℂ) * ut s x + ((h : ℂ) ^ 2) * lap (u s) x) (S.φ j).f)
      (Icc 0 T))
    (hres_bound : ∀ s (hs : s ∈ Icc 0 T),
      ‖((hut_mem s hs).const_mul (Complex.I * (h : ℂ))).add
        ((hlap_mem s hs).const_mul ((h : ℂ) ^ 2)) |>.toLp _‖ ≤ M) :
    ‖(hu_mem T ⟨hT, le_rfl⟩).toLp (u T) -
      unitary h hS T ((hu_mem 0 ⟨le_rfl, hT⟩).toLp (u 0))‖ ≤ (T / h) * M := by
  let uT : Space Ω := (hu_mem T ⟨hT, le_rfl⟩).toLp (u T)
  let u0 : Space Ω := (hu_mem 0 ⟨le_rfl, hT⟩).toLp (u 0)
  let res : ℝ → Func d := fun s x => Complex.I * (h : ℂ) * ut s x + ((h : ℂ) ^ 2) * lap (u s) x
  have hres_mem : ∀ s (hs : s ∈ Icc 0 T), MemLp (res s) 2 (dx Ω) := fun s hs =>
    ((hut_mem s hs).const_mul (Complex.I * (h : ℂ))).add ((hlap_mem s hs).const_mul ((h : ℂ) ^ 2))
  -- Mode-by-mode Duhamel integral identity
  have hmode_bound : ∀ j : ℕ,
      ‖coeff hS (uT - unitary h hS T u0) j‖ ^ 2 ≤
        (T / h ^ 2) * ∫ s in (0 : ℝ)..T, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 := by
    intro j
    let g : ℝ → ℂ := fun s =>
      Complex.exp (Complex.I * ((s * h * S.μ j : ℝ) : ℂ)) * pair Ω (u s) (S.φ j).f
    let f : ℝ → ℂ := fun s =>
      (Complex.I * (h : ℂ))⁻¹ * Complex.exp (Complex.I * ((s * h * S.μ j : ℝ) : ℂ)) *
        pair Ω (res s) (S.φ j).f
    have hg_deriv : ∀ s ∈ Icc 0 T, HasDerivAt g (f s) s := by
      intro s hs
      have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * h * S.μ j : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((s * h * S.μ j : ℝ) : ℂ)) *
            (Complex.I * ((h * S.μ j : ℝ) : ℂ))) s := by
        have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((t * h * S.μ j : ℝ) : ℂ))
            (Complex.I * ((h * S.μ j : ℝ) : ℂ)) s := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
          have h2 := h1.mul_const ((h * S.μ j : ℝ) : ℂ)
          have h3 := h2.const_mul Complex.I
          simpa [mul_assoc, mul_comm, mul_left_comm, Complex.ofReal_mul] using h3
        exact hlin.cexp
      have hprod := hexp_d.mul (hderiv j s hs)
      convert hprod using 1
      have hpair_res : pair Ω (res s) (S.φ j).f =
          Complex.I * (h : ℂ) * pair Ω (ut s) (S.φ j).f -
            ((h : ℂ) ^ 2) * (S.μ j : ℂ) * pair Ω (u s) (S.φ j).f := by
        have hi1 : Integrable (fun x => Complex.I * (h : ℂ) * ut s x * conj ((S.φ j).f x)) (dx Ω) :=
          ((hut_mem s hs).const_mul _).integrable_mul (hS.1 j).1.1.1.star
        have hi2 : Integrable (fun x => ((h : ℂ) ^ 2) * lap (u s) x * conj ((S.φ j).f x)) (dx Ω) :=
          ((hlap_mem s hs).const_mul _).integrable_mul (hS.1 j).1.1.1.star
        have hneg : pair Ω (lap (u s)) (S.φ j).f = -(S.μ j : ℂ) * pair Ω (u s) (S.φ j).f := by
          have hg := hgreen j s hs
          have h1 : pair Ω (fun x => -lap (u s) x) (S.φ j).f = -pair Ω (lap (u s)) (S.φ j).f := by
            unfold pair; rw [← integral_neg]
            exact integral_congr_ae (Eventually.of_forall fun x => by ring)
          rw [h1] at hg
          linear_combination -hg
        have hm1 : (∫ x, Complex.I * (h : ℂ) * ut s x * conj ((S.φ j).f x) ∂dx Ω) =
            Complex.I * (h : ℂ) * pair Ω (ut s) (S.φ j).f := by
          unfold pair; rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
        have hm2 : (∫ x, ((h : ℂ) ^ 2) * lap (u s) x * conj ((S.φ j).f x) ∂dx Ω) =
            ((h : ℂ) ^ 2) * pair Ω (lap (u s)) (S.φ j).f := by
          unfold pair; rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
        have hstep : pair Ω (res s) (S.φ j).f =
            (∫ x, Complex.I * (h : ℂ) * ut s x * conj ((S.φ j).f x) ∂dx Ω) +
            (∫ x, ((h : ℂ) ^ 2) * lap (u s) x * conj ((S.φ j).f x) ∂dx Ω) := by
          unfold pair res
          simp_rw [add_mul]
          exact integral_add hi1 hi2
        rw [hstep, hm1, hm2, hneg]
        ring
      have hih : Complex.I * (h : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
      dsimp only [f]
      rw [hpair_res]
      field_simp [hih]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hf_cont : ContinuousOn f (Icc 0 T) := by
      unfold f
      refine (continuous_const.continuousOn.mul ?_).mul (hres_cont j)
      have hc : Continuous (fun s : ℝ => Complex.exp (Complex.I * ((s * h * S.μ j : ℝ) : ℂ))) := by
        fun_prop
      exact hc.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hg_deriv s (Ioo_subset_Icc_self hs))
      (hf_cont.intervalIntegrable_of_Icc hT)
    -- Relate g T - g 0 to coeff hS (uT - unitary h hS T u0) j
    have hcoeff_diff : ‖coeff hS (uT - unitary h hS T u0) j‖ = ‖g T - g 0‖ := by
      have h1 : coeff hS (uT - unitary h hS T u0) j =
          phaseMul h S T j * (g T - g 0) := by
        have hlin : coeff hS (uT - unitary h hS T u0) j = coeff hS uT j - coeff hS (unitary h hS T u0) j := by
          simp [coeff]
        rw [hlin, coeff_unitary, coeff_eq_pair, coeff_eq_pair,
          pair_congr (hu_mem T ⟨hT, le_rfl⟩).coeFn_toLp EventuallyEq.rfl,
          pair_congr (hu_mem 0 ⟨le_rfl, hT⟩).coeFn_toLp EventuallyEq.rfl]
        simp only [g, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
          mul_sub]
        have hcancel : phaseMul h S T j * Complex.exp (Complex.I * ((T * h * S.μ j : ℝ) : ℂ)) = 1 := by
          unfold phaseMul
          rw [← Complex.exp_add]
          have : -Complex.I * ((T * h * S.μ j : ℝ) : ℂ) + Complex.I * ((T * h * S.μ j : ℝ) : ℂ) = 0 := by
            ring
          rw [this, Complex.exp_zero]
        rw [← mul_assoc, hcancel, one_mul]
      rw [h1, norm_mul, norm_phaseMul, one_mul]
    rw [hcoeff_diff, ← hftc]
    have hnorm_f : ∀ s ∈ Icc 0 T, ‖f s‖ = h⁻¹ * ‖pair Ω (res s) (S.φ j).f‖ := by
      intro s _
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hh.le,
        show Complex.I * ((s * h * S.μ j : ℝ) : ℂ) = ((s * h * S.μ j : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcs : (∫ s in (0 : ℝ)..T, ‖f s‖) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := by
      have hf_int : IntervalIntegrable (fun s => ‖f s‖) volume 0 T :=
        hf_cont.norm.intervalIntegrable_of_Icc hT
      have hf2_int : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 T :=
        (hf_cont.norm.pow 2).intervalIntegrable_of_Icc hT
      have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T :=
        intervalIntegrable_const
      -- Cauchy-Schwarz via 0 ≤ ∫ (a - b*‖f s‖)²
      have hquad : ∀ c : ℝ, 0 ≤ ∫ s in (0 : ℝ)..T, (c - ‖f s‖) ^ 2 := fun c =>
        intervalIntegral.integral_nonneg hT fun s _ => sq_nonneg _
      have hexp : ∀ c : ℝ, (∫ s in (0 : ℝ)..T, (c - ‖f s‖) ^ 2) =
          c ^ 2 * T - 2 * c * (∫ s in (0 : ℝ)..T, ‖f s‖) + ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := by
        intro c
        have hsub : (fun s => (c - ‖f s‖) ^ 2) = fun s => c ^ 2 - 2 * c * ‖f s‖ + ‖f s‖ ^ 2 := by
          ext s; ring
        rw [hsub, intervalIntegral.integral_add ((intervalIntegrable_const).sub (hf_int.const_mul _)) hf2_int,
          intervalIntegral.integral_sub intervalIntegrable_const (hf_int.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp [smul_eq_mul, mul_comm]
      rcases hT.eq_or_lt with rfl | hTp
      · simp
      · have hq := hquad ((∫ s in (0 : ℝ)..T, ‖f s‖) / T)
        rw [hexp] at hq
        have hTne : T ≠ 0 := hTp.ne'
        have hmul := mul_nonneg hTp.le hq
        have halg : T * (((∫ s in (0 : ℝ)..T, ‖f s‖) / T) ^ 2 * T -
            2 * ((∫ s in (0 : ℝ)..T, ‖f s‖) / T) * (∫ s in (0 : ℝ)..T, ‖f s‖) +
            ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) =
            T * (∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) - (∫ s in (0 : ℝ)..T, ‖f s‖) ^ 2 := by
          field_simp [hTne]; ring
        linarith
    have hnorm_int : ‖∫ s in (0 : ℝ)..T, f s‖ ≤ ∫ s in (0 : ℝ)..T, ‖f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hT
    calc
      ‖∫ s in (0 : ℝ)..T, f s‖ ^ 2
          ≤ (∫ s in (0 : ℝ)..T, ‖f s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
      _ ≤ T * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2 := hcs
      _ = (T / h ^ 2) * ∫ s in (0 : ℝ)..T, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 := by
          have heq : (∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) =
              h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..T, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le hT] at hs
            rw [hnorm_f s hs, mul_pow]
          rw [heq, div_eq_mul_inv, inv_pow]
          ring
  -- Sum over finite sets of modes and apply Parseval at each s ∈ [0, T]
  have hfin_bound : ∀ I : Finset ℕ,
      (∑ j ∈ I, ‖coeff hS (uT - unitary h hS T u0) j‖ ^ 2) ≤ ((T / h) * M) ^ 2 := by
    intro I
    have hint_j : ∀ j ∈ I, IntervalIntegrable (fun s => ‖pair Ω (res s) (S.φ j).f‖ ^ 2) volume 0 T :=
      fun j _ => ((hres_cont j).norm.pow 2).intervalIntegrable_of_Icc hT
    have hsum_int : (∑ j ∈ I, ∫ s in (0 : ℝ)..T, ‖pair Ω (res s) (S.φ j).f‖ ^ 2) =
        ∫ s in (0 : ℝ)..T, ∑ j ∈ I, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 :=
      (intervalIntegral.integral_finsetSum hint_j).symm
    have hpt_le : ∀ s ∈ Icc 0 T, (∑ j ∈ I, ‖pair Ω (res s) (S.φ j).f‖ ^ 2) ≤ M ^ 2 := by
      intro s hs
      let v : Space Ω := (hres_mem s hs).toLp (res s)
      have hterm_eq : ∀ j : ℕ, pair Ω (res s) (S.φ j).f = coeff hS v j := fun j => by
        rw [coeff_eq_pair]
        exact pair_congr (hres_mem s hs).coeFn_toLp.symm EventuallyEq.rfl
      simp_rw [hterm_eq]
      calc
        (∑ j ∈ I, ‖coeff hS v j‖ ^ 2) ≤ ∑' j, ‖coeff hS v j‖ ^ 2 :=
          (summable_coeff_sq hS v).sum_le_tsum I (fun _ _ => sq_nonneg _)
        _ = ‖v‖ ^ 2 := tsum_coeff_sq hS v
        _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hres_bound s hs) 2
    have hsum_int_able : IntervalIntegrable (fun s => ∑ j ∈ I, ‖pair Ω (res s) (S.φ j).f‖ ^ 2) volume 0 T := by
      have heq : (fun s => ∑ j ∈ I, ‖pair Ω (res s) (S.φ j).f‖ ^ 2) =
          ∑ j ∈ I, fun s => ‖pair Ω (res s) (S.φ j).f‖ ^ 2 := by
        ext s; simp
      rw [heq]
      exact IntervalIntegrable.sum I hint_j
    have hmono : (∫ s in (0 : ℝ)..T, ∑ j ∈ I, ‖pair Ω (res s) (S.φ j).f‖ ^ 2) ≤
        ∫ _s in (0 : ℝ)..T, M ^ 2 :=
      intervalIntegral.integral_mono_on hT hsum_int_able
        intervalIntegrable_const hpt_le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    calc
      (∑ j ∈ I, ‖coeff hS (uT - unitary h hS T u0) j‖ ^ 2)
          ≤ ∑ j ∈ I, (T / h ^ 2) * ∫ s in (0 : ℝ)..T, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hmode_bound j
      _ = (T / h ^ 2) * ∑ j ∈ I, ∫ s in (0 : ℝ)..T, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 :=
            (Finset.mul_sum ..).symm
      _ = (T / h ^ 2) * ∫ s in (0 : ℝ)..T, ∑ j ∈ I, ‖pair Ω (res s) (S.φ j).f‖ ^ 2 := by
            rw [hsum_int]
      _ ≤ (T / h ^ 2) * (T * M ^ 2) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((T / h) * M) ^ 2 := by ring
  have hsq : ‖uT - unitary h hS T u0‖ ^ 2 ≤ ((T / h) * M) ^ 2 := by
    rw [← tsum_coeff_sq hS]
    exact (summable_coeff_sq hS _).tsum_le_of_sum_le hfin_bound
  exact le_of_sq_le_sq hsq (by positivity)

end Weyl.Dyn
