module

public import TwoTermWeylLawLean.R10DynHeatMain
public import TwoTermWeylLawLean.Upgrade58.FieldCut

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace

namespace Weyl.Dyn

open Dirichlet Boundary GaussDiv Upgrade58.NonlocalRobinTraceNorm MeasureId

variable {d n : ℕ} {Ω D : Set (V d)} {S : Spectrum d}

/-! ## Section 1: Spectral Wave Propagators (`cosWaveOp`, `sincWaveOp`, `halfWaveOp`) -/

/-- Cosine wave spectral multiplier `cos(t √μ_j)`. -/
def cosWaveMul (S : Spectrum d) (t : ℝ) (j : ℕ) : ℂ :=
  ((Real.cos (t * Real.sqrt (S.μ j)) : ℝ) : ℂ)

/-- Sine-cardinal wave spectral multiplier `sin(t √μ_j) / √μ_j` (and `t` when `μ_j = 0`). -/
def sincWaveMul (S : Spectrum d) (t : ℝ) (j : ℕ) : ℂ :=
  ((if S.μ j = 0 then t else Real.sin (t * Real.sqrt (S.μ j)) / Real.sqrt (S.μ j) : ℝ) : ℂ)

/-- Half-wave spectral multiplier `exp(-i t √μ_j)`. -/
def halfWaveMul (S : Spectrum d) (t : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (-Complex.I * ((t * Real.sqrt (S.μ j) : ℝ) : ℂ))

theorem norm_cosWaveMul_le_one (S : Spectrum d) (t : ℝ) (j : ℕ) :
    ‖cosWaveMul S t j‖ ≤ 1 := by
  unfold cosWaveMul
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem norm_sincWaveMul_le_abs (S : Spectrum d) (t : ℝ) (j : ℕ) :
    ‖sincWaveMul S t j‖ ≤ |t| := by
  unfold sincWaveMul
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h0
  · exact le_rfl
  · by_cases hpos : 0 < Real.sqrt (S.μ j)
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |Real.sin (t * Real.sqrt (S.μ j))|
          ≤ |t * Real.sqrt (S.μ j)| := Real.abs_sin_le_abs
        _ = |t| * Real.sqrt (S.μ j) := by rw [abs_mul, abs_of_pos hpos]
    · have hsq0 : Real.sqrt (S.μ j) = 0 := le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
      rw [hsq0, div_zero, abs_zero]
      exact abs_nonneg t

theorem norm_halfWaveMul_eq_one (S : Spectrum d) (t : ℝ) (j : ℕ) :
    ‖halfWaveMul S t j‖ = 1 := by
  unfold halfWaveMul
  rw [show -Complex.I * ((t * Real.sqrt (S.μ j) : ℝ) : ℂ) =
      ((-(t * Real.sqrt (S.μ j)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem cosWaveMul_zero (S : Spectrum d) (j : ℕ) : cosWaveMul S 0 j = 1 := by
  simp [cosWaveMul]

theorem cosWaveMul_neg (S : Spectrum d) (t : ℝ) (j : ℕ) : cosWaveMul S (-t) j = cosWaveMul S t j := by
  simp [cosWaveMul, neg_mul, Real.cos_neg]

theorem sincWaveMul_neg (S : Spectrum d) (t : ℝ) (j : ℕ) : sincWaveMul S (-t) j = -sincWaveMul S t j := by
  unfold sincWaveMul
  split_ifs with h0
  · simp
  · rw [neg_mul, Real.sin_neg, neg_div, Complex.ofReal_neg]

theorem cosWaveMul_conj (S : Spectrum d) (t : ℝ) (j : ℕ) : conj (cosWaveMul S t j) = cosWaveMul S t j := by
  unfold cosWaveMul; exact Complex.conj_ofReal _

theorem sincWaveMul_conj (S : Spectrum d) (t : ℝ) (j : ℕ) : conj (sincWaveMul S t j) = sincWaveMul S t j := by
  unfold sincWaveMul; exact Complex.conj_ofReal _

theorem cosWaveMul_eq_halfWave_avg (S : Spectrum d) (t : ℝ) (j : ℕ) :
    cosWaveMul S t j = (halfWaveMul S t j + halfWaveMul S (-t) j) / 2 := by
  unfold cosWaveMul halfWaveMul
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : -Complex.I * ((t * Real.sqrt (S.μ j) : ℝ) : ℂ) = -(((t * Real.sqrt (S.μ j) : ℝ) : ℂ) * Complex.I) := by
    ring
  have h2 : -Complex.I * ((-t * Real.sqrt (S.μ j) : ℝ) : ℂ) = ((t * Real.sqrt (S.μ j) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, add_comm, neg_mul]

/-- Bounded spectral wave cosine operator `cos(t √A)` on `Space Ω`. -/
def cosWaveOp (hS : BasisFor Ω D 0 S) (t : ℝ) : Space Ω →L[ℂ] Space Ω :=
  specMulOp hS (cosWaveMul S t) 1 zero_le_one (norm_cosWaveMul_le_one S t)

/-- Bounded spectral wave sine-cardinal operator `sin(t √A) / √A` on `Space Ω`. -/
def sincWaveOp (hS : BasisFor Ω D 0 S) (t : ℝ) : Space Ω →L[ℂ] Space Ω :=
  specMulOp hS (sincWaveMul S t) |t| (abs_nonneg t) (norm_sincWaveMul_le_abs S t)

/-- Unitary half-wave operator `exp(-i t √A)` on `Space Ω`. -/
def halfWaveOp (hS : BasisFor Ω D 0 S) (t : ℝ) : Space Ω →L[ℂ] Space Ω :=
  specMulOp hS (halfWaveMul S t) 1 zero_le_one (fun j => (norm_halfWaveMul_eq_one S t j).le)

theorem coeff_cosWaveOp (hS : BasisFor Ω D 0 S) (t : ℝ) (u : Space Ω) (j : ℕ) :
    coeff hS (cosWaveOp hS t u) j = cosWaveMul S t j * coeff hS u j :=
  coeff_specMulOp hS _ _ _ _ u j

theorem coeff_sincWaveOp (hS : BasisFor Ω D 0 S) (t : ℝ) (u : Space Ω) (j : ℕ) :
    coeff hS (sincWaveOp hS t u) j = sincWaveMul S t j * coeff hS u j :=
  coeff_specMulOp hS _ _ _ _ u j

theorem coeff_halfWaveOp (hS : BasisFor Ω D 0 S) (t : ℝ) (u : Space Ω) (j : ℕ) :
    coeff hS (halfWaveOp hS t u) j = halfWaveMul S t j * coeff hS u j :=
  coeff_specMulOp hS _ _ _ _ u j

theorem opNorm_cosWaveOp_le (hS : BasisFor Ω D 0 S) (t : ℝ) :
    ‖cosWaveOp hS t‖ ≤ 1 :=
  opNorm_specMulOp_le hS _ _ _ _

theorem opNorm_sincWaveOp_le (hS : BasisFor Ω D 0 S) (t : ℝ) :
    ‖sincWaveOp hS t‖ ≤ |t| :=
  opNorm_specMulOp_le hS _ _ _ _

theorem opNorm_halfWaveOp_le (hS : BasisFor Ω D 0 S) (t : ℝ) :
    ‖halfWaveOp hS t‖ ≤ 1 :=
  opNorm_specMulOp_le hS _ _ _ _

theorem cosWaveOp_zero (hS : BasisFor Ω D 0 S) :
    cosWaveOp hS 0 = ContinuousLinearMap.id ℂ (Space Ω) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (cosWaveOp hS 0 u) j = coeff hS u j
  rw [coeff_cosWaveOp, cosWaveMul_zero, one_mul]

theorem cosWaveOp_neg (hS : BasisFor Ω D 0 S) (t : ℝ) :
    cosWaveOp hS (-t) = cosWaveOp hS t := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (cosWaveOp hS (-t) u) j = coeff hS (cosWaveOp hS t u) j
  rw [coeff_cosWaveOp, coeff_cosWaveOp, cosWaveMul_neg]

theorem sincWaveOp_neg (hS : BasisFor Ω D 0 S) (t : ℝ) :
    sincWaveOp hS (-t) = -sincWaveOp hS t := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (sincWaveOp hS (-t) u) j = coeff hS (-sincWaveOp hS t u) j
  rw [coeff_sincWaveOp, sincWaveMul_neg, neg_mul, coeff_eq_inner, coeff_eq_inner]
  change -(sincWaveMul S t j * inner ℂ (modeVec hS j) u) = inner ℂ (modeVec hS j) (-(sincWaveOp hS t u))
  rw [inner_neg_right, ← coeff_eq_inner hS (sincWaveOp hS t u) j, coeff_sincWaveOp, coeff_eq_inner]

theorem cosWaveOp_adjoint (hS : BasisFor Ω D 0 S) (t : ℝ) :
    (cosWaveOp hS t).adjoint = cosWaveOp hS t := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS ((cosWaveOp hS t).adjoint u) j = coeff hS (cosWaveOp hS t u) j
  rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right, coeff_cosWaveOp, coeff_eq_inner]
  have hmode : cosWaveOp hS t (modeVec hS j) = cosWaveMul S t j • modeVec hS j := by
    apply (hilbertBasis hS).repr.injective
    ext i
    change coeff hS (cosWaveOp hS t (modeVec hS j)) i = coeff hS (cosWaveMul S t j • modeVec hS j) i
    rw [coeff_cosWaveOp, coeff_eq_inner, coeff_eq_inner, inner_smul_right]
    have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
    change cosWaveMul S t i * inner ℂ (modeVec hS i) (modeVec hS j) =
      cosWaveMul S t j * inner ℂ (modeVec hS i) (modeVec hS j)
    rw [ho]
    split_ifs with hij
    · subst hij; rfl
    · simp
  rw [hmode, inner_smul_left, cosWaveMul_conj]

theorem sincWaveOp_adjoint (hS : BasisFor Ω D 0 S) (t : ℝ) :
    (sincWaveOp hS t).adjoint = sincWaveOp hS t := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS ((sincWaveOp hS t).adjoint u) j = coeff hS (sincWaveOp hS t u) j
  rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right, coeff_sincWaveOp, coeff_eq_inner]
  have hmode : sincWaveOp hS t (modeVec hS j) = sincWaveMul S t j • modeVec hS j := by
    apply (hilbertBasis hS).repr.injective
    ext i
    change coeff hS (sincWaveOp hS t (modeVec hS j)) i = coeff hS (sincWaveMul S t j • modeVec hS j) i
    rw [coeff_sincWaveOp, coeff_eq_inner, coeff_eq_inner, inner_smul_right]
    have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
    change sincWaveMul S t i * inner ℂ (modeVec hS i) (modeVec hS j) =
      sincWaveMul S t j * inner ℂ (modeVec hS i) (modeVec hS j)
    rw [ho]
    split_ifs with hij
    · subst hij; rfl
    · simp
  rw [hmode, inner_smul_left, sincWaveMul_conj]

/-- Helper: integrability of a finite pointwise sum of integrable functions. -/
theorem integrable_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: Bochner integral of a finite pointwise sum of integrable functions. -/
theorem integral_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ## Section 2: Finite-Mode Wave Fields and Master Weighted Wave Energy Identity -/

/-- Finite linear combination of fields `∑ j ∈ s, c j • F j`. -/
def linCombField (s : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → Field d) : Field d where
  f x := ∑ j ∈ s, c j * (F j).f x
  g i x := ∑ j ∈ s, c j * (F j).g i x
  tr y := ∑ j ∈ s, c j * (F j).tr y

theorem linCombField_essential (hΩ : Domain Ω) {s : Finset ℕ} (c : ℕ → ℂ) {F : ℕ → Field d}
    (hF : ∀ j ∈ s, Essential Ω D (F j)) :
    Essential Ω D (linCombField s c F) := by
  have hmem_sum : ∀ {μ : Measure (V d)} (t : Finset ℕ) (G : ℕ → Func d),
      (∀ j ∈ t, MemLp (G j) 2 μ) → MemLp (fun x => ∑ j ∈ t, c j * G j x) 2 μ := by
    intro μ t G
    classical
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hG
      simp_rw [Finset.sum_insert ha]
      exact ((hG a (Finset.mem_insert_self a t)).const_mul (c a)).add
        (ih fun j hj => hG j (Finset.mem_insert_of_mem hj))
  refine ⟨⟨hmem_sum s (fun j => (F j).f) (fun j hj => (hF j hj).1.1),
    hmem_sum s (fun j => (F j).tr) (fun j hj => (hF j hj).1.2.1), fun i => ?_⟩, ?_⟩
  · refine ⟨hmem_sum s (fun j => (F j).g i) (fun j hj => ((hF j hj).1.2.2 i).1), fun φ hφ => ?_⟩
    have hφ_mem : MemLp φ 2 (dx Ω) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hφ.continuous
    have hdφ_mem : MemLp (fun x => fderiv ℝ φ x (axis i)) 2 (dx Ω) :=
      bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hφ_tr : MemLp (fun y => φ y * ((normal Ω y i : ℝ) : ℂ)) 2 (area Ω) := by
      have := area_finite hΩ
      obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hmeas_n : Measurable (normal Ω) := by
        unfold normal gradient
        exact ((InnerProductSpace.toDual ℝ (V d)).symm.continuous.measurable.comp
          (measurable_fderiv ℝ (sd Ω))).neg
      refine (memLp_const (max M 0)).mono' ?_ ?_
      · exact (hφ.continuous.measurable.mul
          (Complex.continuous_ofReal.measurable.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hmeas_n))).aestronglyMeasurable
      · filter_upwards [wall_ae Ω] with y hy
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hny : |normal Ω y i| ≤ 1 := by
          have h1 := PiLp.norm_apply_le (normal Ω y) i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (normal_norm hΩ hy).le
        exact (mul_le_of_le_one_right (norm_nonneg _) hny).trans ((hM y hy.1).trans (le_max_left _ _))
    have hL : (∫ x, (∑ j ∈ s, c j * (F j).g i x) * φ x +
          (∑ j ∈ s, c j * (F j).f x) * fderiv ℝ φ x (axis i) ∂dx Ω) =
        ∑ j ∈ s, c j * ∫ x, (F j).g i x * φ x + (F j).f x * fderiv ℝ φ x (axis i) ∂dx Ω := by
      have hrew : (fun x => (∑ j ∈ s, c j * (F j).g i x) * φ x +
            (∑ j ∈ s, c j * (F j).f x) * fderiv ℝ φ x (axis i)) =
          fun x => ∑ j ∈ s, c j * ((F j).g i x * φ x + (F j).f x * fderiv ℝ φ x (axis i)) := by
        ext x; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hint : ∀ j ∈ s, Integrable (fun x => c j * ((F j).g i x * φ x + (F j).f x * fderiv ℝ φ x (axis i))) (dx Ω) :=
        fun j hj => ((((hF j hj).1.2.2 i).1.integrable_mul hφ_mem).add ((hF j hj).1.1.integrable_mul hdφ_mem)).const_mul (c j)
      rw [hrew, integral_finset_sum_fun s hint]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hR : (∫ y, (∑ j ∈ s, c j * (F j).tr y) * φ y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω) =
        ∑ j ∈ s, c j * ∫ y, (F j).tr y * φ y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω := by
      have hrew : (fun y => (∑ j ∈ s, c j * (F j).tr y) * φ y * ((normal Ω y i : ℝ) : ℂ)) =
          fun y => ∑ j ∈ s, c j * ((F j).tr y * (φ y * ((normal Ω y i : ℝ) : ℂ))) := by
        ext y; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hint : ∀ j ∈ s, Integrable (fun y => c j * ((F j).tr y * (φ y * ((normal Ω y i : ℝ) : ℂ)))) (area Ω) :=
        fun j hj => ((hF j hj).1.2.1.integrable_mul hφ_tr).const_mul (c j)
      rw [hrew, integral_finset_sum_fun s hint]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    dsimp only [linCombField]
    rw [hL, hR]
    exact Finset.sum_congr rfl fun j hj => congrArg (c j * ·) (((hF j hj).1.2.2 i).2 φ hφ)
  · have hall : ∀ᵐ y ∂(area Ω).restrict D, ∀ j ∈ s, (F j).tr y = 0 :=
      (ae_ball_iff s.countable_toSet).mpr fun j hj => (hF j hj).2
    filter_upwards [hall] with y hy
    dsimp only [linCombField]
    exact Finset.sum_eq_zero fun j hj => by rw [hy j hj, mul_zero]

/-- Exact time-dependent mode coefficient `a_j cos(t √μ_j) + b_j sinc(t √μ_j)` and its first two derivatives. -/
def waveCoeff (S : Spectrum d) (a b : ℕ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  a j * cosWaveMul S t j + b j * sincWaveMul S t j

def waveCoeffDeriv (S : Spectrum d) (a b : ℕ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  -a j * ((Real.sqrt (S.μ j) * Real.sin (t * Real.sqrt (S.μ j)) : ℝ) : ℂ) +
    b j * cosWaveMul S t j

def waveCoeffDeriv2 (S : Spectrum d) (a b : ℕ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  -((S.μ j : ℝ) : ℂ) * waveCoeff S a b t j

theorem waveCoeff_hasDerivAt (hS : BasisFor Ω D 0 S) (a b : ℕ → ℂ) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun r => waveCoeff S a b r j) (waveCoeffDeriv S a b t j) t := by
  have hμ_nn : 0 ≤ S.μ j := eigenvalue_nonneg_partition hS j
  let freq : ℝ := Real.sqrt (S.μ j)
  have hcos : HasDerivAt (fun r : ℝ => cosWaveMul S r j)
      ((-(freq * Real.sin (t * freq)) : ℝ) : ℂ) t := by
    unfold cosWaveMul
    have h1 : HasDerivAt (fun r : ℝ => Real.cos (r * freq)) (-(Real.sin (t * freq) * freq)) t := by
      have h := (Real.hasDerivAt_cos (t * freq)).comp t ((hasDerivAt_id t).mul_const freq)
      refine h.congr_deriv ?_; ring
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_; simp [freq]; ring
  have hsinc : HasDerivAt (fun r : ℝ => sincWaveMul S r j) (cosWaveMul S t j) t := by
    unfold sincWaveMul cosWaveMul
    by_cases h0 : S.μ j = 0
    · simp only [h0, ↓reduceIte, Real.sqrt_zero, mul_zero, Real.cos_zero, Complex.ofReal_one]
      exact (hasDerivAt_id t).ofReal_comp
    · simp only [h0, ↓reduceIte]
      have hω_pos : 0 < freq := Real.sqrt_pos.mpr (lt_of_le_of_ne hμ_nn (Ne.symm h0))
      have h1 : HasDerivAt (fun r : ℝ => Real.sin (r * freq) / freq) (Real.cos (t * freq)) t := by
        have h := ((Real.hasDerivAt_sin (t * freq)).comp t ((hasDerivAt_id t).mul_const freq)).div_const freq
        refine h.congr_deriv ?_; field_simp [hω_pos.ne']
      exact h1.ofReal_comp
  have hcomb := (hcos.const_mul (a j)).add (hsinc.const_mul (b j))
  refine hcomb.congr_deriv ?_
  unfold waveCoeffDeriv; dsimp only [freq]; rw [Complex.ofReal_neg]; ring

theorem waveCoeffDeriv_hasDerivAt (hS : BasisFor Ω D 0 S) (a b : ℕ → ℂ) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun r => waveCoeffDeriv S a b r j) (waveCoeffDeriv2 S a b t j) t := by
  have hμ_nn : 0 ≤ S.μ j := eigenvalue_nonneg_partition hS j
  let freq : ℝ := Real.sqrt (S.μ j)
  have hω_sq : freq ^ 2 = S.μ j := Real.sq_sqrt hμ_nn
  have hsin : HasDerivAt (fun r : ℝ => ((freq * Real.sin (r * freq) : ℝ) : ℂ))
      (((S.μ j * Real.cos (t * freq) : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun r : ℝ => freq * Real.sin (r * freq)) (S.μ j * Real.cos (t * freq)) t := by
      have h := ((Real.hasDerivAt_sin (t * freq)).comp t ((hasDerivAt_id t).mul_const freq)).const_mul freq
      refine h.congr_deriv ?_; rw [← hω_sq]; ring
    exact h1.ofReal_comp
  have hcos : HasDerivAt (fun r : ℝ => cosWaveMul S r j)
      ((-(freq * Real.sin (t * freq)) : ℝ) : ℂ) t := by
    unfold cosWaveMul
    have h1 : HasDerivAt (fun r : ℝ => Real.cos (r * freq)) (-(freq * Real.sin (t * freq))) t := by
      have h := (Real.hasDerivAt_cos (t * freq)).comp t ((hasDerivAt_id t).mul_const freq)
      refine h.congr_deriv ?_; ring
    exact h1.ofReal_comp
  have hcomb := (hsin.const_mul (-a j)).add (hcos.const_mul (b j))
  refine hcomb.congr_deriv ?_
  unfold waveCoeffDeriv2 waveCoeff cosWaveMul sincWaveMul
  by_cases h0 : S.μ j = 0
  · simp [h0, freq]
  · simp only [h0, ↓reduceIte]
    have hω_pos : 0 < freq := Real.sqrt_pos.mpr (lt_of_le_of_ne hμ_nn (Ne.symm h0))
    have h1 : (S.μ j : ℂ) * ((Real.sin (t * freq) / freq : ℝ) : ℂ) = ((freq * Real.sin (t * freq) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; rw [← hω_sq]; field_simp [hω_pos.ne']
    dsimp only [freq] at h1 ⊢
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination b j * h1

/-- Finite-mode wave field `u_N(t) = ∑_{j < N} waveCoeff S a b t j • S.φ j`. -/
def finWaveField (S : Spectrum d) (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) : Field d :=
  linCombField (Finset.range N) (waveCoeff S a b t) S.φ

def finWaveFieldDeriv (S : Spectrum d) (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) : Field d :=
  linCombField (Finset.range N) (waveCoeffDeriv S a b t) S.φ

def finWaveFieldDeriv2 (S : Spectrum d) (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) : Field d :=
  linCombField (Finset.range N) (waveCoeffDeriv2 S a b t) S.φ

theorem finWaveField_essential (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    Essential Ω D (finWaveField S N a b t) :=
  linCombField_essential hΩ _ fun j _ => (hS.1 j).1

theorem finWaveFieldDeriv_essential (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    Essential Ω D (finWaveFieldDeriv S N a b t) :=
  linCombField_essential hΩ _ fun j _ => (hS.1 j).1

/-- Weak wave equation for finite-mode waves: for every `v` with `Essential Ω D v`,
`∑ i, pair Ω (u(t).g i) (v.g i) = -pair Ω (u''(t).f) (v.f)`. -/
theorem finWaveField_weak_wave (hS : BasisFor Ω D 0 S)
    (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) {v : Field d} (hv : Essential Ω D v) :
    (∑ i : Fin d, pair Ω ((finWaveField S N a b t).g i) (v.g i)) =
      -pair Ω ((finWaveFieldDeriv2 S N a b t).f) v.f := by
  have h1 : ∀ i : Fin d, pair Ω ((finWaveField S N a b t).g i) (v.g i) =
      ∑ j ∈ Finset.range N, waveCoeff S a b t j * pair Ω ((S.φ j).g i) (v.g i) := fun i => by
    unfold pair finWaveField linCombField
    dsimp only
    have hrew : (fun x => (∑ j ∈ Finset.range N, waveCoeff S a b t j * (S.φ j).g i x) * conj (v.g i x)) =
        fun x => ∑ j ∈ Finset.range N, waveCoeff S a b t j * ((S.φ j).g i x * conj (v.g i x)) := by
      ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hint : ∀ j ∈ Finset.range N, Integrable (fun x => waveCoeff S a b t j * ((S.φ j).g i x * conj (v.g i x))) (dx Ω) :=
      fun j _ => (((hS.1 j).1.1.2.2 i).1.integrable_mul (hv.1.2.2 i).1.star).const_mul (waveCoeff S a b t j)
    rw [hrew, integral_finset_sum_fun _ hint]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have h2 : pair Ω ((finWaveFieldDeriv2 S N a b t).f) v.f =
      ∑ j ∈ Finset.range N, waveCoeffDeriv2 S a b t j * pair Ω (S.φ j).f v.f := by
    unfold pair finWaveFieldDeriv2 linCombField
    dsimp only
    have hrew : (fun x => (∑ j ∈ Finset.range N, waveCoeffDeriv2 S a b t j * (S.φ j).f x) * conj (v.f x)) =
        fun x => ∑ j ∈ Finset.range N, waveCoeffDeriv2 S a b t j * ((S.φ j).f x * conj (v.f x)) := by
      ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hint : ∀ j ∈ Finset.range N, Integrable (fun x => waveCoeffDeriv2 S a b t j * ((S.φ j).f x * conj (v.f x))) (dx Ω) :=
      fun j _ => ((hS.1 j).1.1.1.integrable_mul hv.1.1.star).const_mul (waveCoeffDeriv2 S a b t j)
    rw [hrew, integral_finset_sum_fun _ hint]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp_rw [h1]
  rw [Finset.sum_comm, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have hm := (hS.1 j).2.2 v hv
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero] at hm
  rw [hm]; unfold waveCoeffDeriv2; ring

private theorem hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun r => ‖z r‖ ^ 2) (2 * (z' * conj (z t)).re) t := by
  have heq : (fun r => ‖z r‖ ^ 2) = fun r => (z r).re ^ 2 + (z r).im ^ 2 := by
    ext r; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  have hre : HasDerivAt (fun r => (z r).re) z'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him : HasDerivAt (fun r => (z r).im) z'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have h := (hre.pow 2).add (him.pow 2)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_finset_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ j ∈ s, f j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, f j‖ ≤ ∑ j ∈ s, ‖f j‖ := norm_sum_le s f
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => ‖f j‖)
  exact h2.trans hcs

/-- **Master Weighted Wave Energy Derivative Identity** (works for ALL smooth `w : ℝ → V d → ℝ`,
ALL smooth domains `Ω`, and ALL mixed Dirichlet/Neumann partitions `D` — ZERO boundary condition on `w`!). -/
theorem finWave_weighted_energy_deriv (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    (N : ℕ) (a b : ℕ → ℂ)
    {w wt : ℝ → V d → ℝ}
    (hw_x : ∀ t : ℝ, ContDiff ℝ ∞ (w t))
    (hw_t : ∀ t x, HasDerivAt (fun r => w r x) (wt t x) t)
    (hw_cont : ∀ t : ℝ, Continuous (wt t))
    (hw_bd : ∀ t₀ : ℝ, ∃ δ > 0, ∃ M ≥ 0, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x ∈ Ω,
      |w t x| ≤ M ∧ |wt t x| ≤ M)
    (t₀ : ℝ) :
    let E : ℝ → ℝ := fun t =>
      ∫ x, w t x * (‖(finWaveFieldDeriv S N a b t).f x‖ ^ 2 +
        ∑ i : Fin d, ‖(finWaveField S N a b t).g i x‖ ^ 2) ∂dx Ω
    HasDerivAt E
      (∫ x, (wt t₀ x * (‖(finWaveFieldDeriv S N a b t₀).f x‖ ^ 2 +
          ∑ i : Fin d, ‖(finWaveField S N a b t₀).g i x‖ ^ 2) -
        2 * ∑ i : Fin d, ((finWaveField S N a b t₀).g i x *
          conj ((finWaveFieldDeriv S N a b t₀).f x)).re * slope (w t₀) i x) ∂dx Ω) t₀ := by
  intro E
  obtain ⟨δ, hδ, M_w, hMw_nn, hMw⟩ := hw_bd t₀
  let u := finWaveField S N a b
  let ut := finWaveFieldDeriv S N a b
  let utt := finWaveFieldDeriv2 S N a b
  -- Step 1: Uniform coefficient bounds on (t₀ - δ, t₀ + δ) for dominated differentiation
  let K_c : ℝ := ∑ j ∈ Finset.range N,
    (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) + 1
  have hKc_pos : 0 < K_c := by
    dsimp only [K_c]
    have hnn : 0 ≤ ∑ j ∈ Finset.range N, (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity)
        (by linarith [eigenvalue_nonneg_partition hS j]))
        (by linarith [abs_nonneg t₀, Real.sqrt_nonneg (S.μ j)])
    linarith
  have hc_bd : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ j ∈ Finset.range N,
      ‖waveCoeff S a b t j‖ ≤ K_c ∧ ‖waveCoeffDeriv S a b t j‖ ≤ K_c ∧ ‖waveCoeffDeriv2 S a b t j‖ ≤ K_c := by
    intro t ht j hj
    have ht_abs : |t| ≤ |t₀| + δ := by
      have h1 : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := abs_add_le (t - t₀) t₀
      rw [sub_add_cancel] at h2; linarith
    have hμ_nn : 0 ≤ S.μ j := eigenvalue_nonneg_partition hS j
    have hsingle : (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) ≤ K_c := by
      have hle := Finset.single_le_sum
        (f := fun k => (‖a k‖ + ‖b k‖) * (1 + S.μ k) * (1 + |t₀| + δ + Real.sqrt (S.μ k)))
        (fun k _ => mul_nonneg (mul_nonneg (by positivity)
          (by linarith [eigenvalue_nonneg_partition hS k]))
          (by linarith [abs_nonneg t₀, Real.sqrt_nonneg (S.μ k)])) hj
      dsimp only [K_c]; linarith
    have h1 : ‖waveCoeff S a b t j‖ ≤ (‖a j‖ + ‖b j‖) * (1 + |t₀| + δ) := by
      unfold waveCoeff
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have ha := mul_le_mul_of_nonneg_left (norm_cosWaveMul_le_one S t j) (norm_nonneg (a j))
      have hb := mul_le_mul_of_nonneg_left ((norm_sincWaveMul_le_abs S t j).trans ht_abs) (norm_nonneg (b j))
      nlinarith [norm_nonneg (a j), norm_nonneg (b j), abs_nonneg t₀]
    have h2 : ‖waveCoeffDeriv S a b t j‖ ≤ (‖a j‖ + ‖b j‖) * (1 + Real.sqrt (S.μ j)) := by
      unfold waveCoeffDeriv
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have ha : ‖a j‖ * (Real.sqrt (S.μ j) * |Real.sin (t * Real.sqrt (S.μ j))|) ≤ ‖a j‖ * Real.sqrt (S.μ j) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)) (norm_nonneg _)
      have hb := mul_le_mul_of_nonneg_left (norm_cosWaveMul_le_one S t j) (norm_nonneg (b j))
      nlinarith [norm_nonneg (a j), norm_nonneg (b j), Real.sqrt_nonneg (S.μ j)]
    have h3 : ‖waveCoeffDeriv2 S a b t j‖ ≤ S.μ j * ((‖a j‖ + ‖b j‖) * (1 + |t₀| + δ)) := by
      unfold waveCoeffDeriv2
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hμ_nn]
      exact mul_le_mul_of_nonneg_left h1 hμ_nn
    have hfac_ge1 : 1 ≤ 1 + S.μ j := by linarith
    have hab_nn : 0 ≤ ‖a j‖ + ‖b j‖ := by positivity
    refine ⟨?_, ?_, ?_⟩
    · calc ‖waveCoeff S a b t j‖
          ≤ (‖a j‖ + ‖b j‖) * (1 + |t₀| + δ) := h1
        _ ≤ (‖a j‖ + ‖b j‖) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (S.μ j)]) hab_nn
        _ = (‖a j‖ + ‖b j‖) * 1 * (1 + |t₀| + δ + Real.sqrt (S.μ j)) := by ring
        _ ≤ (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge1 hab_nn)
              (by linarith [abs_nonneg t₀, Real.sqrt_nonneg (S.μ j)])
        _ ≤ K_c := hsingle
    · calc ‖waveCoeffDeriv S a b t j‖
          ≤ (‖a j‖ + ‖b j‖) * (1 + Real.sqrt (S.μ j)) := h2
        _ ≤ (‖a j‖ + ‖b j‖) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t₀]) hab_nn
        _ = (‖a j‖ + ‖b j‖) * 1 * (1 + |t₀| + δ + Real.sqrt (S.μ j)) := by ring
        _ ≤ (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge1 hab_nn)
              (by linarith [abs_nonneg t₀, Real.sqrt_nonneg (S.μ j)])
        _ ≤ K_c := hsingle
    · calc ‖waveCoeffDeriv2 S a b t j‖
          ≤ S.μ j * ((‖a j‖ + ‖b j‖) * (1 + |t₀| + δ)) := h3
        _ = (‖a j‖ + ‖b j‖) * S.μ j * (1 + |t₀| + δ) := by ring
        _ ≤ (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hab_nn)
              (by linarith [abs_nonneg t₀])
        _ ≤ (‖a j‖ + ‖b j‖) * (1 + S.μ j) * (1 + |t₀| + δ + Real.sqrt (S.μ j)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (S.μ j)])
              (mul_nonneg hab_nn (by linarith))
        _ ≤ K_c := hsingle
  -- Step 2: Dominated differentiation under dx Ω
  let G_dom : V d → ℝ := fun x =>
    (N : ℝ) * K_c ^ 2 * ∑ j ∈ Finset.range N, (‖(S.φ j).f x‖ ^ 2 + ∑ i : Fin d, ‖(S.φ j).g i x‖ ^ 2)
  have hG_int : Integrable G_dom (dx Ω) := by
    refine (integrable_finset_sum_fun _ fun j _ => ?_).const_mul _
    exact ((hS.1 j).1.1.1.norm.integrable_sq).add
      (integrable_finset_sum_fun _ fun i _ => ((hS.1 j).1.1.2.2 i).1.norm.integrable_sq)
  have hG_nn : ∀ x, 0 ≤ G_dom x := fun x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
  have hsq_le_G : ∀ (c : ℕ → ℂ), (∀ j ∈ Finset.range N, ‖c j‖ ≤ K_c) → ∀ x,
      ‖∑ j ∈ Finset.range N, c j * (S.φ j).f x‖ ^ 2 ≤ G_dom x ∧
      (∑ i : Fin d, ‖∑ j ∈ Finset.range N, c j * (S.φ j).g i x‖ ^ 2) ≤ G_dom x := by
    intro c hc x
    constructor
    · refine (norm_finset_sum_sq_le _ _).trans ?_
      rw [Finset.card_range]
      calc (N : ℝ) * ∑ j ∈ Finset.range N, ‖c j * (S.φ j).f x‖ ^ 2
          ≤ (N : ℝ) * ∑ j ∈ Finset.range N, K_c ^ 2 * (‖(S.φ j).f x‖ ^ 2 + ∑ i : Fin d, ‖(S.φ j).g i x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg N)
            rw [norm_mul, mul_pow]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hc j hj) 2
            have h2 : ‖(S.φ j).f x‖ ^ 2 ≤ ‖(S.φ j).f x‖ ^ 2 + ∑ i : Fin d, ‖(S.φ j).g i x‖ ^ 2 :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg K_c)
        _ = G_dom x := by dsimp only [G_dom]; rw [← Finset.mul_sum]; ring
    · calc ∑ i : Fin d, ‖∑ j ∈ Finset.range N, c j * (S.φ j).g i x‖ ^ 2
          ≤ ∑ i : Fin d, ((N : ℝ) * ∑ j ∈ Finset.range N, ‖c j * (S.φ j).g i x‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => by simpa [Finset.card_range] using norm_finset_sum_sq_le (Finset.range N) (fun j => c j * (S.φ j).g i x)
        _ = (N : ℝ) * ∑ j ∈ Finset.range N, ∑ i : Fin d, ‖c j * (S.φ j).g i x‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (N : ℝ) * ∑ j ∈ Finset.range N, K_c ^ 2 * (‖(S.φ j).f x‖ ^ 2 + ∑ i : Fin d, ‖(S.φ j).g i x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg N)
            have h1 : (∑ i : Fin d, ‖c j * (S.φ j).g i x‖ ^ 2) = ‖c j‖ ^ 2 * ∑ i : Fin d, ‖(S.φ j).g i x‖ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]
            rw [h1]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc j hj) 2)
              (le_add_of_nonneg_left (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg K_c)
        _ = G_dom x := by dsimp only [G_dom]; rw [← Finset.mul_sum]; ring
  let F : ℝ → V d → ℝ := fun t x =>
    w t x * (‖(ut t).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t).g i x‖ ^ 2)
  let F' : ℝ → V d → ℝ := fun t x =>
    wt t x * (‖(ut t).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t).g i x‖ ^ 2) +
      w t x * (2 * ((utt t).f x * conj ((ut t).f x)).re +
        ∑ i : Fin d, 2 * ((ut t).g i x * conj ((u t).g i x)).re)
  have hF_deriv : ∀ t x, HasDerivAt (fun r => F r x) (F' t x) t := fun t x => by
    have hutf : HasDerivAt (fun r => (ut r).f x) ((utt t).f x) t := by
      dsimp only [ut, utt, finWaveFieldDeriv, finWaveFieldDeriv2, linCombField]
      exact HasDerivAt.fun_sum fun j _ => (waveCoeffDeriv_hasDerivAt hS a b t j).mul_const ((S.φ j).f x)
    have hug : ∀ i : Fin d, HasDerivAt (fun r => (u r).g i x) ((ut t).g i x) t := fun i => by
      dsimp only [u, ut, finWaveField, finWaveFieldDeriv, linCombField]
      exact HasDerivAt.fun_sum fun j _ => (waveCoeff_hasDerivAt hS a b t j).mul_const ((S.φ j).g i x)
    have hsum_d : HasDerivAt (fun r => ‖(ut r).f x‖ ^ 2 + ∑ i : Fin d, ‖(u r).g i x‖ ^ 2)
        (2 * ((utt t).f x * conj ((ut t).f x)).re +
          ∑ i : Fin d, 2 * ((ut t).g i x * conj ((u t).g i x)).re) t :=
      (hasDerivAt_norm_sq_complex hutf).add (HasDerivAt.fun_sum fun i _ => hasDerivAt_norm_sq_complex (hug i))
    exact (hw_t t x).mul hsum_d
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (dx Ω) := fun t => by
    have hu_e := finWaveField_essential hΩ hS N a b t
    have hut_e := finWaveFieldDeriv_essential hΩ hS N a b t
    exact (hw_x t).continuous.aestronglyMeasurable.mul
      (hut_e.1.1.aestronglyMeasurable.norm.pow 2 |>.add
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hu_e.1.2.2 i).1.aestronglyMeasurable.norm.pow 2))
  have hF_int_t₀ : Integrable (F t₀) (dx Ω) := by
    have hbd := hMw t₀ ⟨by linarith, by linarith⟩
    have hc := hc_bd t₀ ⟨by linarith, by linarith⟩
    refine (hG_int.const_mul (2 * M_w)).mono' (hF_meas t₀)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
    dsimp only [F]
    have hsum_nn : 0 ≤ ‖(ut t₀).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsum_nn]
    have h1 : ‖(ut t₀).f x‖ ^ 2 ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).2.1) x).1
    have h2 : (∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2) ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).1) x).2
    have h3 : ‖(ut t₀).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2 ≤ 2 * G_dom x := by linarith
    calc |w t₀ x| * (‖(ut t₀).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2)
        ≤ M_w * (2 * G_dom x) := mul_le_mul (hbd x hx).1 h3 hsum_nn hMw_nn
      _ = 2 * M_w * G_dom x := by ring
  have hF'_meas : AEStronglyMeasurable (F' t₀) (dx Ω) := by
    have hu_e := finWaveField_essential hΩ hS N a b t₀
    have hut_e := finWaveFieldDeriv_essential hΩ hS N a b t₀
    have hutt_e : Essential Ω D (utt t₀) := linCombField_essential hΩ _ fun j _ => (hS.1 j).1
    refine ((hw_cont t₀).aestronglyMeasurable.mul
      (hut_e.1.1.aestronglyMeasurable.norm.pow 2 |>.add
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hu_e.1.2.2 i).1.aestronglyMeasurable.norm.pow 2))).add ?_
    exact (hw_x t₀).continuous.aestronglyMeasurable.mul
      ((Complex.reCLM.continuous.comp_aestronglyMeasurable
        (hutt_e.1.1.aestronglyMeasurable.mul hut_e.1.1.aestronglyMeasurable.star)).const_mul 2 |>.add
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            ((hut_e.1.2.2 i).1.aestronglyMeasurable.mul (hu_e.1.2.2 i).1.aestronglyMeasurable.star)).const_mul 2))
  have hF'_bound : ∀ᵐ x ∂dx Ω, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ‖F' t x‖ ≤ 6 * M_w * G_dom x := by
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx t ht
    have hbd := hMw t ht x hx
    have hc := hc_bd t ht
    have h_ut : ‖(ut t).f x‖ ^ 2 ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).2.1) x).1
    have h_utt : ‖(utt t).f x‖ ^ 2 ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).2.2) x).1
    have h_ug : (∑ i : Fin d, ‖(u t).g i x‖ ^ 2) ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).1) x).2
    have h_utg : (∑ i : Fin d, ‖(ut t).g i x‖ ^ 2) ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).2.1) x).2
    have hre_le : ∀ z₁ z₂ : ℂ, |2 * (z₁ * conj z₂).re| ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := fun z₁ z₂ => by
      have h1 : |(z₁ * conj z₂).re| ≤ ‖z₁‖ * ‖z₂‖ := by
        calc |(z₁ * conj z₂).re| ≤ ‖z₁ * conj z₂‖ := Complex.abs_re_le_norm _
          _ = ‖z₁‖ * ‖z₂‖ := by rw [norm_mul, Complex.norm_conj]
      rw [abs_mul, abs_of_pos zero_lt_two]
      nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
    have hterm1 : |wt t x * (‖(ut t).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t).g i x‖ ^ 2)| ≤ 2 * M_w * G_dom x := by
      have hsum_nn : 0 ≤ ‖(ut t).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t).g i x‖ ^ 2 :=
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [abs_mul, abs_of_nonneg hsum_nn]
      calc |wt t x| * (‖(ut t).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t).g i x‖ ^ 2)
          ≤ M_w * (2 * G_dom x) := mul_le_mul hbd.2 (by linarith) hsum_nn hMw_nn
        _ = 2 * M_w * G_dom x := by ring
    have hterm2 : |w t x * (2 * ((utt t).f x * conj ((ut t).f x)).re +
          ∑ i : Fin d, 2 * ((ut t).g i x * conj ((u t).g i x)).re)| ≤ 4 * M_w * G_dom x := by
      rw [abs_mul]
      have hinner : |2 * ((utt t).f x * conj ((ut t).f x)).re +
            ∑ i : Fin d, 2 * ((ut t).g i x * conj ((u t).g i x)).re| ≤ 4 * G_dom x := by
        refine (abs_add_le _ _).trans ?_
        have ha := hre_le ((utt t).f x) ((ut t).f x)
        have hb : |∑ i : Fin d, 2 * ((ut t).g i x * conj ((u t).g i x)).re| ≤
            (∑ i : Fin d, ‖(ut t).g i x‖ ^ 2) + ∑ i : Fin d, ‖(u t).g i x‖ ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => hre_le _ _
        linarith
      calc |w t x| * |2 * ((utt t).f x * conj ((ut t).f x)).re +
            ∑ i : Fin d, 2 * ((ut t).g i x * conj ((u t).g i x)).re|
          ≤ M_w * (4 * G_dom x) := mul_le_mul hbd.1 hinner (abs_nonneg _) hMw_nn
        _ = 4 * M_w * G_dom x := by ring
    dsimp only [F']
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  have hderiv_raw : HasDerivAt E (∫ x, F' t₀ x ∂dx Ω) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall hF_meas) hF_int_t₀ hF'_meas hF'_bound (hG_int.const_mul (6 * M_w))
      (Eventually.of_forall fun x t _ => hF_deriv t x)).2
  -- Step 3: Apply the weak wave equation with v = scaleField (w t₀) (ut t₀) to rewrite ∫ F' t₀!
  refine hderiv_raw.congr_deriv ?_
  have hu_e := finWaveField_essential hΩ hS N a b t₀
  have hut_e := finWaveFieldDeriv_essential hΩ hS N a b t₀
  have hutt_e : Essential Ω D (utt t₀) := linCombField_essential hΩ _ fun j _ => (hS.1 j).1
  have hv_e := scaled hΩ (hw_x t₀) hut_e
  have hweak := finWaveField_weak_wave hS N a b t₀ hv_e
  have hweak_re := congrArg (fun z : ℂ => 2 * z.re) hweak
  have hd_ae : ∀ᵐ x ∂dx Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx
  have hL_pair : ∀ i : Fin d, (pair Ω ((u t₀).g i) ((scaleField (w t₀) (ut t₀)).g i)).re =
      (∫ x, w t₀ x * ((ut t₀).g i x * conj ((u t₀).g i x)).re ∂dx Ω) +
      (∫ x, ((u t₀).g i x * conj ((ut t₀).f x)).re * slope (w t₀) i x ∂dx Ω) := fun i => by
    have hmem1 := scale_mem (hut_e.1.2.2 i).1 (hw_x t₀).continuous hΩ hd_ae
    have hmem2 := scale_mem hut_e.1.1 (slope_cont (hw_x t₀) i) hΩ hd_ae
    have hi1 : Integrable (fun x => (u t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).g i x)) (dx Ω) :=
      (hu_e.1.2.2 i).1.integrable_mul hmem1.star
    have hi2 : Integrable (fun x => (u t₀).g i x * conj (((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x)) (dx Ω) :=
      (hu_e.1.2.2 i).1.integrable_mul hmem2.star
    unfold pair scaleField; dsimp only
    have hrew : (fun x => (u t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).g i x +
          ((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x)) =
        fun x => (u t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).g i x) +
          (u t₀).g i x * conj (((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x) := by
      ext x; rw [map_add, mul_add]
    rw [hrew, integral_add hi1 hi2, Complex.add_re]
    have hr1 : (∫ x, (u t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).g i x) ∂dx Ω).re =
        ∫ x, w t₀ x * ((ut t₀).g i x * conj ((u t₀).g i x)).re ∂dx Ω := by
      have hre1 : (∫ x, (u t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).g i x) ∂dx Ω).re =
          ∫ x, ((u t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).g i x)).re ∂dx Ω := by
        simpa [RCLike.re_to_complex] using (integral_re hi1).symm
      rw [hre1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hconj_re : ((u t₀).g i x * conj ((ut t₀).g i x)).re = ((ut t₀).g i x * conj ((u t₀).g i x)).re := by
        simp [mul_comm]
      rw [map_mul, Complex.conj_ofReal,
        show (u t₀).g i x * ((w t₀ x : ℂ) * conj ((ut t₀).g i x)) =
          (w t₀ x : ℂ) * ((u t₀).g i x * conj ((ut t₀).g i x)) by ring, Complex.re_ofReal_mul, hconj_re]
    have hr2 : (∫ x, (u t₀).g i x * conj (((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x) ∂dx Ω).re =
        ∫ x, ((u t₀).g i x * conj ((ut t₀).f x)).re * slope (w t₀) i x ∂dx Ω := by
      have hre2 : (∫ x, (u t₀).g i x * conj (((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x) ∂dx Ω).re =
          ∫ x, ((u t₀).g i x * conj (((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x)).re ∂dx Ω := by
        simpa [RCLike.re_to_complex] using (integral_re hi2).symm
      rw [hre2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal,
        show (u t₀).g i x * ((slope (w t₀) i x : ℂ) * conj ((ut t₀).f x)) =
          (slope (w t₀) i x : ℂ) * ((u t₀).g i x * conj ((ut t₀).f x)) by ring,
        Complex.re_ofReal_mul, mul_comm]
    rw [hr1, hr2]
  have hR_pair : (pair Ω ((utt t₀).f) ((scaleField (w t₀) (ut t₀)).f)).re =
      ∫ x, w t₀ x * ((utt t₀).f x * conj ((ut t₀).f x)).re ∂dx Ω := by
    have hmem := scale_mem hut_e.1.1 (hw_x t₀).continuous hΩ hd_ae
    have hi : Integrable (fun x => (utt t₀).f x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).f x)) (dx Ω) :=
      hutt_e.1.1.integrable_mul hmem.star
    unfold pair scaleField; dsimp only
    have hre := (integral_re hi).symm
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal,
      show (utt t₀).f x * ((w t₀ x : ℂ) * conj ((ut t₀).f x)) =
        (w t₀ x : ℂ) * ((utt t₀).f x * conj ((ut t₀).f x)) by ring, Complex.re_ofReal_mul]
  have hi_wt : Integrable (fun x => wt t₀ x * (‖(ut t₀).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2)) (dx Ω) := by
    have hbd := hMw t₀ ⟨by linarith, by linarith⟩
    have hc := hc_bd t₀ ⟨by linarith, by linarith⟩
    refine (hG_int.const_mul (2 * M_w)).mono'
      ((hw_cont t₀).aestronglyMeasurable.mul
        (hut_e.1.1.aestronglyMeasurable.norm.pow 2 |>.add
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hu_e.1.2.2 i).1.aestronglyMeasurable.norm.pow 2)))
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
    have hsum_nn : 0 ≤ ‖(ut t₀).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsum_nn]
    have h1 : ‖(ut t₀).f x‖ ^ 2 ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).2.1) x).1
    have h2 : (∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2) ≤ G_dom x := (hsq_le_G _ (fun j hj => (hc j hj).1) x).2
    calc |wt t₀ x| * (‖(ut t₀).f x‖ ^ 2 + ∑ i : Fin d, ‖(u t₀).g i x‖ ^ 2)
        ≤ M_w * (2 * G_dom x) := mul_le_mul (hbd x hx).2 (by linarith) hsum_nn hMw_nn
      _ = 2 * M_w * G_dom x := by ring
  have hi_utt : Integrable (fun x => w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re)) (dx Ω) := by
    have hmem := scale_mem hut_e.1.1 (hw_x t₀).continuous hΩ hd_ae
    have hi : Integrable (fun x => 2 * ((utt t₀).f x * conj (((w t₀ x : ℝ) : ℂ) * (ut t₀).f x)).re) (dx Ω) :=
      (hutt_e.1.1.integrable_mul hmem.star).re.const_mul 2
    refine hi.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal,
      show (utt t₀).f x * ((w t₀ x : ℂ) * conj ((ut t₀).f x)) =
        (w t₀ x : ℂ) * ((utt t₀).f x * conj ((ut t₀).f x)) by ring, Complex.re_ofReal_mul]; ring
  have hi_ug : ∀ i : Fin d, Integrable (fun x => w t₀ x * (2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re)) (dx Ω) := fun i => by
    have hmem := scale_mem (hu_e.1.2.2 i).1 (hw_x t₀).continuous hΩ hd_ae
    have hi : Integrable (fun x => 2 * ((ut t₀).g i x * conj (((w t₀ x : ℝ) : ℂ) * (u t₀).g i x)).re) (dx Ω) :=
      ((hut_e.1.2.2 i).1.integrable_mul hmem.star).re.const_mul 2
    refine hi.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal,
      show (ut t₀).g i x * ((w t₀ x : ℂ) * conj ((u t₀).g i x)) =
        (w t₀ x : ℂ) * ((ut t₀).g i x * conj ((u t₀).g i x)) by ring, Complex.re_ofReal_mul]; ring
  have hi_sl : ∀ i : Fin d, Integrable (fun x => ((u t₀).g i x * conj ((ut t₀).f x)).re * slope (w t₀) i x) (dx Ω) := fun i => by
    have hmem := scale_mem hut_e.1.1 (slope_cont (hw_x t₀) i) hΩ hd_ae
    have hi : Integrable (fun x => ((u t₀).g i x * conj (((slope (w t₀) i x : ℝ) : ℂ) * (ut t₀).f x)).re) (dx Ω) :=
      ((hu_e.1.2.2 i).1.integrable_mul hmem.star).re
    refine hi.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal,
      show (u t₀).g i x * ((slope (w t₀) i x : ℂ) * conj ((ut t₀).f x)) =
        (slope (w t₀) i x : ℂ) * ((u t₀).g i x * conj ((ut t₀).f x)) by ring, Complex.re_ofReal_mul, mul_comm]
  have hcancel : (∫ x, w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re +
        ∑ i : Fin d, 2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re) ∂dx Ω) =
      -(2 * ∫ x, ∑ i : Fin d, ((u t₀).g i x * conj ((ut t₀).f x)).re * slope (w t₀) i x ∂dx Ω) := by
    have hsplit : (fun x => w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re +
          ∑ i : Fin d, 2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re)) =
        fun x => w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re) +
          ∑ i : Fin d, w t₀ x * (2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re) := by
      ext x; rw [mul_add, Finset.mul_sum]
    rw [hsplit, integral_add hi_utt (integrable_finset_sum_fun _ fun i _ => hi_ug i),
      integral_finset_sum_fun _ fun i _ => hi_ug i, integral_finset_sum_fun _ fun i _ => hi_sl i]
    have h2 : ∀ i : Fin d, (∫ x, w t₀ x * (2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re) ∂dx Ω) =
        2 * ∫ x, w t₀ x * ((ut t₀).g i x * conj ((u t₀).g i x)).re ∂dx Ω := fun i => by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h3 : (∫ x, w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re) ∂dx Ω) =
        2 * ∫ x, w t₀ x * ((utt t₀).f x * conj ((ut t₀).f x)).re ∂dx Ω := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    simp_rw [h2, h3]
    rw [← Finset.mul_sum]
    dsimp only [u, ut, utt] at hL_pair hR_pair ⊢
    rw [Complex.re_sum, Complex.neg_re, hR_pair] at hweak_re
    simp_rw [hL_pair] at hweak_re
    rw [Finset.sum_add_distrib] at hweak_re
    linarith [hweak_re]
  have hi_F'2 : Integrable (fun x => w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re +
        ∑ i : Fin d, 2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re)) (dx Ω) := by
    have hsplit : (fun x => w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re +
          ∑ i : Fin d, 2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re)) =
        fun x => w t₀ x * (2 * ((utt t₀).f x * conj ((ut t₀).f x)).re) +
          ∑ i : Fin d, w t₀ x * (2 * ((ut t₀).g i x * conj ((u t₀).g i x)).re) := by
      ext x; rw [mul_add, Finset.mul_sum]
    rw [hsplit]
    exact hi_utt.add (integrable_finset_sum_fun _ fun i _ => hi_ug i)
  dsimp only [F']
  rw [integral_add hi_wt hi_F'2, hcancel,
    integral_sub hi_wt ((integrable_finset_sum_fun _ fun i _ => hi_sl i).const_mul 2),
    integral_const_mul]
  ring

/-! ## Section 3: Exact Wave Finite Speed of Propagation (`cosWaveOp_finite_speed`, `sincWaveOp_finite_speed`) -/

/-- Smooth light-cone cutoff `Real.smoothTransition ((R - t - √(‖x - x₀‖² + δ²)) / ε)`. -/
def coneWeight (x₀ : V d) (R δ ε : ℝ) (t : ℝ) (x : V d) : ℝ :=
  Real.smoothTransition ((R - t - Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2)) / ε)

theorem coneWeight_nonneg (x₀ : V d) (R δ ε t : ℝ) (x : V d) :
    0 ≤ coneWeight x₀ R δ ε t x :=
  Real.smoothTransition.nonneg _

theorem coneWeight_le_one (x₀ : V d) (R δ ε t : ℝ) (x : V d) :
    coneWeight x₀ R δ ε t x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem coneWeight_continuous (x₀ : V d) (R δ ε t : ℝ) :
    Continuous (coneWeight x₀ R δ ε t) := by
  unfold coneWeight
  exact Real.smoothTransition.continuous.comp
    ((continuous_const.sub (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).sqrt).div_const ε)

/-- Finite-mode light-cone energy monotonicity: `E_cone(t) ≤ E_cone(0)` for all `t ≥ 0`! -/
theorem finWave_light_cone_mono (hΩ : Domain Ω) (hS : BasisFor Ω D 0 S)
    (N : ℕ) (a b : ℕ → ℂ) (x₀ : V d) {R δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, coneWeight x₀ R δ ε t x * (‖(finWaveFieldDeriv S N a b t).f x‖ ^ 2 +
        ∑ i : Fin d, ‖(finWaveField S N a b t).g i x‖ ^ 2) ∂dx Ω) ≤
      ∫ x, coneWeight x₀ R δ ε 0 x * (‖(finWaveFieldDeriv S N a b 0).f x‖ ^ 2 +
        ∑ i : Fin d, ‖(finWaveField S N a b 0).g i x‖ ^ 2) ∂dx Ω := by
  let w : ℝ → V d → ℝ := coneWeight x₀ R δ ε
  let r_δ : V d → ℝ := fun x => Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2)
  have hr_pos : ∀ x, 0 < r_δ x := fun x => Real.sqrt_pos.mpr (by positivity)
  have hr_cd : ContDiff ℝ ∞ r_δ := by
    have hsq : ContDiff ℝ ∞ (fun x : V d => ‖x - x₀‖ ^ 2 + δ ^ 2) :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
    exact hsq.sqrt fun x => by positivity
  let wt : ℝ → V d → ℝ := fun s x =>
    -(1 / ε) * deriv Real.smoothTransition ((R - s - r_δ x) / ε)
  have hw_x : ∀ s : ℝ, ContDiff ℝ ∞ (w s) := fun s =>
    Real.smoothTransition.contDiff.comp (((contDiff_const.sub hr_cd).div_const ε))
  have hw_t : ∀ s x, HasDerivAt (fun r => w r x) (wt s x) s := fun s x => by
    have hlin : HasDerivAt (fun r : ℝ => (R - r - r_δ x) / ε) (-(1 / ε)) s := by
      have h1 : HasDerivAt (fun r : ℝ => R - r - r_δ x) (-1) s := by
        have h := ((hasDerivAt_const s R).sub (hasDerivAt_id s)).sub_const (r_δ x)
        refine h.congr_deriv ?_; ring
      exact (h1.div_const ε).congr_deriv (by ring)
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((R - s - r_δ x) / ε))
        ((R - s - r_δ x) / ε) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by decide) _).hasDerivAt
    exact (hst.comp s hlin).congr_deriv (by dsimp only [wt]; ring)
  have hst'_cont : Continuous (deriv Real.smoothTransition) := by
    have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hd : deriv Real.smoothTransition = fun y => fderiv ℝ Real.smoothTransition y 1 := funext fun _ => rfl
    rw [hd]; exact (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw_cont : ∀ s : ℝ, Continuous (wt s) := fun s => by
    dsimp only [wt]
    exact continuous_const.mul (hst'_cont.comp ((continuous_const.sub hr_cd.continuous).div_const ε))
  have hst'_bdd : ∃ C_st ≥ 0, ∀ y : ℝ, |deriv Real.smoothTransition y| ≤ C_st := by
    obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hst'_cont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have h1 := hC y hy
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left C 0)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have hd0 : deriv Real.smoothTransition y = 0 := by
        rcases hy with h1 | h2
        · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 :=
            Filter.Eventually.mono (Iio_mem_nhds h1) fun z hz => Real.smoothTransition.zero_of_nonpos hz.le
          rw [hev.deriv_eq, deriv_const]
        · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 :=
            Filter.Eventually.mono (Ioi_mem_nhds h2) fun z hz => Real.smoothTransition.one_of_one_le hz.le
          rw [hev.deriv_eq, deriv_const]
      rw [hd0, abs_zero]; exact le_max_right _ _
  obtain ⟨C_st, hCst_nn, hCst⟩ := hst'_bdd
  have hw_bd : ∀ t₀ : ℝ, ∃ δ₀ > 0, ∃ M ≥ 0, ∀ s ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), ∀ x ∈ Ω,
      |w s x| ≤ M ∧ |wt s x| ≤ M := fun _ =>
    ⟨1, zero_lt_one, max 1 (C_st / ε), le_trans zero_le_one (le_max_left _ _), fun s _ x _ => by
      constructor
      · rw [abs_of_nonneg (coneWeight_nonneg _ _ _ _ _ _)]
        exact (coneWeight_le_one _ _ _ _ _ _).trans (le_max_left _ _)
      · dsimp only [wt]
        rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
        exact ((mul_le_mul_of_nonneg_left (hCst _) (by positivity)).trans_eq (by ring)).trans (le_max_right _ _)⟩
  have hslope_eq : ∀ s x (i : Fin d), Upgrade58.NonlocalRobinTraceNorm.slope (w s) i x = wt s x * ((x i - x₀ i) / r_δ x) := fun s x i => by
    unfold Upgrade58.NonlocalRobinTraceNorm.slope
    have hnorm_d : HasFDerivAt (fun z : V d => ‖z - x₀‖ ^ 2 + δ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
      have h1 := ((hasFDerivAt_id x).sub_const x₀).norm_sq
      refine (h1.add_const (δ ^ 2)).congr_fderiv ?_
      ext v; simp [nsmul_eq_mul]
    have hr_d : HasFDerivAt r_δ ((1 / (2 * r_δ x)) • ((2 : ℝ) • innerSL ℝ (x - x₀))) x := by
      have h1 := (Real.hasDerivAt_sqrt (by positivity : ‖x - x₀‖ ^ 2 + δ ^ 2 ≠ 0)).comp_hasFDerivAt x hnorm_d
      refine h1.congr_fderiv ?_
      ext v; simp [r_δ]
    have harg_d : HasFDerivAt (fun z : V d => (R - s - r_δ z) / ε)
        ((-(1 / ε)) • ((1 / (2 * r_δ x)) • ((2 : ℝ) • innerSL ℝ (x - x₀)))) x := by
      have h1 := ((hasFDerivAt_const (R - s) x).sub hr_d).const_smul ε⁻¹
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [div_eq_inv_mul])).congr_fderiv ?_
      ext v; simp
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((R - s - r_δ x) / ε))
        ((R - s - r_δ x) / ε) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by decide) _).hasDerivAt
    have htot := hst.comp_hasFDerivAt x harg_d
    change fderiv ℝ (Real.smoothTransition ∘ fun z => (R - s - r_δ z) / ε) x (axis i) = _
    rw [htot.fderiv]
    change deriv Real.smoothTransition ((R - s - r_δ x) / ε) *
      (-(1 / ε) * (1 / (2 * r_δ x) * (2 * ⟪x - x₀, axis i⟫))) = _
    have hin : ⟪x - x₀, axis i⟫ = x i - x₀ i := by
      rw [PiLp.inner_apply]; simp [axis, EuclideanSpace.single]
    rw [hin]
    have hr0 : r_δ x ≠ 0 := (hr_pos x).ne'
    dsimp only [wt]; field_simp [hr0, hε.ne']
  have hwt_nonpos : ∀ s x, wt s x ≤ 0 := fun s x => by
    dsimp only [wt]
    have hnn : 0 ≤ deriv Real.smoothTransition ((R - s - r_δ x) / ε) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith [one_div_pos.mpr hε]
  let E : ℝ → ℝ := fun s =>
    ∫ x, w s x * (‖(finWaveFieldDeriv S N a b s).f x‖ ^ 2 +
      ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) ∂dx Ω
  have hderiv : ∀ s : ℝ, HasDerivAt E
      (∫ x, (wt s x * (‖(finWaveFieldDeriv S N a b s).f x‖ ^ 2 +
          ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) -
        2 * ∑ i : Fin d, ((finWaveField S N a b s).g i x *
          conj ((finWaveFieldDeriv S N a b s).f x)).re * slope (w s) i x) ∂dx Ω) s :=
    fun s => finWave_weighted_energy_deriv hΩ hS N a b hw_x hw_t hw_cont hw_bd s
  have hderiv_nonpos : ∀ s : ℝ, deriv E s ≤ 0 := fun s => by
    rw [(hderiv s).deriv]
    refine integral_nonpos fun x => ?_
    have hcs : |2 * ∑ i : Fin d, ((finWaveField S N a b s).g i x *
          conj ((finWaveFieldDeriv S N a b s).f x)).re * slope (w s) i x| ≤
        (-wt s x) * (‖(finWaveFieldDeriv S N a b s).f x‖ ^ 2 +
          ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) := by
      have hnn_wt : 0 ≤ -wt s x := neg_nonneg.mpr (hwt_nonpos s x)
      have hslope_sq : (∑ i : Fin d, (slope (w s) i x) ^ 2) ≤ (-wt s x) ^ 2 := by
        simp_rw [hslope_eq s x]
        have hsum : (∑ i : Fin d, (wt s x * ((x i - x₀ i) / r_δ x)) ^ 2) =
            (-wt s x) ^ 2 * (‖x - x₀‖ ^ 2 / (r_δ x) ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp_rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        refine mul_le_of_le_one_right (sq_nonneg _) ?_
        rw [div_le_one (sq_pos_of_pos (hr_pos x))]
        dsimp only [r_δ]
        rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg δ]
      have h1 : |∑ i : Fin d, ((finWaveField S N a b s).g i x *
            conj ((finWaveFieldDeriv S N a b s).f x)).re * slope (w s) i x| ≤
          ‖(finWaveFieldDeriv S N a b s).f x‖ *
            ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ * |slope (w s) i x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hre : |((finWaveField S N a b s).g i x * conj ((finWaveFieldDeriv S N a b s).f x)).re| ≤
            ‖(finWaveField S N a b s).g i x‖ * ‖(finWaveFieldDeriv S N a b s).f x‖ := by
          calc _ ≤ ‖(finWaveField S N a b s).g i x * conj ((finWaveFieldDeriv S N a b s).f x)‖ :=
                Complex.abs_re_le_norm _
            _ = ‖(finWaveField S N a b s).g i x‖ * ‖(finWaveFieldDeriv S N a b s).f x‖ := by
                rw [norm_mul, Complex.norm_conj]
        calc _ ≤ (‖(finWaveField S N a b s).g i x‖ * ‖(finWaveFieldDeriv S N a b s).f x‖) * |slope (w s) i x| :=
              mul_le_mul_of_nonneg_right hre (abs_nonneg _)
          _ = ‖(finWaveFieldDeriv S N a b s).f x‖ * (‖(finWaveField S N a b s).g i x‖ * |slope (w s) i x|) := by ring
      have h2 : (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ * |slope (w s) i x|) ≤
          Real.sqrt (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) * (-wt s x) := by
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
          (fun i => ‖(finWaveField S N a b s).g i x‖) (fun i => |slope (w s) i x|)
        simp_rw [sq_abs] at hcs2
        have hsq_le : (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ * |slope (w s) i x|) ^ 2 ≤
            (Real.sqrt (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) * (-wt s x)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hcs2.trans (mul_le_mul_of_nonneg_left hslope_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) hnn_wt)
      rw [abs_mul, abs_of_pos zero_lt_two]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) zero_le_two
      have ham : 2 * (‖(finWaveFieldDeriv S N a b s).f x‖ *
            Real.sqrt (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2)) ≤
          ‖(finWaveFieldDeriv S N a b s).f x‖ ^ 2 + ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2 := by
        have hsq := sq_nonneg (‖(finWaveFieldDeriv S N a b s).f x‖ -
          Real.sqrt (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2))
        nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖(finWaveField S N a b s).g i x‖)]
      calc 2 * |∑ i : Fin d, ((finWaveField S N a b s).g i x *
              conj ((finWaveFieldDeriv S N a b s).f x)).re * slope (w s) i x|
          ≤ (2 * (‖(finWaveFieldDeriv S N a b s).f x‖ *
              Real.sqrt (∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2))) * (-wt s x) := by
            linarith
        _ ≤ (‖(finWaveFieldDeriv S N a b s).f x‖ ^ 2 +
              ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) * (-wt s x) :=
            mul_le_mul_of_nonneg_right ham hnn_wt
        _ = (-wt s x) * (‖(finWaveFieldDeriv S N a b s).f x‖ ^ 2 +
              ∑ i : Fin d, ‖(finWaveField S N a b s).g i x‖ ^ 2) := by ring
    have hneg := (abs_le.mp hcs).1
    rw [← neg_mul, neg_neg] at hneg
    exact sub_nonpos.mpr hneg
  have hanti : Antitone E := antitone_of_deriv_nonpos (fun s => (hderiv s).differentiableAt) hderiv_nonpos
  exact hanti ht

/-- Exact `H¹(Ω)` convergence of the eigenfunction finite sums for smooth `f` with `tsupport f ⊆ Ω`. -/
theorem h1_partial_sum_tendsto_of_smooth_cc (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {f : Func d} (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ Ω) :
    let a : ℕ → ℂ := fun j => pair Ω f (S.φ j).f
    Tendsto (fun N : ℕ =>
        ∑ i : Fin d, ∫ x, ‖partialAt i f x - (linCombField (Finset.range N) a S.φ).g i x‖ ^ 2 ∂dx Ω)
      atTop (𝓝 0) := by
  intro a
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have hfev_fr : ∀ y ∈ frontier Ω, f =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    have hnot : y ∉ tsupport f := fun h => hy.2 (ho.interior_eq.symm ▸ hsupp h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hbc : PartitionBC Ω D f := by
    refine ⟨fun y hy => (hfev_fr y (hD.1 hy)).eq_of_nhds, fun y hy => ?_⟩
    rw [(hfev_fr y hy.1).fderiv_eq]; simp
  let v_f : Field d := ⟨f, fun i => partialAt i f, f⟩
  have hvf_H1 : H1 Ω v_f := smooth_H1 hΩ hf
  have hvf_ess : Essential Ω D v_f := by
    refine ⟨hvf_H1, ?_⟩
    filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with y hy
    exact hbc.1 y hy
  -- Exact identity: ∑ i, ‖∂_i f‖² = (pair Ω (-lap f) f).re!
  have hdir_f : (∑ i : Fin d, ∫ x, ‖partialAt i f x‖ ^ 2 ∂dx Ω) = (pair Ω (fun x => -lap f x) f).re := by
    let K := Complex.conjCLE.toContinuousLinearMap
    have hterm : ∀ i : Fin d,
        pair Ω (partialAt i f) (partialAt i f) + pair Ω f (partialAt i (partialAt i f)) = 0 := fun i => by
      have hpi : ContDiff ℝ ∞ (partialAt i f) := smooth_partial hf i
      have hK : ContDiff ℝ ∞ (K ∘ partialAt i f) := K.contDiff.comp hpi
      have hh := (hvf_H1.2.2 i).2 _ hK
      have he : ∀ x, fderiv ℝ (K ∘ partialAt i f) x (axis i) = conj (partialAt i (partialAt i f) x) := fun x => by
        rw [(K.comp_hasFDerivAt (hpi.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl
      simp_rw [he] at hh
      have hK_app : ∀ x, (K ∘ partialAt i f) x = conj (partialAt i f x) := fun _ => rfl
      simp_rw [hK_app] at hh
      have hi1 : Integrable (fun x => partialAt i f x * conj (partialAt i f x)) (dx Ω) :=
        (bounded_memLp ho hb hpi.continuous).integrable_mul (bounded_memLp ho hb hpi.continuous).star
      have hi2 : Integrable (fun x => f x * conj (partialAt i (partialAt i f) x)) (dx Ω) :=
        (bounded_memLp ho hb hf.continuous).integrable_mul
          (bounded_memLp ho hb (smooth_partial hpi i).continuous).star
      dsimp only [v_f] at hh
      rw [integral_add hi1 hi2] at hh
      have hzero_rhs : (∫ y, f y * conj (partialAt i f y) * ((normal Ω y i : ℝ) : ℂ) ∂area Ω) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [wall_ae Ω] with y hy
        rw [Pi.zero_apply, (hfev_fr y hy).eq_of_nhds, zero_mul, zero_mul]
      exact hh.trans hzero_rhs
    have hsum : (∑ i : Fin d, (pair Ω (partialAt i f) (partialAt i f) + pair Ω f (partialAt i (partialAt i f)))) = 0 :=
      Finset.sum_eq_zero fun i _ => hterm i
    rw [Finset.sum_add_distrib] at hsum
    have hlap_eq : (∑ i : Fin d, pair Ω f (partialAt i (partialAt i f))) =
        -conj (pair Ω (fun x => -lap f x) f) := by
      have h1 : ∀ i : Fin d, pair Ω f (partialAt i (partialAt i f)) =
          conj (pair Ω (partialAt i (partialAt i f)) f) := fun i => by
        unfold pair; rw [← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
      simp_rw [h1, ← map_sum]
      rw [← map_neg]
      congr 1
      unfold pair
      have hint_l : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun x => partialAt i (partialAt i f) x * conj (f x)) (dx Ω) := fun i _ =>
        (bounded_memLp ho hb (smooth_partial (smooth_partial hf i) i).continuous).integrable_mul
          (bounded_memLp ho hb hf.continuous).star
      rw [← integral_finset_sum_fun _ hint_l, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [lap_eq_sum_partialAt hf x, ← Finset.sum_mul]; ring
    have hnorm : ∀ i : Fin d, (pair Ω (partialAt i f) (partialAt i f)).re =
        ∫ x, ‖partialAt i f x‖ ^ 2 ∂dx Ω := fun i => by
      have hi : Integrable (fun x => partialAt i f x * conj (partialAt i f x)) (dx Ω) :=
        (bounded_memLp ho hb (smooth_partial hf i).continuous).integrable_mul
          (bounded_memLp ho hb (smooth_partial hf i).continuous).star
      have hre := integral_re hi
      simp only [RCLike.re_to_complex] at hre
      unfold pair; rw [← hre]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq])
    have hsum_re := congrArg Complex.re hsum
    rw [Complex.add_re, Complex.re_sum, hlap_eq, Complex.neg_re, Complex.conj_re, Complex.zero_re] at hsum_re
    simp_rw [hnorm] at hsum_re
    linarith
  -- Orthogonality & cross-terms of eigenmode gradients!
  have hcross : ∀ j : ℕ, (∑ i : Fin d, pair Ω (partialAt i f) ((S.φ j).g i)) =
      (S.μ j : ℂ) * a j := fun j => by
    have hm := (hS.1 j).2.2 v_f hvf_ess
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero] at hm
    have hconj := congrArg conj hm
    rw [map_sum, map_mul, Complex.conj_ofReal] at hconj
    have hp : ∀ (g₁ g₂ : Func d), conj (pair Ω g₁ g₂) = pair Ω g₂ g₁ := fun g₁ g₂ => by
      unfold pair; rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
    simp_rw [hp] at hconj
    exact hconj
  have horth : ∀ j k : ℕ, (∑ i : Fin d, pair Ω ((S.φ j).g i) ((S.φ k).g i)) =
      if j = k then (S.μ j : ℂ) else 0 := fun j k => by
    have hm := (hS.1 j).2.2 (S.φ k) (hS.1 k).1
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero] at hm
    rw [hm, hS.2.1 j k]; split_ifs <;> simp
  -- Exact Pythagorean identity: ∑ i, ‖∂_i f - u_N.g i‖² = (pair Ω (-lap f) f).re - ∑_{j < N} μ_j ‖a_j‖²!
  have hpyth : ∀ N : ℕ,
      (∑ i : Fin d, ∫ x, ‖partialAt i f x - (linCombField (Finset.range N) a S.φ).g i x‖ ^ 2 ∂dx Ω) =
        (pair Ω (fun x => -lap f x) f).re - ∑ j ∈ Finset.range N, S.μ j * ‖a j‖ ^ 2 := fun N => by
    let uN := linCombField (Finset.range N) a S.φ
    have huN_e := linCombField_essential hΩ (s := Finset.range N) a (F := S.φ) fun j _ => (hS.1 j).1
    have hterm_i : ∀ i : Fin d,
        (∫ x, ‖partialAt i f x - uN.g i x‖ ^ 2 ∂dx Ω) =
          (∫ x, ‖partialAt i f x‖ ^ 2 ∂dx Ω) -
          2 * (pair Ω (partialAt i f) (uN.g i)).re +
          (pair Ω (uN.g i) (uN.g i)).re := fun i => by
      have hf_m := bounded_memLp ho hb (smooth_partial hf i).continuous
      have hu_m := (huN_e.1.2.2 i).1
      have hi1 : Integrable (fun x => ‖partialAt i f x‖ ^ 2) (dx Ω) := hf_m.norm.integrable_sq
      have hi2_base : Integrable (fun x => partialAt i f x * conj (uN.g i x)) (dx Ω) :=
        hf_m.integrable_mul hu_m.star
      have hi2 : Integrable (fun x => 2 * (partialAt i f x * conj (uN.g i x)).re) (dx Ω) :=
        hi2_base.re.const_mul 2
      have hi3_base : Integrable (fun x => uN.g i x * conj (uN.g i x)) (dx Ω) :=
        hu_m.integrable_mul hu_m.star
      have hi3 : Integrable (fun x => ‖uN.g i x‖ ^ 2) (dx Ω) := hu_m.norm.integrable_sq
      have hi12 : Integrable (fun x => ‖partialAt i f x‖ ^ 2 - 2 * (partialAt i f x * conj (uN.g i x)).re) (dx Ω) :=
        hi1.sub hi2
      have hpt : ∀ x, ‖partialAt i f x - uN.g i x‖ ^ 2 =
          ‖partialAt i f x‖ ^ 2 - 2 * (partialAt i f x * conj (uN.g i x)).re + ‖uN.g i x‖ ^ 2 := fun x => by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp_rw [hpt]
      rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
      have hr2 := integral_re hi2_base
      have hr3 := integral_re hi3_base
      simp only [RCLike.re_to_complex] at hr2 hr3
      have h3eq : (∫ x, ‖uN.g i x‖ ^ 2 ∂dx Ω) = (pair Ω (uN.g i) (uN.g i)).re := by
        unfold pair; rw [← hr3]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq])
      rw [h3eq, hr2]; rfl
    change (∑ i : Fin d, ∫ x, ‖partialAt i f x - uN.g i x‖ ^ 2 ∂dx Ω) = _
    simp_rw [hterm_i]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdir_f]
    have hsum_cross : (∑ i : Fin d, (pair Ω (partialAt i f) (uN.g i)).re) =
        ∑ j ∈ Finset.range N, S.μ j * ‖a j‖ ^ 2 := by
      rw [← Complex.re_sum]
      have h1 : ∀ i : Fin d, pair Ω (partialAt i f) (uN.g i) =
          ∑ j ∈ Finset.range N, conj (a j) * pair Ω (partialAt i f) ((S.φ j).g i) := fun i => by
        unfold pair uN linCombField; dsimp only
        have hrew : (fun x => partialAt i f x * conj (∑ j ∈ Finset.range N, a j * (S.φ j).g i x)) =
            fun x => ∑ j ∈ Finset.range N, conj (a j) * (partialAt i f x * conj ((S.φ j).g i x)) := by
          ext x; rw [map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        have hint_c : ∀ j ∈ Finset.range N,
            Integrable (fun x => conj (a j) * (partialAt i f x * conj ((S.φ j).g i x))) (dx Ω) := fun j _ =>
          ((bounded_memLp ho hb (smooth_partial hf i).continuous).integrable_mul
            ((hS.1 j).1.1.2.2 i).1.star).const_mul (conj (a j))
        rw [hrew, integral_finset_sum_fun _ hint_c]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ j ∈ Finset.range N,
          (∑ i : Fin d, conj (a j) * pair Ω (partialAt i f) ((S.φ j).g i)) =
            ((S.μ j * ‖a j‖ ^ 2 : ℝ) : ℂ) := fun j _ => by
        rw [← Finset.mul_sum, hcross j,
          show conj (a j) * ((S.μ j : ℂ) * a j) = (S.μ j : ℂ) * (a j * conj (a j)) by ring,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [Finset.sum_congr rfl h2, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    have hsum_uu : (∑ i : Fin d, (pair Ω (uN.g i) (uN.g i)).re) =
        ∑ j ∈ Finset.range N, S.μ j * ‖a j‖ ^ 2 := by
      rw [← Complex.re_sum]
      have h1 : ∀ i : Fin d, pair Ω (uN.g i) (uN.g i) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            a j * conj (a k) * pair Ω ((S.φ j).g i) ((S.φ k).g i) := fun i => by
        unfold pair uN linCombField; dsimp only
        have hrew : (fun x => (∑ j ∈ Finset.range N, a j * (S.φ j).g i x) *
              conj (∑ k ∈ Finset.range N, a k * (S.φ k).g i x)) =
            fun x => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              a j * conj (a k) * ((S.φ j).g i x * conj ((S.φ k).g i x)) := by
          ext x; rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
        have hint_jk : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N,
            Integrable (fun x => a j * conj (a k) * ((S.φ j).g i x * conj ((S.φ k).g i x))) (dx Ω) := fun j _ k _ =>
          (((hS.1 j).1.1.2.2 i).1.integrable_mul ((hS.1 k).1.1.2.2 i).1.star).const_mul (a j * conj (a k))
        rw [hrew, integral_finset_sum_fun _ fun j hj =>
          integrable_finset_sum_fun _ fun k hk => hint_jk j hj k hk]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [integral_finset_sum_fun _ fun k hk => hint_jk j hj k hk]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ j ∈ Finset.range N,
          (∑ i : Fin d, ∑ k ∈ Finset.range N, a j * conj (a k) * pair Ω ((S.φ j).g i) ((S.φ k).g i)) =
            ((S.μ j * ‖a j‖ ^ 2 : ℝ) : ℂ) := fun j hj => by
        rw [Finset.sum_comm]
        have h3 : ∀ k ∈ Finset.range N,
            (∑ i : Fin d, a j * conj (a k) * pair Ω ((S.φ j).g i) ((S.φ k).g i)) =
              if j = k then ((S.μ j * ‖a j‖ ^ 2 : ℝ) : ℂ) else 0 := fun k _ => by
          rw [← Finset.mul_sum, horth j k]
          split_ifs with hjk
          · subst hjk
            rw [show a j * conj (a j) * (S.μ j : ℂ) = (S.μ j : ℂ) * (a j * conj (a j)) by ring,
              Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
          · simp
        rw [Finset.sum_congr rfl h3]
        simp [hj]
      rw [Finset.sum_congr rfl h2, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    rw [hsum_cross, hsum_uu]; ring
  simp_rw [hpyth]
  -- By Parseval on (-lap f) and f in Space Ω: pair Ω (-lap f) f = ∑' j, μ_j * ‖a_j‖²!
  let u_f : Space Ω := (bounded_memLp ho hb hf.continuous).toLp f
  let neg_lap_f : Func d := fun x => -lap f x
  have hnl_cont : Continuous neg_lap_f := (smooth_lap hf).continuous.neg
  let u_lap : Space Ω := (bounded_memLp ho hb hnl_cont).toLp neg_lap_f
  have hpars := (hilbertBasis hS).hasSum_inner_mul_inner u_f u_lap
  have hterm_pars : ∀ j : ℕ,
      inner ℂ u_f (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) u_lap =
        ((S.μ j * ‖a j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    have h1 : inner ℂ (hilbertBasis hS j) u_f = a j := by
      rw [hilbertBasis_apply, ← coeff_eq_inner, coeff_eq_pair,
        pair_congr (bounded_memLp ho hb hf.continuous).coeFn_toLp EventuallyEq.rfl]
    have h2 : inner ℂ (hilbertBasis hS j) u_lap = (S.μ j : ℂ) * a j := by
      rw [hilbertBasis_apply, ← coeff_eq_inner, coeff_eq_pair,
        pair_congr (bounded_memLp ho hb hnl_cont).coeFn_toLp EventuallyEq.rfl]
      exact green_mode_partition hΩ hD hS hf hbc j
    rw [← inner_conj_symm, h1, h2,
      show conj (a j) * ((S.μ j : ℂ) * a j) = (S.μ j : ℂ) * (a j * conj (a j)) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hinner_eq : inner ℂ u_f u_lap = pair Ω (fun x => -lap f x) f := by
    dsimp only [u_f, u_lap]
    rw [inner_pair, pair_congr (bounded_memLp ho hb hnl_cont).coeFn_toLp
      (bounded_memLp ho hb hf.continuous).coeFn_toLp]
  simp_rw [hterm_pars, hinner_eq] at hpars
  have hre_hasSum : HasSum (fun j : ℕ => S.μ j * ‖a j‖ ^ 2) (pair Ω (fun x => -lap f x) f).re := by
    have h := Complex.reCLM.hasSum hpars
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h
  have hlim := hre_hasSum.tendsto_sum_nat
  have hsub := (tendsto_const_nhds (x := (pair Ω (fun x => -lap f x) f).re)).sub hlim
  simpa only [sub_self] using hsub

/-- Helper: exact wave vanishing inside the light cone `ball x₀ (R - t)` for smooth `f` with `tsupport f ⊆ Ω`
and `f = 0` on `ball x₀ R`! -/
private theorem waveOp_vanish_ball_of_smooth_cc (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {f : Func d} (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ Ω)
    (x₀ : V d) {R t : ℝ} (ht_nn : 0 ≤ t) (ht_lt : t < R)
    (hzero : ∀ x ∈ ball x₀ R, f x = 0) :
    let u_f : Space Ω := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.continuous).toLp f
    (∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - t) → (cosWaveOp hS t u_f) x = 0) ∧
    (∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - t) → (sincWaveOp hS t u_f) x = 0) := by
  intro u_f
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have hfin := finite_dx hb
  let a : ℕ → ℂ := fun j => pair Ω f (S.φ j).f
  have ha_eq : ∀ j, a j = coeff hS u_f j := fun j => by
    rw [coeff_eq_pair, pair_congr (bounded_memLp ho hb hf.continuous).coeFn_toLp EventuallyEq.rfl]
  have hdf_zero : ∀ x ∈ ball x₀ R, ∀ i : Fin d, partialAt i f x = 0 := fun x hx i => by
    have hev : f =ᶠ[𝓝 x] fun _ => 0 := Filter.Eventually.mono (isOpen_ball.mem_nhds hx) hzero
    unfold partialAt; rw [hev.fderiv_eq]; simp
  -- Core: for ANY ε, δ > 0 with R' = R - 2*(δ + ε) > t, the cone-weighted L² norm on B(x₀, R' - t - δ - ε) is 0!
  have hcore_cos : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → δ + ε < R →
      ∀ s : ℝ, 0 ≤ s → s ≤ t →
        (∫ x, coneWeight x₀ (R - δ - ε) δ ε s x * ‖(cosWaveOp hS s u_f) x‖ ^ 2 ∂dx Ω) = 0 := by
    intro δ ε hδ hε hδε s hs hst
    let R₁ : ℝ := R - δ - ε
    -- Notice: if coneWeight x₀ R₁ δ ε 0 x ≠ 0, then √(‖x - x₀‖² + δ²) < R₁ < R, so x ∈ ball x₀ R!
    have hw0_supp : ∀ x, coneWeight x₀ R₁ δ ε 0 x ≠ 0 → x ∈ ball x₀ R := fun x hx => by
      by_contra hnot
      rw [mem_ball, dist_eq_norm, not_lt] at hnot
      have harg : (R₁ - 0 - Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2)) / ε ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ hε.le
        have h1 : ‖x - x₀‖ ≤ Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) := by
          calc ‖x - x₀‖ = Real.sqrt (‖x - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        dsimp only [R₁]; linarith
      exact hx (Real.smoothTransition.zero_of_nonpos harg)
    -- Step A: For every N, E_N(r) ≤ E_N(0) for all r ∈ [0, s]!
    let E_N : ℕ → ℝ → ℝ := fun N r =>
      ∫ x, coneWeight x₀ R₁ δ ε r x * (‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 +
        ∑ i : Fin d, ‖(finWaveField S N a 0 r).g i x‖ ^ 2) ∂dx Ω
    have hE_mono : ∀ N r, 0 ≤ r → E_N N r ≤ E_N N 0 := fun N r hr =>
      finWave_light_cone_mono hΩ hS N a 0 x₀ hδ hε hr
    have hE0_lim : Tendsto (fun N => E_N N 0) atTop (𝓝 0) := by
      have hH1 := h1_partial_sum_tendsto_of_smooth_cc hΩ hD hS hf hsupp
      refine squeeze_zero (fun N => integral_nonneg fun x => mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (by positivity))
        (fun N => ?_) hH1
      have hut0 : ∀ x, (finWaveFieldDeriv S N a 0 0).f x = 0 := fun x => by
        dsimp only [finWaveFieldDeriv, linCombField, waveCoeffDeriv, Pi.zero_apply]
        exact Finset.sum_eq_zero fun j _ => by simp
      have hu0_g : ∀ i x, (finWaveField S N a 0 0).g i x = (linCombField (Finset.range N) a S.φ).g i x := fun i x => by
        dsimp only [finWaveField, linCombField, waveCoeff, Pi.zero_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [cosWaveMul_zero]
      dsimp only [E_N]
      simp_rw [hut0, norm_zero, sq, zero_mul, zero_add, hu0_g]
      have hint_lhs : ∀ i : Fin d, Integrable (fun x => coneWeight x₀ R₁ δ ε 0 x *
            ‖(linCombField (Finset.range N) a S.φ).g i x‖ ^ 2) (dx Ω) := fun i => by
        have hu_e := linCombField_essential hΩ (s := Finset.range N) a (F := S.φ) fun j _ => (hS.1 j).1
        refine ((hu_e.1.2.2 i).1.norm.integrable_sq).mono'
          ((coneWeight_continuous x₀ R₁ δ ε 0).aestronglyMeasurable.mul
            ((hu_e.1.2.2 i).1.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _)
      have hrew : (fun x => coneWeight x₀ R₁ δ ε 0 x * ∑ i : Fin d, ‖(linCombField (Finset.range N) a S.φ).g i x‖ ^ 2) =
          fun x => ∑ i : Fin d, coneWeight x₀ R₁ δ ε 0 x * ‖(linCombField (Finset.range N) a S.φ).g i x‖ ^ 2 := by
        ext x; rw [Finset.mul_sum]
      simp_rw [← sq]
      rw [hrew, integral_finset_sum_fun _ fun i _ => hint_lhs i]
      refine Finset.sum_le_sum fun i _ => ?_
      have hu_e := linCombField_essential hΩ (s := Finset.range N) a (F := S.φ) fun j _ => (hS.1 j).1
      have hsub_m := (bounded_memLp ho hb (smooth_partial hf i).continuous).sub (hu_e.1.2.2 i).1
      refine integral_mono (hint_lhs i) hsub_m.norm.integrable_sq fun x => ?_
      by_cases hwx : coneWeight x₀ R₁ δ ε 0 x = 0
      · rw [hwx, zero_mul]; exact sq_nonneg _
      · rw [hdf_zero x (hw0_supp x hwx) i, zero_sub, norm_neg]
        exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _)
    -- Step B: Bound ∫ w(s, x) * ‖u_N(s)‖² via FTC u_N(s) = u_N(0) + ∫_0^s ut_N(r) dr!
    have hL2_lim : Tendsto (fun N : ℕ =>
        ∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 s).f x‖ ^ 2 ∂dx Ω) atTop (𝓝 0) := by
      have hu0_L2 : Tendsto (fun N : ℕ =>
          ∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2 ∂dx Ω) atTop (𝓝 0) := by
        -- u_N(0) → u_f in L²(Ω), and w(s) ≤ w(0) vanishes outside ball x₀ R where f = 0!
        have hpart : Tendsto (fun N : ℕ => ‖u_f - ∑ j ∈ Finset.range N, a j • modeVec hS j‖ ^ 2) atTop (𝓝 0) := by
          have hsum := (hilbertBasis hS).hasSum_repr u_f
          have h1 : Tendsto (fun N => ∑ j ∈ Finset.range N, a j • modeVec hS j) atTop (𝓝 u_f) := by
            have heq : (fun j => (hilbertBasis hS).repr u_f j • hilbertBasis hS j) = fun j => a j • modeVec hS j :=
              funext fun j => by rw [hilbertBasis_apply, ha_eq j]; rfl
            rw [heq] at hsum
            exact hsum.tendsto_sum_nat
          have h2 : Tendsto (fun N => ‖u_f - ∑ j ∈ Finset.range N, a j • modeVec hS j‖) atTop (𝓝 0) := by
            simpa [sub_self, norm_zero] using ((tendsto_const_nhds (x := u_f)).sub h1).norm
          simpa [sq] using h2.mul h2
        refine squeeze_zero (fun N => integral_nonneg fun x => mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))
          (fun N => ?_) hpart
        have hcoe : (fun x => (finWaveField S N a 0 0).f x) =ᵐ[dx Ω]
            (∑ j ∈ Finset.range N, a j • modeVec hS j : Space Ω) := by
          have hsum_ae : (∑ j ∈ Finset.range N, a j • modeVec hS j : Space Ω) =ᵐ[dx Ω]
              fun x => ∑ j ∈ Finset.range N, a j * (S.φ j).f x := by
            classical
            induction N with
            | zero =>
              filter_upwards [Lp.coeFn_zero ℂ 2 (dx Ω)] with x hx
              simpa using hx
            | succ k ih =>
              rw [Finset.sum_range_succ]
              filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range k, a j • modeVec hS j) (a k • modeVec hS k),
                ih, Lp.coeFn_smul (a k) (modeVec hS k), modeVec_ae hS k] with x h1 h2 h3 h4
              rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Finset.sum_range_succ]
          filter_upwards [hsum_ae] with x hx
          rw [hx]; dsimp only [finWaveField, linCombField, waveCoeff, Pi.zero_apply]
          exact Finset.sum_congr rfl fun j _ => by simp [cosWaveMul_zero]
        have hws_le_w0 : ∀ x, coneWeight x₀ R₁ δ ε s x ≤ coneWeight x₀ R₁ δ ε 0 x := fun x =>
          Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
        rw [← L2_sq]
        have hiuN := (finWaveField_essential hΩ hS N a 0 0).1.1
        have hint_l : Integrable (fun x => coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2) (dx Ω) :=
          hiuN.norm.integrable_sq.mono'
            ((coneWeight_continuous x₀ R₁ δ ε s).aestronglyMeasurable.mul
              (hiuN.aestronglyMeasurable.norm.pow 2))
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
              exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _))
        refine integral_mono_ae hint_l (Lp.memLp _).norm.integrable_sq ?_
        filter_upwards [hcoe, Lp.coeFn_sub u_f (∑ j ∈ Finset.range N, a j • modeVec hS j),
          (bounded_memLp ho hb hf.continuous).coeFn_toLp] with x h1 h2 h3
        rw [h2, Pi.sub_apply, h3, ← h1]
        by_cases hws : coneWeight x₀ R₁ δ ε s x = 0
        · rw [hws, zero_mul]; exact sq_nonneg _
        · have hw0 : coneWeight x₀ R₁ δ ε 0 x ≠ 0 := fun h0 => hws (le_antisymm ((hws_le_w0 x).trans h0.le) (coneWeight_nonneg _ _ _ _ _ _))
          rw [hzero x (hw0_supp x hw0), zero_sub, norm_neg]
          exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _)
      -- Pointwise bound: ‖u_N(s, x)‖² ≤ 2 ‖u_N(0, x)‖² + 2 s ∫_0^s ‖ut_N(r, x)‖² dr!
      have hpt_ftc : ∀ N x, ‖(finWaveField S N a 0 s).f x‖ ^ 2 ≤
          2 * ‖(finWaveField S N a 0 0).f x‖ ^ 2 +
            2 * s * ∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 := fun N x => by
        have hderiv_u : ∀ r, HasDerivAt (fun q => (finWaveField S N a 0 q).f x)
            ((finWaveFieldDeriv S N a 0 r).f x) r := fun r => by
          dsimp only [finWaveField, finWaveFieldDeriv, linCombField]
          exact HasDerivAt.fun_sum fun j _ => (waveCoeff_hasDerivAt hS a 0 r j).mul_const ((S.φ j).f x)
        have hcont_ut : Continuous (fun r => (finWaveFieldDeriv S N a 0 r).f x) := by
          dsimp only [finWaveFieldDeriv, linCombField, waveCoeffDeriv, Pi.zero_apply]
          have hterm : ∀ j : ℕ, Continuous (fun r : ℝ =>
              (-a j * ((Real.sqrt (S.μ j) * Real.sin (r * Real.sqrt (S.μ j)) : ℝ) : ℂ) +
                0 * cosWaveMul S r j) * (S.φ j).f x) := fun j => by
            have hc1 : Continuous (fun r : ℝ => ((Real.sqrt (S.μ j) * Real.sin (r * Real.sqrt (S.μ j)) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
            have hc2 : Continuous (fun r : ℝ => cosWaveMul S r j) :=
              Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))
            exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).mul continuous_const
          have hsum_c : ∀ M : ℕ, Continuous (fun r : ℝ =>
              ∑ j ∈ Finset.range M, (-a j * ((Real.sqrt (S.μ j) * Real.sin (r * Real.sqrt (S.μ j)) : ℝ) : ℂ) +
                0 * cosWaveMul S r j) * (S.φ j).f x) := fun M => by
            induction M with
            | zero => simpa using continuous_const
            | succ k ih =>
              simp_rw [Finset.sum_range_succ]
              exact ih.add (hterm k)
          exact hsum_c N
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
          (fun r _ => hderiv_u r) (hcont_ut.intervalIntegrable 0 s)
        have hu_eq : (finWaveField S N a 0 s).f x =
            (finWaveField S N a 0 0).f x + ∫ r in (0 : ℝ)..s, (finWaveFieldDeriv S N a 0 r).f x := by
          linear_combination -hftc
        have htri : ‖(finWaveField S N a 0 s).f x‖ ≤
            ‖(finWaveField S N a 0 0).f x‖ + ∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ := by
          rw [hu_eq]
          exact (norm_add_le _ _).trans
            (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs))
        have hsq1 : ‖(finWaveField S N a 0 s).f x‖ ^ 2 ≤
            2 * ‖(finWaveField S N a 0 0).f x‖ ^ 2 +
              2 * (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖) ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖(finWaveField S N a 0 0).f x‖ - ∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖)]
        have hcs_int : (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖) ^ 2 ≤
            s * ∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 := by
          have hnn : ∀ r ∈ Icc (0 : ℝ) s, 0 ≤ ‖(finWaveFieldDeriv S N a 0 r).f x‖ := fun _ _ => norm_nonneg _
          have hc1 : IntervalIntegrable (fun r => ‖(finWaveFieldDeriv S N a 0 r).f x‖) volume 0 s :=
            hcont_ut.norm.intervalIntegrable 0 s
          have hc2 : IntervalIntegrable (fun r => ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2) volume 0 s :=
            (hcont_ut.norm.pow 2).intervalIntegrable 0 s
          -- Cauchy-Schwarz: ∫_0^s (a * g - b)^2 ≥ 0
          let I1 := ∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖
          let I2 := ∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2
          have hq : ∀ c : ℝ, 0 ≤ s * c ^ 2 - 2 * I1 * c + I2 := fun c => by
            have h1 : 0 ≤ ∫ r in (0 : ℝ)..s, (c - ‖(finWaveFieldDeriv S N a 0 r).f x‖) ^ 2 :=
              intervalIntegral.integral_nonneg hs fun r _ => sq_nonneg _
            have h2 : (∫ r in (0 : ℝ)..s, (c - ‖(finWaveFieldDeriv S N a 0 r).f x‖) ^ 2) =
                s * c ^ 2 - 2 * I1 * c + I2 := by
              have hrew : (fun r => (c - ‖(finWaveFieldDeriv S N a 0 r).f x‖) ^ 2) =
                  fun r => (c ^ 2 - (2 * c) * ‖(finWaveFieldDeriv S N a 0 r).f x‖) +
                    ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 := by ext r; ring
              rw [hrew, intervalIntegral.integral_add ((intervalIntegrable_const).sub (hc1.const_mul _)) hc2,
                intervalIntegral.integral_sub intervalIntegrable_const (hc1.const_mul _),
                intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
              dsimp only [I1, I2]; ring
            linarith
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · simp
          · have := hq (I1 / s)
            have hsimp : s * (I1 / s) ^ 2 - 2 * I1 * (I1 / s) + I2 = I2 - I1 ^ 2 / s := by
              field_simp [hs_pos.ne']; ring
            rw [hsimp] at this
            have := (div_le_iff₀ hs_pos).mp (show I1 ^ 2 / s ≤ I2 by linarith)
            linarith
        nlinarith [hsq1, hcs_int]
      have htot_le : ∀ N : ℕ,
          (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 s).f x‖ ^ 2 ∂dx Ω) ≤
            2 * (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2 ∂dx Ω) +
            2 * s ^ 2 * E_N N 0 := fun N => by
        -- Fubini on Icc 0 s × Ω for w(s, x) * ‖ut_N(r, x)‖² ≤ w(r, x) * ‖ut_N(r, x)‖²!
        have hws_le : ∀ r ∈ Icc (0 : ℝ) s, ∀ x, coneWeight x₀ R₁ δ ε s x ≤ coneWeight x₀ R₁ δ ε r x := fun r hr x =>
          Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith [hr.2]) hε.le)
        -- Uniform domination for Fubini on Ioc 0 s × Ω!
        let K_ut : ℝ := ∑ j ∈ Finset.range N, ‖a j‖ * Real.sqrt (S.μ j) + 1
        let G_ut : V d → ℝ := fun x => (N : ℝ) * K_ut ^ 2 * ∑ j ∈ Finset.range N, ‖(S.φ j).f x‖ ^ 2
        have hGut_int : Integrable G_ut (dx Ω) :=
          (integrable_finset_sum_fun _ fun j _ => (hS.1 j).1.1.1.norm.integrable_sq).const_mul _
        have hut_le_G : ∀ r x, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 ≤ G_ut x := fun r x => by
          dsimp only [finWaveFieldDeriv, linCombField, waveCoeffDeriv, Pi.zero_apply]
          refine (norm_finset_sum_sq_le _ _).trans ?_
          rw [Finset.card_range]
          dsimp only [G_ut]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
          have h1 : ‖-a j * ((Real.sqrt (S.μ j) * Real.sin (r * Real.sqrt (S.μ j)) : ℝ) : ℂ) + 0 * cosWaveMul S r j‖ ≤
              ‖a j‖ * Real.sqrt (S.μ j) := by
            rw [zero_mul, add_zero, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)) (norm_nonneg _)
          have h2 : ‖a j‖ * Real.sqrt (S.μ j) ≤ K_ut := by
            have hle := Finset.single_le_sum (f := fun k => ‖a k‖ * Real.sqrt (S.μ k))
              (fun k _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hj
            dsimp only [K_ut]; linarith
          exact h1.trans h2
        have hprod_int : Integrable (fun p : V d × ℝ => coneWeight x₀ R₁ δ ε s p.1 *
              ‖(finWaveFieldDeriv S N a 0 p.2).f p.1‖ ^ 2) ((dx Ω).prod (volume.restrict (Ioc 0 s))) := by
          have : IsFiniteMeasure (volume.restrict (Ioc 0 s)) := ⟨by simp⟩
          have hdom : Integrable (fun p : V d × ℝ => G_ut p.1 * (1 : ℝ)) ((dx Ω).prod (volume.restrict (Ioc 0 s))) :=
            hGut_int.mul_prod (integrable_const (1 : ℝ))
          have hmeas_ut : AEStronglyMeasurable (fun p : V d × ℝ =>
              (finWaveFieldDeriv S N a 0 p.2).f p.1) ((dx Ω).prod (volume.restrict (Ioc 0 s))) := by
            dsimp only [finWaveFieldDeriv, linCombField, waveCoeffDeriv, Pi.zero_apply]
            refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
            have hc1 : Continuous (fun r : ℝ => ((Real.sqrt (S.μ j) * Real.sin (r * Real.sqrt (S.μ j)) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
            have hc2 : Continuous (fun r : ℝ => cosWaveMul S r j) :=
              Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))
            have h1 : Continuous (fun r : ℝ =>
                -a j * ((Real.sqrt (S.μ j) * Real.sin (r * Real.sqrt (S.μ j)) : ℝ) : ℂ) + 0 * cosWaveMul S r j) :=
              (continuous_const.mul hc1).add (continuous_const.mul hc2)
            exact (h1.comp continuous_snd).aestronglyMeasurable.mul
              ((hS.1 j).1.1.1.aestronglyMeasurable.comp_fst)
          have hmeas_w : AEStronglyMeasurable (fun p : V d × ℝ => coneWeight x₀ R₁ δ ε s p.1)
              ((dx Ω).prod (volume.restrict (Ioc 0 s))) :=
            ((coneWeight_continuous x₀ R₁ δ ε s).comp continuous_fst).aestronglyMeasurable
          refine hdom.mono' (hmeas_w.mul (hmeas_ut.norm.pow 2)) (Eventually.of_forall fun p => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _)), mul_one]
          exact (mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _)).trans (hut_le_G p.2 p.1)
        have hfub : (∫ x, coneWeight x₀ R₁ δ ε s x *
              (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2) ∂dx Ω) =
            ∫ r in Ioc 0 s, ∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 ∂dx Ω := by
          have hrew : (fun x => coneWeight x₀ R₁ δ ε s x *
                (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2)) =
              fun x => ∫ r in Ioc 0 s, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 := by
            ext x; rw [intervalIntegral.integral_of_le hs, ← integral_const_mul]
          rw [hrew, integral_integral_swap hprod_int]
        have hfub_le : (∫ r in Ioc 0 s, ∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 ∂dx Ω) ≤
            s * E_N N 0 := by
          have hinner_le : ∀ r ∈ Ioc 0 s,
              (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 ∂dx Ω) ≤ E_N N 0 := fun r hr => by
            have h1 : (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 ∂dx Ω) ≤ E_N N r := by
              have hi_l : Integrable (fun x => coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2) (dx Ω) :=
                hGut_int.mono'
                  ((coneWeight_continuous x₀ R₁ δ ε s).aestronglyMeasurable.mul
                    ((finWaveFieldDeriv_essential hΩ hS N a 0 r).1.1.aestronglyMeasurable.norm.pow 2))
                  (Eventually.of_forall fun x => by
                    rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
                    exact (mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _)).trans (hut_le_G r x))
              have hi_r : Integrable (fun x => coneWeight x₀ R₁ δ ε r x *
                    (‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 + ∑ i : Fin d, ‖(finWaveField S N a 0 r).g i x‖ ^ 2)) (dx Ω) := by
                have hut_e := finWaveFieldDeriv_essential hΩ hS N a 0 r
                have hu_e := finWaveField_essential hΩ hS N a 0 r
                refine (hut_e.1.1.norm.integrable_sq.add (integrable_finset_sum_fun _ fun i _ => (hu_e.1.2.2 i).1.norm.integrable_sq)).mono'
                  ((coneWeight_continuous x₀ R₁ δ ε r).aestronglyMeasurable.mul
                    (hut_e.1.1.aestronglyMeasurable.norm.pow 2 |>.add
                      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hu_e.1.2.2 i).1.aestronglyMeasurable.norm.pow 2)))
                  (Eventually.of_forall fun x => by
                    have hnn : 0 ≤ ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 + ∑ i : Fin d, ‖(finWaveField S N a 0 r).g i x‖ ^ 2 :=
                      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) hnn)]
                    exact mul_le_of_le_one_left hnn (coneWeight_le_one _ _ _ _ _ _))
              refine integral_mono hi_l hi_r fun x => ?_
              calc coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2
                  ≤ coneWeight x₀ R₁ δ ε r x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (hws_le r ⟨hr.1.le, hr.2⟩ x) (sq_nonneg _)
                _ ≤ coneWeight x₀ R₁ δ ε r x * (‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 +
                      ∑ i : Fin d, ‖(finWaveField S N a 0 r).g i x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                      (coneWeight_nonneg _ _ _ _ _ _)
            exact h1.trans (hE_mono N r hr.1.le)
          have hconst_int : IntegrableOn (fun _ : ℝ => E_N N 0) (Ioc 0 s) volume :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          calc (∫ r in Ioc 0 s, ∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 ∂dx Ω)
              ≤ ∫ _r in Ioc 0 s, E_N N 0 :=
                setIntegral_mono_on hprod_int.integral_prod_right hconst_int measurableSet_Ioc hinner_le
            _ = s * E_N N 0 := by
                rw [setIntegral_const, Real.volume_real_Ioc_of_le hs, sub_zero, smul_eq_mul]
        have hi_lhs : Integrable (fun x => coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 s).f x‖ ^ 2) (dx Ω) := by
          have hu_e := finWaveField_essential hΩ hS N a 0 s
          refine hu_e.1.1.norm.integrable_sq.mono'
            ((coneWeight_continuous x₀ R₁ δ ε s).aestronglyMeasurable.mul
              (hu_e.1.1.aestronglyMeasurable.norm.pow 2))
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
              exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _))
        have hi_0 : Integrable (fun x => coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2) (dx Ω) := by
          have hu_e := finWaveField_essential hΩ hS N a 0 0
          refine hu_e.1.1.norm.integrable_sq.mono'
            ((coneWeight_continuous x₀ R₁ δ ε s).aestronglyMeasurable.mul
              (hu_e.1.1.aestronglyMeasurable.norm.pow 2))
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
              exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _))
        have hi_r : Integrable (fun x => coneWeight x₀ R₁ δ ε s x *
            (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2)) (dx Ω) := by
          have hrew : (fun x => coneWeight x₀ R₁ δ ε s x *
                (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2)) =
              fun x => ∫ r in Ioc 0 s, coneWeight x₀ R₁ δ ε s x * ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2 := by
            ext x; rw [intervalIntegral.integral_of_le hs, ← integral_const_mul]
          rw [hrew]; exact hprod_int.integral_prod_left
        calc (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 s).f x‖ ^ 2 ∂dx Ω)
            ≤ ∫ x, (2 * (coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2) +
                (2 * s) * (coneWeight x₀ R₁ δ ε s x * (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2))) ∂dx Ω := by
              refine integral_mono hi_lhs ((hi_0.const_mul 2).add (hi_r.const_mul (2 * s))) fun x => ?_
              have h1 := mul_le_mul_of_nonneg_left (hpt_ftc N x) (coneWeight_nonneg x₀ R₁ δ ε s x)
              linarith
          _ = 2 * (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2 ∂dx Ω) +
                (2 * s) * (∫ x, coneWeight x₀ R₁ δ ε s x * (∫ r in (0 : ℝ)..s, ‖(finWaveFieldDeriv S N a 0 r).f x‖ ^ 2) ∂dx Ω) := by
              rw [integral_add (hi_0.const_mul 2) (hi_r.const_mul (2 * s)), integral_const_mul, integral_const_mul]
          _ ≤ 2 * (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2 ∂dx Ω) +
                2 * s ^ 2 * E_N N 0 := by
              rw [hfub]
              have h1 := mul_le_mul_of_nonneg_left hfub_le (by positivity : 0 ≤ 2 * s)
              linarith
      have hlim_rhs : Tendsto (fun N : ℕ =>
          2 * (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 0).f x‖ ^ 2 ∂dx Ω) +
          2 * s ^ 2 * E_N N 0) atTop (𝓝 0) := by
        simpa using (hu0_L2.const_mul 2).add (hE0_lim.const_mul (2 * s ^ 2))
      exact squeeze_zero (fun N => integral_nonneg fun x => mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))
        htot_le hlim_rhs
    -- Step C: u_N(s) → cosWaveOp hS s u_f in L²(Ω), so ∫ w(s) ‖cosWaveOp hS s u_f‖² = 0!
    have hL2_conv : Tendsto (fun N : ℕ =>
        ∫ x, coneWeight x₀ R₁ δ ε s x * ‖(finWaveField S N a 0 s).f x‖ ^ 2 ∂dx Ω)
        atTop (𝓝 (∫ x, coneWeight x₀ R₁ δ ε s x * ‖(cosWaveOp hS s u_f) x‖ ^ 2 ∂dx Ω)) := by
      let u_s : Space Ω := cosWaveOp hS s u_f
      let uN_s : ℕ → Space Ω := fun N => ∑ j ∈ Finset.range N, (cosWaveMul S s j * a j) • modeVec hS j
      have hconv_sp : Tendsto uN_s atTop (𝓝 u_s) := by
        have hsum := (hilbertBasis hS).hasSum_repr u_s
        have heq : (fun j => (hilbertBasis hS).repr u_s j • hilbertBasis hS j) =
            fun j => (cosWaveMul S s j * a j) • modeVec hS j := funext fun j => by
          rw [hilbertBasis_apply]
          change coeff hS (cosWaveOp hS s u_f) j • modeVec hS j = _
          rw [coeff_cosWaveOp, ha_eq j]
        rw [heq] at hsum
        exact hsum.tendsto_sum_nat
      let M_w : Space Ω →L[ℂ] Space Ω := mulOp hΩ (fun x => ((Real.sqrt (coneWeight x₀ R₁ δ ε s x) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp (coneWeight_continuous x₀ R₁ δ ε s).sqrt)
      have hM_norm : ∀ v : Space Ω, ‖M_w v‖ ^ 2 = ∫ x, coneWeight x₀ R₁ δ ε s x * ‖v x‖ ^ 2 ∂dx Ω := fun v => by
        rw [← L2_sq]
        refine integral_congr_ae ?_
        filter_upwards [mulOp_ae hΩ _ _ v] with x hx
        rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (coneWeight_nonneg _ _ _ _ _ _)]
      have h1 : Tendsto (fun N => ‖M_w (uN_s N)‖ ^ 2) atTop (𝓝 (‖M_w u_s‖ ^ 2)) :=
        ((M_w.continuous.tendsto u_s).comp hconv_sp).norm.pow 2
      rw [hM_norm u_s] at h1
      refine h1.congr fun N => ?_
      rw [hM_norm (uN_s N)]
      have hcoe : (uN_s N : Func d) =ᵐ[dx Ω] fun x => (finWaveField S N a 0 s).f x := by
        have hsum_ae : (uN_s N : Func d) =ᵐ[dx Ω] fun x => ∑ j ∈ Finset.range N, (cosWaveMul S s j * a j) * (S.φ j).f x := by
          dsimp only [uN_s]
          classical
          induction N with
          | zero =>
            filter_upwards [Lp.coeFn_zero ℂ 2 (dx Ω)] with x hx
            simpa using hx
          | succ k ih =>
            rw [Finset.sum_range_succ]
            filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range k, (cosWaveMul S s j * a j) • modeVec hS j)
              ((cosWaveMul S s k * a k) • modeVec hS k), ih,
              Lp.coeFn_smul (cosWaveMul S s k * a k) (modeVec hS k), modeVec_ae hS k] with x h1 h2 h3 h4
            rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Finset.sum_range_succ]
        filter_upwards [hsum_ae] with x hx
        rw [hx]; dsimp only [finWaveField, linCombField, waveCoeff, Pi.zero_apply]
        exact Finset.sum_congr rfl fun j _ => by ring
      exact integral_congr_ae (hcoe.mono fun x hx => by dsimp only; rw [hx])
    exact tendsto_nhds_unique hL2_conv hL2_lim
  -- Deduce a.e. vanishing of cosWaveOp hS t u_f on ball x₀ (R - t) by letting δ = ε = (R - t) / (4*(k+1)) → 0!
  have hcos_ae : ∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - t) → (cosWaveOp hS t u_f) x = 0 := by
    have hstep : ∀ k : ℕ, ∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - t - (R - t) / (k + 1 : ℝ)) → (cosWaveOp hS t u_f) x = 0 := by
      intro k
      let η : ℝ := (R - t) / (4 * ((k : ℝ) + 1))
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      have h2η_lt : η + η < R := by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : η + η = (R - t) / (2 * ((k : ℝ) + 1)) := by dsimp only [η]; field_simp; ring
        have h2 : (R - t) / (2 * ((k : ℝ) + 1)) ≤ (R - t) / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hz := hcore_cos hη_pos hη_pos h2η_lt t ht_nn le_rfl
      have hint : Integrable (fun x => coneWeight x₀ (R - η - η) η η t x * ‖(cosWaveOp hS t u_f) x‖ ^ 2) (dx Ω) :=
        (Lp.memLp _).norm.integrable_sq.mono'
          ((coneWeight_continuous x₀ (R - η - η) η η t).aestronglyMeasurable.mul
            ((Lp.stronglyMeasurable _).aestronglyMeasurable.norm.pow 2))
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
            exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _))
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _)) hint).mp hz
      filter_upwards [hae0] with x hx hxb
      rw [mem_ball, dist_eq_norm] at hxb
      have hrad : Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) ≤ ‖x - x₀‖ + η := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖x - x₀‖ + η)]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x - x₀)])
      have hw1 : coneWeight x₀ (R - η - η) η η t x = 1 := by
        apply Real.smoothTransition.one_of_one_le
        rw [one_le_div hη_pos]
        dsimp only [η] at hrad ⊢
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk : (R - t) / ((k : ℝ) + 1) = 4 * ((R - t) / (4 * ((k : ℝ) + 1))) := by field_simp
        linarith
      rw [Pi.zero_apply, hw1, one_mul, sq_eq_zero_iff, norm_eq_zero] at hx
      exact hx
    filter_upwards [ae_all_iff.mpr hstep] with x hx hxb
    rw [mem_ball, dist_eq_norm] at hxb
    have hgap : 0 < (R - t) - ‖x - x₀‖ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((R - t) / ((R - t) - ‖x - x₀‖))
    have hlt : (R - t) / (k + 1 : ℝ) < (R - t) - ‖x - x₀‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hgap).mp hk
      nlinarith
    exact hx k (by rw [mem_ball, dist_eq_norm]; linarith)
  refine ⟨hcos_ae, ?_⟩
  -- For sincWaveOp hS t u_f: note sincWaveMul S t j = ∫_0^t cosWaveMul S s j ds, so
  -- inner (sincWaveOp hS t u_f) g = ∫_0^t inner (cosWaveOp hS s u_f) g ds = 0 for all g supported in ball x₀ (R - t)!
  have hsinc_inner : ∀ g : Func d, ContDiff ℝ ∞ g → tsupport g ⊆ ball x₀ (R - t) ∩ Ω →
      ∫ x, (sincWaveOp hS t u_f) x * conj (g x) ∂dx Ω = 0 := by
    intro g hg hgsupp
    let u_g : Space Ω := (bounded_memLp ho hb hg.continuous).toLp g
    have h1 : (∫ x, (sincWaveOp hS t u_f) x * conj (g x) ∂dx Ω) = inner ℂ u_g (sincWaveOp hS t u_f) := by
      rw [inner_pair, pair_congr EventuallyEq.rfl (bounded_memLp ho hb hg.continuous).coeFn_toLp]; rfl
    rw [h1]
    -- Show inner u_g (sincWaveOp hS t u_f) = ∫_0^t inner u_g (cosWaveOp hS s u_f) ds!
    have hinner_int : inner ℂ u_g (sincWaveOp hS t u_f) =
        ∫ s in (0 : ℝ)..t, inner ℂ u_g (cosWaveOp hS s u_f) := by
      -- Mode expansion: inner u_g (sincWaveOp hS t u_f) = ∑' j, sinc(t √μ_j) * a_j * conj(g_j)
      have hpars_s := (hilbertBasis hS).hasSum_inner_mul_inner u_g (sincWaveOp hS t u_f)
      have hterm_s : ∀ j, inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (sincWaveOp hS t u_f) =
          ∫ s in (0 : ℝ)..t, inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f) := fun j => by
        simp_rw [hilbertBasis_apply, ← coeff_eq_inner, coeff_sincWaveOp, coeff_cosWaveOp]
        have hsinc_int : (∫ s in (0 : ℝ)..t, cosWaveMul S s j) = sincWaveMul S t j := by
          have hd : ∀ r, HasDerivAt (fun q => sincWaveMul S q j) (cosWaveMul S r j) r := fun r => by
            have h := waveCoeff_hasDerivAt hS 0 (fun _ => 1) r j
            unfold waveCoeff waveCoeffDeriv at h
            simpa using h
          have hc : Continuous fun r => cosWaveMul S r j := by unfold cosWaveMul; fun_prop
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
            (fun r _ => hd r) (hc.intervalIntegrable 0 t)
          have hz0 : sincWaveMul S 0 j = 0 := by unfold sincWaveMul; split_ifs <;> simp
          rw [hz0, sub_zero] at hftc; exact hftc
        have hpull : (∫ s in (0 : ℝ)..t, inner ℂ u_g (modeVec hS j) * (cosWaveMul S s j * coeff hS u_f j)) =
            inner ℂ u_g (modeVec hS j) * ((∫ s in (0 : ℝ)..t, cosWaveMul S s j) * coeff hS u_f j) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
        rw [hpull, hsinc_int]
      -- Swap tsum and ∫_0^t by dominated convergence (‖term j s‖ ≤ ‖g_j‖ * ‖a_j‖, summable!)
      have hdom : Summable fun j : ℕ => ‖inner ℂ u_g (hilbertBasis hS j)‖ * ‖coeff hS u_f j‖ := by
        have hg_sq := summable_coeff_sq hS u_g
        have hf_sq := summable_coeff_sq hS u_f
        refine ((hg_sq.add hf_sq).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
        have hcg : ‖inner ℂ u_g (hilbertBasis hS j)‖ = ‖coeff hS u_g j‖ := by
          rw [hilbertBasis_apply, ← inner_conj_symm, Complex.norm_conj, ← coeff_eq_inner]
        rw [hcg]; nlinarith [sq_nonneg (‖coeff hS u_g j‖ - ‖coeff hS u_f j‖)]
      have hswap : (∑' j : ℕ, ∫ s in Ioc 0 t,
            inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)) =
          ∫ s in Ioc 0 t, ∑' j : ℕ,
            inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f) := by
        refine (integral_tsum (μ := volume.restrict (Ioc 0 t)) (fun j => ?_) ?_).symm
        · have hc : Continuous fun s => inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f) := by
            have heq : (fun s => inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)) =
                fun s => inner ℂ u_g (hilbertBasis hS j) * (cosWaveMul S s j * coeff hS u_f j) :=
              funext fun s => by rw [hilbertBasis_apply, ← coeff_eq_inner, coeff_cosWaveOp]
            rw [heq]; unfold cosWaveMul; fun_prop
          exact hc.aestronglyMeasurable
        · have hle : ∀ j, (∫⁻ s in Ioc 0 t, ‖inner ℂ u_g (hilbertBasis hS j) *
                inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)‖ₑ) ≤
              ENNReal.ofReal (t * (‖inner ℂ u_g (hilbertBasis hS j)‖ * ‖coeff hS u_f j‖)) := fun j => by
            calc (∫⁻ s in Ioc 0 t, ‖inner ℂ u_g (hilbertBasis hS j) *
                    inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)‖ₑ)
                ≤ ∫⁻ _s in Ioc 0 t, ENNReal.ofReal (‖inner ℂ u_g (hilbertBasis hS j)‖ * ‖coeff hS u_f j‖) := by
                  refine lintegral_mono fun s => ?_
                  have hze : ‖inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)‖ₑ =
                      ENNReal.ofReal ‖inner ℂ u_g (hilbertBasis hS j) * inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)‖ := by
                    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]; rfl
                  rw [hze]
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [hilbertBasis_apply, ← coeff_eq_inner, coeff_cosWaveOp, norm_mul, norm_mul]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_of_le_one_left (norm_nonneg _) (norm_cosWaveMul_le_one S s j)) (norm_nonneg _)
              _ = ENNReal.ofReal (‖inner ℂ u_g (hilbertBasis hS j)‖ * ‖coeff hS u_f j‖) * volume (Ioc 0 t) := by
                  rw [setLIntegral_const]
              _ = ENNReal.ofReal (t * (‖inner ℂ u_g (hilbertBasis hS j)‖ * ‖coeff hS u_f j‖)) := by
                  rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
          refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hdom.mul_left t)]
          exact ENNReal.ofReal_lt_top
      have hpars_cos : ∀ s, (∑' j : ℕ, inner ℂ u_g (hilbertBasis hS j) *
            inner ℂ (hilbertBasis hS j) (cosWaveOp hS s u_f)) = inner ℂ u_g (cosWaveOp hS s u_f) := fun s =>
        ((hilbertBasis hS).hasSum_inner_mul_inner u_g (cosWaveOp hS s u_f)).tsum_eq
      rw [← hpars_s.tsum_eq, intervalIntegral.integral_of_le ht_nn]
      simp_rw [hterm_s, intervalIntegral.integral_of_le ht_nn]
      rw [hswap]
      simp_rw [hpars_cos]
    rw [hinner_int, intervalIntegral.integral_of_le ht_nn]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hs_nn : 0 ≤ s := hs.1.le
    have hs_le : s ≤ t := hs.2
    -- Since tsupport g ⊆ ball x₀ (R - t) ∩ Ω is compact, pick η > 0 so coneWeight = 1 on tsupport g!
    have hcomp_g : IsCompact (tsupport g) :=
      (isCompact_closedBall x₀ (R - t)).of_isClosed_subset isClosed_closure
        (hgsupp.trans (inter_subset_left.trans ball_subset_closedBall))
    have hdist_pos : ∃ ρ > 0, tsupport g ⊆ ball x₀ (R - t - ρ) := by
      rcases eq_empty_or_nonempty (tsupport g) with hem | hne
      · exact ⟨(R - t) / 2, by linarith, by rw [hem]; exact empty_subset _⟩
      · obtain ⟨y_m, hym, hmax⟩ := hcomp_g.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
        have hlt_m : dist y_m x₀ < R - t := (hgsupp hym).1
        refine ⟨(R - t - dist y_m x₀) / 2, by linarith, fun y hy => ?_⟩
        have hle : dist y x₀ ≤ dist y_m x₀ := hmax hy
        rw [mem_ball]; linarith
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hdist_pos
    let η : ℝ := ρ / 4
    have hη_pos : 0 < η := by positivity
    by_cases hem : tsupport g = ∅
    · have hg0 : g = 0 := by
        ext x; exact image_eq_zero_of_notMem_tsupport (by rw [hem]; simp)
      rw [inner_pair, pair_congr EventuallyEq.rfl (bounded_memLp ho hb hg.continuous).coeFn_toLp]
      unfold pair; simp [hg0]
    · obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hem
      have hρ_le : ρ ≤ R - t := by
        have h1 := hρ_sub hy₀; rw [mem_ball] at h1; linarith [dist_nonneg (x := y₀) (y := x₀)]
      have h2η_lt' : η + η < R := by dsimp only [η]; linarith
      have hz := hcore_cos hη_pos hη_pos h2η_lt' s hs_nn hs_le
      have hint_w : Integrable (fun x => coneWeight x₀ (R - η - η) η η s x * ‖(cosWaveOp hS s u_f) x‖ ^ 2) (dx Ω) :=
        (Lp.memLp _).norm.integrable_sq.mono'
          ((coneWeight_continuous x₀ (R - η - η) η η s).aestronglyMeasurable.mul
            ((Lp.stronglyMeasurable _).aestronglyMeasurable.norm.pow 2))
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _))]
            exact mul_le_of_le_one_left (sq_nonneg _) (coneWeight_le_one _ _ _ _ _ _))
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (coneWeight_nonneg _ _ _ _ _ _) (sq_nonneg _)) hint_w).mp hz
      rw [inner_pair, pair_congr EventuallyEq.rfl (bounded_memLp ho hb hg.continuous).coeFn_toLp]
      unfold pair
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with x hx
      rw [Pi.zero_apply]
      by_cases hxg : x ∈ tsupport g
      · have hxb : ‖x - x₀‖ < R - t - ρ := by simpa [mem_ball, dist_eq_norm] using hρ_sub hxg
        have hrad : Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) ≤ ‖x - x₀‖ + η := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖x - x₀‖ + η)]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x - x₀)])
        have hw1 : coneWeight x₀ (R - η - η) η η s x = 1 := by
          apply Real.smoothTransition.one_of_one_le
          rw [one_le_div hη_pos]; dsimp only [η] at hrad ⊢; linarith
        rw [Pi.zero_apply, hw1, one_mul, sq_eq_zero_iff, norm_eq_zero] at hx
        rw [hx, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hxg, map_zero, mul_zero]
  -- Deduce a.e. vanishing of sincWaveOp hS t u_f on the open set ball x₀ (R - t) ∩ Ω!
  have hopen_U : IsOpen (ball x₀ (R - t) ∩ Ω) := isOpen_ball.inter ho
  have hi_U : IntegrableOn (⇑(sincWaveOp hS t u_f)) (ball x₀ (R - t) ∩ Ω) volume :=
    IntegrableOn.mono_set ((Lp.memLp (sincWaveOp hS t u_f)).integrable (by norm_num)) inter_subset_right
  have hae_U : ∀ᵐ x, x ∈ ball x₀ (R - t) ∩ Ω → (sincWaveOp hS t u_f) x = 0 := by
    refine hopen_U.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi_U.locallyIntegrableOn fun φ hφ _ hφsupp => ?_
    have h1 := hsinc_inner (fun x => (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
      ((tsupport_comp_subset (g := Complex.ofReal) rfl φ).trans hφsupp)
    have h2 : (∫ x, (sincWaveOp hS t u_f) x * conj ((φ x : ℝ) : ℂ) ∂dx Ω) =
        ∫ x, φ x • (sincWaveOp hS t u_f) x := by
      have h3 : (∫ x, (sincWaveOp hS t u_f) x * conj ((φ x : ℝ) : ℂ) ∂dx Ω) =
          ∫ x, (sincWaveOp hS t u_f) x * conj ((φ x : ℝ) : ℂ) := by
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have hnot : x ∉ tsupport φ := fun h => hx (hφsupp h).2
          simp [image_eq_zero_of_notMem_tsupport hnot])
      rw [h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.conj_ofReal, Complex.real_smul, mul_comm]
    rw [← h2]; exact h1
  filter_upwards [ae_restrict_of_ae hae_U, ae_restrict_mem ho.measurableSet] with x hx hxΩ hxb
  exact hx ⟨hxb, hxΩ⟩

/-- **Exact Wave Finite Speed of Propagation = 1** (for EVERY `u : Space Ω`, ALL `Domain Ω`,
and ALL mixed Dirichlet/Neumann partitions `D`!):
if `u` vanishes a.e. on `ball x₀ R`, then for ALL `t : ℝ` with `|t| < R`, both
`cosWaveOp hS t u` and `sincWaveOp hS t u` vanish a.e. on `ball x₀ (R - |t|)`! -/
theorem waveOp_finite_speed (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {u : Space Ω} (x₀ : V d) {R t : ℝ} (_ht_lt : |t| < R)
    (hu_zero : ∀ᵐ x ∂dx Ω, x ∈ ball x₀ R → u x = 0) :
    (∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - |t|) → (cosWaveOp hS t u) x = 0) ∧
    (∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - |t|) → (sincWaveOp hS t u) x = 0) := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have hfin := finite_dx hb
  -- Helper: any smooth compactly supported test g in ball x₀ (R - |t|) ∩ Ω maps under cos/sinc to 0 a.e. outside ball x₀ R!
  have htest_vanish : ∀ (g : Func d) (hg : ContDiff ℝ ∞ g), tsupport g ⊆ ball x₀ (R - |t|) ∩ Ω →
      let u_g : Space Ω := (bounded_memLp ho hb hg.continuous).toLp g
      (∀ᵐ x ∂dx Ω, x ∉ ball x₀ R → (cosWaveOp hS t u_g) x = 0) ∧
      (∀ᵐ x ∂dx Ω, x ∉ ball x₀ R → (sincWaveOp hS t u_g) x = 0) := by
    intro g hg hgsupp u_g
    by_cases hem : tsupport g = ∅
    · have hu0 : u_g = 0 := by
        apply Lp.ext
        filter_upwards [(bounded_memLp ho hb hg.continuous).coeFn_toLp, Lp.coeFn_zero (E := ℂ) 2 (dx Ω)] with x h1 h2
        rw [h1, h2, Pi.zero_apply]
        exact image_eq_zero_of_notMem_tsupport (by rw [hem]; simp)
      rw [hu0, map_zero, map_zero]
      exact ⟨(Lp.coeFn_zero (E := ℂ) 2 (dx Ω)).mono fun x hx _ => hx,
        (Lp.coeFn_zero (E := ℂ) 2 (dx Ω)).mono fun x hx _ => hx⟩
    · obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hem
      have hcomp_g : IsCompact (tsupport g) :=
        (isCompact_closedBall x₀ (R - |t|)).of_isClosed_subset isClosed_closure
          (hgsupp.trans (inter_subset_left.trans ball_subset_closedBall))
      obtain ⟨y_m, hym, hmax⟩ := hcomp_g.exists_isMaxOn ⟨y₀, hy₀⟩ (continuous_id.dist continuous_const).continuousOn
      have hlt_m : dist y_m x₀ < R - |t| := (hgsupp hym).1
      let ρ : ℝ := (R - |t| - dist y_m x₀) / 4
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
      have hρ_sub : tsupport g ⊆ ball x₀ (R - |t| - 2 * ρ) := fun y hy => by
        have hle : dist y x₀ ≤ dist y_m x₀ := hmax hy
        rw [mem_ball]; dsimp only [ρ]; linarith
      obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq (V d)
      -- For every k with R - ρ/2 ≤ ‖seq k - x₀‖, g vanishes on ball (seq k) (|t| + ρ)!
      have hball_k : ∀ k : ℕ, R - ρ / 2 ≤ ‖seq k - x₀‖ →
          (∀ᵐ x ∂dx Ω, x ∈ ball (seq k) ρ → (cosWaveOp hS t u_g) x = 0) ∧
          (∀ᵐ x ∂dx Ω, x ∈ ball (seq k) ρ → (sincWaveOp hS t u_g) x = 0) := by
        intro k hk
        have hg_zero : ∀ z ∈ ball (seq k) (|t| + ρ), g z = 0 := fun z hz => by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have h1 : ‖z - x₀‖ < R - |t| - 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hρ_sub hmem
          have h2 : ‖z - seq k‖ < |t| + ρ := by simpa [mem_ball, dist_eq_norm] using hz
          have htri := norm_sub_le (seq k - z) (x₀ - z)
          rw [show (seq k - z) - (x₀ - z) = seq k - x₀ by abel, norm_sub_rev (seq k) z, norm_sub_rev x₀ z] at htri
          linarith
        have hraw := waveOp_vanish_ball_of_smooth_cc hΩ hD hS hg (hgsupp.trans inter_subset_right)
          (seq k) (abs_nonneg t) (by linarith) hg_zero
        have hrad_eq : |t| + ρ - |t| = ρ := by ring
        rw [hrad_eq] at hraw
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at hraw; exact hraw
        · rw [abs_of_neg ht0] at hraw
          have hcos_eq : cosWaveOp hS t u_g = cosWaveOp hS (-t) u_g := by rw [cosWaveOp_neg]
          have hsinc_eq : sincWaveOp hS t u_g = -(sincWaveOp hS (-t) u_g) := by
            rw [← neg_neg t, sincWaveOp_neg, neg_neg]; simp
          refine ⟨hraw.1.mono fun x hx hxb => by rw [hcos_eq]; exact hx hxb, ?_⟩
          filter_upwards [hraw.2, Lp.coeFn_neg (sincWaveOp hS (-t) u_g)] with x hx hneg hxb
          rw [hsinc_eq, hneg, Pi.neg_apply, hx hxb, neg_zero]
      have hall_cos : ∀ᵐ x ∂dx Ω, ∀ k : ℕ, R - ρ / 2 ≤ ‖seq k - x₀‖ → x ∈ ball (seq k) ρ → (cosWaveOp hS t u_g) x = 0 :=
        ae_all_iff.mpr fun k => by
          by_cases hk : R - ρ / 2 ≤ ‖seq k - x₀‖
          · exact (hball_k k hk).1.mono fun x hx _ hxb => hx hxb
          · exact Eventually.of_forall fun _ h => (hk h).elim
      have hall_sinc : ∀ᵐ x ∂dx Ω, ∀ k : ℕ, R - ρ / 2 ≤ ‖seq k - x₀‖ → x ∈ ball (seq k) ρ → (sincWaveOp hS t u_g) x = 0 :=
        ae_all_iff.mpr fun k => by
          by_cases hk : R - ρ / 2 ≤ ‖seq k - x₀‖
          · exact (hball_k k hk).2.mono fun x hx _ hxb => hx hxb
          · exact Eventually.of_forall fun _ h => (hk h).elim
      have hfind : ∀ x, x ∉ ball x₀ R → ∃ k : ℕ, R - ρ / 2 ≤ ‖seq k - x₀‖ ∧ x ∈ ball (seq k) ρ := fun x hx => by
        rw [mem_ball, dist_eq_norm, not_lt] at hx
        have hne : ((ball x (ρ / 2)) ∩ range seq).Nonempty :=
          hseq_dense.inter_open_nonempty (ball x (ρ / 2)) isOpen_ball ⟨x, mem_ball_self (by positivity)⟩
        obtain ⟨_, hbx, k, rfl⟩ := hne
        rw [mem_ball, dist_eq_norm] at hbx
        refine ⟨k, ?_, ?_⟩
        · have htri := norm_sub_le (x - seq k) (x₀ - seq k)
          rw [show (x - seq k) - (x₀ - seq k) = x - x₀ by abel, norm_sub_rev x (seq k), norm_sub_rev x₀ (seq k)] at htri
          linarith
        · rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith
      refine ⟨hall_cos.mono fun x hx hnot => ?_, hall_sinc.mono fun x hx hnot => ?_⟩
      · obtain ⟨k, hk, hxb⟩ := hfind x hnot; exact hx k hk hxb
      · obtain ⟨k, hk, hxb⟩ := hfind x hnot; exact hx k hk hxb
  -- Deduce vanishing on open U = ball x₀ (R - |t|) ∩ Ω by self-adjoint duality!
  have hopen_U : IsOpen (ball x₀ (R - |t|) ∩ Ω) := isOpen_ball.inter ho
  have hfinish : ∀ (W : Space Ω →L[ℂ] Space Ω), W.adjoint = W →
      (∀ (g : Func d) (hg : ContDiff ℝ ∞ g), tsupport g ⊆ ball x₀ (R - |t|) ∩ Ω →
        ∀ᵐ x ∂dx Ω, x ∉ ball x₀ R → (W ((bounded_memLp ho hb hg.continuous).toLp g)) x = 0) →
      ∀ᵐ x ∂dx Ω, x ∈ ball x₀ (R - |t|) → (W u) x = 0 := by
    intro W hWadj hWvan
    have hi_U : IntegrableOn (⇑(W u)) (ball x₀ (R - |t|) ∩ Ω) volume :=
      IntegrableOn.mono_set ((Lp.memLp (W u)).integrable (by norm_num)) inter_subset_right
    have hae_U : ∀ᵐ x, x ∈ ball x₀ (R - |t|) ∩ Ω → (W u) x = 0 := by
      refine hopen_U.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi_U.locallyIntegrableOn fun φ hφ _ hφsupp => ?_
      let g : Func d := fun x => (φ x : ℂ)
      have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hφ
      have hgsupp : tsupport g ⊆ ball x₀ (R - |t|) ∩ Ω :=
        (tsupport_comp_subset (g := Complex.ofReal) rfl φ).trans hφsupp
      let u_g : Space Ω := (bounded_memLp ho hb hg.continuous).toLp g
      have hint_eq : (∫ x, φ x • (W u) x) = inner ℂ u_g (W u) := by
        rw [inner_pair, pair_congr EventuallyEq.rfl (bounded_memLp ho hb hg.continuous).coeFn_toLp]
        unfold pair dx
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
          have hnot : x ∉ tsupport φ := fun h => hx (hφsupp h).2
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul])]
        refine setIntegral_congr_fun ho.measurableSet fun x _ => ?_
        dsimp only [g]; rw [Complex.conj_ofReal, Complex.real_smul, mul_comm]
      rw [hint_eq, ← ContinuousLinearMap.adjoint_inner_left, hWadj, inner_pair]
      unfold pair
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu_zero, hWvan g hg hgsupp] with x h1 h2
      rw [Pi.zero_apply]
      by_cases hx : x ∈ ball x₀ R
      · rw [h1 hx, zero_mul]
      · rw [h2 hx, map_zero, mul_zero]
    filter_upwards [ae_restrict_of_ae hae_U, ae_restrict_mem ho.measurableSet] with x hx hxΩ hxb
    exact hx ⟨hxb, hxΩ⟩
  exact ⟨hfinish (cosWaveOp hS t) (cosWaveOp_adjoint hS t) (fun g hg hs => (htest_vanish g hg hs).1),
    hfinish (sincWaveOp hS t) (sincWaveOp_adjoint hS t) (fun g hg hs => (htest_vanish g hg hs).2)⟩

/-- Support expansion form of exact wave finite speed of propagation = 1:
if `u : Space Ω` vanishes a.e. outside `closedBall x₀ r`, then for ALL `t : ℝ`,
both `cosWaveOp hS t u` and `sincWaveOp hS t u` vanish a.e. outside `closedBall x₀ (r + |t|)`! -/
theorem waveOp_support_expand (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {u : Space Ω} (x₀ : V d) {r : ℝ} (t : ℝ)
    (hu_supp : ∀ᵐ x ∂dx Ω, x ∉ closedBall x₀ r → u x = 0) :
    (∀ᵐ x ∂dx Ω, x ∉ closedBall x₀ (r + |t|) → (cosWaveOp hS t u) x = 0) ∧
    (∀ᵐ x ∂dx Ω, x ∉ closedBall x₀ (r + |t|) → (sincWaveOp hS t u) x = 0) := by
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq (V d)
  -- Cover (closedBall x₀ (r + |t|))ᶜ by countably many open balls ball (seq k) ρ_k with |t| + ρ_k < dist (seq k) x₀ - r!
  have hball : ∀ (k m : ℕ), r + |t| + 1 / ((m : ℝ) + 1) < ‖seq k - x₀‖ →
      (∀ᵐ x ∂dx Ω, x ∈ ball (seq k) (1 / ((m : ℝ) + 1)) → (cosWaveOp hS t u) x = 0) ∧
      (∀ᵐ x ∂dx Ω, x ∈ ball (seq k) (1 / ((m : ℝ) + 1)) → (sincWaveOp hS t u) x = 0) := by
    intro k m hkm
    let ρ : ℝ := 1 / ((m : ℝ) + 1)
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    have hu_ball : ∀ᵐ x ∂dx Ω, x ∈ ball (seq k) (|t| + ρ) → u x = 0 := by
      filter_upwards [hu_supp] with x hx hxb
      refine hx fun hcl => ?_
      rw [mem_closedBall, dist_eq_norm] at hcl
      rw [mem_ball, dist_eq_norm] at hxb
      have htri := norm_sub_le (seq k - x) (x₀ - x)
      rw [show (seq k - x) - (x₀ - x) = seq k - x₀ by abel, norm_sub_rev (seq k) x, norm_sub_rev x₀ x] at htri
      dsimp only [ρ] at hxb; linarith
    have hfs := waveOp_finite_speed hΩ hD hS (seq k) (R := |t| + ρ) (by linarith) hu_ball
    rw [show |t| + ρ - |t| = ρ by ring] at hfs
    exact hfs
  have hall_cos : ∀ᵐ x ∂dx Ω, ∀ (k m : ℕ), r + |t| + 1 / ((m : ℝ) + 1) < ‖seq k - x₀‖ →
      x ∈ ball (seq k) (1 / ((m : ℝ) + 1)) → (cosWaveOp hS t u) x = 0 :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => by
      by_cases hkm : r + |t| + 1 / ((m : ℝ) + 1) < ‖seq k - x₀‖
      · exact (hball k m hkm).1.mono fun x hx _ hxb => hx hxb
      · exact Eventually.of_forall fun _ h => (hkm h).elim
  have hall_sinc : ∀ᵐ x ∂dx Ω, ∀ (k m : ℕ), r + |t| + 1 / ((m : ℝ) + 1) < ‖seq k - x₀‖ →
      x ∈ ball (seq k) (1 / ((m : ℝ) + 1)) → (sincWaveOp hS t u) x = 0 :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => by
      by_cases hkm : r + |t| + 1 / ((m : ℝ) + 1) < ‖seq k - x₀‖
      · exact (hball k m hkm).2.mono fun x hx _ hxb => hx hxb
      · exact Eventually.of_forall fun _ h => (hkm h).elim
  have hfind : ∀ x, x ∉ closedBall x₀ (r + |t|) →
      ∃ k m : ℕ, r + |t| + 1 / ((m : ℝ) + 1) < ‖seq k - x₀‖ ∧ x ∈ ball (seq k) (1 / ((m : ℝ) + 1)) := fun x hx => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    have hgap : 0 < ‖x - x₀‖ - (r + |t|) := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / (‖x - x₀‖ - (r + |t|)))
    have hρ_lt : 2 * (1 / ((m : ℝ) + 1)) < ‖x - x₀‖ - (r + |t|) := by
      have hm1 : 2 / (‖x - x₀‖ - (r + |t|)) < (m : ℝ) + 1 := by linarith
      have h1 := (div_lt_iff₀ hgap).mp hm1
      rw [show 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) by ring, div_lt_iff₀ (by positivity)]
      linarith
    have hne : ((ball x (1 / ((m : ℝ) + 1))) ∩ range seq).Nonempty :=
      hseq_dense.inter_open_nonempty _ isOpen_ball ⟨x, mem_ball_self (by positivity)⟩
    obtain ⟨_, hbx, k, rfl⟩ := hne
    rw [mem_ball, dist_eq_norm] at hbx
    refine ⟨k, m, ?_, ?_⟩
    · have htri := norm_sub_le (x - seq k) (x₀ - seq k)
      rw [show (x - seq k) - (x₀ - seq k) = x - x₀ by abel, norm_sub_rev x (seq k), norm_sub_rev x₀ (seq k)] at htri
      linarith
    · rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hbx
  refine ⟨hall_cos.mono fun x hx hnot => ?_, hall_sinc.mono fun x hx hnot => ?_⟩
  · obtain ⟨k, m, hkm, hxb⟩ := hfind x hnot; exact hx k m hkm hxb
  · obtain ⟨k, m, hkm, hxb⟩ := hfind x hnot; exact hx k m hkm hxb

/-! ## Section 4: Exact Volume-Preserving Graph Straightening Map (`graphMap`, `graphInv`) -/

/-- Global `C^∞`, exact volume-preserving boundary-straightening map associated with a `BoundaryChart`:
`(u, s) ↦ y_b + Q⁻¹ (insertV (Fin.last n) u (φ u + s))`. -/
def graphMap {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b)
    (p : V n × ℝ) : V (n + 1) :=
  y_b + ch.Q.symm (insertV (Fin.last n) p.1 (ch.φ p.1 + p.2))

/-- Exact global inverse of `graphMap ch`:
`x ↦ (projV (Fin.last n) (Q (x - y_b)), (Q (x - y_b)) (Fin.last n) - φ (projV (Fin.last n) (Q (x - y_b))))`. -/
def graphInv {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b)
    (x : V (n + 1)) : V n × ℝ :=
  let z := ch.Q (x - y_b)
  (projV (Fin.last n) z, z (Fin.last n) - ch.φ (projV (Fin.last n) z))

theorem graphInv_graphMap {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b)
    (p : V n × ℝ) : graphInv ch (graphMap ch p) = p := by
  ext
  · simp [graphInv, graphMap, projV_insertV]
  · simp [graphInv, graphMap, projV_insertV, insertV_apply_self]

theorem graphMap_graphInv {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b)
    (x : V (n + 1)) : graphMap ch (graphInv ch x) = x := by
  dsimp only [graphMap, graphInv]
  have hins : insertV (Fin.last n) (projV (Fin.last n) (ch.Q (x - y_b)))
      (ch.φ (projV (Fin.last n) (ch.Q (x - y_b))) +
        ((ch.Q (x - y_b)) (Fin.last n) - ch.φ (projV (Fin.last n) (ch.Q (x - y_b))))) = ch.Q (x - y_b) := by
    rw [add_sub_cancel]
    ext j
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) j with rfl | ⟨k, rfl⟩
    · exact insertV_apply_self (Fin.last n) _ _
    · rw [insertV_apply_succAbove]; rfl
  rw [hins, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]

theorem graphMap_contDiff {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b) :
    ContDiff ℝ ∞ (graphMap ch) := by
  unfold graphMap
  exact contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
    ((insertLastCLM n).contDiff.comp
      (contDiff_fst.prodMk ((ch.hφ_smooth.comp contDiff_fst).add contDiff_snd))))

theorem graphInv_contDiff {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b) :
    ContDiff ℝ ∞ (graphInv ch) := by
  have hz : ContDiff ℝ ∞ (fun x : V (n + 1) => ch.Q (x - y_b)) :=
    ch.Q.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hu : ContDiff ℝ ∞ (fun x : V (n + 1) => projV (Fin.last n) (ch.Q (x - y_b))) :=
    (projLastCLM n).contDiff.comp hz
  have hs : ContDiff ℝ ∞ (fun x : V (n + 1) => (ch.Q (x - y_b)) (Fin.last n) - ch.φ (projV (Fin.last n) (ch.Q (x - y_b)))) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff.comp hz).sub (ch.hφ_smooth.comp hu)
  exact hu.prodMk hs

/-- Exact `MeasurableEquiv` packaging `graphMap ch` and `graphInv ch`. -/
def graphMeasEquiv {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b) :
    (V n × ℝ) ≃ᵐ V (n + 1) where
  toFun := graphMap ch
  invFun := graphInv ch
  left_inv := graphInv_graphMap ch
  right_inv := graphMap_graphInv ch
  measurable_toFun := (graphMap_contDiff ch).continuous.measurable
  measurable_invFun := (graphInv_contDiff ch).continuous.measurable

/-- `graphMap ch` is **EXACTLY** measure-preserving (`det D(graphMap ch) ≡ 1` everywhere)! -/
theorem graphMap_measurePreserving {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b) :
    MeasurePreserving (graphMap ch) (volume.prod volume) volume := by
  -- Decompose graphMap ch = (y_b + ·) ∘ Q.symm ∘ (splitMeasEquiv (Fin.last n)).symm ∘ shear!
  let shear : V n × ℝ → V n × ℝ := fun p => (p.1, ch.φ p.1 + p.2)
  have hshear_meas : Measurable shear :=
    measurable_fst.prodMk ((ch.hφ_smooth.continuous.measurable.comp measurable_fst).add measurable_snd)
  have hshear_mp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    refine ⟨hshear_meas, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hshear_meas hs, Measure.prod_apply (hshear_meas hs), Measure.prod_apply hs]
    refine lintegral_congr fun u => ?_
    have hpre : Prod.mk u ⁻¹' (shear ⁻¹' s) = (fun t : ℝ => ch.φ u + t) ⁻¹' (Prod.mk u ⁻¹' s) := by
      ext t; rfl
    rw [hpre]
    have hmp_add := measurePreserving_add_left (volume : Measure ℝ) (ch.φ u)
    have hs_u : MeasurableSet (Prod.mk u ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
    have hmap := Measure.map_apply (μ := (volume : Measure ℝ)) hmp_add.measurable hs_u
    rw [hmp_add.map_eq] at hmap
    exact hmap.symm
  have hsplit_mp : MeasurePreserving (splitMeasEquiv (Fin.last n)).symm (volume.prod volume) volume :=
    (volume_preserving_split (Fin.last n)).symm (splitMeasEquiv (Fin.last n))
  have hQ_mp : MeasurePreserving ch.Q.symm volume volume := ch.Q.symm.measurePreserving
  have htr_mp : MeasurePreserving (fun z : V (n + 1) => y_b + z) volume volume :=
    measurePreserving_add_left volume y_b
  have hcomp := ((htr_mp.comp hQ_mp).comp hsplit_mp).comp hshear_mp
  exact hcomp

/-- Inside the chart box, `graphMap ch (u, s) ∈ Ω ↔ 0 < s`! -/
theorem graphMap_mem_Ω_iff {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b)
    {u : V n} (hu : ‖u‖ < ch.r) {s : ℝ} (hs : |ch.φ u + s| < ch.r) :
    graphMap ch (u, s) ∈ Ω ↔ 0 < s := by
  have hmem := ch.hmem_Ω u (by simpa [mem_ball, dist_eq_norm] using hu) (ch.φ u + s)
    (abs_lt.mp hs)
  unfold graphMap; dsimp only; rw [hmem]; constructor <;> intro h <;> linarith

/-- Exact chain rule for pulling back the gradient of any smooth function `f` via `graphMap ch`:
for `F(u, s) = f(graphMap ch (u, s))`, `Q (∇_x f) = (∇_u F - (∂_s F) ∇φ(u), ∂_s F)`! -/
theorem graphMap_fderiv_apply {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b)
    {f : Func (n + 1)} (hf : ContDiff ℝ ∞ f) (u : V n) (s : ℝ) :
    let F : V n × ℝ → ℂ := fun p => f (graphMap ch p)
    (fderiv ℝ F (u, s) (0, 1) = fderiv ℝ f (graphMap ch (u, s)) (ch.Q.symm (axis (Fin.last n)))) ∧
    (∀ j : Fin n, fderiv ℝ F (u, s) (axis j, 0) =
      fderiv ℝ f (graphMap ch (u, s)) (ch.Q.symm (axis ((Fin.last n).succAbove j))) +
        ((fderiv ℝ ch.φ u (axis j) : ℝ) : ℂ) *
          fderiv ℝ f (graphMap ch (u, s)) (ch.Q.symm (axis (Fin.last n)))) := by
  intro F
  have hgm_d : HasFDerivAt (graphMap ch)
      (ch.Q.symm.toContinuousLinearMap.comp
        ((insertLastCLM n).comp
          ((ContinuousLinearMap.fst ℝ (V n) ℝ).prod
            (((fderiv ℝ ch.φ u).comp (ContinuousLinearMap.fst ℝ (V n) ℝ)) +
              ContinuousLinearMap.snd ℝ (V n) ℝ)))) (u, s) := by
    unfold graphMap
    have hφ_d : HasFDerivAt (fun p : V n × ℝ => ch.φ p.1 + p.2)
        (((fderiv ℝ ch.φ u).comp (ContinuousLinearMap.fst ℝ (V n) ℝ)) +
          ContinuousLinearMap.snd ℝ (V n) ℝ) (u, s) :=
      ((ch.hφ_smooth.differentiable (by simp) u).hasFDerivAt.comp (u, s) hasFDerivAt_fst).add hasFDerivAt_snd
    have hprod : HasFDerivAt (fun p : V n × ℝ => (p.1, ch.φ p.1 + p.2))
        ((ContinuousLinearMap.fst ℝ (V n) ℝ).prod
          (((fderiv ℝ ch.φ u).comp (ContinuousLinearMap.fst ℝ (V n) ℝ)) +
            ContinuousLinearMap.snd ℝ (V n) ℝ)) (u, s) :=
      hasFDerivAt_fst.prodMk hφ_d
    have hins : HasFDerivAt (fun p : V n × ℝ => insertV (Fin.last n) p.1 (ch.φ p.1 + p.2))
        ((insertLastCLM n).comp _) (u, s) :=
      (insertLastCLM n).hasFDerivAt.comp (u, s) hprod
    have hQ := ch.Q.symm.toContinuousLinearMap.hasFDerivAt.comp (u, s) hins
    exact ((hasFDerivAt_const y_b (u, s)).add hQ).congr_fderiv (zero_add _)
  have hF_d := (hf.differentiable (by simp) (graphMap ch (u, s))).hasFDerivAt.comp (u, s) hgm_d
  have haxis_last : insertV (Fin.last n) (0 : V n) 1 = axis (Fin.last n) := by
    ext l
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨k, rfl⟩
    · simp [insertV_apply_self, axis, EuclideanSpace.single]
    · rw [insertV_apply_succAbove]; simp [axis, EuclideanSpace.single]
  have haxis_tan : ∀ j : Fin n, ∀ a : ℝ,
      insertV (Fin.last n) (axis j) a = axis ((Fin.last n).succAbove j) + a • axis (Fin.last n) := fun j a => by
    ext l
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨k, rfl⟩
    · simp [insertV_apply_self, axis, EuclideanSpace.single]
    · rw [insertV_apply_succAbove]; simp [axis, EuclideanSpace.single]
  constructor
  · change fderiv ℝ (f ∘ graphMap ch) (u, s) (0, 1) = _
    rw [hF_d.fderiv]
    change fderiv ℝ f (graphMap ch (u, s)) (ch.Q.symm (insertV (Fin.last n) 0 (fderiv ℝ ch.φ u 0 + 1))) = _
    rw [map_zero, zero_add, haxis_last]
  · intro j
    change fderiv ℝ (f ∘ graphMap ch) (u, s) (axis j, 0) = _
    rw [hF_d.fderiv]
    change fderiv ℝ f (graphMap ch (u, s))
      (ch.Q.symm (insertV (Fin.last n) (axis j) (fderiv ℝ ch.φ u (axis j) + 0))) = _
    rw [add_zero, haxis_tan j (fderiv ℝ ch.φ u (axis j)), map_add, map_smul, map_add, map_smul,
      Complex.real_smul]

end Weyl.Dyn


