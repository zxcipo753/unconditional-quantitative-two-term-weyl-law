module

public import TwoTermWeylLawLean.Green

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

open scoped RealInnerProductSpace

/-- The negative phase used for testing weak derivatives. -/
def phase (ξ x : V d) : ℂ := Real.fourierChar (-⟪x, ξ⟫)

def symbol (ξ : V d) (i : Fin d) : ℂ := -2 * Real.pi * Complex.I * ξ i

theorem phase_smooth (ξ : V d) : ContDiff ℝ ∞ (phase ξ) := by
  unfold phase
  simp only [Real.fourierChar_apply]
  change ContDiff ℝ ∞ (fun x => Complex.exp (Complex.ofRealCLM (2 * Real.pi * -⟪x, ξ⟫) * Complex.I))
  have h : ContDiff ℝ ∞ (fun x : V d => 2 * Real.pi * -⟪x, ξ⟫) :=
    contDiff_const.mul ((innerSL ℝ).flip ξ).contDiff.neg
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

theorem phase_partial (ξ : V d) (i : Fin d) (x : V d) :
    partialAt i (phase ξ) x = symbol ξ i * phase ξ x := by
  have h := Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x (axis i) ξ
  have hi : innerSL ℝ (axis i) ξ = ξ i := by
    change ⟪axis i, ξ⟫ = _
    rw [real_inner_comm]
    simp [axis, EuclideanSpace.inner_single_right]
  rw [hi] at h
  exact h

theorem continuous_F {f : Func d} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem F_swap {f g : Func d} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x • g x) = ∫ x, f x • 𝓕 g x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (V d))
    Real.continuous_fourierChar continuous_inner hf hg

/-- Plancherel's isometry agrees with the ordinary Fourier integral on L¹ ∩ L².
The equality is tested against compactly supported smooth functions. -/
theorem F_ae {f : Func d} (hf : Integrable f) (hu : MemLp f 2) :
    (fun ξ => (𝓕 (hu.toLp f) : Lp ℂ 2 (volume : Measure (V d))) ξ) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_F hf).locallyIntegrable
  intro g h hc
  let a : Func d := fun x => g x
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp h
  have hca : HasCompactSupport a := hc.comp_left (show Complex.ofReal 0 = 0 from rfl)
  let ψ := hca.toSchwartzMap ha
  have eq := congrArg (fun T => T ψ)
    (Lp.fourier_toTemperedDistribution_eq (hu.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at eq
  simp only [← Complex.coe_smul]
  change (∫ x, ψ x • (𝓕 (hu.toLp f) : Lp ℂ 2 (volume : Measure (V d))) x) = ∫ x, ψ x • 𝓕 f x
  rw [← eq, ← F_swap ψ.integrable hf]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun _ h' => by dsimp only; rw [h']; rfl)

abbrev Space (Ω : Set (V d)) := Lp ℂ 2 (dx Ω)

theorem finite_dx (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (dx Ω) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (subset_closure : Ω ⊆ closure Ω)).trans_lt
    hb.isCompact_closure.measure_lt_top).ne

def transform (Ω : Set (V d)) (f : Func d) : Func d := 𝓕 (Ω.indicator f)

theorem transform_eq (ho : IsOpen Ω) (f : Func d) (ξ : V d) :
    transform Ω f ξ = ∫ x, f x * phase ξ x ∂dx Ω := by
  rw [transform, Real.fourier_eq, dx, ← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Ω <;> simp [h, phase, Circle.smul_def, mul_comm]

theorem L2_sq {μ : Measure (V d)} (u : Lp ℂ 2 μ) :
    (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact h

theorem transform_sq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : Space Ω) :
    Integrable (fun ξ => ‖transform Ω u ξ‖ ^ 2) ∧
    (∫ ξ, ‖transform Ω u ξ‖ ^ 2) = ‖u‖ ^ 2 := by
  have := finite_dx hb
  have hm := ho.measurableSet
  have hf : Integrable (Ω.indicator u) := (integrable_indicator_iff hm).mpr
    ((Lp.memLp u).integrable (by norm_num))
  have hu : MemLp (Ω.indicator u) 2 :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (Lp.memLp u)
  let v := hu.toLp (Ω.indicator u)
  have he : (fun ξ => ‖𝓕 v ξ‖ ^ 2) =ᵐ[volume] (fun ξ => ‖transform Ω u ξ‖ ^ 2) :=
    (F_ae hf hu).mono fun _ h => by simp only [v, h, transform]
  refine ⟨(Lp.memLp (𝓕 v)).norm.integrable_sq.congr he,?_⟩
  rw [← integral_congr_ae he, L2_sq, Lp.norm_fourier_eq, ← L2_sq, ← L2_sq u]
  change _ = ∫ x in Ω, ‖u x‖ ^ 2
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  by_cases h : x ∈ Ω <;> simp [v, hx, h]

end Weyl.Dirichlet
