module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

/-! A differential test for the outer measure of the projection of a
family of trajectories. No measurable choice of trajectories is required. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def thin (S : Set E) : Set E :=
  {x ∈ S | ∃ (f : E → ℝ) (D : E →L[ℝ] ℝ), HasFDerivAt f D x ∧ EqOn f 0 S ∧ D ≠ 0}

/-- On the constrained set the identity has a singular derivative:
subtract a multiple of the defining equation in a transverse direction. -/
theorem thin_null (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set E) :
    μ (thin S) = 0 := by
  have hex : ∀ x ∈ thin S, ∃ A : E →L[ℝ] E,
      HasFDerivWithinAt id A (thin S) x ∧ A.det = 0 := by
    rintro x ⟨hx, f, D, hf, hS, hn⟩
    obtain ⟨v,hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra! h
      exact hn (ContinuousLinearMap.ext h)
    let w := (D v)⁻¹ • v
    have hw : D w = 1 := by simp [w,hv]
    let A := ContinuousLinearMap.id ℝ E - D.smulRight w
    refine ⟨A, ?_, ?_⟩
    · apply ((hasFDerivAt_id x).sub (hf.smul_const w)).hasFDerivWithinAt.congr
      · intro y hy
        simp [show f y = 0 from hS hy.1]
      · simp [show f x = 0 from hS hx]
    · apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro he
      have hk : w ∈ LinearMap.ker A.toLinearMap := by
        rw [LinearMap.mem_ker]
        simp [A,hw]
      rw [he,Submodule.mem_bot] at hk
      simp [hk] at hw
  choose! A hA hdet using hex
  simpa using addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hA hdet

variable {X : Type} [TopologicalSpace X] {π : X → E} {S : Set X} {x : X}

/-- At a full point, any equation that holds on the projection of a
relative neighborhood has zero differential. -/
def Full (π : X → E) (S : Set X) (x : X) : Prop :=
  ∀ ⦃f : E → ℝ⦄ ⦃D : E →L[ℝ] ℝ⦄, HasFDerivAt f D (π x) →
    (∀ᶠ y in 𝓝[S] x, f (π y) = 0) → D = 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Full.vector {d : ℕ} (h : Full π S x)
    {f : E → V d} {D : E →L[ℝ] V d} (hf : HasFDerivAt f D (π x))
    (hz : ∀ᶠ y in 𝓝[S] x, f (π y) = 0) : D = 0 := by
  ext1 v
  have he := h ((innerSL ℝ (D v)).hasFDerivAt.comp (π x) hf) (by
    filter_upwards [hz] with y hy
    simp [hy])
  have hv := DFunLike.congr_fun he v
  simpa using hv

theorem projection_null [SecondCountableTopology X] (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : ∀ x ∈ S, ¬ Full π S x) : μ (π '' S) = 0 := by
  refine measure_mono_null (t := ⋃ B : countableBasis X, thin (π '' (B.val ∩ S))) ?_
    (measure_iUnion_null fun _ => thin_null μ _)
  rintro _ ⟨x,hx,rfl⟩
  have hh := h x hx
  unfold Full at hh
  push Not at hh
  obtain ⟨f,D,hf,hz,hn⟩ := hh
  obtain ⟨U,hU,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hz
  obtain ⟨B,hB,hxB,hBU⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hU
  refine mem_iUnion.mpr ⟨⟨B,hB⟩, ⟨x,⟨hxB,hx⟩,rfl⟩,f,D,hf,?_,hn⟩
  rintro _ ⟨y,⟨hy,hys⟩,rfl⟩
  exact hs ⟨hBU hy,hys⟩

end Variation
end Weyl
