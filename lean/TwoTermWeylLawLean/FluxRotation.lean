module
public import TwoTermWeylLawLean.StrainGlobal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

namespace Flux
variable (R : V d ≃ₗᵢ[ℝ] V d)

theorem emb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding

theorem rotate_dx : MeasurePreserving R (dx (R ⁻¹' Ω)) (dx Ω) :=
  R.measurePreserving.restrict_preimage_emb (emb R) Ω

theorem rotate_wall : R ⁻¹' frontier Ω = frontier (R ⁻¹' Ω) :=
  R.toHomeomorph.preimage_frontier Ω

theorem rotate_area : MeasurePreserving R (area (R ⁻¹' Ω)) (area Ω) := by
  have h : MeasurePreserving R (Measure.hausdorffMeasure ((d-1:ℕ):ℝ))
      (Measure.hausdorffMeasure ((d-1:ℕ):ℝ)) :=
    ⟨R.continuous.measurable,R.toIsometryEquiv.map_hausdorffMeasure _⟩
  refine ⟨h.measurable,?_⟩
  rw [area,area,← rotate_wall,Measure.map_smul,
    (h.restrict_preimage_emb (emb R) (frontier Ω)).map_eq]
  exact h.measurable.aemeasurable

theorem rotate_sd : sd (R ⁻¹' Ω) = sd Ω ∘ R := by
  funext x
  have he (S : Set (V d)) : infDist x (R ⁻¹' S) = infDist (R x) S := by
    rw [← infDist_image R.isometry,Set.image_preimage_eq _ R.surjective]
  rw [sd,← preimage_compl,he,he]
  rfl

theorem rotate_domain (hΩ : Domain Ω) : Domain (R ⁻¹' Ω) := by
  refine ⟨hΩ.1,hΩ.2.1.preimage R.surjective,hΩ.2.2.1.preimage R.continuous,
    R.isometry.antilipschitzWith.isBounded_preimage hΩ.2.2.2.1,?_⟩
  intro y hy
  rw [← rotate_wall] at hy
  rw [rotate_sd]
  exact (hΩ.2.2.2.2 _ hy).comp y R.contDiff.contDiffAt

open scoped RealInnerProductSpace in
theorem rotate_normal (hΩ : Domain Ω) {x : V d} (hx : x ∈ frontier (R ⁻¹' Ω)) (i : Fin d) :
    normal (R ⁻¹' Ω) x i = ⟪normal Ω (R x),R (axis i)⟫ := by
  rw [← rotate_wall] at hx
  have hd := (hΩ.2.2.2.2 (R x) hx).differentiableAt (by simp)
  have he := Variation.normal_eval (R ⁻¹' Ω) x (axis i)
  rw [rotate_sd,fderiv_comp x hd R.differentiableAt,R.hasFDerivAt.fderiv] at he
  rw [Variation.normal_eval]
  simpa [axis,EuclideanSpace.inner_single_right] using he

end Flux

end Weyl.Strain
