module
public import TwoTermWeylLawLean.R9Ivrii.ChartTangent
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! ## Local Liouville volumes in boundary charts

Use the positive density given by the square root of the absolute
determinant of the canonical form. It is defined even at tangential
states, where positivity is not claimed. No global normalization of
this auxiliary density is needed. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace
namespace Ivrii

variable {d m : ℕ} {Ω : Set (E d)} {U : Set (E m)} {p q : E m → State d} {x : E m}

def formDet (B : LinearMap.BilinForm ℝ (E m)) : ℝ :=
  (LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis B).det

def density (p : E m → State d) (x : E m) : ℝ := Real.sqrt |formDet (sectionForm p x)|

def chartVolume (p : E m → State d) : Measure (E m) :=
  volume.withDensity (fun x => ENNReal.ofReal (density p x))

theorem density_pos (h : Domain ∞ Ω) (hk : m = 2*d-2) (hp : Patch ∞ U p)
    (hm : MapsTo p U (boundaryUnit Ω)) (hx : x ∈ U) (hz : p x ∈ sectionSpace Ω) :
    0 < density p x := by
  apply Real.sqrt_pos_of_pos
  apply abs_pos.mpr
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
    (sectionForm_nondegenerate h hk hp hm hx hz)

theorem formDet_comp (B : LinearMap.BilinForm ℝ (E m)) (T : E m →ₗ[ℝ] E m) :
    formDet (B.comp T T) = (LinearMap.det T)^2 * formDet B := by
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [formDet,LinearMap.BilinForm.toMatrix_comp e,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,LinearMap.det_toMatrix]
  unfold formDet
  ring

theorem density_change {g : E m → E m} (hg : DifferentiableAt ℝ g x)
    (hq : DifferentiableAt ℝ q (g x)) (he : sectionForm p x = sectionForm (q ∘ g) x) :
    density p x = |(fderiv ℝ g x).det| * density q (g x) := by
  rw [density,he,sectionForm_comp hg hq,formDet_comp,abs_mul,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem density_continuous (hp : Patch ∞ U p) : ContinuousOn (density p) U := by
  intro y hy
  have hc := hp.2.1.contDiffAt (hp.1.mem_nhds hy)
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hD (v : E m) : ContinuousAt (fun x => fderiv ℝ (pos ∘ p) x v) y :=
    ((pos_smooth.contDiffAt.comp y hc).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const
  have hV (v : E m) : ContinuousAt (fun x => fderiv ℝ (vel ∘ p) x v) y :=
    ((vel_smooth.contDiffAt.comp y hc).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const
  let F (x : E m) := LinearMap.BilinForm.toMatrix e (sectionForm p x)
  have hF : ContinuousAt F y := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [F,LinearMap.BilinForm.toMatrix_apply,sectionForm_apply,phaseForm]
    exact ((hD (e i)).inner (𝕜 := ℝ) (hV (e j))).sub ((hD (e j)).inner (𝕜 := ℝ) (hV (e i)))
  have hdet : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => A.det) := continuous_id'.matrix_det
  exact (hdet.continuousAt.comp hF).abs.sqrt.continuousWithinAt

theorem chartVolume_finite {K : Set (E m)} (hp : Patch ∞ U p)
    (hc : IsCompact K) (hu : K ⊆ U) : chartVolume p K < ⊤ := by
  obtain ⟨C,hC⟩ := hc.bddAbove_image (density_continuous hp |>.mono hu)
  rw [chartVolume,withDensity_apply _ hc.measurableSet]
  have hl : ∀ᵐ y ∂(volume : Measure (E m)).restrict K,
      ENNReal.ofReal (density p y) ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hy))
  apply (lintegral_mono_ae hl).trans_lt
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

theorem chartVolume_change {g : E m → E m} {T : Set (E m)}
    (ht : MeasurableSet T) (hi : InjOn g T)
    (hg : ∀ x ∈ T, DifferentiableAt ℝ g x)
    (hq : ∀ x ∈ T, DifferentiableAt ℝ q (g x))
    (he : ∀ x ∈ T, sectionForm p x = sectionForm (q ∘ g) x) :
    MeasurableSet (g '' T) ∧ chartVolume q (g '' T) = chartVolume p T := by
  have hd : ∀ x ∈ T, HasFDerivWithinAt g (fderiv ℝ g x) T x :=
    fun x hx => (hg x hx).hasFDerivAt.hasFDerivWithinAt
  have hm := (measurableEmbedding_of_fderivWithin ht hd hi).measurableSet_range
  rw [Set.range_domRestrict] at hm
  refine ⟨hm,?_⟩
  rw [chartVolume,chartVolume,withDensity_apply _ hm,withDensity_apply _ ht,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hd hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ht] with x hx
  rw [density_change (hg x hx) (hq x hx) (he x hx), ENNReal.ofReal_mul (abs_nonneg _)]

end Ivrii
