module
public import TwoTermWeylLawLean.R9Ivrii.ImpactForm
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-! ## Pullback of the canonical form by the actual collision map

The parametrization is arbitrary, need not be injective, and need
only take values on the section near the given state. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {p : X → State d}

def sectionForm (p : X → State d) (x : X) : LinearMap.BilinForm ℝ X :=
  LinearMap.mk₂ ℝ (phaseForm (pos ∘ p) (vel ∘ p) x)
    (by intros; simp only [phaseForm,map_add,inner_add_left,inner_add_right]; ring)
    (by intros; simp only [phaseForm,map_smul,real_inner_smul_left,real_inner_smul_right,
      smul_eq_mul]; ring)
    (by intros; simp only [phaseForm,map_add,inner_add_left,inner_add_right]; ring)
    (by intros; simp only [phaseForm,map_smul,real_inner_smul_left,real_inner_smul_right,
      smul_eq_mul]; ring)

theorem sectionForm_apply (p : X → State d) (x a b : X) :
    sectionForm p x a b = phaseForm (pos ∘ p) (vel ∘ p) x a b := rfl

theorem sectionForm_congr {w : X → State d} (he : p =ᶠ[𝓝 x] w) :
    sectionForm p x = sectionForm w x := by
  ext a b
  rw [sectionForm_apply,sectionForm_apply,phaseForm,phaseForm,
    (he.fun_comp pos).fderiv_eq,(he.fun_comp vel).fderiv_eq]

theorem sectionForm_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : X → Y} {w : Y → State d} (ha : DifferentiableAt ℝ a x)
    (hw : DifferentiableAt ℝ w (a x)) :
    sectionForm (w ∘ a) x = (sectionForm w (a x)).comp
      (fderiv ℝ a x).toLinearMap (fderiv ℝ a x).toLinearMap := by
  ext u v
  have hp := (pos_smooth.differentiable (by simp)).differentiableAt.comp _ hw
  have hv := (vel_smooth.differentiable (by simp)).differentiableAt.comp _ hw
  rw [sectionForm_apply,phaseForm,← Function.comp_assoc,← Function.comp_assoc,
    fderiv_comp _ hp ha,fderiv_comp _ hv ha]
  rfl

theorem parametrized_step (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (ht : Transverse Ω (p x)) :
    ContDiffAt ℝ ∞ (B Ω ∘ p) x ∧ ContDiffAt ℝ ∞ (flight Ω ∘ p) x ∧
      ∀ᶠ y in 𝓝 x, p y ∈ regularStep Ω ∧ B Ω (p y) ∈ sectionSpace Ω := by
  obtain ⟨b,hb,he⟩ := ht.extension h hs.self_of_nhds
  obtain ⟨t,hd,_,hu⟩ := ht.roof h hs.self_of_nhds
  refine ⟨(hb.comp _ hp).congr_of_eventuallyEq ?_,(hd.comp _ hp).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hs,hp.continuousAt.eventually he] with y hy hy'
    exact (hy' hy).2.symm
  · filter_upwards [hs,hp.continuousAt.eventually hu] with y hy hy'
    exact (hy' hy).1.symm
  · filter_upwards [hs,hp.continuousAt.eventually he] with y hy hy'
    have hm := (hy' hy).1
    exact ⟨⟨hy,hm⟩,hm.next h hy.2.1⟩

theorem collision_form (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (ht : Transverse Ω (p x)) :
    sectionForm (B Ω ∘ p) x = sectionForm p x := by
  obtain ⟨hb,hf,hb'⟩ := parametrized_step h hp hs ht
  have hq := pos_smooth.contDiffAt.comp _ hb
  have hw := (vel_smooth.contDiffAt.comp _ hb).differentiableAt (by simp)
  have hP := (pos_smooth.contDiffAt.comp _ hp).differentiableAt (by simp)
  have hv := (vel_smooth.contDiffAt.comp _ hp).differentiableAt (by simp)
  ext a b
  rw [sectionForm_apply,sectionForm_apply]
  refine (reflection_form h hq hv hw ?_ a b).trans ?_
  · filter_upwards [hb'] with y hy
    exact ⟨hy.2.1,vel_B _ _⟩
  · exact flight_form hP hv (hf.differentiableAt (by simp)) (hs.mono fun _ hy => hy.2.1) a b

end Ivrii
