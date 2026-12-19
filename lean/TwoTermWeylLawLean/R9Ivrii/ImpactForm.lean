module
public import TwoTermWeylLawLean.R9Ivrii.Reversal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## The canonical two-form under flight and specular reflection, §18.3

Use the scalar covector applied to a constant test direction. Taking
the skew part of its derivative cancels the second derivative of the
position map. Reflection preserves the covector at the new contact.
Free flight adds only the differential of the flight length. -/

@[expose] public section
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {P V W : X → E d} {t : X → ℝ}

def phaseForm (P V : X → E d) (x a b : X) : ℝ :=
  ⟪fderiv ℝ P x a, fderiv ℝ V x b⟫ - ⟪fderiv ℝ P x b, fderiv ℝ V x a⟫

def momentum (P V : X → E d) (a x : X) : ℝ := ⟪fderiv ℝ P x a,V x⟫

theorem deriv_momentum (hp : ContDiffAt ℝ ∞ P x) (hv : DifferentiableAt ℝ V x) (a b : X) :
    fderiv ℝ (momentum P V a) x b = ⟪fderiv ℝ P x a, fderiv ℝ V x b⟫ +
      ⟪fderiv ℝ (fderiv ℝ P) x b a,V x⟫ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hp.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).inner ℝ hv.hasFDerivAt
  unfold momentum
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,zero_apply,map_zero,zero_add]
  rfl

theorem skew_momentum (hp : ContDiffAt ℝ ∞ P x) (hv : DifferentiableAt ℝ V x) (a b : X) :
    fderiv ℝ (momentum P V a) x b - fderiv ℝ (momentum P V b) x a = phaseForm P V x a b := by
  rw [deriv_momentum hp hv,deriv_momentum hp hv,
    hp.isSymmSndFDerivAt (by simp) b a,phaseForm]
  ring

theorem boundary_derivative (h : Domain ∞ Ω) (hp : DifferentiableAt ℝ P x)
    (hm : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) (a : X) :
    ⟪fderiv ℝ P x a,normal Ω (P x)⟫ = 0 := by
  obtain ⟨f,h0,he,hf⟩ := h.local_frontier hm.self_of_nhds
  have hi : f ∘ P =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm,hp.continuousAt.eventually hf] with y hy hy'
    exact hy'.2.2.1.mp hy
  have hd := (hf.self_of_nhds.1.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.comp
    x hp.hasFDerivAt
  have hz := hd.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hi)
  rw [real_inner_comm,he]
  exact DFunLike.congr_fun hz a

theorem unit_derivative (hv : DifferentiableAt ℝ V x) (hm : ∀ᶠ y in 𝓝 x, ‖V y‖ = 1) (a : X) :
    ⟪V x,fderiv ℝ V x a⟫ = 0 := by
  have hi : (fun y => ⟪V y,V y⟫) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hm] with y hy
    rw [real_inner_self_eq_norm_sq,hy,one_pow]
  have hd := hv.hasFDerivAt.inner ℝ hv.hasFDerivAt
  have hz := hd.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hi)
  have h : ⟪V x,fderiv ℝ V x a⟫ + ⟪fderiv ℝ V x a,V x⟫ = 0 := DFunLike.congr_fun hz a
  rw [real_inner_comm (V x)] at h
  linarith

theorem reflection_form (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ P x)
    (hv : DifferentiableAt ℝ V x) (hw : DifferentiableAt ℝ W x)
    (hm : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω ∧ W y = reflect (normal Ω (P y)) (V y))
    (a b : X) : phaseForm P W x a b = phaseForm P V x a b := by
  have hh (u : X) : momentum P W u =ᶠ[𝓝 x] momentum P V u := by
    have he := eventually_eventually_nhds.mpr hm
    filter_upwards [he,(hp.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
    rw [momentum,momentum,hy.self_of_nhds.2,reflect,inner_sub_right,real_inner_smul_right,
      boundary_derivative h (hy'.differentiableAt one_ne_zero) (hy.mono fun _ h => h.1),
      mul_zero,sub_zero]
  rw [← skew_momentum hp hw,← skew_momentum hp hv,(hh a).fderiv_eq,(hh b).fderiv_eq]

theorem flight_form (hp : DifferentiableAt ℝ P x) (hv : DifferentiableAt ℝ V x)
    (ht : DifferentiableAt ℝ t x) (hm : ∀ᶠ y in 𝓝 x, ‖V y‖ = 1) (a b : X) :
    phaseForm (P + t • V) V x a b = phaseForm P V x a b := by
  have hd := hp.hasFDerivAt.add (ht.hasFDerivAt.smul hv.hasFDerivAt)
  rw [phaseForm,phaseForm,hd.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,
    unit_derivative hv hm, mul_zero,add_zero]
  rw [real_inner_comm (fderiv ℝ V x a) (fderiv ℝ V x b)]
  ring

end Ivrii
