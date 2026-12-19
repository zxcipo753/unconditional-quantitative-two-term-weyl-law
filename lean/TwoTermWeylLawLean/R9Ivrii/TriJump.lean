module
public import TwoTermWeylLawLean.R9Ivrii.TriImpulse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## The physical three-term Jacobi recurrence -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

variable {g : E d → ℝ} {a b c : E d} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {p : Z → State d}

theorem TriGerm.recurrence (h : TriGerm g a b c p x) (w : Z) :
    let r := B (bentBall g) ∘ p
    triParts b c (triX p x w) + triParts c a (triX r x w) +
      triParts a b (triX (B (bentBall g) ∘ r) x w) = 0 := by
  intro r
  obtain ⟨s,hs,hs₀,he⟩ := h.impulse
  have hr : TriGerm g b c a r x := h.step.2
  have hp := (pos_smooth.differentiable (by simp)).differentiableAt.comp x hr.diff
  have hv := (vel_smooth.differentiable (by simp)).differentiableAt.comp x h.diff
  have hv' := (vel_smooth.differentiable (by simp)).differentiableAt.comp x hr.diff
  have hg := ((gradient_smooth (bent_smooth h.tri.smooth.smooth).contDiffAt).differentiableAt
    (by simp) (x := (pos ∘ r) x)).hasFDerivAt.comp x hp.hasFDerivAt
  have hh := (hv.hasFDerivAt.sub hv'.hasFDerivAt).unique
    ((hs.hasFDerivAt.smul hg).congr_of_eventuallyEq he)
  have hd := DFunLike.congr_fun hh w
  have hc : (pos ∘ r) x = b := by rw [Function.comp_apply,hr.center]; rfl
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,hs₀,hc,Function.comp_apply] at hd
  change triV p x w - triV r x w =
    -triLength • (fderiv ℝ (gradient (bentHeight g)) b (triX r x w)) +
      fderiv ℝ s x w • gradient (bentHeight g) b at hd
  rw [hr.tri.hessian,hr.tri.contact.2.1] at hd
  apply h.tri.frame.recurrence (h.tangent w) (hr.tangent w) (hr.step.2.tangent w)
    (s := -(triLength * fderiv ℝ s x w))
  rw [← h.linear_flight,← hr.linear_flight,← smul_sub,hd,smul_add,smul_smul,
    mul_neg,← pow_two,tri_sq,triCoord]
  module

end Ivrii
