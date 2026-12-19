module
public import TwoTermWeylLawLean.R9Ivrii.TriJump
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## The three-bounce return has identity derivative in every parametrization -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

variable {g : E d → ℝ} {a b c : E d} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {p : Z → State d}

theorem TriGerm.position (h : TriGerm g a b c p x) (w : Z) :
    let f := B (bentBall g)
    triX (f ∘ (f ∘ (f ∘ p))) x w = triX p x w := by
  intro f
  have hs := h.recurrence w
  have ht := h.step.2.recurrence w
  apply triParts_injective b c
  apply add_left_cancel (a := triParts c a (triX (f ∘ p) x w) +
    triParts a b (triX (f ∘ (f ∘ p)) x w))
  exact ht.trans ((add_comm _ _).trans (by rw [← add_assoc]; exact hs)).symm

theorem TriGerm.velocity (h : TriGerm g a b c p x) (w : Z) :
    let f := B (bentBall g)
    triV (f ∘ (f ∘ (f ∘ p))) x w = triV p x w := by
  intro f
  apply smul_right_injective _ tri_pos.ne'
  dsimp only [f]
  rw [h.step.2.step.2.step.2.linear_flight,h.linear_flight,h.position w,h.step.2.position w]

theorem TriGerm.derivative (h : TriGerm g a b c p x) :
    fderiv ℝ (displacement (bentBall g) 3 ∘ p) x = 0 := by
  let f := B (bentBall g)
  let r := f ∘ (f ∘ (f ∘ p))
  have hr : DifferentiableAt ℝ r x := h.step.2.step.2.step.2.diff
  have he : displacement (bentBall g) 3 ∘ p = r - p := by
    funext y
    simp only [Function.comp_apply,displacement,Function.iterate_succ_apply',
      Function.iterate_zero_apply,r,f,Pi.sub_apply]
  rw [he,(hr.hasFDerivAt.sub h.diff.hasFDerivAt).fderiv]
  apply sub_eq_zero.mpr
  apply ContinuousLinearMap.ext
  intro w
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d)).injective
  have h₁ : fderiv ℝ (Ball.location d ∘ r) x w = fderiv ℝ (Ball.location d ∘ p) x w := h.position w
  have h₂ : fderiv ℝ (Ball.direction d ∘ r) x w = fderiv ℝ (Ball.direction d ∘ p) x w := h.velocity w
  rw [((Ball.location d).hasFDerivAt.comp x hr.hasFDerivAt).fderiv,
    ((Ball.location d).hasFDerivAt.comp x h.diff.hasFDerivAt).fderiv] at h₁
  rw [((Ball.direction d).hasFDerivAt.comp x hr.hasFDerivAt).fderiv,
    ((Ball.direction d).hasFDerivAt.comp x h.diff.hasFDerivAt).fderiv] at h₂
  exact Prod.ext h₁ h₂

end Ivrii
