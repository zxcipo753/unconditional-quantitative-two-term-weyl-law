module
public import TwoTermWeylLawLean.R9Ivrii.TriRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## Differentiating a flight in arbitrary local parameters -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

variable {g : E d → ℝ} {a b c : E d} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {p : Z → State d}

structure TriGerm (g : E d → ℝ) (a b c : E d) (p : Z → State d) (x : Z) : Prop where
  tri : TriOn g a b c
  diff : DifferentiableAt ℝ p x
  near : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace (bentBall g)
  center : p x = triState a b

def triX (p : Z → State d) (x w : Z) := fderiv ℝ (pos ∘ p) x w
def triV (p : Z → State d) (x w : Z) := fderiv ℝ (vel ∘ p) x w

theorem TriGerm.step (h : TriGerm g a b c p x) :
    DifferentiableAt ℝ (flight (bentBall g) ∘ p) x ∧
    TriGerm g b c a (B (bentBall g) ∘ p) x := by
  have ht : Transverse (bentBall g) (p x) := h.center.symm ▸ h.tri.step.1
  have hd := h.tri.smooth.bent_domain
  obtain ⟨f,hf,hf'⟩ := ht.extension hd h.near.self_of_nhds
  obtain ⟨τ,hτ,_,hτ'⟩ := ht.roof hd h.near.self_of_nhds
  refine ⟨((hτ.differentiableAt (by simp)).comp x h.diff).congr_of_eventuallyEq ?_,
    h.tri.rotate,((hf.differentiableAt (by simp)).comp x h.diff).congr_of_eventuallyEq ?_,?_,?_⟩
  · filter_upwards [h.diff.continuousAt.eventually hτ',h.near] with y hy hs
    exact (hy hs).1.symm
  · filter_upwards [h.diff.continuousAt.eventually hf',h.near] with y hy hs
    exact (hy hs).2.symm
  · filter_upwards [h.diff.continuousAt.eventually hf',h.near] with y hy hs
    exact (hy hs).1.next hd hs.2.1
  · rw [Function.comp_apply,h.center,h.tri.step.2.2]

theorem TriGerm.tangent (h : TriGerm g a b c p x) (w : Z) :
    ⟪a,triX p x w⟫ = 0 := by
  have hp := (pos_smooth.differentiable (by simp)).differentiableAt.comp x h.diff
  have he := boundary_derivative h.tri.smooth.bent_domain hp (h.near.mono fun _ hy => hy.1) w
  rw [Function.comp_apply,h.center,triState,pos_state,h.tri.contact.2.2,
    inner_neg_right,neg_eq_zero,real_inner_comm] at he
  exact he

theorem TriGerm.linear_flight (h : TriGerm g a b c p x) (w : Z) :
    triLength • triV p x w =
      triChord a b c (triX p x w) (triX (B (bentBall g) ∘ p) x w) := by
  have hp := (pos_smooth.differentiable (by simp)).differentiableAt.comp x h.diff
  have hv := (vel_smooth.differentiable (by simp)).differentiableAt.comp x h.diff
  have hu := unit_derivative hv (h.near.mono fun _ hy => hy.2.1) w
  rw [Function.comp_apply,h.center,triState,vel_state] at hu
  have ht := h.step.1
  apply h.tri.frame.linear_chord (h.tangent w) (h.step.2.tangent w) hu
    (t := fderiv ℝ (flight (bentBall g) ∘ p) x w)
  have he := (hp.hasFDerivAt.add (ht.hasFDerivAt.smul hv.hasFDerivAt)).fderiv
  change fderiv ℝ (pos ∘ (B (bentBall g) ∘ p)) x = _ at he
  rw [triX,he]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,h.center,h.tri.step.2.1]
  rfl

end Ivrii
