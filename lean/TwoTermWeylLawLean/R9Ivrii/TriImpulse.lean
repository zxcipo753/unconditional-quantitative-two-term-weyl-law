module
public import TwoTermWeylLawLean.R9Ivrii.TriGerm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## Factoring the velocity jump by a smooth defining gradient -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

variable {g : E d → ℝ} {a b c : E d} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {p : Z → State d}

theorem TriGerm.impulse (h : TriGerm g a b c p x) :
    let r := B (bentBall g) ∘ p
    let G := gradient (bentHeight g) ∘ (pos ∘ r)
    ∃ s : Z → ℝ, DifferentiableAt ℝ s x ∧ s x = -triLength ∧
      ((vel ∘ p) - (vel ∘ r)) =ᶠ[𝓝 x] s • G := by
  intro r G
  let f := bentHeight g
  have hg : G x = -b := by
    change gradient f (pos (r x)) = _
    rw [show r x = triState b c from h.step.2.center,triState,pos_state]
    exact h.tri.rotate.contact.2.1
  have hn : ‖G x‖ = 1 := by rw [hg,norm_neg,h.tri.frame.nb]
  have hs : ContDiff ℝ ∞ f := bent_smooth h.tri.smooth.smooth
  have hr : DifferentiableAt ℝ (pos ∘ r) x :=
    (pos_smooth.differentiable (by simp)).differentiableAt.comp x h.step.2.diff
  have hd : DifferentiableAt ℝ G x :=
    ((gradient_smooth hs.contDiffAt).differentiableAt (by simp)).comp x hr
  have hv := (vel_smooth.differentiable (by simp)).differentiableAt.comp x h.diff
  let s := fun y => (2*⟪G y,(vel ∘ p) y⟫) * (‖G y‖⁻¹)^2
  refine ⟨s,?_,?_,?_⟩
  · exact ((hd.inner ℝ hv).const_mul 2).mul
      (((hd.norm ℝ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))).inv (by rw [hn]; norm_num)).pow 2)
  · change 2*⟪G x,vel (p x)⟫*(‖G x‖⁻¹)^2 = _
    rw [hn,hg,h.center,triState,vel_state,inner_neg_left,h.tri.frame.edge_pair.2]
    ring
  · filter_upwards [h.step.2.near] with y hy
    have hy' : pos (r y) ∈ frontier (bentBall g) := hy.1
    have ho := h.tri.smooth.bent_domain
    have hh : ∀ᶠ z in 𝓝 (pos (r y)), z ∈ bentBall g ↔ 0 < f z :=
      Eventually.of_forall fun _ => Iff.rfl
    have hz := boundary_zero ho.1 hy' hs.continuous.continuousAt hh
    have he : normal (bentBall g) (pos (r y)) = ‖G y‖⁻¹ • G y :=
      ho.normal_formula hy' (hs.differentiable (by simp) _) hh (h.tri.smooth.bent_regular hz)
    have hv' : vel (r y) = reflect (normal (bentBall g) (pos (r y))) (vel (p y)) := rfl
    change vel (p y) - vel (r y) = (2*⟪G y,vel (p y)⟫*(‖G y‖⁻¹)^2) • G y
    rw [hv',he,reflect,sub_sub_cancel,real_inner_smul_left,smul_smul]
    congr 1
    ring

end Ivrii
