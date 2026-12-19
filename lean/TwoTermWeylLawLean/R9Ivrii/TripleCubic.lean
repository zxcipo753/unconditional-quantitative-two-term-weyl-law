module
public import TwoTermWeylLawLean.R9Ivrii.Equilateral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## A single cubic prescribing the three required contact gradients -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

def triCubic (a b c x : E d) : ℝ :=
  (-4/9 : ℝ) * ⟪b-c,x⟫ * ⟪c-a,x⟫ * ⟪a-b,x⟫

variable {a b c : E d}

theorem triCubic_rotate (a b c : E d) : triCubic b c a = triCubic a b c := by
  funext x
  unfold triCubic
  ring

theorem triCubic_deriv (a b c x w : E d) :
    ⟪gradient (triCubic a b c) x,w⟫ =
      (-4/9 : ℝ) * (⟪b-c,w⟫ * ⟪c-a,x⟫ * ⟪a-b,x⟫ +
        ⟪b-c,x⟫ * ⟪c-a,w⟫ * ⟪a-b,x⟫ + ⟪b-c,x⟫ * ⟪c-a,x⟫ * ⟪a-b,w⟫) := by
  have hd := ((((toDual ℝ (E d) (b-c)).hasFDerivAt (x := x)).const_mul (-4/9)).mul
    (toDual ℝ (E d) (c-a)).hasFDerivAt).mul (toDual ℝ (E d) (a-b)).hasFDerivAt
  have he := hd.fderiv
  change fderiv ℝ (triCubic a b c) x = _ at he
  rw [← toDual_apply_apply,toDual_gradient,he]
  simp only [add_apply,smul_apply,
    Pi.mul_apply,toDual_apply_apply,smul_eq_mul]
  ring

theorem triCubic_smooth (a b c : E d) : SmoothCubic (triCubic a b c) := by
  refine ⟨?_,?_,?_⟩
  · have ht : ContDiff ℝ ∞ (fun _ : E d => (-4/9 : ℝ)) := contDiff_const
    exact ((ht.mul (toDual ℝ (E d) (b-c)).contDiff).mul
      (toDual ℝ (E d) (c-a)).contDiff).mul (toDual ℝ (E d) (a-b)).contDiff
  · intro t x
    simp only [triCubic,real_inner_smul_right]
    ring
  · intro x
    rw [triCubic_deriv,triCubic]
    ring

theorem Equi.cubic_at (h : Equi a b c) :
    triCubic a b c a = 0 ∧ gradient (triCubic a b c) a = b-c := by
  have he : ⟪b-c,a⟫ = 0 := by rw [real_inner_comm,h.orthogonal]
  refine ⟨by simp [triCubic,he],?_⟩
  apply ext_inner_right ℝ
  intro w
  rw [triCubic_deriv,he,inner_sub_left,inner_sub_left,inner_sub_left,
    real_inner_self_eq_norm_sq,h.na,h.ca,real_inner_comm a b,h.ab]
  simp only [inner_sub_left]
  ring

end Ivrii
