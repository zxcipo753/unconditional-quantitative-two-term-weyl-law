module
public import TwoTermWeylLawLean.R9Ivrii.BentBall
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## Regularity of the perturbed sphere by the radial derivative -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

structure SmoothCubic (g : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  scale : ∀ t : ℝ, ∀ x, g (t • x) = t^3*g x
  radial : ∀ x, ⟪gradient g x,x⟫ = 3*g x

variable {g : E d → ℝ} {x : E d}

theorem bent_gradient (hg : ContDiff ℝ ∞ g) (x : E d) :
    gradient (bentHeight g) x =
      (1+g x*g x) • (-x) + (2*g x*(Ball.height x+1/8)) • gradient g x := by
  have ha := (Ball.height_smooth.differentiable (by simp) x).hasGradientAt.hasFDerivAt
  have hb := (hg.differentiable (by simp) x).hasGradientAt.hasFDerivAt
  have he := (ha.add ((ha.add_const (1/8)).mul (hb.mul hb))).fderiv
  apply (toDual ℝ (E d)).injective
  rw [toDual_gradient]
  change fderiv ℝ (bentHeight g) x = _ at he
  rw [he,Ball.height_gradient]
  simp only [map_add,map_smul,Pi.mul_apply]
  module

theorem SmoothCubic.bent_regular (hg : SmoothCubic g) (hx : bentHeight g x = 0) :
    gradient (bentHeight g) x ≠ 0 := by
  have hl : 1 ≤ ‖x‖^2 := by
    by_contra! ht
    have hp : 0 < bentHeight g x := bent_inner g (by nlinarith [norm_nonneg x])
    exact hp.ne' hx
  intro he
  have hh := congrArg (fun y => ⟪y,x⟫) he
  simp only [bent_gradient hg.smooth,inner_add_left,real_inner_smul_left,inner_neg_left,
    real_inner_self_eq_norm_sq,hg.radial,inner_zero_left,Ball.height,smul_eq_mul] at hh
  nlinarith [sq_nonneg (g x),mul_nonneg (sq_nonneg (g x)) (sub_nonneg.mpr hl)]

theorem SmoothCubic.bent_domain (hg : SmoothCubic g) : Domain ∞ (bentBall g) := by
  have hd := bent_smooth hg.smooth
  have ho : IsOpen (bentBall g) := isOpen_lt continuous_const hd.continuous
  refine ⟨ho,bent_bounded g,bent_connected hg.scale,?_⟩
  intro y hy
  have hz := boundary_zero ho hy hd.continuous.continuousAt (Eventually.of_forall fun _ => Iff.rfl)
  let c := ‖gradient (bentHeight g) y‖⁻¹
  have hp : 0 < c := inv_pos.mpr (norm_pos_iff.mpr (hg.bent_regular hz))
  refine ⟨fun z => c • bentHeight g z,⟨by simp [hz],?_,?_⟩,univ,univ_mem,
    ((show ContDiff ℝ ∞ (fun _ : E d => c) from contDiff_const).smul hd).contDiffOn⟩
  · have he : gradient (fun z => c • bentHeight g z) y = c • gradient (bentHeight g) y := by
      apply (toDual ℝ (E d)).injective
      rw [toDual_gradient,map_smul,toDual_gradient,fderiv_fun_const_smul (hd.differentiable (by simp) y)]
    rw [he,norm_smul,Real.norm_of_nonneg hp.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg.bent_regular hz))
  · exact Eventually.of_forall fun _ => (mul_pos_iff_of_pos_left hp).symm

end Ivrii
