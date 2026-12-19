module
public import TwoTermWeylLawLean.R9Ivrii.BentGradient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## The first two boundary derivatives at a preserved spherical contact -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

variable {g : E d → ℝ} {x : E d}

theorem bent_at_zero (hg : SmoothCubic g) (hx : ‖x‖ = 1) (hz : g x = 0) :
    x ∈ frontier (bentBall g) ∧ gradient (bentHeight g) x = -x ∧
    normal (bentBall g) x = -x := by
  have hf := (bent_smooth hg.smooth).differentiable (by simp) x
  have hs : ∀ᶠ y in 𝓝 x, y ∈ bentBall g ↔ 0 < bentHeight g y := Eventually.of_forall fun _ => Iff.rfl
  have he : bentHeight g x = 0 := by simp [bentHeight,Ball.height,hx,hz]
  have hn := hg.bent_regular he
  have hb := (regular_frontier hg.bent_domain.1 hf hs hn).mpr he
  have hG : gradient (bentHeight g) x = -x := by simp [bent_gradient hg.smooth,hz]
  refine ⟨hb,hG,?_⟩
  rw [hg.bent_domain.normal_formula hb hf hs hn,hG,norm_neg,hx,inv_one,one_smul]

theorem bent_hessian (hg : SmoothCubic g) (hx : ‖x‖ = 1) (hz : g x = 0) (w : E d) :
    fderiv ℝ (gradient (bentHeight g)) x w =
      -w + (⟪gradient g x,w⟫ / 4) • gradient g x := by
  have ha := (Ball.height_smooth.differentiable (by simp) x).hasFDerivAt
  have hb := (hg.smooth.differentiable (by simp) x).hasGradientAt.hasFDerivAt
  have hc := ((gradient_smooth hg.smooth.contDiffAt).differentiableAt (by simp)
    (x := x)).hasFDerivAt
  have h1 := ((hb.mul hb).const_add 1).smul (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have h2 := (((hb.const_mul 2).mul (ha.add_const (1/8)))).smul hc
  have he : gradient (bentHeight g) = fun y =>
      (1+g y*g y) • (-y) + (2*g y*(Ball.height y+1/8)) • gradient g y :=
    funext (bent_gradient hg.smooth)
  rw [he]
  have hd := (h1.add h2).fderiv
  exact (DFunLike.congr_fun hd w).trans (by
    simp [hz,Ball.height,hx]
    module)

end Ivrii
