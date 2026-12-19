module
public import TwoTermWeylLawLean.R9Ivrii.BoundedCycle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
public import Mathlib.Analysis.Convex.PathConnected

/-! ## A star-shaped perturbation preserving selected contacts of the sphere -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

def bentHeight (g : E d → ℝ) (x : E d) :=
  Ball.height x + (Ball.height x + 1/8) * (g x * g x)

def bentBall (g : E d → ℝ) : Set (E d) := {x | 0 < bentHeight g x}

variable {g : E d → ℝ} {x : E d}

theorem bent_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (bentHeight g) :=
  Ball.height_smooth.add ((Ball.height_smooth.add contDiff_const).mul (hg.mul hg))

theorem bent_inner (g : E d → ℝ) (hx : ‖x‖ < 1) : x ∈ bentBall g := by
  have hp : 0 < Ball.height x := by
    rw [Ball.height,smul_eq_mul]
    nlinarith [norm_nonneg x]
  exact add_pos_of_pos_of_nonneg hp
    (mul_nonneg (by linarith : 0 ≤ Ball.height x + 1/8) (mul_self_nonneg _))

theorem bent_outer (hx : x ∈ bentBall g) : ‖x‖ ^ 2 < 5/4 := by
  by_contra! h
  have hn : Ball.height x ≤ -(1/8) := by rw [Ball.height,smul_eq_mul]; linarith
  have hm := mul_nonpos_of_nonpos_of_nonneg (by linarith : Ball.height x + 1/8 ≤ 0)
    (mul_self_nonneg (g x))
  change 0 < Ball.height x + (Ball.height x + 1/8)*(g x*g x) at hx
  linarith

theorem bent_bounded (g : E d → ℝ) : Bornology.IsBounded (bentBall g) := by
  apply (Metric.isBounded_ball (x := (0 : E d)) (r := (2 : ℝ))).subset
  intro x hx
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith [bent_outer hx]

theorem bent_scale (hg : ∀ t : ℝ, ∀ x, g (t • x) = t^3*g x)
    (hx : x ∈ bentBall g) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : t • x ∈ bentBall g := by
  have h1 : 0 ≤ 1-t^2 := by nlinarith
  have h2 : t^2 + t^4 ≤ 2 := by nlinarith [mul_nonneg (sq_nonneg t) h1]
  have h3 : 0 ≤ 1+(1-‖x‖^2)*(t^2+t^4)+‖x‖^2*t^6*(g x)^2 := by
    have ha : 0 ≤ t^2+t^4 := by positivity
    have hb : 0 ≤ ‖x‖^2*t^6*(g x)^2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr (bent_outer hx).le) ha]
  have he : bentHeight g (t • x) =
      t^6*bentHeight g x + (1-t^2)/2*(1+(1-‖x‖^2)*(t^2+t^4)+‖x‖^2*t^6*(g x)^2) := by
    simp only [bentHeight,Ball.height,smul_eq_mul,hg,norm_smul,Real.norm_of_nonneg ht.le]
    ring
  change 0 < bentHeight g _
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos ht _) hx) (mul_nonneg (by linarith) h3)

theorem bent_connected (hg : ∀ t : ℝ, ∀ x, g (t • x) = t^3*g x) :
    IsConnected (bentBall g) := by
  have h0 : (0 : E d) ∈ bentBall g := bent_inner g (by simp)
  have hs : StarConvex ℝ (0 : E d) (bentBall g) := by
    apply (starConvex_iff_forall_pos h0).mpr
    intro y hy a b ha hb he
    rw [smul_zero,zero_add]
    exact bent_scale hg hy hb (by linarith)
  exact (hs.isPathConnected h0).isConnected

end Ivrii
