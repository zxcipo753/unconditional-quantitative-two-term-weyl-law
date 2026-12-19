module
public import TwoTermWeylLawLean.R9Ivrii.GraphFrames
import Mathlib.Tactic.Ring

/-! ## The derivative of the actual graph determines its normal

A graph normal is unnormalized. The inward orientation can have either
sign relative to the chosen coordinate axis. -/

@[expose] public section
noncomputable section
open Filter Set Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {n : ℕ} {Ω : Set (E (n+1))} {p : E (n+1)} {e : Axes n}
    {H : (Fin n → ℝ) → ℝ} {b : Fin n → ℝ}

def graphNormal (e : Axes n) (H : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ) : E (n+1) :=
  WithLp.toLp 2 fun j => match e.symm j with
    | none => 1
    | some i => -dirDiff (coordDir i) H b

theorem graphNormal_none (e : Axes n) (H : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ) :
    graphNormal e H b (e none) = 1 := by simp [graphNormal]

theorem graphNormal_some (e : Axes n) (H : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ) (i : Fin n) :
    graphNormal e H b (e (some i)) = -dirDiff (coordDir i) H b := by simp [graphNormal]

theorem graphNormal_smooth (e : Axes n) (hH : ContDiffAt ℝ ∞ H b) :
    ContDiffAt ℝ ∞ (graphNormal e H) b := by
  apply (contDiffAt_piLp 2).mpr
  intro j
  obtain ⟨k,rfl⟩ := e.surjective j
  cases k with
  | none => simp only [graphNormal_none]; exact contDiffAt_const
  | some i => simp only [graphNormal_some]; exact (dirDiff_smooth hH _).neg

theorem graph_normal_scale (h : Domain ∞ Ω) (hd : DifferentiableAt ℝ H b)
    (hs : ∀ᶠ y in 𝓝 b, graphPoint e H y ∈ frontier Ω) :
    normal Ω (graphPoint e H b) =
      (normal Ω (graphPoint e H b) (e none)) • graphNormal e H b := by
  have hf := (basePlane e).hasFDerivAt (x := b) |>.add
    (hd.hasFDerivAt.smul_const (axisVec (e none)))
  have hf' : HasFDerivAt (graphPoint e H)
      (basePlane e + (fderiv ℝ H b).smulRight (axisVec (e none))) b := hf
  ext j
  obtain ⟨k,rfl⟩ := e.surjective j
  cases k with
  | none => simp [graphNormal_none]
  | some i =>
    have ht := boundary_derivative h hf'.differentiableAt hs (coordDir i)
    rw [hf'.fderiv,add_apply,basePlane_dir,
      ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,
      axis_inner,axis_inner] at ht
    rw [PiLp.smul_apply,graphNormal_some,smul_eq_mul,mul_neg,mul_comm]
    exact eq_neg_of_add_eq_zero_left ht

theorem LocalGraph.normal_scale (hg : LocalGraph Ω p e H) (h : Domain ∞ Ω) :
    ∀ᶠ y in 𝓝 p, y ∈ frontier Ω →
      normal Ω y = normal Ω y (e none) • graphNormal e H (horizontal e y) := by
  have hs := (horizontal_smooth e p).continuousAt
  filter_upwards [hg.height,hs.eventually (eventually_diff_smooth hg.smooth),
    hs.eventually (eventually_eventually_nhds.mpr hg.onGraph)] with y hy hd he
  intro hb
  have heq : graphPoint e H (horizontal e y) = y := by
    rw [graphPoint,hy hb]
    exact vertical_identity e y
  have hn := graph_normal_scale h hd he
  rwa [heq] at hn

theorem scaled_reflect {d : ℕ} {a : ℝ} {u N w : E d} (hn : ‖w‖ = 1) (he : w = a • N) :
    ⟪N,N⟫ • (u - reflect w u) = (2 * ⟪u,N⟫) • N := by
  subst w
  have hs : a * (a * ⟪N,N⟫) = 1 := by
    rw [← real_inner_smul_right,← real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow]
  rw [reflect,sub_sub_cancel,real_inner_smul_left,real_inner_comm u N,smul_smul,smul_smul]
  congr 1
  calc
    _ = 2 * ⟪u,N⟫ * (a * (a * ⟪N,N⟫)) := by ring
    _ = _ := by rw [hs,mul_one]

end Ivrii
