module
public import TwoTermWeylLawLean.R9Ivrii.Boundary
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! ## Smooth and locally unique transverse intersections

At this stage the crossing time is allowed either sign. Its identification
with the infimum of all positive boundary times is a separate step. -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {x : E d} {f : E d → ℝ} {z : State d} {t : ℝ}

theorem regular_frontier (ho : IsOpen Ω) (hf : DifferentiableAt ℝ f x)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < f y) (hn : gradient f x ≠ 0) :
    x ∈ frontier Ω ↔ f x = 0 := by
  refine ⟨fun hx => boundary_zero ho hx hf.continuousAt hs, fun hz => ?_⟩
  rw [ho.frontier_eq]
  refine ⟨mem_closure_iff_nhds.mpr ?_,fun hx => (hs.self_of_nhds.mp hx).ne hz.symm⟩
  intro U hu
  let v := gradient f x
  have hp : 0 < ⟪gradient f x, v⟫ := real_inner_self_pos.mpr hn
  obtain ⟨s,hs0,hU,hv,hpos⟩ := (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ x + s • v ∈ U ∧
      (x + s • v ∈ Ω ↔ 0 < f (x + s • v)) ∧ 0 < s⁻¹ * f (x + s • v) by
    filter_upwards [self_mem_nhdsWithin, line_tendsto x v hu, (line_tendsto x v).eventually hs,
      (slope_in_direction hf hz v).eventually (lt_mem_nhds hp)] with t ht hu' hs' h'
    exact ⟨ht,hu',hs',h'⟩).exists
  exact ⟨_,hU,hv.mpr (pos_of_mul_pos_right hpos (inv_nonneg.mpr hs0.le))⟩

theorem Domain.local_frontier (h : Domain ∞ Ω) (hx : x ∈ frontier Ω) :
    ∃ f : E d → ℝ, f x = 0 ∧ normal Ω x = gradient f x ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ gradient f y ≠ 0 ∧
        (y ∈ frontier Ω ↔ f y = 0) ∧
        (y ∈ frontier Ω → normal Ω y = ‖gradient f y‖⁻¹ • gradient f y) := by
  obtain ⟨f,hf,he⟩ := h.local_definer hx
  obtain ⟨hd,hn,hs⟩ := he.self_of_nhds
  refine ⟨f,hf.1,?_,?_⟩
  · rw [h.normal_formula hx (hd.differentiableAt (by simp)) hs hn, hf.2.1, inv_one, one_smul]
  · filter_upwards [he] with y hy
    have hd' := hy.1.differentiableAt (by simp)
    exact ⟨hy.1,hy.2.1,regular_frontier h.1 hd' hy.2.2 hy.2.1,
      fun ht => h.normal_formula ht hd' hy.2.2 hy.2.1⟩

theorem pos_smooth : ContDiff ℝ ∞ (pos (d := d)) := WithLp.contDiff_ofLp.fst
theorem vel_smooth : ContDiff ℝ ∞ (vel (d := d)) := WithLp.contDiff_ofLp.snd

theorem ray_smooth : ContDiff ℝ ∞ (fun w : State d × ℝ => ray w.1 w.2) :=
  (pos_smooth.comp contDiff_fst).add (contDiff_snd.smul (vel_smooth.comp contDiff_fst))

theorem time_invertible {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × ℝ → ℝ} {a : X} {b m : ℝ} (hd : DifferentiableAt ℝ F (a,b))
    (hm : HasDerivAt (fun s => F (a,s)) m b) (hn : m ≠ 0) :
    (fderiv ℝ F (a,b) ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible := by
  have hc := hd.hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
  have he : fderiv ℝ F (a,b) (0,1) = m := hc.unique hm
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 m hn),?_⟩
  apply ContinuousLinearMap.ext
  intro r
  have hr : ((0,r) : X × ℝ) = r • ((0,1) : X × ℝ) := by simp
  change _ = fderiv ℝ F (a,b) (0,r)
  rw [hr, map_smul, he]
  rfl

theorem implicit_hit (h : Domain ∞ Ω) (ht : ray z t ∈ frontier Ω)
    (hn : ⟪normal Ω (ray z t), vel z⟫ ≠ 0) :
    ∃ τ : State d → ℝ, τ z = t ∧ ContDiffAt ℝ ∞ τ z ∧
      ∀ᶠ w in 𝓝 (z,t), ray w.1 w.2 ∈ frontier Ω ↔ τ w.1 = w.2 := by
  obtain ⟨f,h0,he,hf⟩ := h.local_frontier ht
  rw [he] at hn
  let F := fun w : State d × ℝ => f (ray w.1 w.2)
  have hd : ContDiffAt ℝ ∞ F (z,t) := hf.self_of_nhds.1.comp (z,t) ray_smooth.contDiffAt
  have hline : HasDerivAt (fun s => ray z s) (vel z) t := by
    simpa only [ray, one_smul] using! ((hasDerivAt_id' t).smul_const (vel z)).const_add (pos z)
  have hm : HasDerivAt (fun s => F (z,s)) ⟪gradient f (ray z t), vel z⟫ t :=
    (hf.self_of_nhds.1.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hi := time_invertible (hd.differentiableAt (by simp)) hm hn
  have hp : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hd.implicitFunction hp hi, hd.implicitFunction_apply_self hp hi,
    hd.contDiffAt_implicitFunction hp hi, ?_⟩
  filter_upwards [hd.eventually_apply_eq_iff_implicitFunction hp hi,
    (ray_smooth.continuous.tendsto (z,t)).eventually hf] with w hw hw'
  rw [hw'.2.2.1, ← hw, show F (z,t) = 0 from h0]

end Ivrii
