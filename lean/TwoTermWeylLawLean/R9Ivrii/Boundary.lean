module
public import TwoTermWeylLawLean.R9Ivrii.Collision
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! ## Intrinsic normal and dimension of a smooth boundary

The normal was selected pointwise. We prove it agrees with the normalized
gradient of *every* local defining function, so the selection is smooth
along the boundary. -/

public section
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {x : E d} {f : E d → ℝ}

theorem boundary_zero (ho : IsOpen Ω) (hx : x ∈ frontier Ω) (hf : ContinuousAt f x)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < f y) : f x = 0 := by
  rw [ho.frontier_eq] at hx
  refine le_antisymm (le_of_not_gt (fun h => hx.2 (hs.self_of_nhds.mpr h))) ?_
  by_contra! he
  obtain ⟨y, ⟨hy, hy'⟩, hym⟩ := (mem_closure_iff_nhds.mp hx.1) _
    (inter_mem hs (hf (gt_mem_nhds he)))
  exact (not_lt_of_ge (le_of_lt hy')) (hy.mp hym)

theorem slope_in_direction (hf : DifferentiableAt ℝ f x) (hz : f x = 0) (v : E d) :
    Tendsto (fun t : ℝ => t⁻¹ * f (x + t • v)) (𝓝[>] 0) (𝓝 ⟪gradient f x, v⟫) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, hz, sub_zero,
    smul_eq_mul, toDual_apply_apply] using hd.tendsto_slope_zero_right

theorem line_tendsto (x v : E d) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  simpa using! ((continuous_const.add (continuous_id'.smul continuous_const) :
    Continuous (fun t : ℝ => x + t • v)).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto

theorem Domain.enters (h : Domain ∞ Ω) (hx : x ∈ frontier Ω) {v : E d}
    (hv : 0 < ⟪normal Ω x, v⟫) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω := by
  obtain ⟨g, hg, hc, he⟩ := h.definer hx
  rw [he] at hv
  have hs := slope_in_direction (hc.differentiableAt one_ne_zero) hg.1 v
  filter_upwards [self_mem_nhdsWithin, (line_tendsto x v).eventually hg.2.2,
      hs.eventually (lt_mem_nhds hv)] with t ht hgt hpos
  exact hgt.mpr (pos_of_mul_pos_right hpos (inv_nonneg.mpr (le_of_lt ht)))

theorem Domain.normal_formula (h : Domain ∞ Ω) (hx : x ∈ frontier Ω)
    (hf : DifferentiableAt ℝ f x) (hs : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < f y)
    (hn : gradient f x ≠ 0) :
    normal Ω x = ‖gradient f x‖⁻¹ • gradient f x := by
  let n := normal Ω x
  let m := gradient f x
  have hn1 : ‖n‖ = 1 := h.normal_unit hx
  have hm : 0 < ‖m‖ := norm_pos_iff.mpr hn
  have he : ‖m‖ • n = m := by
    by_contra hne
    have hlt : ⟪n,m⟫ < ‖m‖ := by
      simpa only [hn1, one_mul, one_smul] using
        ((inner_lt_norm_mul_iff_real (x := n) (y := m)).mpr (by simpa only [hn1, one_smul] using hne))
    let v := ‖m‖ • n - m
    have hv : 0 < ⟪n, v⟫ := by
      change 0 < ⟪n, ‖m‖ • n - m⟫
      rw [inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn1]
      linarith
    have hlim := slope_in_direction hf (boundary_zero h.1 hx hf.continuousAt hs) v
    have hge : 0 ≤ ⟪m, v⟫ := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, h.enters hx hv,
        (line_tendsto x v).eventually hs] with t ht hi hiff
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (hiff.mp hi).le
    change 0 ≤ ⟪m, ‖m‖ • n - m⟫ at hge
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm n m] at hge
    nlinarith [mul_lt_mul_of_pos_left hlt hm]
  exact (inv_smul_eq_iff₀ hm.ne').mpr he.symm |>.symm

theorem gradient_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (gradient f) x := by
  have he : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact (toDual ℝ (E d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x he

theorem Domain.local_definer (h : Domain ∞ Ω) (hx : x ∈ frontier Ω) :
    ∃ f, Defines Ω x f ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧
      gradient f y ≠ 0 ∧ (∀ᶠ w in 𝓝 y, w ∈ Ω ↔ 0 < f w) := by
  obtain ⟨f, hf, U, hu, hd⟩ := h.2.2.2 x hx
  have hn : gradient f x ≠ 0 := norm_ne_zero_iff.mp (by rw [hf.2.1]; exact one_ne_zero)
  refine ⟨f, hf, ?_⟩
  filter_upwards [interior_mem_nhds.mpr hu,
    (gradient_smooth (hd.contDiffAt hu)).continuousAt.eventually_ne hn,
    eventually_eventually_nhds.mpr hf.2.2] with y hy hy' hys
  exact ⟨hd.contDiffAt (mem_interior_iff_mem_nhds.mp hy), hy', hys⟩

theorem Domain.normal_differentiable (h : Domain ∞ Ω) :
    DifferentiableOn ℝ (normal Ω) (frontier Ω) := by
  intro x hx
  obtain ⟨f, _, hh⟩ := h.local_definer hx
  have hn := hh.self_of_nhds.2.1
  have hg := gradient_smooth hh.self_of_nhds.1
  have hc : ContDiffAt ℝ ∞ (fun y => ‖gradient f y‖⁻¹ • gradient f y) x :=
    ((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg
  apply (hc.differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds hh, self_mem_nhdsWithin] with y hy hy'
  exact h.normal_formula hy' (hy.1.differentiableAt (by simp)) hy.2.2 hy.2.1

theorem Domain.boundary_bounds (h : Domain ∞ Ω) :
    DimensionBounds (d-1) (frontier Ω) := by
  apply DimensionBounds.of_local
  intro x hx
  obtain ⟨f, _, hh⟩ := h.local_definer hx
  obtain ⟨U, hu, hU⟩ := eventually_iff_exists_mem.mp hh
  refine ⟨frontier Ω ∩ U, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hu), ?_⟩
  have hr : d - 1 = Module.finrank ℝ (E d) - 1 := by rw [finrank_euclideanSpace_fin]
  rw [hr]
  apply regular_zero_bounds (f := f)
  · rintro y ⟨hy, hy'⟩
    exact boundary_zero h.1 hy (hU y hy').1.continuousAt (hU y hy').2.2
  · rintro y ⟨_, hy⟩
    refine ⟨_, (hU y hy).1.hasStrictFDerivAt_fderiv (by simp), ?_⟩
    intro he
    exact (hU y hy).2.1 (by rw [gradient, he, map_zero])

end Ivrii
