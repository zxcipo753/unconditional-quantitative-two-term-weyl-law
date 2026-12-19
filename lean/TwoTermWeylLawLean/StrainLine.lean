module
public import TwoTermWeylLawLean.Upgrade58.InnerCut
public import TwoTermWeylLawLean.Upgrade58.InteriorBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem line_deriv (hΩ : Domain Ω) (u : bulk Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Fin d) (j : Fin d) (c b t : ℝ)
    (hz : ∀ x ∈ frontier Ω, shift φ (c • axis i + b • axis j) t x = 0) :
    HasDerivAt (fun s => act (inc Ω u) (shift φ (c • axis i + b • axis j) s))
      ⟪test Ω (shift φ (c • axis i + b • axis j) t),(c:ℂ) • u.val (some i) + (b:ℂ) • u.val (some j)⟫ t := by
  let e := c • axis i + b • axis j
  let v := inc Ω u
  let F := fun s x => v x * shift φ e s x
  let D := fun s x => v x * (-fderiv ℝ (shift φ e s) x e)
  have he (s : ℝ) (x) : fderiv ℝ (shift φ e s) x e = fderiv ℝ φ (x-s • e) e := by
    rw [show shift φ e s = φ ∘ fun z => id z - s • e from rfl,((hφ.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (s • e))).fderiv]
    rfl
  have hD (x : V d) (s : ℝ) : HasDerivAt (fun r => F r x) (D s x) s := by
    have hh : HasDerivAt (fun r : ℝ => x - r • e) (-e) s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_sub x
    unfold D
    rw [he,← map_neg]
    exact ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hh).const_mul _
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨A,hA⟩ := ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))).bounded_above_of_compact_support
    (hc.fderiv_apply ℝ e)
  have hi (s) : Integrable (F s) (dx Ω) := (Lp.memLp v).integrable_mul
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (shift_diff hφ e s).continuous)
  have hm : AEStronglyMeasurable (D t) (dx Ω) := (Lp.memLp v).aestronglyMeasurable.mul
    (((shift_diff hφ e t).continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))).neg.aestronglyMeasurable
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := D) (x₀ := t) (s := univ) (μ := dx Ω) (bound := fun x => ‖v x‖ * A)
    univ_mem (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t) hm
    (Eventually.of_forall fun x s _ => by
      rw [show D s x = _ from rfl,norm_mul,norm_neg,he]
      exact mul_le_mul_of_nonneg_left (hA _)
        (norm_nonneg _))
    (((Lp.memLp v).integrable (by norm_num)).norm.mul_const _)
    (Eventually.of_forall fun x s _ => hD x s)).2

  have hi' (k : Fin d) := bulk_test hΩ u k (shift_diff hφ e t) hz
  have hj (k : Fin d) : Integrable (fun x => v x * partialAt k (shift φ e t) x) (dx Ω) :=
    (Lp.memLp _).integrable_mul (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (smooth_partial (shift_diff hφ e t) k).continuous)
  have hv (k : Fin d) : ⟪test Ω (shift φ e t),u.val (some k)⟫ =
      -(∫ x, v x * partialAt k (shift φ e t) x ∂dx Ω) := by
    rw [eq_neg_of_add_eq_zero_left (hi' k),test_eq (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (smooth_partial (shift_diff hφ e t) k).continuous)]
  suffices ⟪test Ω (shift φ e t),(c:ℂ) • u.val (some i) + (b:ℂ) • u.val (some j)⟫ =
      ∫ x, D t x ∂dx Ω by rw [this]; exact ht
  rw [inner_add_right,inner_smul_right,inner_smul_right,hv,hv,
    ← integral_neg,← integral_neg,← integral_const_mul,← integral_const_mul,
    ← integral_add]
  apply integral_congr_ae
  filter_upwards with x
  simp only [D,partialAt,show e = c • axis i + b • axis j from rfl,
    map_add,map_smul,Complex.real_smul]
  ring
  · exact (hj i).neg.const_mul (c:ℂ)
  · exact (hj j).neg.const_mul (b:ℂ)

end Weyl.Strain
