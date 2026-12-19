module

public import TwoTermWeylLawLean.BulkDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω U : Set (V d)} {φ : Func d}

def shift (φ : Func d) (e : V d) (t : ℝ) (x : V d) := φ (x - t • e)

theorem shift_diff (hφ : ContDiff ℝ ∞ φ) (e : V d) (t : ℝ) :
    ContDiff ℝ ∞ (shift φ e t) := hφ.comp (contDiff_id.sub contDiff_const)

theorem shift_norm (hΩ : Domain Ω) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ U) (e : V d) (t : ℝ) :
    ‖test Ω (shift φ e t)‖ ≤ ‖test U φ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [test_norm (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (shift_diff hφ e t).continuous),
    test_norm (bounded_memLp ho hb hφ.continuous)]
  have hc : HasCompactSupport φ := (hb.subset hs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport φ) subset_closure
  have hh : Integrable (fun x => ‖φ x‖^2) :=
    (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hc (μ := volume)).norm.integrable_sq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
  have hi : Integrable (fun x => ‖shift φ e t x‖^2) := hh.comp_sub_right _
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => sq_nonneg _) hi).trans_eq ?_
  exact integral_sub_right_eq_self (fun x => ‖φ x‖ ^ 2) (t • e)

theorem shift_deriv (hΩ : Domain Ω) (u : bulk Ω) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Fin d) (c t : ℝ)
    (hz : ∀ x ∈ frontier Ω, shift φ (c • axis i) t x = 0) :
    HasDerivAt (fun s => act (inc Ω u) (shift φ (c • axis i) s))
      (c • ⟪test Ω (shift φ (c • axis i) t),u.val (some i)⟫) t := by
  let e := c • axis i
  let v := inc Ω u
  let F := fun s x => v x * shift φ e s x
  let D := fun s x => v x * (-c • partialAt i (shift φ e s) x)
  have he (s : ℝ) (x) : partialAt i (shift φ e s) x = partialAt i φ (x-s • e) := by
    rw [partialAt,show shift φ e s = φ ∘ fun z => id z - s • e from rfl,((hφ.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (s • e))).fderiv]
    rfl
  have hD (x : V d) (s : ℝ) : HasDerivAt (fun r => F r x) (D s x) s := by
    have hh : HasDerivAt (fun r : ℝ => x - r • e) (-e) s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_sub x
    unfold D
    rw [he,partialAt,← map_smul,neg_smul]
    exact ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hh).const_mul _
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨A,hA⟩ := (smooth_partial hφ i).continuous.bounded_above_of_compact_support
    (hc.fderiv_apply ℝ (axis i))
  have hi (s) : Integrable (F s) (dx Ω) := (Lp.memLp v).integrable_mul
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (shift_diff hφ e s).continuous)
  have hm : AEStronglyMeasurable (D t) (dx Ω) := (Lp.memLp v).aestronglyMeasurable.mul
    ((continuous_const (y := -c)).smul
      (smooth_partial (shift_diff hφ e t) i).continuous).aestronglyMeasurable
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := D) (x₀ := t) (s := univ) (μ := dx Ω) (bound := fun x => ‖v x‖ * (‖-c‖ * A))
    univ_mem (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t) hm
    (Eventually.of_forall fun x s _ => by
      rw [show D s x = _ from rfl,norm_mul,norm_smul,he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _))
        (norm_nonneg _))
    (((Lp.memLp v).integrable (by norm_num)).norm.mul_const _)
    (Eventually.of_forall fun x s _ => hD x s)).2
  have hh := bulk_test hΩ u i (shift_diff hφ e t) hz
  have hj : (∫ x, D t x ∂dx Ω) = c • ⟪test Ω (shift φ e t),u.val (some i)⟫ := by
    rw [eq_neg_of_add_eq_zero_left hh,test_eq (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (smooth_partial (shift_diff hφ e t) i).continuous),smul_neg,← neg_smul,
      ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_smul_comm _ _ _
  rw [hj] at ht
  exact ht

end Weyl.Boundary
