module

public import TwoTermWeylLawLean.BulkInward
public import TwoTermWeylLawLean.BulkTranslate
public import TwoTermWeylLawLean.BulkInterior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω U : Set (V d)}

theorem patch_bound (hΩ : Domain Ω) (u : bulk Ω)
    (ho : IsOpen U) (hs : U ⊆ Ω) {i : Fin d} {c t : ℝ} (ht : 0 < t)
    (hin : ∀ s ∈ Ioc 0 t, ∀ x ∈ closure U, x + s • c • axis i ∈ Ω)
    {v : Space Ω} (hv : ∀ᵐ x ∂dx Ω, x ∈ (fun z => z + t • c • axis i) '' closure U →
      v x = inc Ω u x) :
    (∫ x in U, ‖inc Ω u x‖^2) ≤ (‖v‖ + ‖c‖ * ‖u‖ * t)^2 := by
  have hb := hΩ.2.2.2.1.subset hs
  have hf : MemLp (inc Ω u) 2 (dx U) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hs le_rfl)
  apply probe_bound ho hb hf (by positivity)
  intro φ hφ hφs
  let e := c • axis i
  let F := fun s => act (inc Ω u) (shift φ e s)
  have hc : HasCompactSupport φ := (hb.subset hφs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport φ) subset_closure
  have hd (s) (h : s ∈ Icc 0 t) :
      HasDerivAt F (c • ⟪test Ω (shift φ e s),u.val (some i)⟫) s := by
    apply shift_deriv hΩ u hφ hc
    intro x hx
    change φ (x - s • e) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have hh' : x - s • e ∈ U := hφs hh
    apply outside_frontier hΩ.2.2.1 hx
    rcases h.1.eq_or_lt with he | he
    · apply hs
      simpa [← he] using hh'
    · simpa [e] using hin s ⟨he,h.2⟩ _ (subset_closure hh')
  have he (s : ℝ) (h : s ∈ Icc 0 t) : ‖deriv F s‖ ≤ ‖c‖ * (‖test U φ‖ * ‖u‖) := by
    rw [(hd s h).deriv,norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (shift_norm hΩ ho hb hφ hφs e s) (PiLp.norm_apply_le u.val (some i))
        (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  have hl := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun s h => (hd s h).differentiableAt) he (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  rw [sub_zero,Real.norm_of_nonneg ht.le] at hl
  have h0 : (∫ x in U, inc Ω u x * φ x) = F 0 := by
    change _ = ∫ x in Ω, inc Ω u x * φ (x - (0:ℝ) • e)
    simp only [zero_smul,sub_zero]
    rw [← Measure.restrict_restrict_of_subset hs]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (mt (@hφs x) hx)]
  have h1 : F t = ⟪test Ω (shift φ e t),v⟫ := by
    rw [test_eq (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (shift_diff hφ e t).continuous)]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    by_cases h : x - t • e ∈ U
    · rw [hx ⟨_,subset_closure h,sub_add_cancel _ _⟩]
    · simp [shift,image_eq_zero_of_notMem_tsupport (mt (@hφs _) h)]
  have hn : ‖F t‖ ≤ ‖test U φ‖ * ‖v‖ := by
    rw [h1]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (shift_norm hΩ ho hb hφ hφs e t) (norm_nonneg _))
  rw [h0]
  linarith [norm_sub_norm_le (F 0) (F t),norm_sub_rev (F 0) (F t)]

theorem patch_limit (hΩ : Domain Ω) [CompleteSpace (bulk Ω)] (u : ℕ → bulk Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : bulk Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0))
    {y : V d} (hy : y ∈ closure Ω) :
    ∃ U ∈ 𝓝[Ω] y, U ⊆ Ω ∧ Tendsto (fun n => ∫ x in U, ‖inc Ω (u n) x‖^2) atTop (𝓝 0) := by
  obtain ⟨i,c,r,U,ho,hs,hn,hr,hi⟩ := inward hΩ hy
  refine ⟨U,hn,hs,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hl : Tendsto (fun t : ℝ => (‖c‖ * 2 * t)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous fun t : ℝ => (‖c‖ * 2 * t)^2 by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 r from Ioc_mem_nhdsGT hr).and (hl.eventually (gt_mem_nhds hε))).exists
  let K := (fun z => z + t • c • axis i) '' closure U
  have hk : IsCompact K := (hΩ.2.2.2.1.subset hs).isCompact_closure.image (by fun_prop)
  have hk' : K ⊆ Ω := image_subset_iff.mpr (fun x hx => hi t ht x hx)
  obtain ⟨L,hL,hL'⟩ := interior_limit hΩ u hu hw hk hk'
  have hl' := (hL'.add_const (‖c‖ * 2 * t)).pow 2
  rw [zero_add] at hl'
  filter_upwards [hl'.eventually (gt_mem_nhds he)] with n hn'
  rw [dist_zero_right,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  refine (patch_bound hΩ (u n) ho hs (i := i) (c := c) ht.1
    (fun s h => hi s ⟨h.1,h.2.trans ht.2⟩) (v := incl Ω (L (u n))) (hL (u n))).trans_lt ?_
  refine lt_of_le_of_lt ?_ hn'
  have := ht.1
  gcongr
  exact hu n

end Weyl.Boundary
