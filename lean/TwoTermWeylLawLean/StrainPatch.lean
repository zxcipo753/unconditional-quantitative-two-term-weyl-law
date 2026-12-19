module
public import TwoTermWeylLawLean.StrainLine

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem line_bound (hΩ : Domain Ω) (u : bulk Ω)
    (ho : IsOpen U) (hs : U ⊆ Ω) {i j : Fin d} {c b t : ℝ} (ht : 0 < t)
    (hin : ∀ s ∈ Ioc 0 t, ∀ x ∈ closure U, x + s • (c • axis i + b • axis j) ∈ Ω)
    {v : Space Ω} (hv : ∀ᵐ x ∂dx Ω, x ∈ (fun z => z + t • (c • axis i + b • axis j)) '' closure U →
      v x = inc Ω u x) :
    (∫ x in U, ‖inc Ω u x‖^2) ≤ (‖v‖ + ‖(c:ℂ) • u.val (some i) + (b:ℂ) • u.val (some j)‖ * t)^2 := by
  have hb := hΩ.2.2.2.1.subset hs
  have hf : MemLp (inc Ω u) 2 (dx U) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hs le_rfl)
  apply probe_bound ho hb hf (by positivity)
  intro φ hφ hφs
  let e := (c • axis i + b • axis j)
  let F := fun s => act (inc Ω u) (shift φ e s)
  have hc : HasCompactSupport φ := (hb.subset hφs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport φ) subset_closure
  have hd (s) (h : s ∈ Icc 0 t) :
      HasDerivAt F (⟪test Ω (shift φ e s),(c:ℂ) • u.val (some i) + (b:ℂ) • u.val (some j)⟫) s := by
    apply line_deriv hΩ u hφ hc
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
  let g := (c:ℂ) • u.val (some i) + (b:ℂ) • u.val (some j)
  have he (s : ℝ) (h : s ∈ Icc 0 t) : ‖deriv F s‖ ≤ ‖test U φ‖ * ‖g‖ := by
    rw [(hd s h).deriv]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (shift_norm hΩ ho hb hφ hφs e s) (norm_nonneg _))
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
  change _ ≤ (‖v‖ + ‖g‖ * t) * _
  linarith [norm_sub_norm_le (F 0) (F t),norm_sub_rev (F 0) (F t)]

end Weyl.Strain
