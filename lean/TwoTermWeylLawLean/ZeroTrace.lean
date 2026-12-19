module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal NNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {f : Func d}

/-- A zero trace prevents a discontinuity of the extension even if the
open set has several components. -/
theorem zero_extension_lip (hb : Bornology.IsBounded Ω)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ y ∈ frontier Ω, f y = 0) :
    ∃ C, LipschitzWith C (Ω.indicator f) := by
  obtain ⟨r, hr⟩ := hb.closure.subset_closedBall 0
  obtain ⟨C,hC⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : V d) r) (isCompact_closedBall _ _)
  have hi : ∀ x ∈ Ω, ∀ y ∉ Ω, dist (f x) 0 ≤ (C : ℝ) * dist x y := by
    intro x hx y hy
    obtain ⟨z,hz',hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
      (by rintro he; exact hy (he.symm ▸ mem_univ _))
    rw [← hz z hz']
    refine (hC.dist_le_mul x (hr (subset_closure hx)) z (hr hz'.1)).trans ?_
    rw [← hd]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (show y ∈ Ωᶜ from hy)) C.coe_nonneg
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      exact hC.dist_le_mul x (hr (subset_closure hx)) y (hr (subset_closure hy))
    · rw [indicator_of_notMem hy]
      exact hi x hx y hy
  · rw [indicator_of_notMem hx]
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy,dist_comm,dist_comm x]
      exact hi y hy x hx
    · rw [indicator_of_notMem hy, dist_self]
      positivity

/-- Translation invariance, with a compact majorant for the difference
quotients. This argument works directly with complex test functions. -/
theorem integral_direction (g : Func d) (v : V d) {C : ℝ≥0}
    (hf : LipschitzWith C f) (hc : HasCompactSupport f)
    (hd : ∀ᵐ x ∂volume, HasLineDerivAt ℝ f (g x) x v) :
    (∫ x, g x) = 0 := by
  let K := cthickening ‖v‖ (tsupport f)
  have hK : IsCompact K := IsCompact.cthickening hc
  have ht : Tendsto (fun t : ℝ => ∫ x, t⁻¹ • (f (x + t • v) - f x))
      (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun _ => (C : ℝ) * ‖v‖))
    · filter_upwards with t
      have he := hf.continuous
      exact (show Continuous (fun x => t⁻¹ • (f (x + t • v) - f x)) by
        exact (continuous_const (y := t⁻¹)).smul ((he.comp (continuous_id.add (continuous_const (y := t • v)))).sub he)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have hp : 0 < t := ht.1
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
        refine (mul_le_mul_of_nonneg_left (hf.norm_sub_le (x + t • v) x)
          (inv_pos.mpr hp).le).trans ?_
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        apply le_of_eq
        field_simp
      · have h0 : f x = 0 := by
          by_contra h
          exact hx (self_subset_cthickening _ (subset_tsupport f h))
        have h1 : f (x + t • v) = 0 := by
          by_contra h
          apply hx
          apply mem_cthickening_of_dist_le x (x + t • v) _ _ (subset_tsupport f h)
          rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        simp [h0,h1,hx]
    · rw [integrable_indicator_iff hK.measurableSet]
      exact ContinuousOn.integrableOn_compact hK continuousOn_const
    · exact hd.mono fun _ hx => hx.tendsto_slope_zero_right
  have hi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  refine tendsto_nhds_unique ht ?_
  have he : ∀ t : ℝ, (∫ x, t⁻¹ • (f (x + t • v) - f x)) = 0 := by
    intro t
    rw [integral_smul,integral_sub (hi.comp_add_right _) hi,integral_add_right_eq_self,
      sub_self,smul_zero]
  simp only [he]
  exact tendsto_const_nhds

theorem integral_deriv_zero (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : volume (frontier Ω) = 0) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y ∈ frontier Ω, f y = 0) (v : V d) :
    (∫ x, fderiv ℝ f x v ∂dx Ω) = 0 := by
  obtain ⟨C,hC⟩ := zero_extension_lip hb hf hz
  have hc : HasCompactSupport (Ω.indicator f) :=
    HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
      (support_indicator_subset.trans subset_closure)
  unfold dx
  rw [← integral_indicator ho.measurableSet]
  apply integral_direction _ v hC hc
  filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier Ω from ae_iff.mpr (by simpa using hn)] with x hx
  by_cases hy : x ∈ Ω
  · rw [indicator_of_mem hy]
    have he : Ω.indicator f =ᶠ[𝓝 x] f :=
      (ho.eventually_mem hy).mono fun _ hm => indicator_of_mem hm _
    exact (he.hasFDerivAt_iff.mpr ((hf.differentiable (by simp) x).hasFDerivAt)).hasLineDerivAt v
  · rw [indicator_of_notMem hy]
    have he : Ω.indicator f =ᶠ[𝓝 x] (fun _ => 0) := by
      have hn' : x ∉ closure Ω := fun h => hx ⟨h,fun he => hy (interior_subset he)⟩
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hn'] with y hy'
      exact indicator_of_notMem (fun h => hy' (subset_closure h)) _
    exact (he.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℂ) x)).hasLineDerivAt v

def partialAt (i : Fin d) (f : Func d) : Func d := fun x => fderiv ℝ f x (axis i)

theorem smooth_partial (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialAt i f) :=
  (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

theorem bounded_memLp (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : Continuous f) : MemLp f 2 (dx Ω) := by
  have hvol : volume Ω ≠ (⊤ : ℝ≥0∞) := ((measure_mono (subset_closure : Ω ⊆ closure Ω)).trans_lt
    hb.isCompact_closure.measure_lt_top).ne
  have : IsFiniteMeasure (dx Ω) := isFiniteMeasure_restrict.mpr hvol
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  exact (ae_restrict_mem ho.measurableSet).mono fun x hx => hC x (subset_closure hx)

def smoothField (f : Func d) : Field d := ⟨f,fun i => partialAt i f,0⟩

theorem smooth_essential (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : volume (frontier Ω) = 0) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y ∈ frontier Ω, f y = 0) :
    Essential Ω (frontier Ω) (smoothField f) := by
  refine ⟨⟨bounded_memLp ho hb hf.continuous,MemLp.zero,?_⟩, Eventually.of_forall fun _ => rfl⟩
  intro i
  refine ⟨bounded_memLp ho hb (smooth_partial hf i).continuous,?_⟩
  intro φ hφ
  have hd := integral_deriv_zero ho hb hn (hf.mul hφ) (fun y hy => by simp [hz y hy]) (axis i)
  simp only [smoothField,Pi.zero_apply,zero_mul,integral_zero]
  refine Eq.trans ?_ hd
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hu := (hf.differentiable (by simp) x).hasFDerivAt
  have hv := (hφ.differentiable (by simp) x).hasFDerivAt
  change partialAt i f x * φ x + f x * fderiv ℝ φ x (axis i) = fderiv ℝ (f * φ) x (axis i)
  rw [(hu.mul hv).fderiv]
  change partialAt i f x * φ x + f x * partialAt i φ x =
    f x * partialAt i φ x + φ x * partialAt i f x
  ring

end Weyl

