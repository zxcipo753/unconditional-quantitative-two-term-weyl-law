module

public import TwoTermWeylLawLean.WeakGradient

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Plate
open Dirichlet Boundary

variable {d : ℕ} {Ω U : Set (V d)} {f : Func d}

/- The inward translation argument for the maximal gradient domain.
Only zero-boundary tests are used, even when localizing on a patch
whose closure touches the boundary. -/
theorem weak_test (u : weak Ω) (i : Fin d) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (hz : ∀ x ∈ frontier Ω, φ x = 0) :
    ⟪test Ω φ,u.val (some i)⟫ + ⟪test Ω (partialAt i φ),value Ω u⟫ = 0 :=
  u.property i φ hφ hz

theorem localize_weak (hΩ : Domain Ω) {k : Func d} (hk : ContDiff ℝ ∞ k)
    (hz : ∀ x ∈ frontier Ω, k x = 0) :
    ∃ L : weak Ω →L[ℂ] graph Ω, ∀ u, ⇑(incl Ω (L u)) =ᵐ[dx Ω] k * ⇑(value Ω u) := by
  obtain ⟨M,hM⟩ := mul_op hΩ hk.continuous
  choose N hN using fun i => mul_op hΩ (smooth_partial hk i).continuous
  let B : Option (Fin d) → weak Ω →L[ℂ] Space Ω
    | none => M.comp (value Ω)
    | some i => (M.comp ((PiLp.proj 2 _ (some i)).comp (weak Ω).subtypeL)) +
        (N i).comp (value Ω)
  let L : weak Ω →L[ℂ] Data Ω :=
    { toFun := fun u => WithLp.toLp 2 fun j => B j u
      map_add' := by intro u v; ext1 j; exact map_add (B j) u v
      map_smul' := by intro a u; ext1 j; exact map_smul (B j) a u
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (B j).continuous) }
  have hl (u : weak Ω) : L u ∈ graph Ω := by
    intro i φ hφ
    let v := u.val (some i)
    let w := value Ω u
    have hh := weak_test u i (φ := k * φ) (hk.mul hφ) (fun x hx => by simp [hz x hx])
    have he {g : Func d} (hg : ContDiff ℝ ∞ g) := bounded_memLp hΩ.2.2.1
      hΩ.2.2.2.1 hg.continuous
    have ht : partialAt i (k * φ) = k * partialAt i φ + partialAt i k * φ := by
      ext x
      rw [partialAt,((hk.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
      change k x * partialAt i φ x + φ x * partialAt i k x = _
      simp [mul_comm]
    rw [test_eq (φ := k * φ) (he (hk.mul hφ)),ht,test_eq (φ := k * partialAt i φ + partialAt i k * φ) (he ((hk.mul (smooth_partial hφ i)).add
      ((smooth_partial hk i).mul hφ)))] at hh
    change ⟪test Ω φ,M v + N i w⟫ + ⟪test Ω (partialAt i φ),M w⟫ = _
    have ha : Integrable (fun x => (M v + N i w) x * φ x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he hφ)
    have hb : Integrable (fun x => M w x * partialAt i φ x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (smooth_partial hφ i))
    have hc : Integrable (fun x => u.val (some i) x * (k*φ) x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (hk.mul hφ))
    have hd : Integrable (fun x => value Ω u x *
        (k * partialAt i φ + partialAt i k * φ) x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he ((hk.mul (smooth_partial hφ i)).add
        ((smooth_partial hk i).mul hφ)))
    rw [← integral_add hc hd] at hh
    rw [test_eq (he hφ),test_eq (he (smooth_partial hφ i)),← integral_add ha hb,← hh]
    apply integral_congr_ae
    filter_upwards [hM v,hN i w,hM w,Lp.coeFn_add (M v) (N i w)] with x hv hn hw hadd
    rw [hadd,Pi.add_apply,hv,hn,hw]
    simp only [v,w,Pi.mul_apply,Pi.add_apply]
    ring
  exact ⟨L.codRestrict _ hl,fun u => hM (value Ω u)⟩

theorem interior_weak (hΩ : Domain Ω) [CompleteSpace (weak Ω)] (u : ℕ → weak Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : weak Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0))
    {K : Set (V d)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ L : weak Ω →L[ℂ] graph Ω,
      (∀ v : weak Ω, ∀ᵐ x ∂dx Ω, x ∈ K → incl Ω (L v) x = value Ω v x) ∧
      Tendsto (fun n => ‖incl Ω (L (u n))‖) atTop (𝓝 0) := by
  obtain ⟨k,hk',_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hΩ.2.2.1 hk.isClosed hs
  obtain ⟨L,hL⟩ := localize_weak hΩ (Complex.ofRealCLM.contDiff.comp hk') (by
    intro x hx
    have hh : x ∉ Function.support k := by rw [he]; exact outside_frontier hΩ.2.2.1 hx
    simp [Function.notMem_support.mp hh])
  refine ⟨L,fun v => ?_,?_⟩
  · filter_upwards [hL v] with x hx h
    simp [hx,(h1 x).mp h]
  let a : ℂ := (1 + ‖L‖ : ℝ)
  have ha : ‖a‖ = 1 + ‖L‖ := by rw [show a = _ from rfl,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hp : 0 < ‖a‖ := by rw [ha]; positivity
  have ht := strong_of_weak hΩ.2.2.1 hΩ.2.2.2.1 (fun j => a⁻¹ • L (u j))
    (fun j => by
      rw [norm_smul,norm_inv,inv_mul_le_iff₀ hp,ha]
      exact (L.le_opNorm _).trans (by nlinarith [hu j,norm_nonneg L]))
    (fun z => by
      have ht := (hw (L.adjoint z)).const_mul a⁻¹
      rw [mul_zero] at ht
      exact ht.congr' (Eventually.of_forall fun j => by
        change a⁻¹ * ⟪L.adjoint z,u j⟫ = ⟪z,a⁻¹ • L (u j)⟫
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact (inner_smul_right z (L (u j)) a⁻¹).symm))
  have ht' := ht.norm.const_mul ‖a‖
  simpa only [map_smul,norm_smul,norm_inv,← mul_assoc,mul_inv_cancel₀ hp.ne',
    one_mul,norm_zero,mul_zero] using ht'

variable {φ : Func d}

theorem weak_shift (hΩ : Domain Ω) (u : weak Ω) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Fin d) (c t : ℝ)
    (hz : ∀ x ∈ frontier Ω, shift φ (c • axis i) t x = 0) :
    HasDerivAt (fun s => act (value Ω u) (shift φ (c • axis i) s))
      (c • ⟪test Ω (shift φ (c • axis i) t),u.val (some i)⟫) t := by
  let e := c • axis i
  let v := value Ω u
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
  have hh := weak_test u i (shift_diff hφ e t) hz
  have hj : (∫ x, D t x ∂dx Ω) = c • ⟪test Ω (shift φ e t),u.val (some i)⟫ := by
    rw [eq_neg_of_add_eq_zero_left hh,test_eq (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (smooth_partial (shift_diff hφ e t) i).continuous),smul_neg,← neg_smul,
      ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_smul_comm _ _ _
  rw [hj] at ht
  exact ht

theorem weak_patch_bound (hΩ : Domain Ω) (u : weak Ω)
    (ho : IsOpen U) (hs : U ⊆ Ω) {i : Fin d} {c t : ℝ} (ht : 0 < t)
    (hin : ∀ s ∈ Ioc 0 t, ∀ x ∈ closure U, x + s • c • axis i ∈ Ω)
    {v : Space Ω} (hv : ∀ᵐ x ∂dx Ω, x ∈ (fun z => z + t • c • axis i) '' closure U →
      v x = value Ω u x) :
    (∫ x in U, ‖value Ω u x‖^2) ≤ (‖v‖ + ‖c‖ * ‖u‖ * t)^2 := by
  have hb := hΩ.2.2.2.1.subset hs
  have hf : MemLp (value Ω u) 2 (dx U) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hs le_rfl)
  apply probe_bound ho hb hf (by positivity)
  intro φ hφ hφs
  let e := c • axis i
  let F := fun s => act (value Ω u) (shift φ e s)
  have hc : HasCompactSupport φ := (hb.subset hφs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport φ) subset_closure
  have hd (s) (h : s ∈ Icc 0 t) :
      HasDerivAt F (c • ⟪test Ω (shift φ e s),u.val (some i)⟫) s := by
    apply weak_shift hΩ u hφ hc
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
  have h0 : (∫ x in U, value Ω u x * φ x) = F 0 := by
    change _ = ∫ x in Ω, value Ω u x * φ (x - (0:ℝ) • e)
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

theorem weak_patch_limit (hΩ : Domain Ω) [CompleteSpace (weak Ω)] (u : ℕ → weak Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : weak Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0))
    {y : V d} (hy : y ∈ closure Ω) :
    ∃ U ∈ 𝓝[Ω] y, U ⊆ Ω ∧ Tendsto (fun n => ∫ x in U, ‖value Ω (u n) x‖^2) atTop (𝓝 0) := by
  obtain ⟨i,c,r,U,ho,hs,hn,hr,hi⟩ := inward hΩ hy
  refine ⟨U,hn,hs,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hl : Tendsto (fun t : ℝ => (‖c‖ * 2 * t)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous fun t : ℝ => (‖c‖ * 2 * t)^2 by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 r from Ioc_mem_nhdsGT hr).and (hl.eventually (gt_mem_nhds hε))).exists
  let K := (fun z => z + t • c • axis i) '' closure U
  have hk : IsCompact K := (hΩ.2.2.2.1.subset hs).isCompact_closure.image (by fun_prop)
  have hk' : K ⊆ Ω := image_subset_iff.mpr (fun x hx => hi t ht x hx)
  obtain ⟨L,hL,hL'⟩ := interior_weak hΩ u hu hw hk hk'
  have hl' := (hL'.add_const (‖c‖ * 2 * t)).pow 2
  rw [zero_add] at hl'
  filter_upwards [hl'.eventually (gt_mem_nhds he)] with n hn'
  rw [dist_zero_right,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  refine (weak_patch_bound hΩ (u n) ho hs (i := i) (c := c) ht.1
    (fun s h => hi s ⟨h.1,h.2.trans ht.2⟩) (v := incl Ω (L (u n))) (hL (u n))).trans_lt ?_
  refine lt_of_le_of_lt ?_ hn'
  have := ht.1
  gcongr
  exact hu n

theorem weak_limit (hΩ : Domain Ω) [CompleteSpace (weak Ω)] (u : ℕ → weak Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : weak Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0)) :
    Tendsto (fun n => value Ω (u n)) atTop (𝓝 0) := by
  let f := fun n x => ‖value Ω (u n) x‖^2
  have hi (n) : Integrable (f n) (dx Ω) := (Lp.memLp _).norm.integrable_sq
  let P := fun S : Set (V d) => Tendsto (fun n => ∫ x in S, f n x ∂dx Ω) atTop (𝓝 0)
  have hm {S T} (hs : S ⊆ T) (h : P T) : P S :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n =>
        integral_mono_measure (Measure.restrict_mono hs le_rfl)
          (Eventually.of_forall fun _ => sq_nonneg _) (hi n).restrict)
  have ha : P (closure Ω) := by
    refine hΩ.2.2.2.1.isCompact_closure.induction_on (p := P) ?_
      (fun _ _ h g => hm h g) ?_ ?_
    · simp [P]
    · intro S T hS hT
      have h := hS.add hT
      rw [zero_add] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      rw [← integral_add_measure (hi n).restrict (hi n).restrict]
      exact integral_mono_measure (Measure.restrict_union_le _ _)
        (Eventually.of_forall fun _ => sq_nonneg _) ((hi n).restrict.add_measure (hi n).restrict)
    · intro y hy
      obtain ⟨U,hU,hsub,h⟩ := weak_patch_limit hΩ u hu hw hy
      obtain ⟨V,hV,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
      refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,?_⟩
      unfold P dx
      simp only [Measure.restrict_restrict' hΩ.2.2.1.measurableSet]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      exact setIntegral_mono_set (by
        exact (hi n).mono_measure (Measure.restrict_mono hsub le_rfl))
        (Eventually.of_forall fun _ => sq_nonneg _) h'.eventuallySubset
  unfold P at ha
  have he (n) : (∫ x in closure Ω, f n x ∂dx Ω) = ‖value Ω (u n)‖^2 := by
    have hme : (dx Ω).restrict (closure Ω) = dx Ω := by
      unfold dx
      rw [Measure.restrict_restrict' hΩ.2.2.1.measurableSet,inter_eq_right.mpr subset_closure]
    rw [hme]
    exact L2_sq _
  simp_rw [he] at ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using ha.sqrt

/-- Rellich compactness in the maximal gradient graph. -/
theorem compact_value (hΩ : Domain Ω) : IsCompactOperator (value Ω) := by
  have := finite_dx hΩ.2.2.2.1
  have := (weak_closed Ω).completeSpace_coe
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Space Ω) := by infer_instance
  have : SecondCountableTopology (Data Ω) := by infer_instance
  have : SecondCountableTopology (weak Ω) := by infer_instance
  apply (isCompactOperator_iff_image_closedBall_subset_compact _ one_pos).mpr
  refine ⟨_,isCompact_iff_isSeqCompact.mpr ?_,Subset.rfl⟩
  intro x hx
  choose u hu he using hx
  have hu' (n : ℕ) : ‖u n‖ ≤ 1 := by simpa using hu n
  obtain ⟨v,hv,k,hk,h⟩ := weak_subseq hu'
  refine ⟨value Ω v,⟨v,by simpa using hv,rfl⟩,k,hk,?_⟩
  have hs : Tendsto (fun n => value Ω (u (k n) - v)) atTop (𝓝 0) := by
    apply weak_limit hΩ
    · intro n
      exact (norm_sub_le _ _).trans (by linarith [hu' (k n)])
    · intro z
      simpa only [inner_sub_right,sub_self] using (h z).sub_const ⟪z,v⟫
  have he' (n : ℕ) : value Ω (u n) = x n := he n
  simp only [map_sub,he'] at hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Function.comp_def] using hs.norm)

end Weyl.Plate
