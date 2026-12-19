module

public import TwoTermWeylLawLean.DirichletGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

open scoped ComplexInnerProductSpace

theorem weak_subseq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {x : ℕ → H} (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ y : H, ‖y‖ ≤ 1 ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ z : H, Tendsto (fun n => ⟪z,x (k n)⟫) atTop (𝓝 ⟪z,y⟫) := by
  let T := InnerProductSpace.toDual ℂ H
  let f := fun n => StrongDual.toWeakDual (T (x n))
  have h : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ H) 1 := by
    intro n
    change T (x n) ∈ closedBall 0 1
    simpa using hx n
  obtain ⟨a,ha,k,hk,ht⟩ := WeakDual.isSeqCompact_closedBall ℂ H 0 1 h
  refine ⟨T.symm a.toStrongDual, ?_, k,hk,fun z => ?_⟩
  · simpa using (show a.toStrongDual ∈ closedBall 0 1 from ha)
  have ht' := WeakDual.tendsto_iff_forall_eval_tendsto.mp ht z
  change Tendsto (fun n => ⟪x (k n),z⟫) atTop (𝓝 (a.toStrongDual z)) at ht'
  rw [← InnerProductSpace.toDual_symm_apply] at ht'
  simpa only [Complex.star_def,inner_conj_symm] using ht'.star

theorem transform_graph (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : graph Ω)
    (i : Fin d) (ξ : V d) :
    transform Ω (u.val (some i)) ξ = -symbol ξ i * transform Ω (incl Ω u) ξ := by
  have h := graph_weak ho hb u i (phase_smooth ξ)
  simp_rw [phase_partial, mul_left_comm (incl Ω u _) (symbol ξ i)] at h
  rw [integral_const_mul] at h
  rw [transform_eq ho,transform_eq ho,neg_mul]
  exact eq_neg_of_add_eq_zero_left h

theorem transform_moment (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : graph Ω)
    (ξ : V d) :
    ‖ξ‖ ^ 2 * ‖transform Ω (incl Ω u) ξ‖ ^ 2 ≤
    ∑ i : Fin d, ‖transform Ω (u.val (some i)) ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [transform_graph ho hb, norm_mul, norm_neg, mul_pow]
  have hπ := Real.pi_gt_three
  have h1 : 1 ≤ 2 * Real.pi := by linarith
  gcongr
  simp only [symbol, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- Splitting at R gives a tail controlled by the whole graph norm. -/
theorem split_norm (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : graph Ω)
    {R : ℝ} (hr : 0 < R) :
    ‖incl Ω u‖ ^ 2 ≤
      (∫ ξ in closedBall (0 : V d) R, ‖transform Ω (incl Ω u) ξ‖ ^ 2) +
        ‖u‖ ^ 2 / R ^ 2 := by
  let B := closedBall (0 : V d) R
  let f := fun ξ => ‖transform Ω (incl Ω u) ξ‖ ^ 2
  let g := fun (i : Fin d) ξ => ‖transform Ω (u.val (some i)) ξ‖ ^ 2
  have hi : Integrable f := (transform_sq ho hb _).1
  have hj (i : Fin d) : Integrable (g i) := (transform_sq ho hb _).1
  have he : (∫ ξ, (∑ i, g i ξ) / R ^ 2) ≤ ‖u‖ ^ 2 / R ^ 2 := by
    rw [integral_div,integral_finsetSum _ fun i _ => hj i]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [g, (transform_sq ho hb _).2]
    change _ ≤ ‖u.val‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
    exact le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (add_le_add_right he _)
  rw [← (transform_sq ho hb (incl Ω u)).2, ← integral_indicator measurableSet_closedBall,
    ← integral_add (hi.indicator measurableSet_closedBall)
      ((integrable_finsetSum _ (fun i _ => hj i)).div_const _)]
  apply integral_mono hi ((hi.indicator measurableSet_closedBall).add
    ((integrable_finsetSum _ (fun i _ => hj i)).div_const _))
  intro ξ
  change f ξ ≤ B.indicator f ξ + (∑ i, g i ξ) / R ^ 2
  by_cases h : ξ ∈ B
  · rw [indicator_of_mem h]
    unfold g
    exact le_add_of_nonneg_right (by positivity)
  rw [indicator_of_notMem h,zero_add,le_div_iff₀ (by positivity),mul_comm]
  have hR : R < ‖ξ‖ := by simpa [B] using h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hR.le 2)
    (sq_nonneg _)).trans (transform_moment ho hb u ξ)

theorem eval_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : Space Ω) (ξ : V d) :
    transform Ω u ξ = ⟪test Ω (phase ξ),u⟫ := by
  rw [transform_eq ho,test_eq (bounded_memLp ho hb (phase_smooth ξ).continuous)]

theorem uniform_bound (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : Space Ω)
    (hu : ‖u‖ ≤ 2) (ξ : V d) : ‖transform Ω u ξ‖ ≤ vol Ω + 4 := by
  have := finite_dx hb
  rw [transform_eq ho]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun x => ‖u x‖ ^ 2) (dx Ω) := (Lp.memLp u).norm.integrable_sq
  have h : (∫ x, ‖u x * phase ξ x‖ ∂dx Ω) ≤ ∫ x, 1 + ‖u x‖ ^ 2 ∂dx Ω := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_const _).add hi)
    filter_upwards with x
    simp only [Pi.add_apply,norm_mul,phase,Circle.norm_coe,mul_one]
    nlinarith [sq_nonneg (‖u x‖ - 1)]
  rw [integral_add (integrable_const _) hi,integral_const,smul_eq_mul,mul_one,L2_sq] at h
  have he : (dx Ω).real univ = vol Ω := by simp [dx,vol,measureReal_def]
  rw [he] at h
  exact h.trans (by nlinarith [norm_nonneg u])



theorem strong_of_weak (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : ℕ → graph Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : graph Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0)) :
    Tendsto (fun n => incl Ω (u n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun R : ℝ => 4 / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨R,hr,hr'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2)))).exists
  let F := fun n ξ => ‖transform Ω (incl Ω (u n)) ξ‖ ^ 2
  have hF : Tendsto (fun n => ∫ ξ in closedBall (0 : V d) R, F n ξ) atTop (𝓝 0) := by
    have hi : IntegrableOn (fun _ : V d => (vol Ω + 4) ^ 2) (closedBall 0 R) :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
    rw [← integral_zero (μ := volume.restrict (closedBall (0 : V d) R)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
    rotate_left 2
    · filter_upwards with ξ
      have h := hw ((incl Ω).adjoint (test Ω (phase ξ)))
      simp only [ContinuousLinearMap.adjoint_inner_left, ← eval_eq ho hb] at h
      simpa [F] using h.norm.pow 2
    · intro n
      exact (transform_sq ho hb (incl Ω (u n))).1.restrict.aestronglyMeasurable
    · intro n
      filter_upwards with ξ
      have h : ‖incl Ω (u n)‖ ≤ 2 := (PiLp.norm_apply_le (u n).val none).trans (hu n)
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (uniform_bound ho hb _ h ξ) 2
  filter_upwards [hF.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2))] with n hn
  rw [dist_zero_right]
  have h := split_norm ho hb (u n) hr
  have h' := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2)
    (sq_nonneg R)
  dsimp only [F] at hn
  rw [show (2:ℝ)^2 = 4 by norm_num] at h'
  nlinarith

/-- The zero-trace graph embeds compactly into the original L² space. -/
theorem compact_incl (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsCompactOperator (incl Ω) := by
  have := finite_dx hb
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Space Ω) := by infer_instance
  have : SecondCountableTopology (Data Ω) := by infer_instance
  have : SecondCountableTopology (graph Ω) := by infer_instance
  apply (isCompactOperator_iff_image_closedBall_subset_compact _ one_pos).mpr
  refine ⟨_,isCompact_iff_isSeqCompact.mpr ?_,Subset.rfl⟩
  intro x hx
  choose u hu he using hx
  have hu' (n : ℕ) : ‖u n‖ ≤ 1 := by simpa using hu n
  obtain ⟨v,hv,k,hk,h⟩ := weak_subseq hu'
  refine ⟨incl Ω v,⟨v,by simpa using hv,rfl⟩,k,hk,?_⟩
  have hs : Tendsto (fun n => incl Ω (u (k n) - v)) atTop (𝓝 0) := by
    apply strong_of_weak ho hb
    · intro n
      exact (norm_sub_le _ _).trans (by linarith [hu' (k n)])
    · intro z
      simpa only [inner_sub_right,sub_self] using (h z).sub_const ⟪z,v⟫
  have he' (n : ℕ) : incl Ω (u n) = x n := he n
  simp only [map_sub,he'] at hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Function.comp_def] using hs.norm)

end Weyl.Dirichlet
